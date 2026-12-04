/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.AbsoluteValue.Extension

import Mathlib.Analysis.Normed.Field.Ultra

/-!
# Ultrametric Orthogonal Bases and Constructive Orthogonalization

Foundations (Lean with standard axioms) for non-Archimedean orthogonality of vectors with respect
to an ultrametric seminorm `N` over a non-Archimedean normed field `K`, explicit norm-equivalence
constants via basis coordinate bounds, ultrametric Hadamard and triangular dual-matrix bounds, and
the constructive orthogonalization algorithm for lattices.

## Main declarations

- `Seminorm.IsUltrametricOrthogonal`, `Seminorm.isUltrametricOrthogonal_def`,
  `Seminorm.isUltrametricOrthogonal_iff_univ`, `Seminorm.isUltrametricOrthogonal_iff_le`:
  ultrametric orthogonality of vector families with respect to a `Seminorm K V`.
- `Seminorm.isNonarchimedean_normSeminorm_pi`, `Seminorm.isUltrametricOrthogonal_piBasisFun`,
  `Seminorm.le_max_norm_of_isNonarchimedean`, `Seminorm.equiv_maxNorm_of_isPosDef`:
  properties of the maximum norm on `ι → K`, explicit `max_i N(e_i)` upper bound, and norm
  equivalence over complete nontrivially valued fields.
- `Seminorm.norm_det_le_prod_col_norm`, `Seminorm.isUltrametricOrthogonal_of_lowerTriangular`,
  `Seminorm.isUltrametricOrthogonal_of_upperTriangular`,
  `Seminorm.dual_upperTriangular_of_lowerTriangular`: ultrametric Hadamard bound and orthogonal
  triangular dual-basis matrix bounds.
- `Seminorm.orthogAlgorithm`, `Seminorm.orthogAlgorithm_correct`: constructive orthogonalization
  algorithm producing an ordered `N`-orthogonal `R`-basis and triangular permuted matrix form.
-/

public section

open scoped NNReal Matrix

namespace Seminorm

section OrthogonalDefs

variable {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]

/-- A family `v : ι → V` is *ultrametrically `N`-orthogonal* if for every finite subset `s` and
scalars `c : ι → K`, `N (∑ i ∈ s, c i • v i) = sup_{i ∈ s} N (c i • v i)`. -/
@[expose] def IsUltrametricOrthogonal {ι : Type*} (N : Seminorm K V) (v : ι → V) : Prop :=
  ∀ (s : Finset ι) (c : ι → K),
    N (∑ i ∈ s, c i • v i) = ((s.sup (α := ℝ≥0) fun i ↦ (N (c i • v i)).toNNReal) : ℝ)

/-- Propositional unfolding lemma for `Seminorm.IsUltrametricOrthogonal`. -/
theorem isUltrametricOrthogonal_def {ι : Type*} (N : Seminorm K V) (v : ι → V) :
    N.IsUltrametricOrthogonal v =
      (∀ (s : Finset ι) (c : ι → K), N (∑ i ∈ s, c i • v i) =
        ((s.sup (α := ℝ≥0) fun i ↦ (N (c i • v i)).toNNReal) : ℝ)) := by
  rfl

/-- For a finite index type `ι`, `N`-orthogonality reduces to total sums over `Finset.univ`. -/
@[simp]
theorem isUltrametricOrthogonal_iff_univ {ι : Type*} [Fintype ι] (N : Seminorm K V)
    (v : ι → V) :
    N.IsUltrametricOrthogonal v ↔
      ∀ c : ι → K, N (∑ i : ι, c i • v i) =
        ((Finset.univ.sup (α := ℝ≥0) fun i ↦ (N (c i • v i)).toNNReal) : ℝ) := by
  classical
  refine ⟨fun h c ↦ h Finset.univ c, fun h s c ↦ ?_⟩
  let c' : ι → K := fun i ↦ if i ∈ s then c i else 0
  have hsum : (∑ i ∈ s, c i • v i) = ∑ i : ι, c' i • v i := by
    calc
      (∑ i ∈ s, c i • v i) = ∑ i ∈ s, c' i • v i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [c', hi]
      _ = ∑ i : ι, c' i • v i :=
        Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ by simp [c', hi]
  have hsup : (s.sup (α := ℝ≥0) fun i ↦ (N (c i • v i)).toNNReal) =
      Finset.univ.sup (α := ℝ≥0) fun i ↦ (N (c' i • v i)).toNNReal := by
    refine le_antisymm (Finset.sup_le fun i hi ↦ ?_) (Finset.sup_le fun i _ ↦ ?_)
    · refine le_trans (le_of_eq ?_)
        (Finset.le_sup (f := fun j ↦ (N (c' j • v j)).toNNReal) (Finset.mem_univ i))
      simp [c', hi]
    · by_cases hi : i ∈ s
      · refine le_trans (le_of_eq ?_)
          (Finset.le_sup (f := fun j ↦ (N (c j • v j)).toNNReal) hi)
        simp [c', hi]
      · simp [c', hi]
  rw [hsum, h c', hsup]

/-- Coordinate lower bound for an `N`-orthogonal family on a finite subset. -/
theorem IsUltrametricOrthogonal.norm_smul_le {ι : Type*} {N : Seminorm K V} {v : ι → V}
    (hv : N.IsUltrametricOrthogonal v) (s : Finset ι) (c : ι → K) {i : ι} (hi : i ∈ s) :
    N (c i • v i) ≤ N (∑ j ∈ s, c j • v j) := by
  rw [hv s c]
  have hnn : (N (c i • v i)).toNNReal ≤
      s.sup (α := ℝ≥0) fun j ↦ (N (c j • v j)).toNNReal :=
    Finset.le_sup (f := fun j ↦ (N (c j • v j)).toNNReal) hi
  exact (Real.coe_toNNReal (N (c i • v i)) (apply_nonneg _ _)).symm.le.trans
    (NNReal.coe_le_coe.mpr hnn)

/-- Coordinate lower bound for an `N`-orthogonal family over a `Fintype`. -/
theorem IsUltrametricOrthogonal.norm_smul_le_univ {ι : Type*} [Fintype ι] {N : Seminorm K V}
    {v : ι → V} (hv : N.IsUltrametricOrthogonal v) (c : ι → K) (i : ι) :
    N (c i • v i) ≤ N (∑ j : ι, c j • v j) :=
  hv.norm_smul_le Finset.univ c (Finset.mem_univ i)

/-- Every `N`-orthogonal family of nonzero vectors under a definite seminorm `N` is `K`-linearly
independent. -/
theorem IsUltrametricOrthogonal.linearIndependent {ι : Type*} {N : Seminorm K V}
    (hN : PaperLib.Seminorm.IsPosDef N) {v : ι → V} (hv : N.IsUltrametricOrthogonal v)
    (hv0 : ∀ i, v i ≠ 0) :
    LinearIndependent K v := by
  refine linearIndependent_iff'.mpr fun s c hc i hi ↦ ?_
  have hle := hv.norm_smul_le s c hi
  rw [hc, map_zero, map_smul_eq_mul] at hle
  have hpos : 0 < N (v i) := hN.pos_of_ne_zero (hv0 i)
  have hc0 : ‖c i‖ = 0 := by nlinarith [norm_nonneg (c i)]
  exact norm_eq_zero.mp hc0

/-- Reindexing an `N`-orthogonal family along an equivalence preserves `N`-orthogonality. -/
theorem IsUltrametricOrthogonal.comp_equiv {ι ι' : Type*} {N : Seminorm K V} {v : ι → V}
    (hv : N.IsUltrametricOrthogonal v) (e : ι' ≃ ι) :
    N.IsUltrametricOrthogonal (v ∘ e) := by
  classical
  intro s c
  have hsum : (∑ i ∈ s, c i • (v ∘ e) i) =
      ∑ j ∈ s.map e.toEmbedding, c (e.symm j) • v j := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ by simp
  have hsup : (s.sup (α := ℝ≥0) fun i ↦ (N (c i • (v ∘ e) i)).toNNReal) =
      (s.map e.toEmbedding).sup (α := ℝ≥0) fun j ↦ (N (c (e.symm j) • v j)).toNNReal := by
    refine le_antisymm (Finset.sup_le fun i hi ↦ ?_) (Finset.sup_le fun j hj ↦ ?_)
    · refine le_trans (le_of_eq ?_)
        (Finset.le_sup (f := fun j ↦ (N (c (e.symm j) • v j)).toNNReal)
          (Finset.mem_map_of_mem e.toEmbedding hi))
      simp
    · rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
      refine le_trans (le_of_eq ?_)
        (Finset.le_sup (f := fun i ↦ (N (c i • (v ∘ e) i)).toNNReal) hi)
      simp
  rw [hsum, hv, hsup]

/-- Scaling each vector of an `N`-orthogonal family by scalars preserves `N`-orthogonality. -/
theorem IsUltrametricOrthogonal.smul {ι : Type*} {N : Seminorm K V} {v : ι → V}
    (hv : N.IsUltrametricOrthogonal v) (a : ι → K) :
    N.IsUltrametricOrthogonal (fun i ↦ a i • v i) := by
  intro s c
  have hsum : (∑ i ∈ s, c i • (a i • v i)) = ∑ i ∈ s, (c i * a i) • v i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]
  rw [hsum, hv s (fun i ↦ c i * a i)]
  congr 1
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  rw [smul_smul]

/-- An ultrametric seminorm bounds any finite sum by the supremum of its term norms. -/
theorem isNonarchimedean_sum_le {ι : Type*} {N : Seminorm K V}
    (hN : IsNonarchimedean N) (s : Finset ι) (f : ι → V) :
    N (∑ i ∈ s, f i) ≤ ((s.sup (α := ℝ≥0) fun i ↦ (N (f i)).toNNReal) : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sup_insert]
    refine (hN (f i) (∑ j ∈ s, f j)).trans (max_le ?_ ?_)
    · refine (Real.coe_toNNReal (N (f i)) (apply_nonneg _ _)).symm.le.trans ?_
      exact NNReal.coe_le_coe.mpr le_sup_left
    · exact ih.trans (NNReal.coe_le_coe.mpr le_sup_right)

/-- Ultrametric dominance: if `N y < N x` for an ultrametric seminorm `N`, then
`N (x + y) = N x`. -/
theorem isNonarchimedean_add_eq_left {N : Seminorm K V} (hN : IsNonarchimedean N)
    {x y : V} (hxy : N y < N x) : N (x + y) = N x := by
  refine le_antisymm ((hN x y).trans (max_le le_rfl hxy.le)) ?_
  have hle : N x ≤ max (N (x + y)) (N (-y)) := by
    simpa [add_sub_cancel_right] using hN (x + y) (-y)
  rw [map_neg_eq_map] at hle
  rcases le_max_iff.mp hle with h | h
  · exact h
  · exact absurd h hxy.not_ge

/-- Symmetric form of ultrametric dominance: if `N x < N y`, then `N (x + y) = N y`. -/
theorem isNonarchimedean_add_eq_right {N : Seminorm K V} (hN : IsNonarchimedean N)
    {x y : V} (hxy : N x < N y) : N (x + y) = N y := by
  rw [add_comm]
  exact isNonarchimedean_add_eq_left hN hxy

/-- For an ultrametric seminorm `N`, a family `v` is `N`-orthogonal if and only if each
term `N (c i • v i)` is bounded above by `N (∑ j ∈ s, c j • v j)`. -/
theorem isUltrametricOrthogonal_iff_le {ι : Type*} {N : Seminorm K V}
    (hN : IsNonarchimedean N) (v : ι → V) :
    N.IsUltrametricOrthogonal v ↔
      ∀ (s : Finset ι) (c : ι → K) (i : ι), i ∈ s → N (c i • v i) ≤ N (∑ j ∈ s, c j • v j) := by
  refine ⟨fun hv s c i hi ↦ hv.norm_smul_le s c hi, fun h s c ↦ ?_⟩
  refine le_antisymm (isNonarchimedean_sum_le hN s (fun i ↦ c i • v i)) ?_
  rw [← Real.coe_toNNReal (N (∑ j ∈ s, c j • v j)) (apply_nonneg _ _), NNReal.coe_le_coe]
  refine Finset.sup_le fun i hi ↦ Real.toNNReal_le_toNNReal (h s c i hi)

end OrthogonalDefs

section MaxNormAndEquiv

variable {K V : Type*} [NormedField K]

/-- On `ι → K`, the maximum norm `normSeminorm K (ι → K)` is non-Archimedean. -/
theorem isNonarchimedean_normSeminorm_pi (ι : Type*) [Fintype ι] [IsUltrametricDist K] :
    IsNonarchimedean (normSeminorm K (ι → K)) := fun x y ↦ by
  simp only [coe_normSeminorm]
  rw [Pi.norm_def, ← Real.coe_toNNReal (max ‖x‖ ‖y‖) (by positivity), NNReal.coe_le_coe,
    Finset.sup_le_iff]
  intro i _
  rw [Real.le_toNNReal_iff_coe_le (by positivity), coe_nnNorm]
  exact (IsUltrametricDist.norm_add_le_max (x i) (y i)).trans
    (max_le_max (norm_le_pi_norm x i) (norm_le_pi_norm y i))

/-- The standard coordinate basis `Pi.basisFun K ι` is `M`-orthogonal for the maximum norm
`normSeminorm K (ι → K)`. -/
theorem isUltrametricOrthogonal_piBasisFun (ι : Type*) [Fintype ι] :
    (normSeminorm K (ι → K)).IsUltrametricOrthogonal (Pi.basisFun K ι) := by
  classical
  rw [isUltrametricOrthogonal_iff_univ]
  intro c
  have hsum : (∑ i : ι, c i • Pi.basisFun K ι i) = c := by
    ext j
    simp [Pi.basisFun_apply, Pi.single_apply]
  have hhterm : ∀ i : ι, ‖c i • Pi.basisFun K ι i‖ = ‖c i‖ := fun i ↦ by
    rw [norm_smul, Pi.basisFun_apply, Pi.norm_single, norm_one, mul_one]
  simp only [coe_normSeminorm, hsum, hhterm, Pi.norm_def]
  congr 1
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  rw [← coe_nnNorm, Real.toNNReal_coe]

/-- Coordinate upper bound for an ultrametric seminorm `N` relative to a finite basis `e`:
`N v ≤ (max_i N (e i)) * max_i ‖e.repr v i‖`. -/
theorem le_max_norm_of_isNonarchimedean {ι : Type*} [Fintype ι]
    [AddCommGroup V] [Module K V] {N : Seminorm K V} (hN : IsNonarchimedean N)
    (e : Module.Basis ι K V) (v : V) :
    N v ≤ ((Finset.univ.sup (α := ℝ≥0) fun i ↦ (N (e i)).toNNReal) : ℝ) *
      ((Finset.univ.sup (α := ℝ≥0) fun i ↦ ‖e.repr v i‖₊) : ℝ) := by
  calc
    N v = N (∑ i : ι, e.repr v i • e i) := by rw [e.sum_repr]
    _ ≤ ((Finset.univ.sup (α := ℝ≥0) fun i ↦ (N (e.repr v i • e i)).toNNReal) : ℝ) :=
      isNonarchimedean_sum_le hN Finset.univ _
    _ ≤ ((Finset.univ.sup (α := ℝ≥0) fun i ↦ (N (e i)).toNNReal) : ℝ) *
        ((Finset.univ.sup (α := ℝ≥0) fun i ↦ ‖e.repr v i‖₊) : ℝ) := by
      rw [← NNReal.coe_mul, NNReal.coe_le_coe, Finset.sup_le_iff]
      intro i _
      have hterm : (N (e.repr v i • e i)).toNNReal =
          (N (e i)).toNNReal * ‖e.repr v i‖₊ := by
        apply NNReal.eq
        rw [NNReal.coe_mul, Real.coe_toNNReal _ (apply_nonneg _ _),
          Real.coe_toNNReal _ (apply_nonneg _ _), map_smul_eq_mul, coe_nnNorm, mul_comm]
      rw [hterm]
      exact mul_le_mul'
        (Finset.le_sup (f := fun j ↦ (N (e j)).toNNReal) (Finset.mem_univ i))
        (Finset.le_sup (f := fun j ↦ ‖e.repr v j‖₊) (Finset.mem_univ i))

/-- Coordinate upper bound on `ι → K`: `N v ≤ (max_i N (Pi.basisFun K ι i)) * ‖v‖`. -/
theorem le_max_norm_pi_of_isNonarchimedean {ι : Type*} [Fintype ι]
    {N : Seminorm K (ι → K)} (hN : IsNonarchimedean N) (v : ι → K) :
    N v ≤ ((Finset.univ.sup (α := ℝ≥0) fun i ↦ (N (Pi.basisFun K ι i)).toNNReal) : ℝ) * ‖v‖ := by
  have h := le_max_norm_of_isNonarchimedean hN (Pi.basisFun K ι) v
  simpa [Pi.basisFun_repr, Pi.norm_def] using h

end MaxNormAndEquiv

section CompleteEquiv

/-- Explicit equivalence between any positive-definite ultrametric seminorm `N` on `ι → K` and
the maximum norm over a complete nontrivially valued ultrametric field `K`, with
`c₁ = (max_i N (e_i))⁻¹`. -/
theorem equiv_maxNorm_of_isPosDef {K ι : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [Fintype ι] [Nonempty ι] {N : Seminorm K (ι → K)}
    (hN_pos : PaperLib.Seminorm.IsPosDef N) (hN_ultra : IsNonarchimedean N) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      let c₁ : ℝ := ((Finset.univ.sup (α := ℝ≥0) fun i ↦
        (N (Pi.basisFun K ι i)).toNNReal) : ℝ)⁻¹
      0 < c₁ ∧ ∀ v : ι → K, c₁ * N v ≤ ‖v‖ ∧ ‖v‖ ≤ c₂ * N v := by
  obtain ⟨C, hC, hC_bound⟩ :=
    PaperLib.Seminorm.equiv_of_finiteDimensional hN_pos
      (PaperLib.Seminorm.isPosDef_normSeminorm K (ι → K))
  let M_e : ℝ := ((Finset.univ.sup (α := ℝ≥0) fun i ↦
    (N (Pi.basisFun K ι i)).toNNReal) : ℝ)
  have hM_pos : 0 < M_e := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h0 : (Pi.basisFun K ι i₀) ≠ 0 := (Pi.basisFun K ι).ne_zero i₀
    have hpos : 0 < N (Pi.basisFun K ι i₀) := hN_pos.pos_of_ne_zero h0
    have hle : N (Pi.basisFun K ι i₀) ≤ M_e := by
      have : (N (Pi.basisFun K ι i₀)).toNNReal ≤
          Finset.univ.sup (α := ℝ≥0) fun i ↦ (N (Pi.basisFun K ι i)).toNNReal :=
        Finset.le_sup (f := fun i ↦ (N (Pi.basisFun K ι i)).toNNReal) (Finset.mem_univ i₀)
      exact (Real.coe_toNNReal _ (apply_nonneg _ _)).symm.le.trans (NNReal.coe_le_coe.mpr this)
    exact lt_of_lt_of_le hpos hle
  refine ⟨C, hC, inv_pos.mpr hM_pos, fun v ↦ ⟨?_, ?_⟩⟩
  · have hle := le_max_norm_pi_of_isNonarchimedean hN_ultra v
    calc
      M_e⁻¹ * N v ≤ M_e⁻¹ * (M_e * ‖v‖) :=
        mul_le_mul_of_nonneg_left hle (inv_pos.mpr hM_pos).le
      _ = ‖v‖ := inv_mul_cancel_left₀ hM_pos.ne' _
  · have h2 : ‖v‖ ≤ C * N v := by
      have := (hC_bound v).2
      simpa [coe_normSeminorm] using this
    exact h2

end CompleteEquiv

section TriangularAndDual

/-- Ultrametric Hadamard inequality: `‖B.det‖ ≤ ∏ j, ‖col B j‖`. -/
theorem norm_det_le_prod_col_norm {K : Type*} [NormedField K] [IsUltrametricDist K]
    {n : ℕ} (B : Matrix (Fin n) (Fin n) K) :
    ‖B.det‖ ≤ ∏ j : Fin n, ‖fun i ↦ B i j‖ := by
  rw [Matrix.det_apply]
  have hsum : ‖∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, B (σ i) i‖ ≤
      ((Finset.univ.sup (α := ℝ≥0) fun σ : Equiv.Perm (Fin n) ↦
        ‖Equiv.Perm.sign σ • ∏ i : Fin n, B (σ i) i‖.toNNReal) : ℝ) := by
    have h := isNonarchimedean_sum_le (N := normSeminorm K K)
      (fun x y ↦ IsUltrametricDist.norm_add_le_max x y) Finset.univ
      (fun σ : Equiv.Perm (Fin n) ↦ Equiv.Perm.sign σ • ∏ i : Fin n, B (σ i) i)
    simpa [coe_normSeminorm] using h
  refine hsum.trans ?_
  rw [← Real.coe_toNNReal (∏ j : Fin n, ‖fun i ↦ B i j‖)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _), NNReal.coe_le_coe]
  refine Finset.sup_le fun σ _ ↦ ?_
  refine Real.toNNReal_le_toNNReal ?_
  have hsign : ‖Equiv.Perm.sign σ • ∏ i : Fin n, B (σ i) i‖ = ‖∏ i : Fin n, B (σ i) i‖ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  rw [hsign, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦
    norm_le_pi_norm (fun i ↦ B i j) (σ j)

/-- A lower-triangular matrix `B` with column-dominant diagonal entries (`‖B i j‖ ≤ ‖B j j‖`)
has `M`-orthogonal columns with `‖col B j‖ = ‖B j j‖`. -/
theorem isUltrametricOrthogonal_of_lowerTriangular {K : Type*} [NormedField K]
    [IsUltrametricDist K] {n : ℕ} (B : Matrix (Fin n) (Fin n) K)
    (hlow : ∀ i j : Fin n, i < j → B i j = 0)
    (hdom : ∀ i j : Fin n, ‖B i j‖ ≤ ‖B j j‖) :
    (normSeminorm K (Fin n → K)).IsUltrametricOrthogonal (fun j i ↦ B i j) ∧
      ∀ j : Fin n, ‖fun i ↦ B i j‖ = ‖B j j‖ := by
  have hcol : ∀ j : Fin n, ‖fun i ↦ B i j‖ = ‖B j j‖ := fun j ↦ by
    refine le_antisymm ?_ (norm_le_pi_norm (fun i ↦ B i j) j)
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    exact hdom i j
  refine ⟨?_, hcol⟩
  rw [isUltrametricOrthogonal_iff_le (isNonarchimedean_normSeminorm_pi (Fin n))]
  intro s c j hj
  by_cases hcj : ‖c j‖ * ‖B j j‖ = 0
  · simp only [coe_normSeminorm, norm_smul, hcol j, hcj]
    exact norm_nonneg _
  · have hpos : 0 < ‖c j‖ * ‖B j j‖ := lt_of_le_of_ne (by positivity) (Ne.symm hcj)
    let T := s.filter fun k ↦ ‖c k‖ * ‖B k k‖ =
      ((s.sup (α := ℝ≥0) fun m ↦ (‖c m‖ * ‖B m m‖).toNNReal) : ℝ)
    have hTne : T.Nonempty := by
      have hne : s.Nonempty := ⟨j, hj⟩
      obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup s hne (fun m ↦ (‖c m‖ * ‖B m m‖).toNNReal)
      refine ⟨m, Finset.mem_filter.mpr ⟨hm, ?_⟩⟩
      rw [← Real.coe_toNNReal (‖c m‖ * ‖B m m‖) (by positivity), hmax]
    let j₀ := T.min' hTne
    have hj₀T : j₀ ∈ T := Finset.min'_mem T hTne
    have hj₀s : j₀ ∈ s := (Finset.mem_filter.mp hj₀T).1
    have hj₀max : ‖c j₀‖ * ‖B j₀ j₀‖ =
        ((s.sup (α := ℝ≥0) fun m ↦ (‖c m‖ * ‖B m m‖).toNNReal) : ℝ) :=
      (Finset.mem_filter.mp hj₀T).2
    have hjn : ‖c j‖ * ‖B j j‖ ≤ ‖c j₀‖ * ‖B j₀ j₀‖ := by
      rw [hj₀max, ← Real.coe_toNNReal (‖c j‖ * ‖B j j‖) (by positivity), NNReal.coe_le_coe]
      exact Finset.le_sup (f := fun m ↦ (‖c m‖ * ‖B m m‖).toNNReal) hj
    have hj₀_pos : 0 < ‖c j₀‖ * ‖B j₀ j₀‖ := lt_of_lt_of_le hpos hjn
    have hcoord : (∑ k ∈ s, c k • (fun i ↦ B i k)) j₀ =
        c j₀ * B j₀ j₀ + ∑ k ∈ s.erase j₀, c k * B j₀ k := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.add_sum_erase s _ hj₀s]
    have hlt_rest : ‖∑ k ∈ s.erase j₀, c k * B j₀ k‖ < ‖c j₀ * B j₀ j₀‖ := by
      have hsum_le := isNonarchimedean_sum_le (N := normSeminorm K K)
        (fun x y ↦ IsUltrametricDist.norm_add_le_max x y) (s.erase j₀)
        (fun k ↦ c k * B j₀ k)
      simp only [coe_normSeminorm] at hsum_le
      refine lt_of_le_of_lt hsum_le ?_
      rw [← Real.coe_toNNReal ‖c j₀ * B j₀ j₀‖ (norm_nonneg _), NNReal.coe_lt_coe,
        Finset.sup_lt_iff]
      · intro k hk
        rw [Real.toNNReal_lt_toNNReal_iff (by simpa [norm_mul] using hj₀_pos)]
        have hk_s : k ∈ s := Finset.mem_of_mem_erase hk
        have hk_ne : k ≠ j₀ := Finset.ne_of_mem_erase hk
        rcases lt_or_gt_of_ne hk_ne with hkj | hjk
        · have hnotT : k ∉ T := fun hkT ↦ not_lt_of_ge (Finset.min'_le T k hkT) hkj
          have hlt_max : ‖c k‖ * ‖B k k‖ < ‖c j₀‖ * ‖B j₀ j₀‖ := by
            have hle : ‖c k‖ * ‖B k k‖ ≤ ‖c j₀‖ * ‖B j₀ j₀‖ := by
              rw [hj₀max, ← Real.coe_toNNReal (‖c k‖ * ‖B k k‖) (by positivity),
                NNReal.coe_le_coe]
              exact Finset.le_sup (f := fun m ↦ (‖c m‖ * ‖B m m‖).toNNReal) hk_s
            exact lt_of_le_of_ne hle fun heq ↦
              hnotT (Finset.mem_filter.mpr ⟨hk_s, heq.trans hj₀max⟩)
          calc
            ‖c k * B j₀ k‖ = ‖c k‖ * ‖B j₀ k‖ := norm_mul _ _
            _ ≤ ‖c k‖ * ‖B k k‖ := mul_le_mul_of_nonneg_left (hdom j₀ k) (norm_nonneg _)
            _ < ‖c j₀‖ * ‖B j₀ j₀‖ := hlt_max
            _ = ‖c j₀ * B j₀ j₀‖ := (norm_mul _ _).symm
        · rw [hlow j₀ k hjk, mul_zero, norm_zero]
          simpa [norm_mul] using hj₀_pos
      · exact Real.toNNReal_pos.mpr (by simpa [norm_mul] using hj₀_pos)
    have hnorm_j₀ : ‖(∑ k ∈ s, c k • (fun i ↦ B i k)) j₀‖ = ‖c j₀ * B j₀ j₀‖ := by
      rw [hcoord]
      exact isNonarchimedean_add_eq_left
        (N := normSeminorm K K) (fun x y ↦ IsUltrametricDist.norm_add_le_max x y) hlt_rest
    calc
      normSeminorm K (Fin n → K) (c j • (fun i ↦ B i j)) = ‖c j‖ * ‖B j j‖ := by
        simp [coe_normSeminorm, norm_smul, hcol j]
      _ ≤ ‖c j₀‖ * ‖B j₀ j₀‖ := hjn
      _ = ‖(∑ k ∈ s, c k • (fun i ↦ B i k)) j₀‖ := by rw [hnorm_j₀, norm_mul]
      _ ≤ normSeminorm K (Fin n → K) (∑ k ∈ s, c k • (fun i ↦ B i k)) := by
        simpa [coe_normSeminorm] using norm_le_pi_norm (∑ k ∈ s, c k • (fun i ↦ B i k)) j₀

/-- An upper-triangular matrix `D` with column-dominant diagonal entries (`‖D i j‖ ≤ ‖D j j‖`)
has `M`-orthogonal columns with `‖col D j‖ = ‖D j j‖`. -/
theorem isUltrametricOrthogonal_of_upperTriangular {K : Type*} [NormedField K]
    [IsUltrametricDist K] {n : ℕ} (D : Matrix (Fin n) (Fin n) K)
    (hup : ∀ i j : Fin n, j < i → D i j = 0)
    (hdom : ∀ i j : Fin n, ‖D i j‖ ≤ ‖D j j‖) :
    (normSeminorm K (Fin n → K)).IsUltrametricOrthogonal (fun j i ↦ D i j) ∧
      ∀ j : Fin n, ‖fun i ↦ D i j‖ = ‖D j j‖ := by
  let B : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ D i.rev j.rev
  have hB := isUltrametricOrthogonal_of_lowerTriangular B
    (fun i j hij ↦ hup i.rev j.rev (Fin.rev_lt_rev.mpr hij))
    (fun i j ↦ hdom i.rev j.rev)
  refine ⟨?_, fun j ↦ ?_⟩
  · let e : (Fin n → K) ≃ₗᵢ[K] (Fin n → K) :=
      { toFun := fun v i ↦ v i.rev
        invFun := fun v i ↦ v i.rev
        left_inv := fun v ↦ by ext i; simp
        right_inv := fun v ↦ by ext i; simp
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        norm_map' := fun v ↦ by
          apply le_antisymm
          · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
            intro i
            exact norm_le_pi_norm v i.rev
          · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
            intro i
            simpa using norm_le_pi_norm (fun k ↦ v k.rev) i.rev }
    have hcomp := hB.1.comp_equiv Fin.revPerm
    intro s c
    have heq : (∑ j ∈ s, c j • fun i ↦ D i j) =
        e (∑ j ∈ s, c j • fun i ↦ B i j.rev) := by
      ext i
      simp [e, B, Finset.sum_apply]
    simp only [coe_normSeminorm] at hcomp ⊢
    rw [heq, e.norm_map]
    have hcomp' := hcomp s c
    change ‖∑ j ∈ s, c j • fun i ↦ B i j.rev‖ =
        ↑(s.sup (α := ℝ≥0) fun j ↦ ‖c j • fun i ↦ B i j.rev‖.toNNReal) at hcomp'
    rw [hcomp']
    congr 1
    refine Finset.sup_congr rfl fun j _ ↦ ?_
    have hej : c j • (fun i ↦ D i j) = e (c j • fun i ↦ B i j.rev) := by
      ext i
      simp [e, B]
    rw [hej, e.norm_map]
  · refine le_antisymm ?_ (norm_le_pi_norm (fun i ↦ D i j) j)
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    exact hdom i j

private lemma det_lowerTriangular {K : Type*} [CommRing K] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K) (hlow : ∀ i j : Fin n, i < j → B i j = 0) :
    B.det = ∏ i : Fin n, B i i := by
  rw [Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin n), σ ≠ 1 →
      Equiv.Perm.sign σ • ∏ i : Fin n, B (σ i) i = 0 := by
    intro σ hσ
    have hlt : ∃ i : Fin n, σ i < i := by
      by_contra h
      push Not at h
      have hsum : (∑ i : Fin n, ((σ i : Fin n) : ℕ)) = ∑ i : Fin n, ((i : Fin n) : ℕ) :=
        Equiv.sum_comp σ (fun i : Fin n ↦ ((i : Fin n) : ℕ))
      have heq : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          ((i : Fin n) : ℕ) = ((σ i : Fin n) : ℕ) :=
        (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ Fin.le_def.mp (h j))).mp hsum.symm
      exact hσ (Equiv.Perm.ext fun i ↦ Fin.ext (heq i (Finset.mem_univ i)).symm)
    obtain ⟨i, hi⟩ := hlt
    rw [Finset.prod_eq_zero (f := fun x ↦ B (σ x) x) (Finset.mem_univ i) (hlow (σ i) i hi),
      smul_zero]
  rw [Finset.sum_eq_single 1 (fun σ _ hσ ↦ hterm σ hσ) (fun h ↦ absurd (Finset.mem_univ 1) h)]
  simp

/-- Dual matrix of a dominant lower-triangular matrix: if `B` is lower-triangular with
`B i i ≠ 0` and `‖B i j‖ ≤ ‖B j j‖`, then `D := (B⁻¹)ᵀ` is upper-triangular with
`D j j = (B j j)⁻¹`, `‖D i j‖ ≤ ‖D j j‖`, and `M`-orthogonal columns of norm `‖B j j‖⁻¹`. -/
theorem dual_upperTriangular_of_lowerTriangular {K : Type*} [NormedField K]
    [IsUltrametricDist K] {n : ℕ} (B : Matrix (Fin n) (Fin n) K)
    (hlow : ∀ i j : Fin n, i < j → B i j = 0)
    (hdiag : ∀ i : Fin n, B i i ≠ 0)
    (hdom : ∀ i j : Fin n, ‖B i j‖ ≤ ‖B j j‖) :
    let D : Matrix (Fin n) (Fin n) K := (B⁻¹)ᵀ
    (∀ i j : Fin n, j < i → D i j = 0) ∧
    (∀ j : Fin n, D j j = (B j j)⁻¹) ∧
    (∀ i j : Fin n, ‖D i j‖ ≤ ‖D j j‖) ∧
    (normSeminorm K (Fin n → K)).IsUltrametricOrthogonal (fun j i ↦ D i j) ∧
    (∀ j : Fin n, ‖fun i ↦ D i j‖ = ‖B j j‖⁻¹) := by
  intro D
  have hdet : B.det = ∏ i : Fin n, B i i := det_lowerTriangular B hlow
  have hdet_ne : B.det ≠ 0 := by
    rw [hdet]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i
  have hinv : B⁻¹ = B.det⁻¹ • B.adjugate := Matrix.inv_eq_left_inv (by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul])
  have hD_entry : ∀ i j : Fin n, D i j = B.det⁻¹ * (B.updateRow i (Pi.single j 1)).det :=
    fun i j ↦ by
      change (B⁻¹) j i = _
      rw [hinv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  have hup : ∀ i j : Fin n, j < i → D i j = 0 := by
    intro i j hji
    rw [hD_entry]
    have hzero : ∀ σ : Equiv.Perm (Fin n),
        (∏ r : Fin n, (B.updateRow i (Pi.single j 1)) r (σ r)) = 0 := by
      intro σ
      by_cases hσi : σ i = j
      · by_cases hlt : ∃ r ∈ Finset.Iic j, j < σ r
        · rcases hlt with ⟨r, hrIic, hσr⟩
          refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
          rw [Matrix.updateRow_ne (ne_of_lt (lt_of_le_of_lt (Finset.mem_Iic.mp hrIic) hji))]
          exact hlow r (σ r) (lt_of_le_of_lt (Finset.mem_Iic.mp hrIic) hσr)
        · push Not at hlt
          exfalso
          have himg : (insert i (Finset.Iic j)).image σ ⊆ Finset.Iic j := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
            rw [Finset.mem_Iic]
            rcases Finset.mem_insert.mp hr with rfl | hrIic
            · exact hσi.le
            · exact hlt r hrIic
          have hcard := Finset.card_le_card himg
          have hi_not : i ∉ Finset.Iic j := by simp [Finset.mem_Iic, not_le_of_gt hji]
          rw [Finset.card_image_of_injective _ σ.injective,
            Finset.card_insert_of_notMem hi_not, Fin.card_Iic] at hcard
          omega
      · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [Matrix.updateRow_self, hσi]
    have hdet0 : (B.updateRow i (Pi.single j 1)).det = 0 := by
      rw [← Matrix.det_transpose, Matrix.det_apply]
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      change Equiv.Perm.sign σ • ∏ r : Fin n, (B.updateRow i (Pi.single j 1)) r (σ r) = 0
      rw [hzero σ, smul_zero]
    rw [hdet0, mul_zero]
  have hdiagD : ∀ j : Fin n, D j j = (B j j)⁻¹ := by
    intro j
    have hmul : (B⁻¹ * B) j j = 1 := by
      rw [Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hdet_ne), Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at hmul
    have hterm : ∀ k : Fin n, k ≠ j → B⁻¹ j k * B k j = 0 := by
      intro k hkj
      rcases lt_or_gt_of_ne hkj with hkj_lt | hjk_lt
      · rw [hlow k j hkj_lt, mul_zero]
      · have hD0 : D k j = 0 := hup k j hjk_lt
        change B⁻¹ j k = 0 at hD0
        rw [hD0, zero_mul]
    rw [Finset.sum_eq_single j (fun k _ hk ↦ hterm k hk)
      (fun h ↦ absurd (Finset.mem_univ j) h)] at hmul
    exact eq_inv_of_mul_eq_one_left hmul
  have hD_norm : ∀ i j : Fin n, ‖D i j‖ ≤ ‖D j j‖ := fun i j ↦ by
    rw [hdiagD j, norm_inv, hD_entry, norm_mul, norm_inv, ← div_eq_inv_mul,
      div_le_iff₀ (norm_pos_iff.mpr hdet_ne), inv_mul_eq_div]
    conv_lhs => rw [← Matrix.det_transpose, Matrix.det_apply]
    let M₀ := B.updateRow i (Pi.single j 1)
    have hsum : ‖∑ σ : Equiv.Perm (Fin n),
        Equiv.Perm.sign σ • ∏ r : Fin n, M₀ r (σ r)‖ ≤
        ((Finset.univ.sup (α := ℝ≥0) fun σ : Equiv.Perm (Fin n) ↦
          ‖Equiv.Perm.sign σ • ∏ r : Fin n, M₀ r (σ r)‖.toNNReal) : ℝ) := by
      have h := isNonarchimedean_sum_le (N := normSeminorm K K)
        (fun x y ↦ IsUltrametricDist.norm_add_le_max x y) Finset.univ
        (fun σ : Equiv.Perm (Fin n) ↦ Equiv.Perm.sign σ • ∏ r : Fin n, M₀ r (σ r))
      simpa [coe_normSeminorm] using h
    refine hsum.trans ?_
    rw [← Real.coe_toNNReal (‖B.det‖ / ‖B j j‖) (by positivity), NNReal.coe_le_coe,
      Finset.sup_le_iff]
    intro σ _
    refine Real.toNNReal_le_toNNReal ?_
    have hsign : ‖Equiv.Perm.sign σ • ∏ r : Fin n, M₀ r (σ r)‖ = ‖∏ r : Fin n, M₀ r (σ r)‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    rw [hsign]
    by_cases hσ : σ i = j
    · have hprod_split : (∏ r : Fin n, M₀ r (σ r)) =
          ∏ r ∈ Finset.univ.erase i, B r (σ r) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hii : M₀ i (σ i) = 1 := by simp [M₀, hσ]
        rw [hii, one_mul]
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        simp [M₀, Matrix.updateRow_ne (Finset.ne_of_mem_erase hr)]
      rw [hprod_split, norm_prod, hdet, norm_prod]
      have hbij : (∏ r ∈ Finset.univ.erase i, ‖B (σ r) (σ r)‖) =
          ∏ c ∈ Finset.univ.erase j, ‖B c c‖ := by
        refine Finset.prod_bij (fun r _ ↦ σ r) (fun r hr ↦ ?_)
          (fun _ _ _ _ h ↦ σ.injective h) (fun c hc ↦ ?_) (fun _ _ ↦ rfl)
        · exact Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.ne_of_mem_erase hr) (σ.injective (h.trans hσ.symm)),
              Finset.mem_univ _⟩
        · refine ⟨σ.symm c, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by simp⟩
          intro h
          have hc' : σ (σ.symm c) = σ i := congrArg σ h
          rw [σ.apply_symm_apply, hσ] at hc'
          exact (Finset.ne_of_mem_erase hc) hc'
      have hle_diag : (∏ r ∈ Finset.univ.erase i, ‖B r (σ r)‖) ≤
          ∏ r ∈ Finset.univ.erase i, ‖B (σ r) (σ r)‖ :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun r _ ↦ hdom r (σ r)
      refine hle_diag.trans ?_
      rw [hbij, le_div_iff₀ (norm_pos_iff.mpr (hdiag j)), mul_comm,
        Finset.mul_prod_erase Finset.univ (fun c ↦ ‖B c c‖) (Finset.mem_univ j)]
    · have hii : M₀ i (σ i) = 0 := by simp [M₀, hσ]
      rw [Finset.prod_eq_zero (f := fun r ↦ M₀ r (σ r)) (Finset.mem_univ i) hii, norm_zero]
      positivity
  have hup_orth := isUltrametricOrthogonal_of_upperTriangular D hup hD_norm
  refine ⟨hup, hdiagD, hD_norm, hup_orth.1, fun j ↦ ?_⟩
  rw [hup_orth.2 j, hdiagD j, norm_inv]

end TriangularAndDual

section OrthogAlgorithm

private noncomputable def argmaxFinset {α : Type*} (s : Finset α)
    (hs : s.Nonempty) (f : α → ℝ) : α := by
  classical exact (Finset.exists_max_image s f hs).choose

private lemma argmaxFinset_mem {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    argmaxFinset s hs f ∈ s := by
  classical
  exact (Finset.exists_max_image s f hs).choose_spec.1

private lemma le_argmaxFinset {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ)
    {x : α} (hx : x ∈ s) : f x ≤ f (argmaxFinset s hs f) := by
  classical
  exact (Finset.exists_max_image s f hs).choose_spec.2 x hx

private noncomputable def stepMaxVecIdx {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]
    {m : ℕ} (N : Seminorm K V) (k : ℕ) (hk : k < m) (β : Fin m → V) : Fin m := by
  classical
  exact argmaxFinset (Finset.univ.filter fun l : Fin m ↦ k ≤ (l : ℕ))
    ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩ (fun l ↦ N (β l))

private lemma stepMaxVecIdx_ge {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]
    {m : ℕ} (N : Seminorm K V) (k : ℕ) (hk : k < m) (β : Fin m → V) :
    k ≤ (stepMaxVecIdx N k hk β : ℕ) := by
  classical
  exact (Finset.mem_filter.mp (argmaxFinset_mem
    (Finset.univ.filter fun l : Fin m ↦ k ≤ (l : ℕ))
    ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩ (fun l ↦ N (β l)))).2

private lemma le_stepMaxVecIdx {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]
    {m : ℕ} (N : Seminorm K V) (k : ℕ) (hk : k < m) (β : Fin m → V)
    {l : Fin m} (hl : k ≤ (l : ℕ)) : N (β l) ≤ N (β (stepMaxVecIdx N k hk β)) := by
  classical
  exact le_argmaxFinset (Finset.univ.filter fun l : Fin m ↦ k ≤ (l : ℕ))
    ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩ (fun l ↦ N (β l))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)

private noncomputable def stepMaxBasisIdx {K V : Type*} [NormedField K] [AddCommGroup V]
    [Module K V] {n : ℕ} (N : Seminorm K V) (e : Module.Basis (Fin n) K V) (k : ℕ)
    (hk : k < n) (v : V) (σ : Equiv.Perm (Fin n)) : Fin n := by
  classical
  exact argmaxFinset (Finset.univ.filter fun i : Fin n ↦ k ≤ (i : ℕ))
    ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
    (fun i ↦ N ((e.repr v) (σ i) • e (σ i)))

private lemma stepMaxBasisIdx_ge {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]
    {n : ℕ} (N : Seminorm K V) (e : Module.Basis (Fin n) K V) (k : ℕ) (hk : k < n)
    (v : V) (σ : Equiv.Perm (Fin n)) :
    k ≤ (stepMaxBasisIdx N e k hk v σ : ℕ) := by
  classical
  exact (Finset.mem_filter.mp (argmaxFinset_mem
    (Finset.univ.filter fun i : Fin n ↦ k ≤ (i : ℕ))
    ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
    (fun i ↦ N ((e.repr v) (σ i) • e (σ i))))).2

private lemma le_stepMaxBasisIdx {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]
    {n : ℕ} (N : Seminorm K V) (e : Module.Basis (Fin n) K V) (k : ℕ) (hk : k < n)
    (v : V) (σ : Equiv.Perm (Fin n)) {i : Fin n} (hi : k ≤ (i : ℕ)) :
    N ((e.repr v) (σ i) • e (σ i)) ≤
      N ((e.repr v) (σ (stepMaxBasisIdx N e k hk v σ)) •
        e (σ (stepMaxBasisIdx N e k hk v σ))) := by
  classical
  exact le_argmaxFinset (Finset.univ.filter fun i : Fin n ↦ k ≤ (i : ℕ))
    ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
    (fun i ↦ N ((e.repr v) (σ i) • e (σ i)))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)

private noncomputable def orthogStepCore {K V : Type*} [NormedField K] [AddCommGroup V]
    [Module K V] {n m : ℕ} (e : Module.Basis (Fin n) K V) (k : ℕ) (hkm : k < m) (hkn : k < n)
    (β : Fin m → V) (σ : Equiv.Perm (Fin n)) (l₀ : Fin m) (i₀ : Fin n) :
    (Fin m → V) × Equiv.Perm (Fin n) :=
  let β₁ := β ∘ Equiv.swap ⟨k, hkm⟩ l₀
  let σ₁ := σ * Equiv.swap ⟨k, hkn⟩ i₀
  let a_kk := (e.repr (β₁ ⟨k, hkm⟩)) (σ₁ ⟨k, hkn⟩)
  let β₂ : Fin m → V := fun l ↦
    if k < (l : ℕ) then β₁ l - ((e.repr (β₁ l)) (σ₁ ⟨k, hkn⟩) / a_kk) • β₁ ⟨k, hkm⟩ else β₁ l
  (β₂, σ₁)

private noncomputable def orthogStepBody {K V : Type*} [NormedField K] [AddCommGroup V]
    [Module K V] {n m : ℕ} (N : Seminorm K V) (e : Module.Basis (Fin n) K V) (k : ℕ)
    (hkm : k < m) (hkn : k < n) (β : Fin m → V) (σ : Equiv.Perm (Fin n)) :
    (Fin m → V) × Equiv.Perm (Fin n) :=
  let l₀ := stepMaxVecIdx N k hkm β
  let β₁ := β ∘ Equiv.swap ⟨k, hkm⟩ l₀
  let i₀ := stepMaxBasisIdx N e k hkn (β₁ ⟨k, hkm⟩) σ
  orthogStepCore e k hkm hkn β σ l₀ i₀

/-- Single step `k` of the constructive ultrametric orthogonalization algorithm for a family
`α : Fin m → V` relative to an ambient basis `e : Module.Basis (Fin n) K V`.
Note that the basis-reordering search runs over the full remaining ambient range `k ≤ j < n`. -/
noncomputable def orthogStep {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]
    {n m : ℕ} (N : Seminorm K V) (e : Module.Basis (Fin n) K V) (k : ℕ)
    (state : (Fin m → V) × Equiv.Perm (Fin n)) : (Fin m → V) × Equiv.Perm (Fin n) :=
  if hk : k < m ∧ k < n then orthogStepBody N e k hk.1 hk.2 state.1 state.2 else state

private lemma orthogStep_eq_body {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]
    {n m : ℕ} (N : Seminorm K V) (e : Module.Basis (Fin n) K V) (k : ℕ)
    (hkm : k < m) (hkn : k < n) (β : Fin m → V) (σ : Equiv.Perm (Fin n)) :
    orthogStep N e k (β, σ) = orthogStepBody N e k hkm hkn β σ := by
  simp only [orthogStep, hkm, hkn, and_self, ↓reduceDIte]

/-- First `k` steps of the ultrametric orthogonalization algorithm starting from `(α, 1)`. -/
noncomputable def orthogPrefix {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]
    {n m : ℕ} (N : Seminorm K V) (e : Module.Basis (Fin n) K V) (α : Fin m → V) :
    ℕ → (Fin m → V) × Equiv.Perm (Fin n)
  | 0 => (α, 1)
  | k + 1 => orthogStep N e k (orthogPrefix N e α k)

/-- The constructive ultrametric orthogonalization algorithm returning the reduced basis `β`
and the final ambient basis permutation `σ`. -/
noncomputable def orthogAlgorithm {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]
    {n m : ℕ} (N : Seminorm K V) (e : Module.Basis (Fin n) K V) (α : Fin m → V) :
    (Fin m → V) × Equiv.Perm (Fin n) :=
  orthogPrefix N e α m

private structure OrthogInv {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]
    {n m : ℕ} (N : Seminorm K V) (R : Subring K) (e : Module.Basis (Fin n) K V)
    (α : Fin m → V) (k : ℕ) (β : Fin m → V) (σ : Equiv.Perm (Fin n)) : Prop where
  span_eq : Submodule.span R (Set.range β) = Submodule.span R (Set.range α)
  li : LinearIndependent K β
  lower : ∀ j : Fin m, (j : ℕ) < k → ∀ i : Fin n, (i : ℕ) < (j : ℕ) →
    (e.repr (β j)) (σ i) = 0
  elim : ∀ j : Fin n, (j : ℕ) < k → ∀ l : Fin m, (j : ℕ) < (l : ℕ) →
    (e.repr (β l)) (σ j) = 0
  antitone_prefix : ∀ j₁ j₂ : Fin m, (j₁ : ℕ) < k → j₁ ≤ j₂ → N (β j₂) ≤ N (β j₁)
  diag_dom : ∀ j : Fin m, (j : ℕ) < k → ∀ hj : (j : ℕ) < n, ∀ i : Fin n,
    N ((e.repr (β j)) (σ i) • e (σ i)) ≤
      N ((e.repr (β j)) (σ ⟨j, hj⟩) • e (σ ⟨j, hj⟩))

private lemma shear_span_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} (R : Subring K) (β₁ : Fin m → V) (k : ℕ) (hk : k < m) (c : Fin m → K)
    (hc : ∀ l : Fin m, k < (l : ℕ) → c l ∈ R) :
    let β₂ : Fin m → V := fun l ↦ if k < (l : ℕ) then β₁ l - c l • β₁ ⟨k, hk⟩ else β₁ l
    Submodule.span R (Set.range β₂) = Submodule.span R (Set.range β₁) := by
  intro β₂
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨l, rfl⟩
    dsimp only [β₂]
    split_ifs with hkl
    · have hcl : c l ∈ R := hc l hkl
      have hmem1 : β₁ l ∈ Submodule.span R (Set.range β₁) := Submodule.subset_span ⟨l, rfl⟩
      have hmemk : β₁ ⟨k, hk⟩ ∈ Submodule.span R (Set.range β₁) :=
        Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
      have hsm : (⟨c l, hcl⟩ : R) • β₁ ⟨k, hk⟩ ∈ Submodule.span R (Set.range β₁) :=
        Submodule.smul_mem _ _ hmemk
      exact Submodule.sub_mem _ hmem1 hsm
    · exact Submodule.subset_span ⟨l, rfl⟩
  · rintro _ ⟨l, rfl⟩
    by_cases hkl : k < (l : ℕ)
    · have hcl : c l ∈ R := hc l hkl
      have hmem2 : β₂ l ∈ Submodule.span R (Set.range β₂) := Submodule.subset_span ⟨l, rfl⟩
      have hmemk : β₁ ⟨k, hk⟩ ∈ Submodule.span R (Set.range β₂) := by
        refine Submodule.subset_span ⟨⟨k, hk⟩, ?_⟩
        simp [β₂]
      have hsm : (⟨c l, hcl⟩ : R) • β₁ ⟨k, hk⟩ ∈ Submodule.span R (Set.range β₂) :=
        Submodule.smul_mem _ _ hmemk
      have hadd : β₂ l + (⟨c l, hcl⟩ : R) • β₁ ⟨k, hk⟩ = β₁ l := by
        change (if k < (l : ℕ) then β₁ l - c l • β₁ ⟨k, hk⟩ else β₁ l) +
          c l • β₁ ⟨k, hk⟩ = β₁ l
        simp only [hkl, ↓reduceIte, sub_add_cancel]
      rw [← hadd]
      exact Submodule.add_mem _ hmem2 hsm
    · refine Submodule.subset_span ⟨l, ?_⟩
      simp [β₂, hkl]

private lemma shear_linearIndependent {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} (β₁ : Fin m → V) (hβ₁ : LinearIndependent K β₁) (k : ℕ) (hk : k < m)
    (c : Fin m → K) :
    LinearIndependent K (fun l : Fin m ↦
      if k < (l : ℕ) then β₁ l - c l • β₁ ⟨k, hk⟩ else β₁ l) := by
  classical
  let β₂ : Fin m → V := fun l ↦ if k < (l : ℕ) then β₁ l - c l • β₁ ⟨k, hk⟩ else β₁ l
  refine Fintype.linearIndependent_iff.mpr fun x hx l ↦ ?_
  let S := Finset.univ.filter fun r : Fin m ↦ k < (r : ℕ)
  have hx' : (x ⟨k, hk⟩ - ∑ r ∈ S, x r * c r) • β₁ ⟨k, hk⟩ +
      ∑ r ∈ Finset.univ.erase ⟨k, hk⟩, x r • β₁ r = 0 := by
    rw [← hx]
    have hsplit : (∑ r : Fin m, x r • β₂ r) =
        x ⟨k, hk⟩ • β₁ ⟨k, hk⟩ + ∑ r ∈ Finset.univ.erase ⟨k, hk⟩, x r • β₂ r := by
      rw [← Finset.add_sum_erase Finset.univ (fun r ↦ x r • β₂ r) (Finset.mem_univ ⟨k, hk⟩)]
      simp [β₂]
    rw [hsplit]
    have hsub : (∑ r ∈ Finset.univ.erase ⟨k, hk⟩, x r • β₂ r) =
        (∑ r ∈ Finset.univ.erase ⟨k, hk⟩, x r • β₁ r) - (∑ r ∈ S, x r * c r) • β₁ ⟨k, hk⟩ := by
      have hterm : ∀ r ∈ Finset.univ.erase ⟨k, hk⟩, x r • β₂ r =
          x r • β₁ r - (if k < (r : ℕ) then x r * c r else 0) • β₁ ⟨k, hk⟩ := by
        intro r _
        dsimp only [β₂]
        split_ifs with hkr
        · rw [smul_sub, smul_smul]
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_smul]
      have hsumS : (∑ r ∈ S, x r * c r) =
          ∑ r ∈ Finset.univ.erase (⟨k, hk⟩ : Fin m), if k < (r : ℕ) then x r * c r else 0 := by
        dsimp only [S]
        rw [Finset.sum_filter, ← Finset.add_sum_erase Finset.univ
          (fun r : Fin m ↦ if k < (r : ℕ) then x r * c r else 0)
          (Finset.mem_univ (⟨k, hk⟩ : Fin m))]
        simp
      rw [hsumS]
    rw [hsub, sub_smul]
    abel
  have hli_fun := Fintype.linearIndependent_iff.mp hβ₁
    (fun r ↦ if r = ⟨k, hk⟩ then x ⟨k, hk⟩ - ∑ r' ∈ S, x r' * c r' else x r)
  have hzero_sum : (∑ r : Fin m, (if r = ⟨k, hk⟩ then
      x ⟨k, hk⟩ - ∑ r' ∈ S, x r' * c r' else x r) • β₁ r) = 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨k, hk⟩)]
    simp only [↓reduceIte]
    have hcong : (∑ r ∈ Finset.univ.erase ⟨k, hk⟩,
        (if r = ⟨k, hk⟩ then x ⟨k, hk⟩ - ∑ r' ∈ S, x r' * c r' else x r) • β₁ r) =
        ∑ r ∈ Finset.univ.erase ⟨k, hk⟩, x r • β₁ r :=
      Finset.sum_congr rfl fun r hr ↦ by simp [Finset.ne_of_mem_erase hr]
    rw [hcong]
    exact hx'
  have hcoeffs := hli_fun hzero_sum
  by_cases hlk : l = ⟨k, hk⟩
  · subst hlk
    have hk_eq := hcoeffs ⟨k, hk⟩
    simp only [↓reduceIte] at hk_eq
    have hfilt : ∀ r ∈ S, x r * c r = 0 := by
      intro r hr
      have hne : r ≠ ⟨k, hk⟩ := fun heq ↦ by
        dsimp only [S] at hr; rw [Finset.mem_filter] at hr; simp [heq] at hr
      have hxr := hcoeffs r
      simp only [hne, ↓reduceIte] at hxr
      rw [hxr, zero_mul]
    rw [Finset.sum_eq_zero hfilt, sub_zero] at hk_eq
    exact hk_eq
  · simpa [hlk] using hcoeffs l

private lemma orthogStep_beta1_norm_eq {K V : Type*} [NormedField K] [AddCommGroup V]
    [Module K V] {n m : ℕ} {N : Seminorm K V} (e : Module.Basis (Fin n) K V)
    (he : N.IsUltrametricOrthogonal e) (k : ℕ) (hk : k < m) (hkn : k < n)
    (β₁ : Fin m → V) (σ₁ : Equiv.Perm (Fin n))
    (hcoord_max : ∀ i : Fin n,
      N ((e.repr (β₁ ⟨k, hk⟩)) (σ₁ i) • e (σ₁ i)) ≤
        N ((e.repr (β₁ ⟨k, hk⟩)) (σ₁ ⟨k, hkn⟩) • e (σ₁ ⟨k, hkn⟩))) :
    N (β₁ ⟨k, hk⟩) = N ((e.repr (β₁ ⟨k, hk⟩)) (σ₁ ⟨k, hkn⟩) • e (σ₁ ⟨k, hkn⟩)) := by
  have heσ₁ : N.IsUltrametricOrthogonal (e ∘ σ₁) := he.comp_equiv σ₁
  have hsum : β₁ ⟨k, hk⟩ = ∑ i : Fin n, (e.repr (β₁ ⟨k, hk⟩)) (σ₁ i) • e (σ₁ i) := by
    calc
      β₁ ⟨k, hk⟩ = ∑ i : Fin n, (e.repr (β₁ ⟨k, hk⟩)) i • e i := (e.sum_repr _).symm
      _ = ∑ i : Fin n, (e.repr (β₁ ⟨k, hk⟩)) (σ₁ i) • e (σ₁ i) :=
        (Equiv.sum_comp σ₁ (fun j ↦ (e.repr (β₁ ⟨k, hk⟩)) j • e j)).symm
  have horth := (isUltrametricOrthogonal_iff_univ N (e ∘ σ₁)).mp heσ₁
    (fun i ↦ (e.repr (β₁ ⟨k, hk⟩)) (σ₁ i))
  simp only [Function.comp_apply] at horth
  rw [← hsum] at horth
  rw [horth]
  refine le_antisymm ?_ ?_
  · rw [← Real.coe_toNNReal _ (apply_nonneg _ _), NNReal.coe_le_coe, Finset.sup_le_iff]
    intro i _
    exact Real.toNNReal_le_toNNReal (hcoord_max i)
  · rw [← Real.coe_toNNReal _ (apply_nonneg _ _), NNReal.coe_le_coe]
    exact Finset.le_sup
      (f := fun i ↦ (N ((e.repr (β₁ ⟨k, hk⟩)) (σ₁ i) • e (σ₁ i))).toNNReal)
      (Finset.mem_univ (⟨k, hkn⟩ : Fin n))

private lemma orthogStep_c_mem {K V : Type*} [NormedField K] [AddCommGroup V]
    [Module K V] {n m : ℕ} {N : Seminorm K V} (hN_pos : PaperLib.Seminorm.IsPosDef N)
    {R : Subring K} (hR : ∀ x : K, x ∈ R ↔ ‖x‖ ≤ 1)
    (e : Module.Basis (Fin n) K V) (he : N.IsUltrametricOrthogonal e)
    (k : ℕ) (hk : k < m) (hkn : k < n) (β₁ : Fin m → V) (σ₁ : Equiv.Perm (Fin n))
    (hβ₁_max : ∀ l : Fin m, k ≤ (l : ℕ) → N (β₁ l) ≤ N (β₁ ⟨k, hk⟩))
    (hβ₁_norm_eq : N (β₁ ⟨k, hk⟩) = N ((e.repr (β₁ ⟨k, hk⟩)) (σ₁ ⟨k, hkn⟩) • e (σ₁ ⟨k, hkn⟩)))
    (ha_kk_ne : (e.repr (β₁ ⟨k, hk⟩)) (σ₁ ⟨k, hkn⟩) ≠ 0) :
    ∀ l : Fin m, k ≤ (l : ℕ) →
      ((e.repr (β₁ l)) (σ₁ ⟨k, hkn⟩) / (e.repr (β₁ ⟨k, hk⟩)) (σ₁ ⟨k, hkn⟩)) ∈ R := by
  intro l hl
  rw [hR, norm_div]
  have heσ₁ : N.IsUltrametricOrthogonal (e ∘ σ₁) := he.comp_equiv σ₁
  have hle_col : N ((e.repr (β₁ l)) (σ₁ ⟨k, hkn⟩) • e (σ₁ ⟨k, hkn⟩)) ≤ N (β₁ l) := by
    have hsum : β₁ l = ∑ i : Fin n, (e.repr (β₁ l)) (σ₁ i) • (e ∘ σ₁) i := by
      calc
        β₁ l = ∑ i : Fin n, (e.repr (β₁ l)) i • e i := (e.sum_repr _).symm
        _ = ∑ i : Fin n, (e.repr (β₁ l)) (σ₁ i) • (e ∘ σ₁) i :=
          (Equiv.sum_comp σ₁ (fun j ↦ (e.repr (β₁ l)) j • e j)).symm
    have hbound := heσ₁.norm_smul_le_univ (fun i ↦ (e.repr (β₁ l)) (σ₁ i)) ⟨k, hkn⟩
    rwa [← hsum] at hbound
  have hle_norm : ‖(e.repr (β₁ l)) (σ₁ ⟨k, hkn⟩)‖ * N (e (σ₁ ⟨k, hkn⟩)) ≤
      ‖(e.repr (β₁ ⟨k, hk⟩)) (σ₁ ⟨k, hkn⟩)‖ * N (e (σ₁ ⟨k, hkn⟩)) := by
    calc
      ‖(e.repr (β₁ l)) (σ₁ ⟨k, hkn⟩)‖ * N (e (σ₁ ⟨k, hkn⟩))
          = N ((e.repr (β₁ l)) (σ₁ ⟨k, hkn⟩) • e (σ₁ ⟨k, hkn⟩)) :=
        (map_smul_eq_mul _ _ _).symm
      _ ≤ N (β₁ l) := hle_col
      _ ≤ N (β₁ ⟨k, hk⟩) := hβ₁_max l hl
      _ = ‖(e.repr (β₁ ⟨k, hk⟩)) (σ₁ ⟨k, hkn⟩)‖ * N (e (σ₁ ⟨k, hkn⟩)) := by
        rw [hβ₁_norm_eq]
        exact map_smul_eq_mul N ((e.repr (β₁ ⟨k, hk⟩)) (σ₁ ⟨k, hkn⟩)) (e (σ₁ ⟨k, hkn⟩))
  have he_pos : 0 < N (e (σ₁ ⟨k, hkn⟩)) := hN_pos.pos_of_ne_zero (e.ne_zero (σ₁ ⟨k, hkn⟩))
  have hnorm_le :
      ‖(e.repr (β₁ l)) (σ₁ ⟨k, hkn⟩)‖ ≤ ‖(e.repr (β₁ ⟨k, hk⟩)) (σ₁ ⟨k, hkn⟩)‖ :=
    le_of_mul_le_mul_right hle_norm he_pos
  exact (div_le_one (norm_pos_iff.mpr ha_kk_ne)).mpr hnorm_le

private lemma orthogStep_elim_next {K V : Type*} [NormedField K] [AddCommGroup V]
    [Module K V] {n m : ℕ} {N : Seminorm K V} {R : Subring K}
    (e : Module.Basis (Fin n) K V) (α : Fin m → V)
    (k : ℕ) (hk : k < m) (hkn : k < n) {β : Fin m → V} {σ : Equiv.Perm (Fin n)}
    (hinv : OrthogInv N R e α k β σ) (l₀ : Fin m)
    (β₁ : Fin m → V) (hβ₁_eq : β₁ = β ∘ Equiv.swap ⟨k, hk⟩ l₀)
    (σ₁ : Equiv.Perm (Fin n))
    (hβ₁_lt : ∀ j : Fin m, (j : ℕ) < k → β₁ j = β j)
    (hσ₁_lt : ∀ i : Fin n, (i : ℕ) < k → σ₁ i = σ i)
    (hβ₁_zero_lt : ∀ i : Fin n, (i : ℕ) < k → (e.repr (β₁ ⟨k, hk⟩)) (σ₁ i) = 0)
    (c : Fin m → K) (hc_eq : c = fun l ↦ (e.repr (β₁ l)) (σ₁ ⟨k, hkn⟩) /
      (e.repr (β₁ ⟨k, hk⟩)) (σ₁ ⟨k, hkn⟩))
    (ha_kk_ne : (e.repr (β₁ ⟨k, hk⟩)) (σ₁ ⟨k, hkn⟩) ≠ 0)
    (β₂ : Fin m → V)
    (hβ₂_gt : ∀ l : Fin m, k < (l : ℕ) → β₂ l = β₁ l - c l • β₁ ⟨k, hk⟩)
    (hβ₂_le_eq : ∀ l : Fin m, (l : ℕ) ≤ k → β₂ l = β₁ l) :
    ∀ j : Fin n, (j : ℕ) < k + 1 → ∀ l : Fin m, (j : ℕ) < (l : ℕ) →
      (e.repr (β₂ l)) (σ₁ j) = 0 := by
  intro j hj l hjl
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | hjk
  · rw [hσ₁_lt j hjk]
    by_cases hkl : k < (l : ℕ)
    · rw [hβ₂_gt l hkl, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      have hl_swap : (j : ℕ) < (Equiv.swap ⟨k, hk⟩ l₀ l : ℕ) := by
        by_cases hll₀ : l = l₀
        · rw [hll₀, Equiv.swap_apply_right]; exact hjk
        · have hlk : l ≠ ⟨k, hk⟩ := fun heq ↦ by simp [heq] at hkl
          rw [Equiv.swap_apply_of_ne_of_ne hlk hll₀]; exact hjl
      have h1 : (e.repr (β₁ l)) (σ j) = 0 := by
        rw [hβ₁_eq]
        exact hinv.elim j hjk _ hl_swap
      have h2 : (e.repr (β₁ ⟨k, hk⟩)) (σ j) = 0 := by
        rw [← hσ₁_lt j hjk]; exact hβ₁_zero_lt j hjk
      rw [h1, h2, mul_zero, sub_zero]
    · by_cases hlk : (l : ℕ) = k
      · have hl_eq : l = ⟨k, hk⟩ := Fin.ext hlk
        rw [hβ₂_le_eq l (le_of_eq hlk), hl_eq, ← hσ₁_lt j hjk]
        exact hβ₁_zero_lt j hjk
      · have hlk' : (l : ℕ) < k := by omega
        rw [hβ₂_le_eq l hlk'.le, hβ₁_lt l hlk']
        exact hinv.elim j hjk l hjl
  · have hkl : k < (l : ℕ) := by omega
    have hj_eq : j = ⟨k, hkn⟩ := Fin.ext hjk
    rw [hj_eq, hβ₂_gt l hkl, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
      smul_eq_mul, hc_eq]
    dsimp only
    rw [div_mul_cancel₀ _ ha_kk_ne, sub_self]

private lemma perm_linearIndependent {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} {β : Fin m → V} (hβ : LinearIndependent K β) (τ : Equiv.Perm (Fin m)) :
    LinearIndependent K (β ∘ τ) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  have hsum : (∑ j : Fin m, c (τ.symm j) • β j) = 0 := by
    rw [← Equiv.sum_comp τ (fun j ↦ c (τ.symm j) • β j)]
    simpa [Function.comp_apply] using hc
  simpa using Fintype.linearIndependent_iff.mp hβ (fun j ↦ c (τ.symm j)) hsum (τ i)

private lemma orthogStep_li_next {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} {β : Fin m → V} (hβ : LinearIndependent K β) (k : ℕ) (hk : k < m)
    (l₀ : Fin m) (c : Fin m → K) (β₁ β₂ : Fin m → V)
    (hβ₁_eq : β₁ = β ∘ Equiv.swap ⟨k, hk⟩ l₀)
    (hβ₂_eq : β₂ = fun l : Fin m ↦ if k < (l : ℕ) then β₁ l - c l • β₁ ⟨k, hk⟩ else β₁ l) :
    LinearIndependent K β₂ := by
  have hβ₁_li : LinearIndependent K β₁ := by
    rw [hβ₁_eq]
    exact perm_linearIndependent hβ (Equiv.swap ⟨k, hk⟩ l₀)
  rw [hβ₂_eq]
  exact shear_linearIndependent β₁ hβ₁_li k hk c

private lemma orthogStep_span_next {K V : Type*} [NormedField K] [AddCommGroup V]
    [Module K V] {m : ℕ} {R : Subring K} {α β β₁ β₂ : Fin m → V} (k : ℕ) (hk : k < m)
    (l₀ : Fin m) (c : Fin m → K)
    (hinv_span : Submodule.span R (Set.range β) = Submodule.span R (Set.range α))
    (hβ₁_eq : β₁ = β ∘ Equiv.swap ⟨k, hk⟩ l₀)
    (hβ₂_eq : β₂ = fun l : Fin m ↦ if k < (l : ℕ) then β₁ l - c l • β₁ ⟨k, hk⟩ else β₁ l)
    (hc_mem : ∀ l : Fin m, k ≤ (l : ℕ) → c l ∈ R) :
    Submodule.span R (Set.range β₂) = Submodule.span R (Set.range α) := by
  have hβ₁_span : Submodule.span R (Set.range β₁) = Submodule.span R (Set.range β) := by
    rw [hβ₁_eq]; congr 1; exact (Equiv.swap ⟨k, hk⟩ l₀).surjective.range_comp β
  rw [hβ₂_eq]
  exact (shear_span_eq R β₁ k hk c fun l hkl ↦ hc_mem l hkl.le).trans
    (hβ₁_span.trans hinv_span)

private lemma orthogStep_anti_next {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]
    {n m : ℕ} {N : Seminorm K V} {R : Subring K} {e : Module.Basis (Fin n) K V} {α : Fin m → V}
    (k : ℕ) (hk : k < m) {β : Fin m → V} {σ : Equiv.Perm (Fin n)}
    (hinv : OrthogInv N R e α k β σ) (l₀ : Fin m) (hl₀_ge : k ≤ (l₀ : ℕ))
    (β₁ β₂ : Fin m → V) (hβ₁_eq : β₁ = β ∘ Equiv.swap ⟨k, hk⟩ l₀)
    (hβ₁_lt : ∀ j : Fin m, (j : ℕ) < k → β₁ j = β j)
    (hβ₂_le_eq : ∀ l : Fin m, (l : ℕ) ≤ k → β₂ l = β₁ l)
    (hβ₂_le : ∀ l : Fin m, k ≤ (l : ℕ) → N (β₂ l) ≤ N (β₁ ⟨k, hk⟩)) :
    ∀ j₁ j₂ : Fin m, (j₁ : ℕ) < k + 1 → j₁ ≤ j₂ → N (β₂ j₂) ≤ N (β₂ j₁) := by
  intro j₁ j₂ hj₁ hj₁₂
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj₁ with hj₁k | hj₁k
  · have hβ₂j₁ : β₂ j₁ = β j₁ := (hβ₂_le_eq j₁ hj₁k.le).trans (hβ₁_lt j₁ hj₁k)
    by_cases hj₂k : (j₂ : ℕ) < k
    · rw [hβ₂j₁, hβ₂_le_eq j₂ hj₂k.le, hβ₁_lt j₂ hj₂k]
      exact hinv.antitone_prefix j₁ j₂ hj₁k hj₁₂
    · calc
        N (β₂ j₂) ≤ N (β₁ ⟨k, hk⟩) := hβ₂_le j₂ (not_lt.mp hj₂k)
        _ = N (β l₀) := by rw [hβ₁_eq, Function.comp_apply, Equiv.swap_apply_left]
        _ ≤ N (β j₁) := hinv.antitone_prefix j₁ l₀ hj₁k
          (Fin.le_def.mpr (le_trans hj₁k.le hl₀_ge))
        _ = N (β₂ j₁) := by rw [hβ₂j₁]
  · have hj₁_eq : j₁ = ⟨k, hk⟩ := Fin.ext hj₁k
    rw [hβ₂_le_eq j₁ (le_of_eq hj₁k), hj₁_eq]
    exact hβ₂_le j₂ (hj₁k ▸ Fin.le_def.mp hj₁₂)

private lemma orthogStep_dom_next {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]
    {n m : ℕ} {N : Seminorm K V} {R : Subring K} {e : Module.Basis (Fin n) K V} {α : Fin m → V}
    (k : ℕ) (hk : k < m) (hkn : k < n) {β : Fin m → V} {σ : Equiv.Perm (Fin n)}
    (hinv : OrthogInv N R e α k β σ) (i₀ : Fin n)
    (β₁ β₂ : Fin m → V) (σ₁ : Equiv.Perm (Fin n))
    (hσ₁_eq : σ₁ = σ * Equiv.swap ⟨k, hkn⟩ i₀)
    (hβ₁_lt : ∀ j : Fin m, (j : ℕ) < k → β₁ j = β j)
    (hσ₁_lt : ∀ i : Fin n, (i : ℕ) < k → σ₁ i = σ i)
    (hβ₂_le_eq : ∀ l : Fin m, (l : ℕ) ≤ k → β₂ l = β₁ l)
    (hcoord_max : ∀ i : Fin n,
      N ((e.repr (β₁ ⟨k, hk⟩)) (σ₁ i) • e (σ₁ i)) ≤
        N ((e.repr (β₁ ⟨k, hk⟩)) (σ₁ ⟨k, hkn⟩) • e (σ₁ ⟨k, hkn⟩))) :
    ∀ j : Fin m, (j : ℕ) < k + 1 → ∀ hj : (j : ℕ) < n, ∀ i : Fin n,
      N ((e.repr (β₂ j)) (σ₁ i) • e (σ₁ i)) ≤
        N ((e.repr (β₂ j)) (σ₁ ⟨j, hj⟩) • e (σ₁ ⟨j, hj⟩)) := by
  intro j hj hj_n i
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | hjk
  · have hβ₂j : β₂ j = β j := (hβ₂_le_eq j hjk.le).trans (hβ₁_lt j hjk)
    have hσ₁j : σ₁ ⟨(j : ℕ), hj_n⟩ = σ ⟨(j : ℕ), hj_n⟩ := hσ₁_lt ⟨(j : ℕ), hj_n⟩ hjk
    rw [hβ₂j, hσ₁j, hσ₁_eq, Equiv.Perm.mul_apply]
    exact hinv.diag_dom j hjk hj_n (Equiv.swap ⟨k, hkn⟩ i₀ i)
  · have hβ₁j : β₁ j = β₁ ⟨k, hk⟩ := congrArg β₁ (Fin.ext hjk)
    have hj_n_eq : (⟨(j : ℕ), hj_n⟩ : Fin n) = ⟨k, hkn⟩ := Fin.ext hjk
    rw [hβ₂_le_eq j (le_of_eq hjk), hβ₁j, hj_n_eq]
    exact hcoord_max i

private lemma orthogStep_lower_next {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]
    {n m : ℕ} {N : Seminorm K V} {R : Subring K} {e : Module.Basis (Fin n) K V} {α : Fin m → V}
    (k : ℕ) (hk : k < m) {β : Fin m → V} {σ : Equiv.Perm (Fin n)}
    (hinv : OrthogInv N R e α k β σ) (β₁ β₂ : Fin m → V) (σ₁ : Equiv.Perm (Fin n))
    (hβ₁_lt : ∀ j : Fin m, (j : ℕ) < k → β₁ j = β j)
    (hσ₁_lt : ∀ i : Fin n, (i : ℕ) < k → σ₁ i = σ i)
    (hβ₁_zero_lt : ∀ i : Fin n, (i : ℕ) < k → (e.repr (β₁ ⟨k, hk⟩)) (σ₁ i) = 0)
    (hβ₂_le_eq : ∀ l : Fin m, (l : ℕ) ≤ k → β₂ l = β₁ l) :
    ∀ j : Fin m, (j : ℕ) < k + 1 → ∀ i : Fin n, (i : ℕ) < (j : ℕ) →
      (e.repr (β₂ j)) (σ₁ i) = 0 := by
  intro j hj i hij
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | hjk
  · rw [hβ₂_le_eq j hjk.le, hβ₁_lt j hjk, hσ₁_lt i (lt_trans hij hjk)]
    exact hinv.lower j hjk i hij
  · have hβ₁j : β₁ j = β₁ ⟨k, hk⟩ := congrArg β₁ (Fin.ext hjk)
    rw [hβ₂_le_eq j (le_of_eq hjk), hβ₁j]
    exact hβ₁_zero_lt i (Nat.lt_of_lt_of_eq hij hjk)

private lemma orthogStep_coord_max {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]
    {n m : ℕ} {N : Seminorm K V} {e : Module.Basis (Fin n) K V}
    (k : ℕ) (hk : k < m) (hkn : k < n) (β₁ : Fin m → V) (σ σ₁ : Equiv.Perm (Fin n))
    (l₀ : Fin m) (i₀ : Fin n) (hi₀_ge : k ≤ (i₀ : ℕ))
    {β : Fin m → V}
    (hi₀_max : ∀ i : Fin n, k ≤ (i : ℕ) →
      N ((e.repr ((β ∘ Equiv.swap ⟨k, hk⟩ l₀) ⟨k, hk⟩)) (σ i) • e (σ i)) ≤
        N ((e.repr ((β ∘ Equiv.swap ⟨k, hk⟩ l₀) ⟨k, hk⟩)) (σ i₀) • e (σ i₀)))
    (hβ₁_eq : β₁ = β ∘ Equiv.swap ⟨k, hk⟩ l₀)
    (hσ₁_eq : σ₁ = σ * Equiv.swap ⟨k, hkn⟩ i₀)
    (hβ₁_zero_lt : ∀ i : Fin n, (i : ℕ) < k → (e.repr (β₁ ⟨k, hk⟩)) (σ₁ i) = 0) :
    ∀ i : Fin n,
      N ((e.repr (β₁ ⟨k, hk⟩)) (σ₁ i) • e (σ₁ i)) ≤
        N ((e.repr (β₁ ⟨k, hk⟩)) (σ₁ ⟨k, hkn⟩) • e (σ₁ ⟨k, hkn⟩)) := by
  intro i
  by_cases hik : (i : ℕ) < k
  · rw [hβ₁_zero_lt i hik, zero_smul, map_zero]
    exact apply_nonneg _ _
  · push Not at hik
    have hi' : k ≤ (Equiv.swap ⟨k, hkn⟩ i₀ i : ℕ) := by
      by_cases h1 : i = ⟨k, hkn⟩
      · rw [h1, Equiv.swap_apply_left]; exact hi₀_ge
      · by_cases h2 : i = i₀
        · rw [h2, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hik
    have hmax := hi₀_max (Equiv.swap ⟨k, hkn⟩ i₀ i) hi'
    rw [hβ₁_eq, hσ₁_eq, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact hmax

private lemma orthogStep_beta2_le {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]
    {m : ℕ} {N : Seminorm K V} (hN_ultra : IsNonarchimedean N) {R : Subring K}
    (hR : ∀ x : K, x ∈ R ↔ ‖x‖ ≤ 1) (k : ℕ) (hk : k < m) (c : Fin m → K) (β₁ β₂ : Fin m → V)
    (hβ₁_max : ∀ l : Fin m, k ≤ (l : ℕ) → N (β₁ l) ≤ N (β₁ ⟨k, hk⟩))
    (hc_mem : ∀ l : Fin m, k ≤ (l : ℕ) → c l ∈ R)
    (hβ₂_gt : ∀ l : Fin m, k < (l : ℕ) → β₂ l = β₁ l - c l • β₁ ⟨k, hk⟩)
    (hβ₂_le_eq : ∀ l : Fin m, (l : ℕ) ≤ k → β₂ l = β₁ l) :
    ∀ l : Fin m, k ≤ (l : ℕ) → N (β₂ l) ≤ N (β₁ ⟨k, hk⟩) := by
  intro l hl
  by_cases hkl : k < (l : ℕ)
  · rw [hβ₂_gt l hkl, sub_eq_add_neg]
    refine (hN_ultra _ _).trans (max_le (hβ₁_max l hl) ?_)
    rw [map_neg_eq_map, map_smul_eq_mul]
    have hcnorm : ‖c l‖ ≤ 1 := (hR (c l)).mp (hc_mem l hl)
    simpa using mul_le_mul_of_nonneg_right hcnorm (apply_nonneg N (β₁ ⟨k, hk⟩))
  · rw [hβ₂_le_eq l (not_lt.mp hkl)]
    exact hβ₁_max l hl

private lemma orthogStepCore_invariant_split {K V : Type*} [NormedField K]
    [AddCommGroup V] [Module K V] {n m : ℕ} {N : Seminorm K V}
    (hN_pos : PaperLib.Seminorm.IsPosDef N)
    (hN_ultra : IsNonarchimedean N) {R : Subring K} (hR : ∀ x : K, x ∈ R ↔ ‖x‖ ≤ 1)
    (e : Module.Basis (Fin n) K V) (he : N.IsUltrametricOrthogonal e)
    (α : Fin m → V) (k : ℕ) (hk : k < m) (hkn : k < n) {β : Fin m → V}
    {σ : Equiv.Perm (Fin n)} (hinv : OrthogInv N R e α k β σ)
    (l₀ : Fin m) (hl₀_ge : k ≤ (l₀ : ℕ)) (hl₀_max : ∀ l : Fin m, k ≤ (l : ℕ) → N (β l) ≤ N (β l₀))
    (i₀ : Fin n) (hi₀_ge : k ≤ (i₀ : ℕ))
    (hi₀_max : ∀ i : Fin n, k ≤ (i : ℕ) →
      N ((e.repr ((β ∘ Equiv.swap ⟨k, hk⟩ l₀) ⟨k, hk⟩)) (σ i) • e (σ i)) ≤
        N ((e.repr ((β ∘ Equiv.swap ⟨k, hk⟩ l₀) ⟨k, hk⟩)) (σ i₀) • e (σ i₀)))
    (β₁ : Fin m → V) (hβ₁_eq : β₁ = β ∘ Equiv.swap ⟨k, hk⟩ l₀)
    (σ₁ : Equiv.Perm (Fin n)) (hσ₁_eq : σ₁ = σ * Equiv.swap ⟨k, hkn⟩ i₀)
    (c : Fin m → K) (hc_eq : c = fun l ↦ (e.repr (β₁ l)) (σ₁ ⟨k, hkn⟩) /
      (e.repr (β₁ ⟨k, hk⟩)) (σ₁ ⟨k, hkn⟩))
    (β₂ : Fin m → V) (hβ₂_eq : β₂ = fun l : Fin m ↦
      if k < (l : ℕ) then β₁ l - c l • β₁ ⟨k, hk⟩ else β₁ l) :
    OrthogInv N R e α (k + 1) β₂ σ₁ := by
  have hβ₁_max : ∀ l : Fin m, k ≤ (l : ℕ) → N (β₁ l) ≤ N (β₁ ⟨k, hk⟩) := by
    intro l hl
    have hl' : k ≤ (Equiv.swap ⟨k, hk⟩ l₀ l : ℕ) := by
      by_cases h1 : l = ⟨k, hk⟩
      · rw [h1, Equiv.swap_apply_left]; exact hl₀_ge
      · by_cases h2 : l = l₀
        · rw [h2, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hl
    have hmax := hl₀_max (Equiv.swap ⟨k, hk⟩ l₀ l) hl'
    rw [hβ₁_eq, Function.comp_apply, Function.comp_apply, Equiv.swap_apply_left]
    exact hmax
  have hβ₁_lt : ∀ j : Fin m, (j : ℕ) < k → β₁ j = β j := fun j hj ↦ by
    have hjk : j ≠ ⟨k, hk⟩ := fun heq ↦ by simp [heq] at hj
    have hjl₀ : j ≠ l₀ := fun heq ↦ by subst heq; omega
    rw [hβ₁_eq, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hjk hjl₀]
  have hβ₁_li : LinearIndependent K β₁ := by
    rw [hβ₁_eq]
    exact perm_linearIndependent hinv.li (Equiv.swap ⟨k, hk⟩ l₀)
  have hσ₁_lt : ∀ i : Fin n, (i : ℕ) < k → σ₁ i = σ i := fun i hi ↦ by
    have hik : i ≠ ⟨k, hkn⟩ := fun heq ↦ by simp [heq] at hi
    have hii₀ : i ≠ i₀ := fun heq ↦ by subst heq; omega
    rw [hσ₁_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hik hii₀]
  have hβ₁_zero_lt : ∀ i : Fin n, (i : ℕ) < k → (e.repr (β₁ ⟨k, hk⟩)) (σ₁ i) = 0 := by
    intro i hi
    rw [hσ₁_lt i hi, hβ₁_eq]
    exact hinv.elim i hi (Equiv.swap ⟨k, hk⟩ l₀ ⟨k, hk⟩)
      (lt_of_lt_of_le hi (by simpa [Equiv.swap_apply_left] using hl₀_ge))
  have hcoord_max := orthogStep_coord_max k hk hkn β₁ σ σ₁ l₀ i₀ hi₀_ge hi₀_max hβ₁_eq
    hσ₁_eq hβ₁_zero_lt
  have hβ₁_norm_eq := orthogStep_beta1_norm_eq e he k hk hkn β₁ σ₁ hcoord_max
  have ha_kk_ne : (e.repr (β₁ ⟨k, hk⟩)) (σ₁ ⟨k, hkn⟩) ≠ 0 := by
    intro ha0
    have h0 : N (β₁ ⟨k, hk⟩) = 0 := by rw [hβ₁_norm_eq, ha0, zero_smul, map_zero]
    exact hβ₁_li.ne_zero ⟨k, hk⟩ (hN_pos.eq_zero_of_map_eq_zero h0)
  have hc_mem : ∀ l : Fin m, k ≤ (l : ℕ) → c l ∈ R := by
    intro l hl
    rw [hc_eq]
    exact orthogStep_c_mem hN_pos hR e he k hk hkn β₁ σ₁ hβ₁_max hβ₁_norm_eq ha_kk_ne l hl
  have hβ₂_gt : ∀ l : Fin m, k < (l : ℕ) → β₂ l = β₁ l - c l • β₁ ⟨k, hk⟩ := fun l hkl ↦ by
    rw [hβ₂_eq]; simp only [hkl, ↓reduceIte]
  have hβ₂_le_eq : ∀ l : Fin m, (l : ℕ) ≤ k → β₂ l = β₁ l := fun l hkl ↦ by
    rw [hβ₂_eq]; simp only [not_lt.mpr hkl, ↓reduceIte]
  have hβ₂_le := orthogStep_beta2_le hN_ultra hR k hk c β₁ β₂ hβ₁_max hc_mem hβ₂_gt hβ₂_le_eq
  exact ⟨orthogStep_span_next k hk l₀ c hinv.span_eq hβ₁_eq hβ₂_eq hc_mem,
    orthogStep_li_next hinv.li k hk l₀ c β₁ β₂ hβ₁_eq hβ₂_eq,
    orthogStep_lower_next k hk hinv β₁ β₂ σ₁ hβ₁_lt hσ₁_lt hβ₁_zero_lt hβ₂_le_eq,
    orthogStep_elim_next e α k hk hkn hinv l₀ β₁ hβ₁_eq σ₁ hβ₁_lt hσ₁_lt
      hβ₁_zero_lt c hc_eq ha_kk_ne β₂ hβ₂_gt hβ₂_le_eq,
    orthogStep_anti_next k hk hinv l₀ hl₀_ge β₁ β₂ hβ₁_eq hβ₁_lt hβ₂_le_eq hβ₂_le,
    orthogStep_dom_next k hk hkn hinv i₀ β₁ β₂ σ₁ hσ₁_eq hβ₁_lt hσ₁_lt hβ₂_le_eq hcoord_max⟩

private lemma orthogStep_invariant {K V : Type*} [NormedField K]
    [AddCommGroup V] [Module K V] {n m : ℕ} {N : Seminorm K V}
    (hN_pos : PaperLib.Seminorm.IsPosDef N)
    (hN_ultra : IsNonarchimedean N) {R : Subring K} (hR : ∀ x : K, x ∈ R ↔ ‖x‖ ≤ 1)
    (e : Module.Basis (Fin n) K V) (he : N.IsUltrametricOrthogonal e)
    (α : Fin m → V) (hmn : m ≤ n) (k : ℕ) (hk : k < m) {β : Fin m → V} {σ : Equiv.Perm (Fin n)}
    (hinv : OrthogInv N R e α k β σ) :
    OrthogInv N R e α (k + 1) (orthogStep N e k (β, σ)).1 (orthogStep N e k (β, σ)).2 := by
  have hkn : k < n := lt_of_lt_of_le hk hmn
  rw [orthogStep_eq_body N e k hk hkn β σ]
  set l₀ := stepMaxVecIdx N k hk β
  set β₁ := β ∘ Equiv.swap ⟨k, hk⟩ l₀
  set i₀ := stepMaxBasisIdx N e k hkn (β₁ ⟨k, hk⟩) σ
  set σ₁ := σ * Equiv.swap ⟨k, hkn⟩ i₀
  set c : Fin m → K := fun l ↦ (e.repr (β₁ l)) (σ₁ ⟨k, hkn⟩) / (e.repr (β₁ ⟨k, hk⟩)) (σ₁ ⟨k, hkn⟩)
  set β₂ : Fin m → V := fun l ↦ if k < (l : ℕ) then β₁ l - c l • β₁ ⟨k, hk⟩ else β₁ l
  change OrthogInv N R e α (k + 1) β₂ σ₁
  exact orthogStepCore_invariant_split hN_pos hN_ultra hR e he α k hk hkn hinv
    l₀ (stepMaxVecIdx_ge N k hk β) (fun l hl ↦ le_stepMaxVecIdx N k hk β hl)
    i₀ (stepMaxBasisIdx_ge N e k hkn (β₁ ⟨k, hk⟩) σ)
    (fun i hi ↦ le_stepMaxBasisIdx N e k hkn (β₁ ⟨k, hk⟩) σ hi)
    β₁ rfl σ₁ rfl c rfl β₂ rfl

private lemma orthogPrefix_invariant {K V : Type*} [NormedField K]
    [AddCommGroup V] [Module K V] {n m : ℕ} {N : Seminorm K V}
    (hN_pos : PaperLib.Seminorm.IsPosDef N)
    (hN_ultra : IsNonarchimedean N) {R : Subring K} (hR : ∀ x : K, x ∈ R ↔ ‖x‖ ≤ 1)
    (e : Module.Basis (Fin n) K V) (he : N.IsUltrametricOrthogonal e)
    (α : Fin m → V) (hα : LinearIndependent K α) (hmn : m ≤ n) :
    ∀ k : ℕ, k ≤ m →
      OrthogInv N R e α k (orthogPrefix N e α k).1 (orthogPrefix N e α k).2
  | 0, _ =>
    ⟨rfl, hα, fun _ hj ↦ absurd hj (Nat.not_lt_zero _),
      fun _ hj ↦ absurd hj (Nat.not_lt_zero _),
      fun _ _ hj ↦ absurd hj (Nat.not_lt_zero _),
      fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | k + 1, hk =>
    orthogStep_invariant hN_pos hN_ultra hR e he α hmn k
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)
      (orthogPrefix_invariant hN_pos hN_ultra hR e he α hα hmn k (Nat.le_of_succ_le hk))

private lemma norm_eq_diag_of_orthogInv {K V : Type*} [NormedField K]
    [AddCommGroup V] [Module K V] {n m : ℕ} {N : Seminorm K V} {R : Subring K}
    {e : Module.Basis (Fin n) K V} (he : N.IsUltrametricOrthogonal e) {α β : Fin m → V}
    {σ : Equiv.Perm (Fin n)} (hinv : OrthogInv N R e α m β σ) (hmn : m ≤ n) (j : Fin m) :
    N (β j) = N ((e.repr (β j)) (σ ⟨j, lt_of_lt_of_le j.2 hmn⟩) •
      e (σ ⟨j, lt_of_lt_of_le j.2 hmn⟩)) := by
  have heσ : N.IsUltrametricOrthogonal (e ∘ σ) := he.comp_equiv σ
  have hsum : β j = ∑ i : Fin n, (e.repr (β j)) (σ i) • e (σ i) := by
    calc
      β j = ∑ i : Fin n, (e.repr (β j)) i • e i := (e.sum_repr _).symm
      _ = ∑ i : Fin n, (e.repr (β j)) (σ i) • e (σ i) :=
        (Equiv.sum_comp σ (fun i ↦ (e.repr (β j)) i • e i)).symm
  have horth := (isUltrametricOrthogonal_iff_univ N (e ∘ σ)).mp heσ
    (fun i ↦ (e.repr (β j)) (σ i))
  simp only [Function.comp_apply] at horth
  rw [← hsum] at horth
  rw [horth]
  refine le_antisymm ?_ ?_
  · rw [← Real.coe_toNNReal _ (apply_nonneg _ _), NNReal.coe_le_coe, Finset.sup_le_iff]
    intro i _
    exact Real.toNNReal_le_toNNReal (hinv.diag_dom j j.2 (lt_of_lt_of_le j.2 hmn) i)
  · rw [← Real.coe_toNNReal _ (apply_nonneg _ _), NNReal.coe_le_coe]
    exact Finset.le_sup
      (f := fun i ↦ (N ((e.repr (β j)) (σ i) • e (σ i))).toNNReal)
      (Finset.mem_univ (⟨(j : ℕ), lt_of_lt_of_le j.2 hmn⟩ : Fin n))

private lemma isUltrametricOrthogonal_of_orthogInv {K V : Type*} [NormedField K]
    [AddCommGroup V] [Module K V] {n m : ℕ} {N : Seminorm K V}
    (hN_ultra : IsNonarchimedean N) {R : Subring K} {e : Module.Basis (Fin n) K V}
    (he : N.IsUltrametricOrthogonal e) {α β : Fin m → V} {σ : Equiv.Perm (Fin n)}
    (hinv : OrthogInv N R e α m β σ) (hmn : m ≤ n) : N.IsUltrametricOrthogonal β := by
  classical
  have hdiag_norm := norm_eq_diag_of_orthogInv he hinv hmn
  rw [isUltrametricOrthogonal_iff_le hN_ultra]
  intro s c j hj
  by_cases hcj : ‖c j‖ * N (β j) = 0
  · rw [map_smul_eq_mul, hcj]
    exact apply_nonneg _ _
  · have hpos : 0 < ‖c j‖ * N (β j) := lt_of_le_of_ne (by positivity) (Ne.symm hcj)
    let T := s.filter fun k ↦ ‖c k‖ * N (β k) =
      ((s.sup (α := ℝ≥0) fun r ↦ (‖c r‖ * N (β r)).toNNReal) : ℝ)
    have hTne : T.Nonempty := by
      obtain ⟨r, hr, hmax⟩ := Finset.exists_mem_eq_sup s ⟨j, hj⟩
        (fun r ↦ (‖c r‖ * N (β r)).toNNReal)
      refine ⟨r, Finset.mem_filter.mpr ⟨hr, ?_⟩⟩
      rw [← Real.coe_toNNReal (‖c r‖ * N (β r)) (by positivity), hmax]
    let j₀ := T.min' hTne
    have hj₀T : j₀ ∈ T := Finset.min'_mem T hTne
    have hj₀s : j₀ ∈ s := (Finset.mem_filter.mp hj₀T).1
    have hj₀max : ‖c j₀‖ * N (β j₀) =
        ((s.sup (α := ℝ≥0) fun r ↦ (‖c r‖ * N (β r)).toNNReal) : ℝ) :=
      (Finset.mem_filter.mp hj₀T).2
    have hjn : ‖c j‖ * N (β j) ≤ ‖c j₀‖ * N (β j₀) := by
      rw [hj₀max, ← Real.coe_toNNReal (‖c j‖ * N (β j)) (by positivity), NNReal.coe_le_coe]
      exact Finset.le_sup (f := fun r ↦ (‖c r‖ * N (β r)).toNNReal) hj
    have hj₀_pos : 0 < ‖c j₀‖ * N (β j₀) := lt_of_lt_of_le hpos hjn
    have hj₀_n : (j₀ : ℕ) < n := lt_of_lt_of_le j₀.2 hmn
    let i₀ : Fin n := ⟨j₀, hj₀_n⟩
    have heσ : N.IsUltrametricOrthogonal (e ∘ σ) := he.comp_equiv σ
    have hsum_vec : (∑ k ∈ s, c k • β k) =
        ∑ i : Fin n, (∑ k ∈ s, c k * (e.repr (β k)) (σ i)) • e (σ i) := by
      calc
        (∑ k ∈ s, c k • β k) =
            ∑ k ∈ s, c k • ∑ i : Fin n, (e.repr (β k)) (σ i) • e (σ i) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          calc
            β k = ∑ i : Fin n, (e.repr (β k)) i • e i := (e.sum_repr _).symm
            _ = ∑ i : Fin n, (e.repr (β k)) (σ i) • e (σ i) :=
              (Equiv.sum_comp σ (fun i ↦ (e.repr (β k)) i • e i)).symm
        _ = ∑ i : Fin n, (∑ k ∈ s, c k * (e.repr (β k)) (σ i)) • e (σ i) := by
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_smul]
    have hle_coord :
        N ((∑ k ∈ s, c k * (e.repr (β k)) (σ i₀)) • e (σ i₀)) ≤ N (∑ k ∈ s, c k • β k) := by
      rw [hsum_vec]
      change N ((∑ k ∈ s, c k * (e.repr (β k)) (σ i₀)) • (e ∘ σ) i₀) ≤
        N (∑ i : Fin n, (∑ k ∈ s, c k * (e.repr (β k)) (σ i)) • (e ∘ σ) i)
      exact heσ.norm_smul_le_univ (fun i ↦ ∑ k ∈ s, c k * (e.repr (β k)) (σ i)) i₀
    have hsplit_coord : (∑ k ∈ s, c k * (e.repr (β k)) (σ i₀)) • e (σ i₀) =
        (c j₀ * (e.repr (β j₀)) (σ i₀)) • e (σ i₀) +
          ∑ k ∈ s.erase j₀, (c k * (e.repr (β k)) (σ i₀)) • e (σ i₀) := by
      rw [← Finset.add_sum_erase s (fun k ↦ c k * (e.repr (β k)) (σ i₀)) hj₀s,
        add_smul, Finset.sum_smul]
    have hlt_rest :
        N (∑ k ∈ s.erase j₀, (c k * (e.repr (β k)) (σ i₀)) • e (σ i₀)) <
          N ((c j₀ * (e.repr (β j₀)) (σ i₀)) • e (σ i₀)) := by
      have hdom_j₀ :
          N ((c j₀ * (e.repr (β j₀)) (σ i₀)) • e (σ i₀)) = ‖c j₀‖ * N (β j₀) := by
        rw [mul_smul, map_smul_eq_mul, hdiag_norm j₀]
      rw [hdom_j₀]
      refine (isNonarchimedean_sum_le hN_ultra (s.erase j₀) _).trans_lt ?_
      rw [← Real.coe_toNNReal (‖c j₀‖ * N (β j₀)) (by positivity), NNReal.coe_lt_coe,
        Finset.sup_lt_iff]
      · intro k hk
        rw [Real.toNNReal_lt_toNNReal_iff hj₀_pos]
        have hk_s : k ∈ s := Finset.mem_of_mem_erase hk
        have hk_ne : k ≠ j₀ := Finset.ne_of_mem_erase hk
        rcases lt_or_gt_of_ne hk_ne with hkj | hjk
        · have hnotT : k ∉ T := fun hkT ↦ not_lt_of_ge (Finset.min'_le T k hkT) hkj
          have hlt_max : ‖c k‖ * N (β k) < ‖c j₀‖ * N (β j₀) := by
            have hle : ‖c k‖ * N (β k) ≤ ‖c j₀‖ * N (β j₀) := by
              rw [hj₀max, ← Real.coe_toNNReal (‖c k‖ * N (β k)) (by positivity),
                NNReal.coe_le_coe]
              exact Finset.le_sup (f := fun r ↦ (‖c r‖ * N (β r)).toNNReal) hk_s
            exact lt_of_le_of_ne hle fun heq ↦
              hnotT (Finset.mem_filter.mpr ⟨hk_s, heq.trans hj₀max⟩)
          have hk_n : (k : ℕ) < n := lt_of_lt_of_le k.2 hmn
          calc
            N ((c k * (e.repr (β k)) (σ i₀)) • e (σ i₀))
                = ‖c k‖ * N ((e.repr (β k)) (σ i₀) • e (σ i₀)) := by
              rw [mul_smul, map_smul_eq_mul]
            _ ≤ ‖c k‖ * N ((e.repr (β k)) (σ ⟨k, hk_n⟩) • e (σ ⟨k, hk_n⟩)) :=
              mul_le_mul_of_nonneg_left (hinv.diag_dom k k.2 hk_n i₀) (norm_nonneg _)
            _ = ‖c k‖ * N (β k) := by rw [← hdiag_norm k]
            _ < ‖c j₀‖ * N (β j₀) := hlt_max
        · have hzero : (e.repr (β k)) (σ i₀) = 0 := hinv.lower k k.2 i₀ hjk
          rw [hzero, mul_zero, zero_smul, map_zero]
          exact hj₀_pos
      · exact Real.toNNReal_pos.mpr hj₀_pos
    have heq_coord :
        N ((∑ k ∈ s, c k * (e.repr (β k)) (σ i₀)) • e (σ i₀)) = ‖c j₀‖ * N (β j₀) := by
      rw [hsplit_coord, isNonarchimedean_add_eq_left hN_ultra hlt_rest, mul_smul,
        map_smul_eq_mul, hdiag_norm j₀]
    calc
      N (c j • β j) = ‖c j‖ * N (β j) := map_smul_eq_mul _ _ _
      _ ≤ ‖c j₀‖ * N (β j₀) := hjn
      _ = N ((∑ k ∈ s, c k * (e.repr (β k)) (σ i₀)) • e (σ i₀)) := heq_coord.symm
      _ ≤ N (∑ k ∈ s, c k • β k) := hle_coord

/-- Correctness of `Seminorm.orthogAlgorithm`: given a positive-definite ultrametric seminorm `N`
on `V`, an `N`-orthogonal `K`-basis `e` of `V`, and a `K`-linearly independent family
`α : Fin m → V`, the algorithm returns `(β, σ) := orthogAlgorithm N e α` such that:
1. `β` is a `K`-linearly independent `R`-generating family of `Submodule.span R (Set.range α)`;
2. `β` is `N`-orthogonal (`N.IsUltrametricOrthogonal β`);
3. `β` is ordered by non-increasing norm (`Antitone (N ∘ β)`);
4. relative to the permuted basis `e ∘ σ`, `β` is lower-triangular with nonzero diagonal entries,
   diagonal dominance `N (a_{i,j} e_{σ(i)}) ≤ N (a_{j,j} e_{σ(j)})`, and
   `N (β j) = N (a_{j,j} e_{σ(j)})`. -/
theorem orthogAlgorithm_correct {K V : Type*} [NormedField K]
    [AddCommGroup V] [Module K V] {n m : ℕ} {N : Seminorm K V}
    (hN_pos : PaperLib.Seminorm.IsPosDef N)
    (hN_ultra : IsNonarchimedean N) {R : Subring K} (hR : ∀ x : K, x ∈ R ↔ ‖x‖ ≤ 1)
    (e : Module.Basis (Fin n) K V) (he : N.IsUltrametricOrthogonal e)
    (α : Fin m → V) (hα : LinearIndependent K α) :
    Submodule.span R (Set.range (orthogAlgorithm N e α).1) = Submodule.span R (Set.range α) ∧
      LinearIndependent K (orthogAlgorithm N e α).1 ∧
      N.IsUltrametricOrthogonal (orthogAlgorithm N e α).1 ∧
      Antitone (N ∘ (orthogAlgorithm N e α).1) ∧
      (∀ j : Fin m, ∃ hj : (j : ℕ) < n,
        (∀ i : Fin n, (i : ℕ) < (j : ℕ) →
          (e.repr ((orthogAlgorithm N e α).1 j)) ((orthogAlgorithm N e α).2 i) = 0) ∧
        (e.repr ((orthogAlgorithm N e α).1 j)) ((orthogAlgorithm N e α).2 ⟨j, hj⟩) ≠ 0 ∧
        (∀ i : Fin n,
          N ((e.repr ((orthogAlgorithm N e α).1 j)) ((orthogAlgorithm N e α).2 i) •
              e ((orthogAlgorithm N e α).2 i)) ≤
            N ((e.repr ((orthogAlgorithm N e α).1 j)) ((orthogAlgorithm N e α).2 ⟨j, hj⟩) •
              e ((orthogAlgorithm N e α).2 ⟨j, hj⟩))) ∧
        N ((orthogAlgorithm N e α).1 j) =
          N ((e.repr ((orthogAlgorithm N e α).1 j)) ((orthogAlgorithm N e α).2 ⟨j, hj⟩) •
            e ((orthogAlgorithm N e α).2 ⟨j, hj⟩))) := by
  have _ : Module.Finite K V := Module.Finite.of_basis e
  have hmn : m ≤ n := by
    have := hα.fintype_card_le_finrank
    simpa [Module.finrank_eq_card_basis e] using this
  have hinv := orthogPrefix_invariant hN_pos hN_ultra hR e he α hα hmn m le_rfl
  change Submodule.span R (Set.range (orthogPrefix N e α m).1) =
      Submodule.span R (Set.range α) ∧ _
  have hdiag := norm_eq_diag_of_orthogInv he hinv hmn
  have horth := isUltrametricOrthogonal_of_orthogInv hN_ultra he hinv hmn
  refine ⟨hinv.span_eq, hinv.li, horth, fun j₁ j₂ hj₁₂ ↦ hinv.antitone_prefix j₁ j₂ j₁.2 hj₁₂,
    fun j ↦ ?_⟩
  have hj_n : (j : ℕ) < n := lt_of_lt_of_le j.2 hmn
  refine ⟨hj_n, fun i hij ↦ hinv.lower j j.2 i hij, ?_, hinv.diag_dom j j.2 hj_n, hdiag j⟩
  intro h0
  change (e.repr ((orthogPrefix N e α m).1 j)) ((orthogPrefix N e α m).2 ⟨j, hj_n⟩) = 0 at h0
  have hβ0 : N ((orthogPrefix N e α m).1 j) = 0 := by
    rw [hdiag j, h0, zero_smul, map_zero]
  exact hinv.li.ne_zero j (hN_pos.eq_zero_of_map_eq_zero hβ0)

end OrthogAlgorithm

end Seminorm
