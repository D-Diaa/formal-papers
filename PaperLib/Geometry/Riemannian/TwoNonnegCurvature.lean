/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.RayleighTrace
public import PaperLib.Geometry.Riemannian.BonnetMyers
public import PaperLib.Geometry.Riemannian.CurvatureDecomposition
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ExteriorSquare
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Two-Nonnegative Curvature Operators and Scalar–Ricci Quadratic Bounds

Pointwise and global two-nonnegativity of the Riemannian curvature operator
`cov.curvatureEndomorphism hcov x : Module.End ℝ (⋀[ℝ]^2 (TangentSpace I x))` on smooth
Riemannian manifolds (`namespace CovariantDerivative`), the implication from two-nonnegativity
to nonnegative Ricci and scalar curvature, the orthonormal-basis formula for `R² - 2|Ric|²`,
the dimension-two identity `R² - 2|Ric|² = 0`, Lott's quadratic scalar–Ricci bound
`0 ≤ R² - 2|Ric|²` in dimension `3` under nonnegative sectional curvature and in dimensions
`n ≥ 4` under a two-nonnegative curvature operator, and concrete `[Nontrivial]` witnesses and
sharpness counterexamples (`namespace TauCeti`).

## Main declarations

* `CovariantDerivative.IsTwoNonnegCurvatureOperatorAt`,
  `CovariantDerivative.IsTwoNonnegCurvatureOperator`: pointwise and global two-nonnegativity of
  the curvature operator, defined as nonnegativity of the sum of the `min 2 m` smallest ascending
  eigenvalues on `⋀[ℝ]^2 (TangentSpace I x)`.
* `CovariantDerivative.isTwoNonnegCurvatureOperatorAt_iff`,
  `CovariantDerivative.isTwoNonnegCurvatureOperator_iff`,
  `CovariantDerivative.isTwoNonnegCurvatureOperatorAt_of_finrank_le_one`,
  `CovariantDerivative.isTwoNonnegCurvatureOperatorAt_iff_zero_le_add`,
  `CovariantDerivative.isTwoNonnegCurvatureOperatorAt_iff_nonneg_of_finrank_eq_two`:
  definitional and low-dimensional characterizations.
* `CovariantDerivative.isTwoNonnegCurvatureOperatorAt_of_nonneg_curvatureEndomorphism`,
  `CovariantDerivative.isTwoNonnegCurvatureOperatorAt_of_hasSectionalCurvatureAt`:
  nonnegative curvature operator and nonnegative constant sectional curvature imply
  two-nonnegativity.
* `CovariantDerivative.ricciTensor_nonneg_of_isTwoNonnegCurvatureOperatorAt`,
  `CovariantDerivative.scalarCurvature_nonneg_of_isTwoNonnegCurvatureOperatorAt`:
  two-nonnegativity of the curvature operator implies nonnegative Ricci and scalar curvature.
* `CovariantDerivative.exists_orthonormalBasis_diagonalizing_ricciTensor`,
  `CovariantDerivative.scalarCurvature_sq_sub_two_ricci_normSq_eq_sum`,
  `CovariantDerivative.scalarCurvature_sub_two_ricciTensor_eq_sum`:
  Ricci diagonalization and orthonormal-basis expansions for `R² - 2|Ric|²` and `R - 2 Ric(eᵢ, eᵢ)`.
* `CovariantDerivative.scalarCurvature_sq_sub_two_ricci_normSq_eq_zero_of_finrank_eq_two`:
  the surface identity `R² - 2|Ric|² = 0` in dimension `2`.
* `CovariantDerivative.scalarCurvature_sq_sub_two_ricci_normSq_nonneg_of_sectionalCurvature_nonneg`,
  `CovariantDerivative.scalarCurvature_sub_two_ricciTensor_nonneg_of_isTwoNonnegCurvatureOperatorAt`
  and `CovariantDerivative.lott_scalar_sq_sub_two_ricci_normSq_nonneg`:
  nonnegativity of `R² - 2|Ric|²` under nonnegative sectional curvature and Lott's theorem for
  dimension `3` (`K ≥ 0`) and dimensions `n ≥ 4` (two-nonnegative curvature operator).
* `TauCeti.isTwoNonnegCurvatureOperator_model_space`,
  `TauCeti.witness_euclideanSpace_finFour`,
  `TauCeti.isTwoNonnegCurvatureOperator_sphere`,
  `TauCeti.scalarCurvature_sq_sub_two_ricci_normSq_sphere`,
  `TauCeti.witness_sphere_four`,
  `TauCeti.not_isTwoNonnegCurvatureOperatorAt_nil`,
  `TauCeti.not_isTwoNonnegCurvatureOperator_nil`,
  `TauCeti.witness_sharpness_dimThree_twoNonneg_scalar_sq_sub_two_ricci_neg`,
  `TauCeti.witness_not_twoNonneg_exteriorSquare_finThree`:
  concrete `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 4)`, the round unit `4`-sphere,
  `TauCeti.Nil`, and algebraic sharpness counterexamples on `⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 3))`.
-/

public noncomputable section

open Bundle CovariantDerivative Finset Function LinearMap.BilinForm Manifold Metric Module Set
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

/-! ### 1. Private finite-sum, orthonormal-basis, and exterior-square helpers -/

private lemma sum_filter_lt_two_eq_add {m : ℕ} (f : Fin m → ℝ) (hm : 2 ≤ m) :
    ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ (l : ℕ) < 2), f l =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  have hset : Finset.univ.filter (fun l : Fin m ↦ (l : ℕ) < 2) =
      {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_pair]
  intro h
  have := congrArg Fin.val h
  simp at this

private lemma sum_filter_lt_nonneg_of_monotone {m k : ℕ} {f : Fin m → ℝ}
    (hf : Monotone f) (hm : 2 ≤ m) (hk : 2 ≤ k)
    (h01 : 0 ≤ f ⟨0, by omega⟩ + f ⟨1, by omega⟩) :
    0 ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ (l : ℕ) < k), f l := by
  have h0_le_1 : f ⟨0, by omega⟩ ≤ f ⟨1, by omega⟩ :=
    hf (Fin.mk_le_mk.mpr (by omega))
  have h1_nonneg : 0 ≤ f ⟨1, by omega⟩ := by linarith
  have hsplit : Finset.univ.filter (fun l : Fin m ↦ (l : ℕ) < k) =
      Finset.univ.filter (fun l : Fin m ↦ (l : ℕ) < 2) ∪
      Finset.univ.filter (fun l : Fin m ↦ 2 ≤ (l : ℕ) ∧ (l : ℕ) < k) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  have hdisj : Disjoint
      (Finset.univ.filter (fun l : Fin m ↦ (l : ℕ) < 2))
      (Finset.univ.filter (fun l : Fin m ↦ 2 ≤ (l : ℕ) ∧ (l : ℕ) < k)) := by
    rw [Finset.disjoint_left]
    intro l h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj, sum_filter_lt_two_eq_add f hm]
  have htail : 0 ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ 2 ≤ (l : ℕ) ∧ (l : ℕ) < k), f l := by
    refine Finset.sum_nonneg fun l hl ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact h1_nonneg.trans (hf (Fin.mk_le_mk.mpr (by omega)))
  linarith

private noncomputable def spanOrthonormalBasis {W ι : Type*} [Fintype ι]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {v : ι → W} (hv : Orthonormal ℝ v) :
    OrthonormalBasis ι ℝ (Submodule.span ℝ (Set.range v)) :=
  let J := Submodule.span ℝ (Set.range v)
  let v' : ι → J := fun i ↦ ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hv' : Orthonormal ℝ v' := by
    classical
    exact orthonormal_iff_ite.mpr fun i j ↦ by
      simpa [v', Submodule.coe_inner] using orthonormal_iff_ite.mp hv i j
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v') := by
    intro x _
    have hmem : ∀ y ∈ J, ∀ hy : y ∈ J, (⟨y, hy⟩ : J) ∈ Submodule.span ℝ (Set.range v') := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        intro _
        obtain ⟨i, rfl⟩ := hz
        exact Submodule.subset_span ⟨i, rfl⟩
      | zero => intro _; exact Submodule.zero_mem _
      | add a b ha hb iha ihb =>
        intro _
        exact Submodule.add_mem _ (iha ha) (ihb hb)
      | smul c a ha iha =>
        intro _
        exact Submodule.smul_mem _ c (iha ha)
    exact hmem x.1 x.2 x.2
  OrthonormalBasis.mk hv' hspan

private lemma coe_spanOrthonormalBasis {W ι : Type*} [Fintype ι]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {v : ι → W} (hv : Orthonormal ℝ v) (i : ι) :
    (spanOrthonormalBasis hv i : W) = v i := by
  simp [spanOrthonormalBasis, OrthonormalBasis.coe_mk]

private lemma two_le_choose_two_of_three_le {n : ℕ} (hn : 3 ≤ n) : 2 ≤ n.choose 2 := by
  have h1 : (3 : ℕ).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hn
  have h2 : (3 : ℕ).choose 2 = 3 := by decide
  omega

private lemma orthonormal_ιMulti_pairs_lt {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {n : ℕ}
    (e : OrthonormalBasis (Fin n) ℝ W) (i : Fin n) :
    Orthonormal ℝ
      (fun p : {p : Fin n × Fin n // p.1 < p.2 ∧ p.1 ≠ i ∧ p.2 ≠ i} ↦
        exteriorPower.ιMulti ℝ 2 ![e p.1.1, e p.1.2]) := by
  classical
  rw [orthonormal_iff_ite]
  intro p q
  rw [exteriorPower.inner_ιMulti_ιMulti, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    orthonormal_iff_ite.mp e.orthonormal]
  by_cases hpq : p = q
  · subst hpq
    have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2.1
    simp [hne, hne.symm]
  · simp only [hpq, ↓reduceIte]
    have hne_pair : p.1.1 ≠ q.1.1 ∨ p.1.2 ≠ q.1.2 := by
      by_contra h
      push Not at h
      exact hpq (Subtype.ext (Prod.ext h.1 h.2))
    have hnot_swap : ¬ (p.1.2 = q.1.1 ∧ p.1.1 = q.1.2) := by
      rintro ⟨h1, h2⟩
      have hlt : p.1.1 < p.1.1 := lt_trans p.2.1 (by rw [h1, h2]; exact q.2.1)
      exact lt_irrefl _ hlt
    rcases hne_pair with h1 | h2
    · simp only [h1, ↓reduceIte, zero_mul, zero_sub]
      by_cases h21 : p.1.2 = q.1.1
      · have h12 : p.1.1 ≠ q.1.2 := fun h ↦ hnot_swap ⟨h21, h⟩
        simp [h12]
      · simp [h21]
    · simp only [h2, ↓reduceIte, mul_zero, zero_sub]
      by_cases h21 : p.1.2 = q.1.1
      · have h12 : p.1.1 ≠ q.1.2 := fun h ↦ hnot_swap ⟨h21, h⟩
        simp [h12]
      · simp [h21]

private lemma two_le_card_pairs_lt_of_four_le {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    2 ≤ Fintype.card {p : Fin n × Fin n // p.1 < p.2 ∧ p.1 ≠ i ∧ p.2 ≠ i} := by
  classical
  have hcard : 3 ≤ (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hcard
  let emb := s.orderEmbOfFin hs_card
  let a := emb ⟨0, by decide⟩
  let b := emb ⟨1, by decide⟩
  let c := emb ⟨2, by decide⟩
  have hab : a < b := emb.strictMono (by decide)
  have hac : a < c := emb.strictMono (by decide)
  have hbc : b ≠ c := ne_of_lt (emb.strictMono (by decide))
  have ha : a ≠ i := (Finset.mem_erase.mp (hs_sub (s.orderEmbOfFin_mem hs_card ⟨0, by decide⟩))).1
  have hb : b ≠ i := (Finset.mem_erase.mp (hs_sub (s.orderEmbOfFin_mem hs_card ⟨1, by decide⟩))).1
  have hc : c ≠ i := (Finset.mem_erase.mp (hs_sub (s.orderEmbOfFin_mem hs_card ⟨2, by decide⟩))).1
  let p₁ : {p : Fin n × Fin n // p.1 < p.2 ∧ p.1 ≠ i ∧ p.2 ≠ i} := ⟨(a, b), hab, ha, hb⟩
  let p₂ : {p : Fin n × Fin n // p.1 < p.2 ∧ p.1 ≠ i ∧ p.2 ≠ i} := ⟨(a, c), hac, ha, hc⟩
  have hp_ne : p₁ ≠ p₂ := fun h ↦ hbc (congrArg (fun x ↦ x.1.2) h)
  have hsub : ({p₁, p₂} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
  have h2card : ({p₁, p₂} : Finset _).card = 2 := Finset.card_pair hp_ne
  exact h2card ▸ Finset.card_le_card hsub

private lemma finrank_exteriorSquare_tangentSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (x : M) :
    Module.finrank ℝ (⋀[ℝ]^2 (TangentSpace I x)) = (Module.finrank ℝ E).choose 2 := by
  rw [exteriorPower.finrank_eq, TauCeti.finrank_tangentSpace]

/-! ### 2. Two-nonnegative curvature operator definitions and characterizations -/

namespace CovariantDerivative

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

private lemma inner_curvatureTensor_symm
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (x : M) (u v : TangentSpace I x) :
    ⟪cov.curvatureTensor x u v v, u⟫_ℝ = ⟪cov.curvatureTensor x v u u, v⟫_ℝ := by
  rw [cov.curvatureTensor_antisymm x u v, LinearMap.neg_apply, inner_neg_left,
    hcov.inner_curvatureTensor_eq_neg x v u v u, neg_neg]
  exact real_inner_comm _ _

/-- A metric-compatible, torsion-free connection `cov` has a **two-nonnegative curvature operator**
at `x : M` if the sum of the `min 2 m` smallest ascending eigenvalues of its symmetric curvature
endomorphism `cov.curvatureEndomorphism hcov x` on `⋀[ℝ]^2 (TangentSpace I x)` (where
`m = finrank ℝ (⋀[ℝ]^2 (TangentSpace I x))`) is nonnegative.

In dimensions `n ≤ 1`, `m = 0` and the condition holds trivially; in dimension `n = 2`, `m = 1`
and it reduces to nonnegativity of the sectional curvature; in dimensions `n ≥ 3`, `m ≥ 3 ≥ 2` and
it asserts `λ₀ + λ₁ ≥ 0`. -/
def IsTwoNonnegCurvatureOperatorAt
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) : Prop :=
  0 ≤ ∑ l ∈ Finset.univ.filter
        (fun l : Fin (Module.finrank ℝ (⋀[ℝ]^2 (TangentSpace I x))) ↦
          (l : ℕ) < min 2 (Module.finrank ℝ (⋀[ℝ]^2 (TangentSpace I x)))),
      (cov.isSymmetric_curvatureEndomorphism hcov ht x).eigenvaluesAsc rfl l

/-- A metric-compatible, torsion-free connection `cov` has a **two-nonnegative curvature operator**
globally on `M` if it is two-nonnegative at every point `x : M`. -/
def IsTwoNonnegCurvatureOperator
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) : Prop :=
  ∀ x : M, cov.IsTwoNonnegCurvatureOperatorAt hcov ht x

/-- Definitional unfolding of `IsTwoNonnegCurvatureOperatorAt`. -/
theorem isTwoNonnegCurvatureOperatorAt_def
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) :
    cov.IsTwoNonnegCurvatureOperatorAt hcov ht x ↔
      0 ≤ ∑ l ∈ Finset.univ.filter
            (fun l : Fin (Module.finrank ℝ (⋀[ℝ]^2 (TangentSpace I x))) ↦
              (l : ℕ) < min 2 (Module.finrank ℝ (⋀[ℝ]^2 (TangentSpace I x)))),
          (cov.isSymmetric_curvatureEndomorphism hcov ht x).eigenvaluesAsc rfl l :=
  Iff.rfl

@[simp, grind =]
theorem isTwoNonnegCurvatureOperatorAt_iff
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) :
    cov.IsTwoNonnegCurvatureOperatorAt hcov ht x ↔
      0 ≤ ∑ l ∈ Finset.univ.filter
            (fun l : Fin (Module.finrank ℝ (⋀[ℝ]^2 (TangentSpace I x))) ↦ (l : ℕ) < 2),
          (cov.isSymmetric_curvatureEndomorphism hcov ht x).eigenvaluesAsc rfl l := by
  rw [isTwoNonnegCurvatureOperatorAt_def]
  have hfilt :
      Finset.univ.filter (fun l : Fin (Module.finrank ℝ (⋀[ℝ]^2 (TangentSpace I x))) ↦
        (l : ℕ) < min 2 (Module.finrank ℝ (⋀[ℝ]^2 (TangentSpace I x)))) =
      Finset.univ.filter (fun l : Fin (Module.finrank ℝ (⋀[ℝ]^2 (TangentSpace I x))) ↦
        (l : ℕ) < 2) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_min_iff, l.isLt, and_true]
  rw [hfilt]

@[simp, grind =]
theorem isTwoNonnegCurvatureOperator_iff
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) :
    cov.IsTwoNonnegCurvatureOperator hcov ht ↔
      ∀ x : M, cov.IsTwoNonnegCurvatureOperatorAt hcov ht x :=
  Iff.rfl

/-- On a manifold of dimension at most `1`, `⋀[ℝ]^2 (TangentSpace I x)` is zero-dimensional, so
the curvature operator is vacuously two-nonnegative at every point. -/
theorem isTwoNonnegCurvatureOperatorAt_of_finrank_le_one
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) (hn : Module.finrank ℝ E ≤ 1) :
    cov.IsTwoNonnegCurvatureOperatorAt hcov ht x := by
  rw [isTwoNonnegCurvatureOperatorAt_iff]
  have hm0 : Module.finrank ℝ (⋀[ℝ]^2 (TangentSpace I x)) = 0 := by
    rw [finrank_exteriorSquare_tangentSpace I x]
    exact Nat.choose_eq_zero_of_lt (by omega)
  have hempty :
      Finset.univ.filter (fun l : Fin (Module.finrank ℝ (⋀[ℝ]^2 (TangentSpace I x))) ↦
        (l : ℕ) < 2) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro l _
    exact absurd l.isLt (by omega)
  rw [hempty, Finset.sum_empty]

/-- Whenever `2 ≤ finrank ℝ (⋀[ℝ]^2 (TangentSpace I x))` (equivalently, `3 ≤ finrank ℝ E`),
two-nonnegativity at `x` is equivalent to `0 ≤ λ₀ + λ₁`. -/
theorem isTwoNonnegCurvatureOperatorAt_iff_zero_le_add
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M)
    (hm : 2 ≤ Module.finrank ℝ (⋀[ℝ]^2 (TangentSpace I x))) :
    cov.IsTwoNonnegCurvatureOperatorAt hcov ht x ↔
      0 ≤ (cov.isSymmetric_curvatureEndomorphism hcov ht x).eigenvaluesAsc rfl ⟨0, by omega⟩ +
        (cov.isSymmetric_curvatureEndomorphism hcov ht x).eigenvaluesAsc rfl ⟨1, by omega⟩ := by
  rw [isTwoNonnegCurvatureOperatorAt_iff, sum_filter_lt_two_eq_add _ hm]

/-- In dimension `3 ≤ finrank ℝ E`, two-nonnegativity at `x` is equivalent to `0 ≤ λ₀ + λ₁`. -/
theorem isTwoNonnegCurvatureOperatorAt_iff_zero_le_add_of_three_le
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) (hn : 3 ≤ Module.finrank ℝ E) :
    cov.IsTwoNonnegCurvatureOperatorAt hcov ht x ↔
      0 ≤ (cov.isSymmetric_curvatureEndomorphism hcov ht x).eigenvaluesAsc rfl
          ⟨0, by
            rw [finrank_exteriorSquare_tangentSpace I x]
            have := two_le_choose_two_of_three_le hn
            omega⟩ +
        (cov.isSymmetric_curvatureEndomorphism hcov ht x).eigenvaluesAsc rfl
          ⟨1, by
            rw [finrank_exteriorSquare_tangentSpace I x]
            have := two_le_choose_two_of_three_le hn
            omega⟩ := by
  have hm : 2 ≤ Module.finrank ℝ (⋀[ℝ]^2 (TangentSpace I x)) := by
    rw [finrank_exteriorSquare_tangentSpace I x]
    exact two_le_choose_two_of_three_le hn
  exact cov.isTwoNonnegCurvatureOperatorAt_iff_zero_le_add hcov ht x hm

/-- In dimension `2`, two-nonnegativity of the curvature operator at `x` is equivalent to
nonnegativity of the sectional curvature at `x`. -/
theorem isTwoNonnegCurvatureOperatorAt_iff_nonneg_of_finrank_eq_two
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) (hn : Module.finrank ℝ E = 2) :
    cov.IsTwoNonnegCurvatureOperatorAt hcov ht x ↔
      ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
        0 ≤ cov.sectionalCurvature hcov x u v := by
  have hm1 : Module.finrank ℝ (⋀[ℝ]^2 (TangentSpace I x)) = 1 := by
    rw [finrank_exteriorSquare_tangentSpace I x, hn]
    decide
  let hR := cov.isSymmetric_curvatureEndomorphism hcov ht x
  let b := hR.eigenvectorBasis rfl
  let i0 : Fin (Module.finrank ℝ (⋀[ℝ]^2 (TangentSpace I x))) := ⟨0, by omega⟩
  have huniq : ∀ l : Fin (Module.finrank ℝ (⋀[ℝ]^2 (TangentSpace I x))), l = i0 := by
    intro l
    ext
    omega
  have hsum :
      ∑ l ∈ Finset.univ.filter (fun l : Fin (Module.finrank ℝ (⋀[ℝ]^2 (TangentSpace I x))) ↦
        (l : ℕ) < 2), hR.eigenvaluesAsc rfl l = hR.eigenvalues rfl i0 := by
    have hfilt :
        Finset.univ.filter (fun l : Fin (Module.finrank ℝ (⋀[ℝ]^2 (TangentSpace I x))) ↦
          (l : ℕ) < 2) = {i0} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ ↦ huniq l, fun h ↦ by subst h; omega⟩
    rw [hfilt, Finset.sum_singleton, LinearMap.IsSymmetric.eigenvaluesAsc_def]
    congr 1
    exact huniq i0.rev
  have hR_smul : cov.curvatureEndomorphism hcov x = hR.eigenvalues rfl i0 • LinearMap.id := by
    refine LinearMap.ext fun a ↦ ?_
    have ha : a = ⟪b i0, a⟫_ℝ • b i0 := by
      have hrep := (b.sum_repr' a).symm
      have huniv : (Finset.univ : Finset (Fin (Module.finrank ℝ (⋀[ℝ]^2 (TangentSpace I x))))) =
          {i0} := by
        ext l
        simp [huniq l]
      simpa only [huniv, Finset.sum_singleton] using hrep
    conv_lhs => rw [ha]
    rw [map_smul, hR.apply_eigenvectorBasis rfl i0, LinearMap.smul_apply, LinearMap.id_apply]
    conv_rhs => rw [ha]
    rw [smul_comm]
    rfl
  rw [isTwoNonnegCurvatureOperatorAt_iff, hsum]
  constructor
  · intro h0 u v huv
    rw [cov.sectionalCurvature_eq_curvatureEndomorphism hcov x u v, hR_smul]
    simp only [LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left,
      exteriorPower.inner_ιMulti_self]
    rw [mul_div_cancel_right₀ _ (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr huv)]
    exact h0
  · intro hK
    let e : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) :=
      (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
        (finCongr (by rw [TauCeti.finrank_tangentSpace, hn]))
    have hli : LinearIndependent ℝ ![e 0, e 1] := by
      rw [← Matrix.det_gram_ne_zero_iff_linearIndependent, Matrix.real_det_gram_fin_two,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, e.orthonormal.1 0,
        e.orthonormal.1 1, e.orthonormal.2 (by decide)]
      norm_num
    have hK01 := hK (e 0) (e 1) hli
    rw [cov.sectionalCurvature_eq_curvatureEndomorphism hcov x (e 0) (e 1), hR_smul] at hK01
    simp only [LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left,
      exteriorPower.inner_ιMulti_self] at hK01
    rwa [mul_div_cancel_right₀ _ (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hli)] at hK01

/-- A nonnegative curvature operator (`⟪Rop a, a⟫ ≥ 0` for every bivector `a`) is in particular
two-nonnegative. -/
theorem isTwoNonnegCurvatureOperatorAt_of_nonneg_curvatureEndomorphism
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M)
    (hpos : ∀ a : ⋀[ℝ]^2 (TangentSpace I x),
      0 ≤ ⟪cov.curvatureEndomorphism hcov x a, a⟫_ℝ) :
    cov.IsTwoNonnegCurvatureOperatorAt hcov ht x := by
  rw [isTwoNonnegCurvatureOperatorAt_iff]
  refine Finset.sum_nonneg fun l _ ↦ ?_
  let hR := cov.isSymmetric_curvatureEndomorphism hcov ht x
  let v := hR.eigenvectorBasis rfl l.rev
  have hv_norm : ‖v‖ = 1 := (hR.eigenvectorBasis rfl).orthonormal.1 l.rev
  have hv_inner : ⟪cov.curvatureEndomorphism hcov x v, v⟫_ℝ = hR.eigenvaluesAsc rfl l := by
    rw [LinearMap.IsSymmetric.eigenvaluesAsc_def, hR.apply_eigenvectorBasis rfl l.rev,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
    rfl
  exact hv_inner ▸ hpos v

/-- Constant sectional curvature `κ ≥ 0` at `x` implies that the curvature operator at `x` is
two-nonnegative. -/
theorem isTwoNonnegCurvatureOperatorAt_of_hasSectionalCurvatureAt
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) {x : M} {κ : ℝ}
    (hsec : cov.HasSectionalCurvatureAt hcov x κ) (hκ : 0 ≤ κ) :
    cov.IsTwoNonnegCurvatureOperatorAt hcov ht x := by
  refine cov.isTwoNonnegCurvatureOperatorAt_of_nonneg_curvatureEndomorphism hcov ht x fun a ↦ ?_
  rw [hsec.curvatureEndomorphism_eq_smul_id ht, LinearMap.smul_apply, LinearMap.id_apply,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  exact mul_nonneg hκ (sq_nonneg _)

/-! ### 3. Two-nonnegativity implies nonnegative Ricci and scalar curvature -/

/-- **Two-nonnegative curvature operator implies nonnegative Ricci curvature.** If `cov` has a
two-nonnegative curvature operator at `x`, then `cov.ricciTensor x v v ≥ 0` for every tangent
vector `v : TangentSpace I x`. -/
theorem ricciTensor_nonneg_of_isTwoNonnegCurvatureOperatorAt
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) {x : M}
    (h2 : cov.IsTwoNonnegCurvatureOperatorAt hcov ht x) (v : TangentSpace I x) :
    0 ≤ cov.ricciTensor x v v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  by_cases hn1 : Module.finrank ℝ E ≤ 1
  · rw [cov.ricciTensor_eq_zero_of_finrank_le_one x hn1]
    simp
  have h2le : 2 ≤ Module.finrank ℝ E := by omega
  let u : TangentSpace I x := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hv_eq : v = ‖v‖ • u := by
    simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hscale : cov.ricciTensor x v v = ‖v‖ ^ 2 * cov.ricciTensor x u u := by
    conv_lhs => rw [hv_eq]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [hscale]
  refine mul_nonneg (sq_nonneg _) ?_
  let W := (ℝ ∙ u)ᗮ
  have hfin_W : Module.finrank ℝ W = Module.finrank ℝ E - 1 := by
    have hadd : Module.finrank ℝ (ℝ ∙ u) + Module.finrank ℝ W =
        Module.finrank ℝ (TangentSpace I x) :=
      Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hu_norm
      exact zero_ne_one hu_norm
    rw [finrank_span_singleton hu_ne, TauCeti.finrank_tangentSpace] at hadd
    omega
  let b := stdOrthonormalBasis ℝ W
  rw [← cov.sum_inner_curvatureTensor_orthogonal_eq_ricciTensor x u b]
  let w : Fin (Module.finrank ℝ W) → ⋀[ℝ]^2 (TangentSpace I x) :=
    fun i ↦ exteriorPower.ιMulti ℝ 2 ![(b i : TangentSpace I x), u]
  have hw_orth : Orthonormal ℝ w := by
    classical
    rw [orthonormal_iff_ite]
    intro i j
    have hbi_u : ⟪(b i : TangentSpace I x), u⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b i).2
    have hbj_u : ⟪(b j : TangentSpace I x), u⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b j).2
    have hu_bj : ⟪u, (b j : TangentSpace I x)⟫_ℝ = 0 := by
      rw [real_inner_comm, hbj_u]
    have hbibj :
        ⟪(b i : TangentSpace I x), (b j : TangentSpace I x)⟫_ℝ = if i = j then 1 else 0 := by
      simpa [Submodule.coe_inner] using orthonormal_iff_ite.mp b.orthonormal i j
    rw [exteriorPower.inner_ιMulti_ιMulti, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hbi_u, hu_bj, hbibj,
      real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one, mul_zero, sub_zero]
  have hterm : ∀ i : Fin (Module.finrank ℝ W),
      ⟪cov.curvatureEndomorphism hcov x (w i), w i⟫_ℝ =
        ⟪cov.curvatureTensor x (b i : TangentSpace I x) u u, (b i : TangentSpace I x)⟫_ℝ := by
    intro i
    exact cov.inner_curvatureEndomorphism_ιMulti hcov x ![(b i : TangentSpace I x), u]
      ![(b i : TangentSpace I x), u]
  simp_rw [← hterm]
  let hR := cov.isSymmetric_curvatureEndomorphism hcov ht x
  have hky := hR.sum_eigenvaluesAsc_le_sum_inner_apply_self rfl hw_orth
  rw [Fintype.card_fin] at hky
  refine le_trans ?_ hky
  by_cases hn2 : Module.finrank ℝ E = 2
  · have hW1 : Module.finrank ℝ W = 1 := by omega
    have hm1 : Module.finrank ℝ (⋀[ℝ]^2 (TangentSpace I x)) = 1 := by
      rw [finrank_exteriorSquare_tangentSpace I x, hn2]
      decide
    rw [isTwoNonnegCurvatureOperatorAt_iff] at h2
    have hfilt :
        Finset.univ.filter (fun l : Fin (Module.finrank ℝ (⋀[ℝ]^2 (TangentSpace I x))) ↦
          (l : ℕ) < Module.finrank ℝ W) =
        Finset.univ.filter (fun l : Fin (Module.finrank ℝ (⋀[ℝ]^2 (TangentSpace I x))) ↦
          (l : ℕ) < 2) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hl := l.isLt
      omega
    rwa [hfilt]
  · have hn3 : 3 ≤ Module.finrank ℝ E := by omega
    have hm2 : 2 ≤ Module.finrank ℝ (⋀[ℝ]^2 (TangentSpace I x)) := by
      rw [finrank_exteriorSquare_tangentSpace I x]
      exact two_le_choose_two_of_three_le hn3
    have hW2 : 2 ≤ Module.finrank ℝ W := by omega
    have h01 := (cov.isTwoNonnegCurvatureOperatorAt_iff_zero_le_add hcov ht x hm2).mp h2
    exact sum_filter_lt_nonneg_of_monotone (hR.eigenvaluesAsc_monotone rfl) hm2 hW2 h01

/-- A two-nonnegative curvature operator at `x` implies nonnegative scalar curvature at `x`. -/
theorem scalarCurvature_nonneg_of_isTwoNonnegCurvatureOperatorAt
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) {x : M}
    (h2 : cov.IsTwoNonnegCurvatureOperatorAt hcov ht x) :
    0 ≤ cov.scalarCurvature x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [cov.scalarCurvature_eq_sum x b]
  exact Finset.sum_nonneg fun i _ ↦
    cov.ricciTensor_nonneg_of_isTwoNonnegCurvatureOperatorAt hcov ht h2 (b i)

/-! ### 4. Ricci diagonalization, orthonormal-basis formula, dim-2 identity, and Lott Lemma 4.4 -/

/-- For a metric-compatible, torsion-free connection, there exists an orthonormal basis of
`TangentSpace I x` diagonalizing the symmetric bilinear form `cov.ricciTensor x`. -/
theorem exists_orthonormalBasis_diagonalizing_ricciTensor
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) :
    ∃ e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x),
      ∀ i j, i ≠ j → cov.ricciTensor x (e i) (e j) = 0 := by
  let T : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm.toLinearEquiv.toLinearMap ∘ₗ
      (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ cov.ricciTensor x)
  have hinner : ∀ u v : TangentSpace I x, ⟪T u, v⟫_ℝ = cov.ricciTensor x u v := by
    intro u v
    simp [T, InnerProductSpace.toDual_symm_apply]
  have hT : T.IsSymmetric := by
    intro u v
    rw [hinner u v, real_inner_comm, hinner v u]
    exact IsMetricCompatible.ricciTensor_comm cov hcov ht x u v
  let e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    hT.eigenvectorBasis (TauCeti.finrank_tangentSpace x)
  refine ⟨e, fun i j hij ↦ ?_⟩
  rw [← hinner, hT.apply_eigenvectorBasis (TauCeti.finrank_tangentSpace x) i,
    real_inner_smul_left, e.orthonormal.2 hij, mul_zero]

end Definitions

section DiagonalFormula

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- **Orthonormal-basis expansion of `R² - 2|Ric|²`.** For any orthonormal basis `e` of
`TangentSpace I x` diagonalizing `cov.ricciTensor x`,
`R² - 2|Ric|² = ∑ i, Ric(e i, e i) * (R - 2 * Ric(e i, e i))`. -/
theorem scalarCurvature_sq_sub_two_ricci_normSq_eq_sum {ι : Type*} [Fintype ι]
    (x : M) (e : OrthonormalBasis ι ℝ (TangentSpace I x))
    (hdiag : ∀ i j, i ≠ j → cov.ricciTensor x (e i) (e j) = 0) :
    cov.scalarCurvature x ^ 2 - 2 * hilbertSchmidtNormSq (cov.ricciTensor x) =
      ∑ i, cov.ricciTensor x (e i) (e i) *
        (cov.scalarCurvature x - 2 * cov.ricciTensor x (e i) (e i)) := by
  have hR : cov.scalarCurvature x = ∑ i, cov.ricciTensor x (e i) (e i) :=
    cov.scalarCurvature_eq_sum x e
  have hRic : hilbertSchmidtNormSq (cov.ricciTensor x) =
      ∑ i, (cov.ricciTensor x (e i) (e i)) ^ 2 := by
    rw [hilbertSchmidtNormSq_eq_sum (cov.ricciTensor x) e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      rw [hdiag i j hji.symm, zero_pow two_ne_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hsum :
      ∑ i, cov.ricciTensor x (e i) (e i) *
          (cov.scalarCurvature x - 2 * cov.ricciTensor x (e i) (e i)) =
        (∑ i, cov.ricciTensor x (e i) (e i)) * cov.scalarCurvature x -
          2 * ∑ i, (cov.ricciTensor x (e i) (e i)) ^ 2 := by
    have hterm : ∀ i,
        cov.ricciTensor x (e i) (e i) *
            (cov.scalarCurvature x - 2 * cov.ricciTensor x (e i) (e i)) =
          cov.ricciTensor x (e i) (e i) * cov.scalarCurvature x -
            2 * (cov.ricciTensor x (e i) (e i)) ^ 2 := fun i ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hsum, ← hR, ← hRic]
  ring

end DiagonalFormula

section QuadraticBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- In any orthonormal basis `e` of `TangentSpace I x`, for a metric-compatible connection,
`R - 2 Ric(e i, e i)` equals the double sum of sectional curvatures `⟪R(e j, e k) e k, e j⟫`
over indices `j ≠ i` and `k ≠ i`. -/
theorem scalarCurvature_sub_two_ricciTensor_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (x : M) (e : OrthonormalBasis ι ℝ (TangentSpace I x)) (i : ι) :
    cov.scalarCurvature x - 2 * cov.ricciTensor x (e i) (e i) =
      ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
        ⟪cov.curvatureTensor x (e j) (e k) (e k), e j⟫_ℝ := by
  let K : ι → ι → ℝ := fun j k ↦ ⟪cov.curvatureTensor x (e j) (e k) (e k), e j⟫_ℝ
  have hK_diag : ∀ j, K j j = 0 := fun j ↦ by
    simp [K, cov.curvatureTensor_self]
  have hK_symm : ∀ j k, K j k = K k j := fun j k ↦
    cov.inner_curvatureTensor_symm hcov x (e j) (e k)
  have hRic_sum : ∀ j, cov.ricciTensor x (e j) (e j) = ∑ k, K k j := fun j ↦ by
    rw [cov.ricciTensor_eq_sum_inner x e (e j) (e j)]
    exact Finset.sum_congr rfl fun k _ ↦ real_inner_comm _ _
  have hR_sum : cov.scalarCurvature x = ∑ j, ∑ k, K j k := by
    rw [cov.scalarCurvature_eq_sum x e]
    simp_rw [hRic_sum]
    exact Finset.sum_comm
  have hsplit : ∑ j : ι, ∑ k : ι, K j k =
      (∑ k : ι, K i k) +
      (∑ j ∈ Finset.univ.erase i, (K j i + ∑ k ∈ Finset.univ.erase i, K j k)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrow : ∑ k : ι, K i k = cov.ricciTensor x (e i) (e i) := by
    rw [hRic_sum i]
    exact Finset.sum_congr rfl fun k _ ↦ hK_symm i k
  have hcol : ∑ j ∈ Finset.univ.erase i, K j i = cov.ricciTensor x (e i) (e i) := by
    rw [hRic_sum i, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hK_diag i, zero_add]
  rw [hR_sum, hsplit, Finset.sum_add_distrib, hrow, hcol]
  ring

/-- **Dimension-two identity (`R² - 2|Ric|² = 0`).** On any `2`-dimensional manifold with a
metric-compatible connection, `cov.scalarCurvature x ^ 2 - 2 * |Ric_x|_HS² = 0`. -/
theorem scalarCurvature_sq_sub_two_ricci_normSq_eq_zero_of_finrank_eq_two
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (x : M) (hn : Module.finrank ℝ E = 2) :
    cov.scalarCurvature x ^ 2 - 2 * hilbertSchmidtNormSq (cov.ricciTensor x) = 0 := by
  let e : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
      (finCongr (by rw [TauCeti.finrank_tangentSpace, hn]))
  have h01 : cov.ricciTensor x (e 0) (e 1) = 0 := by
    rw [cov.ricciTensor_eq_sum_inner x e (e 0) (e 1), Fin.sum_univ_two, cov.curvatureTensor_self]
    simp only [LinearMap.zero_apply, inner_zero_right, zero_add]
    rw [real_inner_comm]
    have hneg := hcov.inner_curvatureTensor_eq_neg x (e 1) (e 0) (e 1) (e 1)
    rw [real_inner_comm (cov.curvatureTensor x (e 1) (e 0) (e 1)) (e 1)] at hneg
    linarith
  have h10 : cov.ricciTensor x (e 1) (e 0) = 0 := by
    rw [cov.ricciTensor_eq_sum_inner x e (e 1) (e 0), Fin.sum_univ_two, cov.curvatureTensor_self]
    simp only [LinearMap.zero_apply, inner_zero_right, add_zero]
    rw [real_inner_comm]
    have hneg := hcov.inner_curvatureTensor_eq_neg x (e 0) (e 1) (e 0) (e 0)
    rw [real_inner_comm (cov.curvatureTensor x (e 0) (e 1) (e 0)) (e 0)] at hneg
    linarith
  have h00_eq_11 : cov.ricciTensor x (e 0) (e 0) = cov.ricciTensor x (e 1) (e 1) := by
    rw [cov.ricciTensor_eq_sum_inner x e (e 0) (e 0), cov.ricciTensor_eq_sum_inner x e (e 1) (e 1),
      Fin.sum_univ_two, Fin.sum_univ_two, cov.curvatureTensor_self, cov.curvatureTensor_self]
    simp only [LinearMap.zero_apply, inner_zero_right, zero_add, add_zero]
    rw [real_inner_comm _ (e 1), real_inner_comm _ (e 0)]
    exact cov.inner_curvatureTensor_symm hcov x (e 1) (e 0)
  have hR : cov.scalarCurvature x = 2 * cov.ricciTensor x (e 0) (e 0) := by
    rw [cov.scalarCurvature_eq_sum x e, Fin.sum_univ_two, h00_eq_11]
    ring
  have hRic : hilbertSchmidtNormSq (cov.ricciTensor x) =
      2 * (cov.ricciTensor x (e 0) (e 0)) ^ 2 := by
    rw [hilbertSchmidtNormSq_eq_sum (cov.ricciTensor x) e, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two, h01, h10, h00_eq_11]
    ring
  rw [hR, hRic]
  ring

/-- Nonnegative sectional curvature at `x` implies `0 ≤ R² - 2|Ric|²` in every dimension. -/
theorem scalarCurvature_sq_sub_two_ricci_normSq_nonneg_of_sectionalCurvature_nonneg
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) {x : M}
    (hK : ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      0 ≤ cov.sectionalCurvature hcov x u v) :
    0 ≤ cov.scalarCurvature x ^ 2 - 2 * hilbertSchmidtNormSq (cov.ricciTensor x) := by
  obtain ⟨e, hdiag⟩ := cov.exists_orthonormalBasis_diagonalizing_ricciTensor hcov ht x
  rw [cov.scalarCurvature_sq_sub_two_ricci_normSq_eq_sum x e hdiag]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ ?_
  · have hric := cov.le_ricciTensor_of_le_sectionalCurvature hcov hK (e i)
    simpa only [mul_zero, zero_mul] using hric
  · rw [cov.scalarCurvature_sub_two_ricciTensor_eq_sum hcov x e i]
    refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk
      simp [cov.curvatureTensor_self]
    · have hgram : (Matrix.gram ℝ ![e j, e k]).det = 1 := by
        rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          e.orthonormal.1 j, e.orthonormal.1 k, e.orthonormal.2 hjk]
        norm_num
      have hli : LinearIndependent ℝ ![e j, e k] :=
        Matrix.det_gram_ne_zero_iff_linearIndependent.mp (by rw [hgram]; exact one_ne_zero)
      have hsec := hK (e j) (e k) hli
      rw [cov.sectionalCurvature_apply, hgram, div_one] at hsec
      exact hsec

/-- **Subspace projection lower bound for `R - 2 Ric(e i, e i)` in dimension `n ≥ 4`.**
For a two-nonnegative curvature operator at `x` with `4 ≤ finrank ℝ E`, projecting the curvature
endomorphism onto `J = span { e_j ∧ e_k | j < k, j ≠ i, k ≠ i }` yields
`0 ≤ cov.scalarCurvature x - 2 * cov.ricciTensor x (e i) (e i)` for every orthonormal basis `e`. -/
theorem scalarCurvature_sub_two_ricciTensor_nonneg_of_isTwoNonnegCurvatureOperatorAt
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) {x : M} (hn : 4 ≤ Module.finrank ℝ E)
    (h2 : cov.IsTwoNonnegCurvatureOperatorAt hcov ht x)
    (e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (i : Fin (Module.finrank ℝ E)) :
    0 ≤ cov.scalarCurvature x - 2 * cov.ricciTensor x (e i) (e i) := by
  classical
  let ι := {p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) //
    p.1 < p.2 ∧ p.1 ≠ i ∧ p.2 ≠ i}
  let v : ι → ⋀[ℝ]^2 (TangentSpace I x) :=
    fun p ↦ exteriorPower.ιMulti ℝ 2 ![e p.1.1, e p.1.2]
  have hv : Orthonormal ℝ v := orthonormal_ιMulti_pairs_lt e i
  let J : Submodule ℝ (⋀[ℝ]^2 (TangentSpace I x)) := Submodule.span ℝ (Set.range v)
  let bJ := spanOrthonormalBasis hv
  have hdimJ : Module.finrank ℝ J = Fintype.card ι := by
    rw [Module.finrank_eq_card_basis bJ.toBasis]
  have h2_le_J : 2 ≤ Module.finrank ℝ J := by
    rw [hdimJ]
    exact two_le_card_pairs_lt_of_four_le hn i
  let hR := cov.isSymmetric_curvatureEndomorphism hcov ht x
  have hproj_le := hR.sum_eigenvaluesAsc_le_trace_orthogonalProjection rfl J
  rw [hR.trace_starProjection_comp_eq_sum_inner J bJ] at hproj_le
  have hm2 : 2 ≤ Module.finrank ℝ (⋀[ℝ]^2 (TangentSpace I x)) := by
    rw [finrank_exteriorSquare_tangentSpace I x]
    exact two_le_choose_two_of_three_le (by omega)
  have h01 := (cov.isTwoNonnegCurvatureOperatorAt_iff_zero_le_add hcov ht x hm2).mp h2
  have hlhs_nonneg :
      0 ≤ ∑ l ∈ Finset.univ.filter
        (fun l : Fin (Module.finrank ℝ (⋀[ℝ]^2 (TangentSpace I x))) ↦
          (l : ℕ) < Module.finrank ℝ J), hR.eigenvaluesAsc rfl l :=
    sum_filter_lt_nonneg_of_monotone (hR.eigenvaluesAsc_monotone rfl) hm2 h2_le_J h01
  have hsum_nonneg :
      0 ≤ ∑ p : ι, ⟪cov.curvatureTensor x (e p.1.1) (e p.1.2) (e p.1.2), e p.1.1⟫_ℝ := by
    refine hlhs_nonneg.trans (hproj_le.trans (le_of_eq ?_))
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [coe_spanOrthonormalBasis hv p]
    exact cov.inner_curvatureEndomorphism_ιMulti hcov x ![e p.1.1, e p.1.2] ![e p.1.1, e p.1.2]
  -- Relate the unordered pair sum over `j < k` to the full double sum over `j, k ≠ i`.
  let K : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun j k ↦ ⟪cov.curvatureTensor x (e j) (e k) (e k), e j⟫_ℝ
  have hdouble :
      ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i, K j k =
        2 * ∑ p : ι, K p.1.1 p.1.2 := by
    let S := (Finset.univ.erase i) ×ˢ (Finset.univ.erase i)
    have hprod : ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i, K j k =
        ∑ p ∈ S, K p.1 p.2 :=
      (Finset.sum_product (Finset.univ.erase i) (Finset.univ.erase i) (fun p ↦ K p.1 p.2)).symm
    rw [hprod]
    let S_lt := S.filter (fun p ↦ p.1 < p.2)
    let S_gt := S.filter (fun p ↦ p.2 < p.1)
    let S_eq := S.filter (fun p ↦ p.1 = p.2)
    have hpart : S = S_lt ∪ (S_gt ∪ S_eq) := by
      ext p
      simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
        · exact Or.inl ⟨hp, hlt⟩
        · exact Or.inr (Or.inr ⟨hp, heq⟩)
        · exact Or.inr (Or.inl ⟨hp, hgt⟩)
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hd1 : Disjoint S_lt (S_gt ∪ S_eq) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [S_lt, S_gt, S_eq, Finset.mem_filter, Finset.mem_union] at h1 h2
      rcases h2 with ⟨_, hgt⟩ | ⟨_, heq⟩
      · exact lt_asymm h1.2 hgt
      · exact ne_of_lt h1.2 heq
    have hd2 : Disjoint S_gt S_eq := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [S_gt, S_eq, Finset.mem_filter] at h1 h2
      exact ne_of_gt h1.2 h2.2
    have hsum_eq : ∑ p ∈ S_eq, K p.1 p.2 = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      simp only [S_eq, Finset.mem_filter] at hp
      simp [K, hp.2, cov.curvatureTensor_self]
    have hsum_gt : ∑ p ∈ S_gt, K p.1 p.2 = ∑ p ∈ S_lt, K p.1 p.2 := by
      refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
      · intro p hp
        simp only [S_gt, S_lt, S, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p₁ _ p₂ _ h
        exact Prod.swap_injective h
      · intro q hq
        refine ⟨q.swap, ?_, Prod.swap_swap q⟩
        simp only [S_gt, S_lt, S, Finset.mem_filter, Finset.mem_product, Finset.mem_coe] at hq ⊢
        exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
      · intro p _
        exact cov.inner_curvatureTensor_symm hcov x (e p.1) (e p.2)
    have hsum_lt : ∑ p ∈ S_lt, K p.1 p.2 = ∑ p : ι, K p.1.1 p.1.2 := by
      refine (Finset.sum_nbij (fun p : ι ↦ p.1) ?_ ?_ ?_ ?_).symm
      · intro p _
        simp only [S_lt, S, Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
          Finset.mem_univ, and_true]
        exact ⟨⟨p.2.2.1, p.2.2.2⟩, p.2.1⟩
      · intro p₁ _ p₂ _ h
        exact Subtype.ext h
      · intro q hq
        simp only [S_lt, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
          Finset.mem_erase, Finset.mem_univ, and_true] at hq
        exact ⟨⟨q, hq.2, hq.1.1, hq.1.2⟩, Finset.mem_univ _, rfl⟩
      · intro p _
        rfl
    rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, hsum_eq, add_zero, hsum_gt, hsum_lt]
    ring
  rw [cov.scalarCurvature_sub_two_ricciTensor_eq_sum hcov x e i, hdouble]
  linarith

/-- **Lott's scalar–Ricci quadratic inequality.** At any point `x : M` where either `dim M = 3` and
every `2`-plane has nonnegative sectional curvature, or `dim M ≥ 4` and the curvature operator is
two-nonnegative, we have
`0 ≤ cov.scalarCurvature x ^ 2 - 2 * hilbertSchmidtNormSq (cov.ricciTensor x)`. -/
theorem lott_scalar_sq_sub_two_ricci_normSq_nonneg
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) {x : M}
    (h : (Module.finrank ℝ E = 3 ∧
          ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
            0 ≤ cov.sectionalCurvature hcov x u v) ∨
        (4 ≤ Module.finrank ℝ E ∧ cov.IsTwoNonnegCurvatureOperatorAt hcov ht x)) :
    0 ≤ cov.scalarCurvature x ^ 2 - 2 * hilbertSchmidtNormSq (cov.ricciTensor x) := by
  rcases h with ⟨-, hK⟩ | ⟨hn4, h2⟩
  · exact cov.scalarCurvature_sq_sub_two_ricci_normSq_nonneg_of_sectionalCurvature_nonneg hcov ht hK
  · obtain ⟨e, hdiag⟩ := cov.exists_orthonormalBasis_diagonalizing_ricciTensor hcov ht x
    rw [cov.scalarCurvature_sq_sub_two_ricci_normSq_eq_sum x e hdiag]
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ ?_
    · exact cov.ricciTensor_nonneg_of_isTwoNonnegCurvatureOperatorAt hcov ht h2 (e i)
    · exact cov.scalarCurvature_sub_two_ricciTensor_nonneg_of_isTwoNonnegCurvatureOperatorAt
        hcov ht hn4 h2 e i

end QuadraticBounds

end CovariantDerivative

/-! ### 5. Concrete `[Nontrivial]` witnesses and sharpness counterexamples -/

namespace TauCeti

section ManifoldWitnesses

/-- The flat Levi-Civita connection on any finite-dimensional real inner product space has a
two-nonnegative curvature operator globally. -/
theorem isTwoNonnegCurvatureOperator_model_space {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] :
    (CovariantDerivative.leviCivitaConnection
        (modelWithCornersSelf ℝ F) F).IsTwoNonnegCurvatureOperator
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (modelWithCornersSelf ℝ F))
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (modelWithCornersSelf ℝ F)) := by
  intro x
  refine CovariantDerivative.isTwoNonnegCurvatureOperatorAt_of_nonneg_curvatureEndomorphism
    _ _ _ x fun a ↦ ?_
  have hcurv0 :
      (CovariantDerivative.leviCivitaConnection (modelWithCornersSelf ℝ F) F).curvatureEndomorphism
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection (modelWithCornersSelf ℝ F))
        x = 0 := by
    rw [CovariantDerivative.curvatureEndomorphism_eq_iff]
    intro u v
    simp [TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space]
  rw [hcurv0, LinearMap.zero_apply, inner_zero_left]

/-- Concrete flat `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 4)`: the curvature operator is
globally two-nonnegative and `R² - 2|Ric|² = 0` at every point. -/
theorem witness_euclideanSpace_finFour :
    Nontrivial (EuclideanSpace ℝ (Fin 4)) ∧
    (CovariantDerivative.leviCivitaConnection
        (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4)))
        (EuclideanSpace ℝ (Fin 4))).IsTwoNonnegCurvatureOperator
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection
        (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))))
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero
        (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4)))) ∧
    ∀ x : EuclideanSpace ℝ (Fin 4),
      (CovariantDerivative.leviCivitaConnection
        (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4)))
        (EuclideanSpace ℝ (Fin 4))).scalarCurvature x ^ 2 -
      2 * hilbertSchmidtNormSq ((CovariantDerivative.leviCivitaConnection
        (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4)))
        (EuclideanSpace ℝ (Fin 4))).ricciTensor x) = 0 := by
  refine ⟨inferInstance, isTwoNonnegCurvatureOperator_model_space, fun x ↦ ?_⟩
  rw [TauCeti.Manifold.scalarCurvature_leviCivitaConnection_model_space,
    TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space, hilbertSchmidtNormSq_zero]
  norm_num

section SphereWitness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (Module.finrank ℝ E = n + 1)]

local notation "∇S" => CovariantDerivative.leviCivitaConnection (𝓡 n) (sphere (0 : E) 1)

/-- The round unit `n`-sphere has a globally two-nonnegative curvature operator. -/
theorem isTwoNonnegCurvatureOperator_sphere :
    ∇S.IsTwoNonnegCurvatureOperator
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 n))
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (𝓡 n)) := by
  intro p
  exact ∇S.isTwoNonnegCurvatureOperatorAt_of_hasSectionalCurvatureAt
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 n))
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (𝓡 n))
    (hasConstantSectionalCurvature_sphere.hasSectionalCurvatureAt p) zero_le_one

/-- On the round unit `n`-sphere, `R² - 2|Ric|² = n (n - 1)² (n - 2)` at every point. -/
theorem scalarCurvature_sq_sub_two_ricci_normSq_sphere (p : sphere (0 : E) 1) :
    ∇S.scalarCurvature p ^ 2 - 2 * hilbertSchmidtNormSq (∇S.ricciTensor p) =
      (n : ℝ) * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2) := by
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 n) p) = n := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  have hric_eq : ∇S.ricciTensor p = ((n : ℝ) - 1) • innerₗ (TangentSpace (𝓡 n) p) := by
    ext u v
    rw [ricciTensor_sphere, LinearMap.smul_apply, LinearMap.smul_apply, innerₗ_apply_apply,
      smul_eq_mul]
  rw [scalarCurvature_sphere, hric_eq, hilbertSchmidtNormSq_smul, hilbertSchmidtNormSq_innerₗ, hdim]
  ring

end SphereWitness

/-- Concrete positively curved `[Nontrivial]` witness on the round unit `4`-sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1`: it is nontrivial, has a globally two-nonnegative
curvature operator, and satisfies `R² - 2|Ric|² = 72 > 0` at every point. -/
theorem witness_sphere_four :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    Nontrivial (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) ∧
    (CovariantDerivative.leviCivitaConnection (𝓡 4)
        (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)).IsTwoNonnegCurvatureOperator
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 4))
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (𝓡 4)) ∧
    ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1,
      (CovariantDerivative.leviCivitaConnection (𝓡 4)
        (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)).scalarCurvature p ^ 2 -
      2 * hilbertSchmidtNormSq ((CovariantDerivative.leviCivitaConnection (𝓡 4)
        (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)).ricciTensor p) = 72 ∧
      0 < (CovariantDerivative.leviCivitaConnection (𝓡 4)
        (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)).scalarCurvature p ^ 2 -
      2 * hilbertSchmidtNormSq ((CovariantDerivative.leviCivitaConnection (𝓡 4)
        (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)).ricciTensor p) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine ⟨nontrivial_sphere_of_one_le (E := EuclideanSpace ℝ (Fin 5)) (n := 4) (by omega),
    isTwoNonnegCurvatureOperator_sphere (E := EuclideanSpace ℝ (Fin 5)) (n := 4), fun p ↦ ?_⟩
  have hval :
      (CovariantDerivative.leviCivitaConnection (𝓡 4)
        (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)).scalarCurvature p ^ 2 -
      2 * hilbertSchmidtNormSq ((CovariantDerivative.leviCivitaConnection (𝓡 4)
        (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)).ricciTensor p) = 72 := by
    rw [scalarCurvature_sq_sub_two_ricci_normSq_sphere (E := EuclideanSpace ℝ (Fin 5)) (n := 4) p]
    norm_num
  exact ⟨hval, by linarith⟩

/-- Thurston's `3`-dimensional Heisenberg manifold `TauCeti.Nil` does not have a two-nonnegative
curvature operator at any point (its scalar curvature is `-1 / 2 < 0`). -/
theorem not_isTwoNonnegCurvatureOperatorAt_nil (p : Nil) :
    ¬ (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) Nil).IsTwoNonnegCurvatureOperatorAt
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ))
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, ℝ × ℝ × ℝ)) p := by
  intro h2
  have hsc := CovariantDerivative.scalarCurvature_nonneg_of_isTwoNonnegCurvatureOperatorAt
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) Nil)
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ))
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, ℝ × ℝ × ℝ)) h2
  rw [Nil.scalarCurvature_eq p] at hsc
  norm_num at hsc

/-- Thurston's `3`-dimensional Heisenberg manifold `TauCeti.Nil` does not have a globally
two-nonnegative curvature operator. -/
theorem not_isTwoNonnegCurvatureOperator_nil :
    ¬ (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) Nil).IsTwoNonnegCurvatureOperator
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ))
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, ℝ × ℝ × ℝ)) :=
  fun h ↦ not_isTwoNonnegCurvatureOperatorAt_nil (1 : Nil) (h (1 : Nil))

end ManifoldWitnesses

section AlgebraicSharpnessWitnesses

private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

private lemma finrank_exteriorSquare_vec3 :
    Module.finrank ℝ (⋀[ℝ]^2 Vec3) = 3 := by
  rw [exteriorPower.finrank_eq, finrank_euclideanSpace_fin]
  decide

private noncomputable def wedgeLeft3 (w : Vec3) : Vec3 →ₗ[ℝ] ⋀[ℝ]^2 Vec3 where
  toFun u := exteriorPower.ιMulti ℝ 2 ![w, u]
  map_add' u₁ u₂ := by
    have h1 : ![w, u₁ + u₂] = Function.update ![w, u₁] 1 (u₁ + u₂) := by
      ext i; fin_cases i <;> rfl
    have h2 : ![w, u₁] = Function.update ![w, u₁] 1 u₁ := by
      ext i; fin_cases i <;> rfl
    have h3 : ![w, u₂] = Function.update ![w, u₁] 1 u₂ := by
      ext i; fin_cases i <;> rfl
    rw [h1, AlternatingMap.map_update_add, ← h2, ← h3]
  map_smul' c u := by
    have h1 : ![w, c • u] = Function.update ![w, u] 1 (c • u) := by
      ext i; fin_cases i <;> rfl
    have h2 : ![w, u] = Function.update ![w, u] 1 u := by
      ext i; fin_cases i <;> rfl
    rw [h1, AlternatingMap.map_update_smul, ← h2, RingHom.id_apply]

private noncomputable def ext3Vec : Fin 3 → ⋀[ℝ]^2 Vec3
  | 0 => exteriorPower.ιMulti ℝ 2
      ![EuclideanSpace.basisFun (Fin 3) ℝ 0, EuclideanSpace.basisFun (Fin 3) ℝ 1]
  | 1 => exteriorPower.ιMulti ℝ 2
      ![EuclideanSpace.basisFun (Fin 3) ℝ 0, EuclideanSpace.basisFun (Fin 3) ℝ 2]
  | 2 => exteriorPower.ιMulti ℝ 2
      ![EuclideanSpace.basisFun (Fin 3) ℝ 1, EuclideanSpace.basisFun (Fin 3) ℝ 2]

private lemma orthonormal_ext3Vec : Orthonormal ℝ ext3Vec := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [ext3Vec, exteriorPower.inner_ιMulti_ιMulti, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal] <;>
    norm_num

private noncomputable def ext3Basis : OrthonormalBasis (Fin 3) ℝ (⋀[ℝ]^2 Vec3) :=
  (basisOfLinearIndependentOfCardEqFinrank orthonormal_ext3Vec.linearIndependent
    (by rw [finrank_exteriorSquare_vec3, Fintype.card_fin])).toOrthonormalBasis
      (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using orthonormal_ext3Vec)

private lemma ext3Basis_apply (i : Fin 3) : ext3Basis i = ext3Vec i := by
  simp [ext3Basis, coe_basisOfLinearIndependentOfCardEqFinrank]

private noncomputable def diagExt3 (d : Fin 3 → ℝ) : Module.End ℝ (⋀[ℝ]^2 Vec3) :=
  ext3Basis.toBasis.constr ℝ (fun i ↦ d i • ext3Basis i)

private lemma diagExt3_apply (d : Fin 3 → ℝ) (i : Fin 3) :
    diagExt3 d (ext3Basis i) = d i • ext3Basis i := by
  simp [diagExt3]

private lemma diagExt3_isSymmetric (d : Fin 3 → ℝ) : (diagExt3 d).IsSymmetric := by
  intro x y
  have hx : x = ∑ i, ⟪ext3Basis i, x⟫_ℝ • ext3Basis i := by
    simpa only [OrthonormalBasis.repr_apply_apply] using (ext3Basis.sum_repr' x).symm
  have hy : y = ∑ j, ⟪ext3Basis j, y⟫_ℝ • ext3Basis j := by
    simpa only [OrthonormalBasis.repr_apply_apply] using (ext3Basis.sum_repr' y).symm
  nth_rw 1 [hx, hy]
  nth_rw 2 [hx, hy]
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [diagExt3_apply, diagExt3_apply, real_inner_smul_left, real_inner_smul_right,
    orthonormal_iff_ite.mp ext3Basis.orthonormal j i]
  split_ifs with hij
  · subst hij; ring
  · ring

private lemma diagExt3_eigenvaluesAsc {d : Fin 3 → ℝ} (hd : Monotone d) :
    (diagExt3_isSymmetric d).eigenvaluesAsc finrank_exteriorSquare_vec3 = d := by
  have hanti : Antitone (fun j : Fin 3 ↦ d j.rev) :=
    fun _ _ hij ↦ hd (Fin.rev_le_rev.mpr hij)
  have heig : ∀ j : Fin 3,
      diagExt3 d (ext3Basis.reindex Fin.revPerm j) =
        d j.rev • (ext3Basis.reindex Fin.revPerm j) := by
    intro j
    rw [OrthonormalBasis.reindex_apply]
    exact diagExt3_apply d j.rev
  have hrev :=
    (diagExt3_isSymmetric d).eigenvalues_eq_of_eigenbasis finrank_exteriorSquare_vec3
      (ext3Basis.reindex Fin.revPerm) hanti heig
  ext i
  rw [LinearMap.IsSymmetric.eigenvaluesAsc_def, hrev]
  dsimp only
  rw [Fin.rev_rev]

private lemma wedgeLeft3_self (v : Vec3) : wedgeLeft3 v v = 0 :=
  AlternatingMap.map_eq_zero_of_eq (exteriorPower.ιMulti ℝ 2) ![v, v]
    (by simp) (by decide : (0 : Fin 2) ≠ 1)

private lemma wedgeLeft3_swap (u v : Vec3) :
    wedgeLeft3 v u = -(wedgeLeft3 u v) := by
  have hswap : ![v, u] = ![u, v] ∘ Equiv.swap (0 : Fin 2) 1 := by
    ext i; fin_cases i <;> rfl
  change exteriorPower.ιMulti ℝ 2 ![v, u] = -exteriorPower.ιMulti ℝ 2 ![u, v]
  rw [hswap]
  exact AlternatingMap.map_swap (exteriorPower.ιMulti ℝ 2) ![u, v] (by decide)

private noncomputable def algRicci3 (S : Module.End ℝ (⋀[ℝ]^2 Vec3)) :
    LinearMap.BilinForm ℝ Vec3 :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ ∑ k : Fin 3,
      ⟪S (wedgeLeft3 (EuclideanSpace.basisFun (Fin 3) ℝ k) u),
        wedgeLeft3 (EuclideanSpace.basisFun (Fin 3) ℝ k) v⟫_ℝ)
    (fun u₁ u₂ v ↦ by simp [map_add, inner_add_left, Finset.sum_add_distrib])
    (fun c u v ↦ by simp [map_smul, real_inner_smul_left, ← Finset.mul_sum])
    (fun u v₁ v₂ ↦ by simp [map_add, inner_add_right, Finset.sum_add_distrib])
    (fun c u v ↦ by simp [map_smul, real_inner_smul_right, ← Finset.mul_sum])

/-- **Dimension-`3` sharpness counterexample for Lott's inequality.** On `⋀[ℝ]^2 ℝ³`, the symmetric
operator `S` with eigenvalues `(-1, 1, 1)` is two-nonnegative (`λ₀ + λ₁ = -1 + 1 = 0 ≥ 0`), yet
its Ricci contraction `ric` is diagonal with entries `(0, 0, 2)`, scalar trace `R = 2`, squared
Hilbert–Schmidt norm `|ric|² = 4`, and `R² - 2|ric|² = -4 < 0`. This proves that the dimension
threshold `n ≥ 4` in `lott_scalar_sq_sub_two_ricci_normSq_nonneg` is sharp for two-nonnegativity. -/
theorem witness_sharpness_dimThree_twoNonneg_scalar_sq_sub_two_ricci_neg :
    ∃ (S : Module.End ℝ (⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 3)))) (hS : S.IsSymmetric)
      (ric : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 3))),
      (∀ u v, ric u v = ∑ k : Fin 3,
        ⟪S (exteriorPower.ιMulti ℝ 2 ![EuclideanSpace.basisFun (Fin 3) ℝ k, u]),
          exteriorPower.ιMulti ℝ 2 ![EuclideanSpace.basisFun (Fin 3) ℝ k, v]⟫_ℝ) ∧
      (∀ hfin : Module.finrank ℝ (⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 3))) = 3,
        hS.eigenvaluesAsc hfin = ![-1, 1, 1] ∧
        ∑ l ∈ Finset.univ.filter (fun l : Fin 3 ↦ (l : ℕ) < min 2 3),
            hS.eigenvaluesAsc hfin l = 0) ∧
      ric (EuclideanSpace.basisFun (Fin 3) ℝ 0) (EuclideanSpace.basisFun (Fin 3) ℝ 0) = 0 ∧
      ric (EuclideanSpace.basisFun (Fin 3) ℝ 1) (EuclideanSpace.basisFun (Fin 3) ℝ 1) = 0 ∧
      ric (EuclideanSpace.basisFun (Fin 3) ℝ 2) (EuclideanSpace.basisFun (Fin 3) ℝ 2) = 2 ∧
      TauCeti.bilinFormTrace ric = 2 ∧
      ric.hilbertSchmidtNormSq = 4 ∧
      (TauCeti.bilinFormTrace ric) ^ 2 - 2 * ric.hilbertSchmidtNormSq = -4 := by
  let d : Fin 3 → ℝ := ![-1, 1, 1]
  have hd : Monotone d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [d]
  let S := diagExt3 d
  have hS := diagExt3_isSymmetric d
  have heig : hS.eigenvaluesAsc finrank_exteriorSquare_vec3 = d := diagExt3_eigenvaluesAsc hd
  let ric := algRicci3 S
  have h01 : wedgeLeft3 (EuclideanSpace.basisFun (Fin 3) ℝ 0)
      (EuclideanSpace.basisFun (Fin 3) ℝ 1) = ext3Basis 0 := (ext3Basis_apply 0).symm
  have h02 : wedgeLeft3 (EuclideanSpace.basisFun (Fin 3) ℝ 0)
      (EuclideanSpace.basisFun (Fin 3) ℝ 2) = ext3Basis 1 := (ext3Basis_apply 1).symm
  have h12 : wedgeLeft3 (EuclideanSpace.basisFun (Fin 3) ℝ 1)
      (EuclideanSpace.basisFun (Fin 3) ℝ 2) = ext3Basis 2 := (ext3Basis_apply 2).symm
  have h10 : wedgeLeft3 (EuclideanSpace.basisFun (Fin 3) ℝ 1)
      (EuclideanSpace.basisFun (Fin 3) ℝ 0) = -ext3Basis 0 := by rw [wedgeLeft3_swap, h01]
  have h20 : wedgeLeft3 (EuclideanSpace.basisFun (Fin 3) ℝ 2)
      (EuclideanSpace.basisFun (Fin 3) ℝ 0) = -ext3Basis 1 := by rw [wedgeLeft3_swap, h02]
  have h21 : wedgeLeft3 (EuclideanSpace.basisFun (Fin 3) ℝ 2)
      (EuclideanSpace.basisFun (Fin 3) ℝ 1) = -ext3Basis 2 := by rw [wedgeLeft3_swap, h12]
  have hdiag_S : ∀ i j : Fin 3, ⟪S (ext3Basis i), ext3Basis j⟫_ℝ = if i = j then d i else 0 := by
    intro i j
    rw [diagExt3_apply, real_inner_smul_left, orthonormal_iff_ite.mp ext3Basis.orthonormal i j]
    split_ifs <;> ring
  have hric_ij : ∀ i j : Fin 3,
      ric (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      if i = j then (![0, 0, 2] : Fin 3 → ℝ) i else 0 := by
    intro i j
    simp only [ric, algRicci3, LinearMap.mk₂_apply, Fin.sum_univ_three]
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
      simp only [wedgeLeft3_self, h01, h02, h12, h10, h20, h21, map_zero, map_neg,
        inner_zero_left, inner_zero_right, inner_neg_left, inner_neg_right, neg_neg, hdiag_S]
      norm_num [d]
  have htr : TauCeti.bilinFormTrace ric = 2 := by
    rw [TauCeti.bilinFormTrace_eq_sum ric (EuclideanSpace.basisFun (Fin 3) ℝ), Fin.sum_univ_three]
    simp only [hric_ij]
    norm_num
  have hhs : ric.hilbertSchmidtNormSq = 4 := by
    rw [hilbertSchmidtNormSq_eq_sum ric (EuclideanSpace.basisFun (Fin 3) ℝ), Fin.sum_univ_three,
      Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [hric_ij]
    norm_num
  have hsum2 :
      ∑ l ∈ Finset.univ.filter (fun l : Fin 3 ↦ (l : ℕ) < min 2 3),
          hS.eigenvaluesAsc finrank_exteriorSquare_vec3 l = 0 := by
    rw [heig, Finset.sum_filter, Fin.sum_univ_three]
    norm_num [d]
  refine ⟨S, hS, ric, fun _ _ ↦ rfl, fun _ ↦ ⟨heig, hsum2⟩, ?_, ?_, ?_, htr, hhs, ?_⟩
  · rw [hric_ij 0 0]; norm_num
  · rw [hric_ij 1 1]; norm_num
  · rw [hric_ij 2 2]; norm_num
  · rw [htr, hhs]; norm_num

/-- **Algebraic non-two-nonnegative witness.** On `⋀[ℝ]^2 ℝ³`, the symmetric operator with
eigenvalues `(-2, 1, 1)` fails two-nonnegativity since `λ₀ + λ₁ = -1 < 0`. -/
theorem witness_not_twoNonneg_exteriorSquare_finThree :
    ∃ (S : Module.End ℝ (⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 3)))) (hS : S.IsSymmetric),
      ∀ hfin : Module.finrank ℝ (⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 3))) = 3,
        hS.eigenvaluesAsc hfin = ![-2, 1, 1] ∧
        ∑ l ∈ Finset.univ.filter (fun l : Fin 3 ↦ (l : ℕ) < min 2 3),
            hS.eigenvaluesAsc hfin l = -1 ∧
        ¬ (0 ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin 3 ↦ (l : ℕ) < min 2 3),
            hS.eigenvaluesAsc hfin l) := by
  let d : Fin 3 → ℝ := ![-2, 1, 1]
  have hd : Monotone d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [d] <;> norm_num
  let S := diagExt3 d
  have hS := diagExt3_isSymmetric d
  have heig : hS.eigenvaluesAsc finrank_exteriorSquare_vec3 = d := diagExt3_eigenvaluesAsc hd
  have hsum2 :
      ∑ l ∈ Finset.univ.filter (fun l : Fin 3 ↦ (l : ℕ) < min 2 3),
          hS.eigenvaluesAsc finrank_exteriorSquare_vec3 l = -1 := by
    rw [heig, Finset.sum_filter, Fin.sum_univ_three]
    norm_num [d]
  exact ⟨S, hS, fun _ ↦ ⟨heig, hsum2, by rw [hsum2]; norm_num⟩⟩

end AlgebraicSharpnessWitnesses

end TauCeti
