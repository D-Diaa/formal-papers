/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Nonconvex.IndefiniteQuadratic.DynamicalSystem
public import TauCeti.Analysis.Convex.Polyhedron.Basic
import PaperLib.Optimization.Convex.PolyhedralErrorBound
import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Polyhedral R-Linear Convergence of Explicit and Implicit DCA

This module proves the global $R$-linear convergence theorems (`Optimization.ConvergesRLinearlyTo`)
for explicit DCA (Tuan 2015, Theorem 2.1) and implicit DCA (Cuong, Lim, and Yen 2024,
Theorem 3.3) on nonempty convex polyhedra under standard Lean axioms, via:
- sufficient decrease of `Optimization.quadProgObjective`,
- active-constraint Farkas KKT multiplier representation on polyhedra,
- finiteness of KKT objective values over all active-set KKT faces,
- Fourier–Motzkin dual separation of empty KKT faces after finitely many steps,
- Hoffman's global linear inequality error bound on nonempty KKT faces, and
- geometric energy decay and `Optimization.ConvergesRLinearlyTo` convergence of `x^k`.

## Main results

- `PaperLib.Optimization.tuan_dca_explicit_polyhedral_rLinear`: global $R$-linear convergence
  (`Optimization.ConvergesRLinearlyTo`) of `PaperLib.Optimization.explicitDCASeq Q q C ρ x0` to a
  KKT point when `C` is a nonempty convex polyhedron, `hQ.maxEigenvalue < ρ`, `0 < ρ`, and
  `Optimization.quadProgObjective Q q` has a global minimizer on `C`.
- `PaperLib.Optimization.cuong_lim_yen_dca_implicit_polyhedral_rLinear`: global $R$-linear
  convergence (`Optimization.ConvergesRLinearlyTo`) of
  `PaperLib.Optimization.implicitDCASeq Q q C ρ x0` to a KKT point when `C` is a nonempty convex
  polyhedron, `-hQ.minEigenvalue < ρ`, `0 < ρ`, and `Optimization.quadProgObjective Q q` has a
  global minimizer on `C`.

## References

- Hoai An Le Thi and Tao Pham Dinh, *Solving a Class of Linearly Constrained Indefinite
  Quadratic Problems by D.C. Algorithms*, Journal of Global Optimization, 1997,
  DOI `10.1023/a:1008288411710`.
- Hoai An Le Thi and Tao Pham Dinh, *The DC (Difference of Convex Functions) Programming and
  DCA Revisited with DC Models of Real World Nonconvex Optimization Problems*, Annals of
  Operations Research, 2005, DOI `10.1007/s10479-004-5022-1`.
- Hoang Ngoc Tuan and Nguyen Dong Yen, *Convergence of Pham Dinh–Le Thi's algorithm for the
  trust-region subproblem*, Journal of Global Optimization, 2013,
  DOI `10.1007/s10898-011-9820-0`.
- Hoang Ngoc Tuan, *Linear convergence of a type of DCA sequences in nonconvex quadratic
  programming*, Journal of Mathematical Analysis and Applications 423 (2015), 1311–1319.
- T. H. Cuong, Y. Lim, and N. D. Yen, *On a solution method in indefinite quadratic programming
  under linear constraints*, Optimization 73 (2024), 1087–1112.
-/

public section

open Filter Matrix Metric Set Topology
open scoped InnerProductSpace Matrix NNReal
open Optimization

namespace PaperLib.Optimization

section PolyhedralDCAShared

private lemma quadProgObjective_const_on_kkt_face {n m : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (q : EuclideanSpace ℝ (Fin n)) (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (I : Finset (Fin m))
    {y₁ y₂ : EuclideanSpace ℝ (Fin n)}
    (hy₁_eq : ∀ i ∈ I, ⟪a i, y₁⟫_ℝ = b i) (hy₂_eq : ∀ i ∈ I, ⟪a i, y₂⟫_ℝ = b i)
    {μ₁ : Fin m → ℝ} (hμ₁_zero : ∀ i, i ∉ I → μ₁ i = 0)
    (hkkt₁ : Matrix.toEuclideanLin Q y₁ + q + ∑ i : Fin m, μ₁ i • a i = 0) :
    quadProgObjective Q q y₂ - quadProgObjective Q q y₁ =
      (1 / 2 : ℝ) * ⟪Matrix.toEuclideanLin Q (y₂ - y₁), y₂ - y₁⟫_ℝ := by
  have hsub := quadProgObjective_sub_eq (Matrix.isHermitian_iff_isSymm.mp hQ) q y₁ y₂
  have hcomm := real_inner_comm (y₂ - y₁) (Matrix.toEuclideanLin Q (y₂ - y₁))
  have hgrad : Matrix.toEuclideanLin Q y₁ + q = -∑ i : Fin m, μ₁ i • a i :=
    eq_neg_of_add_eq_zero_left hkkt₁
  have hlin : ⟪Matrix.toEuclideanLin Q y₁ + q, y₂ - y₁⟫_ℝ = 0 := by
    rw [hgrad, inner_neg_left, sum_inner]
    have hzero : ∑ i : Fin m, ⟪μ₁ i • a i, y₂ - y₁⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i ∈ I
      · rw [real_inner_smul_left, inner_sub_right, hy₂_eq i hi, hy₁_eq i hi, sub_self, mul_zero]
      · rw [hμ₁_zero i hi, zero_smul, inner_zero_left]
    rw [hzero, neg_zero]
  linarith

private lemma quadProgObjective_eq_of_mem_same_kkt_face {n m : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (q : EuclideanSpace ℝ (Fin n)) (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (I : Finset (Fin m))
    {y₁ y₂ : EuclideanSpace ℝ (Fin n)}
    (hy₁_eq : ∀ i ∈ I, ⟪a i, y₁⟫_ℝ = b i) (hy₂_eq : ∀ i ∈ I, ⟪a i, y₂⟫_ℝ = b i)
    {μ₁ μ₂ : Fin m → ℝ}
    (hμ₁_zero : ∀ i, i ∉ I → μ₁ i = 0) (hμ₂_zero : ∀ i, i ∉ I → μ₂ i = 0)
    (hkkt₁ : Matrix.toEuclideanLin Q y₁ + q + ∑ i : Fin m, μ₁ i • a i = 0)
    (hkkt₂ : Matrix.toEuclideanLin Q y₂ + q + ∑ i : Fin m, μ₂ i • a i = 0) :
    quadProgObjective Q q y₁ = quadProgObjective Q q y₂ := by
  have h1 := quadProgObjective_const_on_kkt_face hQ q a b I hy₁_eq hy₂_eq hμ₁_zero hkkt₁
  have h2 := quadProgObjective_const_on_kkt_face hQ q a b I hy₂_eq hy₁_eq hμ₂_zero hkkt₂
  have hsym : ⟪Matrix.toEuclideanLin Q (y₂ - y₁), y₂ - y₁⟫_ℝ =
      ⟪Matrix.toEuclideanLin Q (y₁ - y₂), y₁ - y₂⟫_ℝ := by
    have hneg : y₁ - y₂ = -(y₂ - y₁) := by abel
    rw [hneg, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  linarith

private lemma kkt_of_active_multipliers {n m : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (q : EuclideanSpace ℝ (Fin n))
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) (I : Finset (Fin m))
    {y : EuclideanSpace ℝ (Fin n)} (hy : ∀ i, ⟪a i, y⟫_ℝ ≤ b i)
    (hy_eq : ∀ i ∈ I, ⟪a i, y⟫_ℝ = b i)
    {μ : Fin m → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_zero : ∀ i, i ∉ I → μ i = 0)
    (hkkt : Matrix.toEuclideanLin Q y + q + ∑ i : Fin m, μ i • a i = 0) :
    isKKTPoint Q q {x | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} y := by
  refine ⟨hy, fun z hz ↦ ?_⟩
  have hgrad : Matrix.toEuclideanLin Q y + q = -∑ i : Fin m, μ i • a i :=
    eq_neg_of_add_eq_zero_left hkkt
  rw [hgrad, inner_neg_left, sum_inner, neg_nonneg]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  by_cases hi : i ∈ I
  · rw [real_inner_smul_left, inner_sub_right, hy_eq i hi]
    exact mul_nonpos_of_nonneg_of_nonpos (hμ_nn i) (sub_nonpos.mpr (hz i))
  · rw [hμ_zero i hi, zero_smul, inner_zero_left]

private lemma implicitDCAStep_sufficient_decrease {n : ℕ} [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (q : EuclideanSpace ℝ (Fin n)) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {ρ : ℝ} (hρ_eig : -hQ.minEigenvalue < ρ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) :
    let y : EuclideanSpace ℝ (Fin n) := implicitDCAStep Q q C ρ x
    quadProgObjective Q q y + (ρ / 2 : ℝ) * ‖y - x‖ ^ 2 ≤ quadProgObjective Q q x := by
  intro y
  have hρ_sym : -(Matrix.isHermitian_symPart Q).minEigenvalue < ρ := by
    have hsym := symPart_eq_self_of_isHermitian hQ
    have heig : (Matrix.isHermitian_symPart Q).minEigenvalue = hQ.minEigenvalue :=
      Matrix.IsHermitian.minEigenvalue_congr hsym (Matrix.isHermitian_symPart Q) hQ
    linarith
  have hmin := (implicitDCAStep_mem_and_isMinOn Q q hne hclosed hconv hρ_sym x).2 hx
  simpa [auxQuadObj_apply] using hmin

private def kktFacePred {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (I : Finset (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (μ : Fin m → ℝ) : Prop :=
  (∀ i, ⟪a i, y⟫_ℝ ≤ b i) ∧ (∀ i ∈ I, ⟪a i, y⟫_ℝ = b i) ∧
  (∀ i, 0 ≤ μ i) ∧ (∀ i, i ∉ I → μ i = 0) ∧
  Matrix.toEuclideanLin Q y + q + ∑ i : Fin m, μ i • a i = 0

private lemma hoffman_and_empty_gap_on_kkt_face {n m : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (I : Finset (Fin m)) :
    (∃ c > 0, ∀ (z : EuclideanSpace ℝ (Fin n)) (ν : Fin m → ℝ),
      (∀ i, ⟪a i, z⟫_ℝ ≤ b i) → (∀ i ∈ I, ⟪a i, z⟫_ℝ = b i) →
      (∀ i, 0 ≤ ν i) → (∀ i, i ∉ I → ν i = 0) →
      (∃ y μ, kktFacePred Q q a b I y μ) →
      ∃ y μ, kktFacePred Q q a b I y μ ∧
        ‖z - y‖ ≤ c * ‖Matrix.toEuclideanLin Q z + q + ∑ i : Fin m, ν i • a i‖) ∧
    (¬ (∃ y μ, kktFacePred Q q a b I y μ) →
      ∃ δ > 0, ∀ (z : EuclideanSpace ℝ (Fin n)) (ν : Fin m → ℝ),
        (∀ i, ⟪a i, z⟫_ℝ ≤ b i) → (∀ i ∈ I, ⟪a i, z⟫_ℝ = b i) →
        (∀ i, 0 ≤ ν i) → (∀ i, i ∉ I → ν i = 0) →
        δ ≤ ‖Matrix.toEuclideanLin Q z + q + ∑ i : Fin m, ν i • a i‖) := by
  classical
  let H := WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
  let vecA : Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin n ⊕ Fin n → H :=
    Sum.elim
      (fun i ↦ WithLp.toLp 2 (a i, 0))
      (Sum.elim
        (fun i ↦ WithLp.toLp 2 (if i ∈ I then -a i else 0, 0))
        (Sum.elim
          (fun i ↦ WithLp.toLp 2 (0, -EuclideanSpace.single i 1))
          (Sum.elim
            (fun i ↦ WithLp.toLp 2 (0, if i ∈ I then 0 else EuclideanSpace.single i 1))
            (Sum.elim
              (fun j ↦ WithLp.toLp 2
                (WithLp.toLp 2 (fun l ↦ Q j l),
                 WithLp.toLp 2 (fun i ↦ if i ∈ I then a i j else 0)))
              (fun j ↦ WithLp.toLp 2
                (-WithLp.toLp 2 (fun l ↦ Q j l),
                 -WithLp.toLp 2 (fun i ↦ if i ∈ I then a i j else 0)))))))
  let rhsB : Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin n ⊕ Fin n → ℝ :=
    Sum.elim
      b
      (Sum.elim
        (fun i ↦ if i ∈ I then -b i else 0)
        (Sum.elim
          (fun _ ↦ 0)
          (Sum.elim
            (fun _ ↦ 0)
            (Sum.elim
              (fun j ↦ -q j)
              (fun j ↦ q j)))))
  have hinner_single : ∀ (p : H) (idx : Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin n ⊕ Fin n),
      ⟪vecA idx, p⟫_ℝ =
        let y : EuclideanSpace ℝ (Fin n) := (WithLp.ofLp p).1
        let μ : EuclideanSpace ℝ (Fin m) := (WithLp.ofLp p).2
        match idx with
        | .inl i => ⟪a i, y⟫_ℝ
        | .inr (.inl i) => if i ∈ I then -⟪a i, y⟫_ℝ else 0
        | .inr (.inr (.inl i)) => -μ i
        | .inr (.inr (.inr (.inl i))) => if i ∈ I then 0 else μ i
        | .inr (.inr (.inr (.inr (.inl j)))) =>
            (Matrix.toEuclideanLin Q y + ∑ i : Fin m, (if i ∈ I then μ i else 0) • a i) j
        | .inr (.inr (.inr (.inr (.inr j)))) =>
            -(Matrix.toEuclideanLin Q y + ∑ i : Fin m, (if i ∈ I then μ i else 0) • a i) j := by
    intro p idx
    dsimp only
    have hmu : ∀ (μ : EuclideanSpace ℝ (Fin m)) (i : Fin m),
        ⟪EuclideanSpace.single i (1 : ℝ), μ⟫_ℝ = μ i := by
      intro μ i
      rw [PiLp.inner_apply, Finset.sum_eq_single i]
      · simp [EuclideanSpace.single]
      · intro k _ hki
        simp [EuclideanSpace.single, hki]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    have hQrow : ∀ (y : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin m)) (j : Fin n),
        ⟪WithLp.toLp 2 (fun l ↦ Q j l), y⟫_ℝ +
          ⟪WithLp.toLp 2 (fun i ↦ if i ∈ I then a i j else 0), μ⟫_ℝ =
        (Matrix.toEuclideanLin Q y + ∑ i : Fin m, (if i ∈ I then μ i else 0) • a i) j := by
      intro y μ j
      rw [PiLp.inner_apply, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, PiLp.add_apply, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, mulVec, dotProduct]
      have hsum_j :
          (∑ i : Fin m, (if i ∈ I then μ.ofLp i else 0) • a i) j =
            ∑ i : Fin m, μ.ofLp i * (if i ∈ I then (a i).ofLp j else 0) := by
        have hcomp :
            ∀ (s : Finset (Fin m)) (f : Fin m → EuclideanSpace ℝ (Fin n)),
              (∑ i ∈ s, f i).ofLp j = ∑ i ∈ s, (f i).ofLp j := by
          intro s f
          induction s using Finset.induction with
          | empty => simp
          | @insert x s hx ih =>
            rw [Finset.sum_insert hx, Finset.sum_insert hx, PiLp.add_apply, ih]
        rw [hcomp]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ I <;> simp [hi, mul_comm]
      rw [hsum_j]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rcases idx with i | idx
    · rw [WithLp.prod_inner_apply]
      simp [vecA]
    · rcases idx with i | idx
      · rw [WithLp.prod_inner_apply]
        by_cases hi : i ∈ I <;> simp [vecA, hi]
      · rcases idx with i | idx
        · rw [WithLp.prod_inner_apply]
          simp [vecA, hmu _ i]
        · rcases idx with i | idx
          · rw [WithLp.prod_inner_apply]
            by_cases hi : i ∈ I
            · simp [vecA, hi]
            · simp [vecA, hi, hmu _ i]
          · rcases idx with j | j
            · rw [WithLp.prod_inner_apply]
              exact hQrow _ _ j
            · rw [WithLp.prod_inner_apply]
              have hneg := congrArg Neg.neg (hQrow (WithLp.ofLp p).1 (WithLp.ofLp p).2 j)
              simpa [vecA, inner_neg_left, neg_add_rev, add_comm] using hneg
  have hiff : ∀ p : H,
      (∀ idx, ⟪vecA idx, p⟫_ℝ ≤ rhsB idx) ↔
        kktFacePred Q q a b I (WithLp.ofLp p).1 (fun i ↦ (WithLp.ofLp p).2 i) := by
    intro p
    let y : EuclideanSpace ℝ (Fin n) := (WithLp.ofLp p).1
    let μ : Fin m → ℝ := fun i ↦ (WithLp.ofLp p).2 i
    constructor
    · intro h
      have hy : ∀ i, ⟪a i, y⟫_ℝ ≤ b i := fun i ↦ by
        have hi := h (.inl i)
        rw [hinner_single] at hi
        exact hi
      have hy_eq : ∀ i ∈ I, ⟪a i, y⟫_ℝ = b i := fun i hiI ↦ by
        have hi1 := hy i
        have hi2 := h (.inr (.inl i))
        rw [hinner_single] at hi2
        simp only [rhsB, Sum.elim_inr, Sum.elim_inl, hiI, ↓reduceIte, neg_le_neg_iff] at hi2
        exact le_antisymm hi1 hi2
      have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ by
        have hi := h (.inr (.inr (.inl i)))
        rw [hinner_single] at hi
        dsimp only [rhsB, Sum.elim_inr, Sum.elim_inl] at hi
        exact neg_nonpos.mp hi
      have hμ_zero : ∀ i, i ∉ I → μ i = 0 := fun i hiI ↦ by
        have hi1 := hμ_nn i
        have hi2 := h (.inr (.inr (.inr (.inl i))))
        rw [hinner_single] at hi2
        simp only [rhsB, Sum.elim_inr, Sum.elim_inl, hiI, ↓reduceIte] at hi2
        exact le_antisymm hi2 hi1
      have hkkt : Matrix.toEuclideanLin Q y + q + ∑ i : Fin m, μ i • a i = 0 := by
        ext j
        have hj1 := h (.inr (.inr (.inr (.inr (.inl j)))))
        have hj2 := h (.inr (.inr (.inr (.inr (.inr j)))))
        rw [hinner_single] at hj1 hj2
        simp only [rhsB, Sum.elim_inr, Sum.elim_inl] at hj1 hj2
        have hsum_eq : ∑ i : Fin m, (if i ∈ I then (WithLp.ofLp p).2 i else 0) • a i =
            ∑ i : Fin m, μ i • a i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : i ∈ I
          · simp only [hi, ↓reduceIte, μ]
          · simp only [hi, ↓reduceIte, μ, hμ_zero i hi, zero_smul]
        change (Matrix.toEuclideanLin Q y +
          ∑ i : Fin m, (if i ∈ I then (WithLp.ofLp p).2 i else 0) • a i) j ≤ -q j at hj1
        change -(Matrix.toEuclideanLin Q y +
          ∑ i : Fin m, (if i ∈ I then (WithLp.ofLp p).2 i else 0) • a i) j ≤ q j at hj2
        rw [hsum_eq] at hj1 hj2
        simp only [PiLp.add_apply, PiLp.zero_apply] at hj1 hj2 ⊢
        linarith
      exact ⟨hy, hy_eq, hμ_nn, hμ_zero, hkkt⟩
    · rintro ⟨hy, hy_eq, hμ_nn, hμ_zero, hkkt⟩ idx
      rw [hinner_single]
      dsimp only
      rcases idx with i | idx
      · exact hy i
      · rcases idx with i | idx
        · by_cases hi : i ∈ I
          · simp only [rhsB, Sum.elim_inr, Sum.elim_inl, hi, ↓reduceIte, neg_le_neg_iff]
            exact le_of_eq (hy_eq i hi).symm
          · simp [rhsB, hi]
        · rcases idx with i | idx
          · simpa [rhsB, μ] using hμ_nn i
          · rcases idx with i | idx
            · by_cases hi : i ∈ I
              · simp [rhsB, hi]
              · simp only [rhsB, Sum.elim_inr, Sum.elim_inl, hi, ↓reduceIte]
                exact le_of_eq (hμ_zero i hi)
            · have hsum_eq : ∑ i : Fin m, (if i ∈ I then (WithLp.ofLp p).2 i else 0) • a i =
                  ∑ i : Fin m, μ i • a i := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                by_cases hi : i ∈ I
                · simp only [hi, ↓reduceIte, μ]
                · simp only [hi, ↓reduceIte, μ, hμ_zero i hi, zero_smul]
              have hcoord : ∀ j : Fin n,
                  (Matrix.toEuclideanLin Q (WithLp.ofLp p).1 +
                    ∑ i : Fin m, μ i • a i) j = -q j := by
                intro j
                have hj := congrFun (congrArg WithLp.ofLp hkkt) j
                change (Matrix.toEuclideanLin Q (WithLp.ofLp p).1).ofLp j + q.ofLp j +
                  (∑ i : Fin m, μ i • a i).ofLp j = 0 at hj
                change ((Matrix.toEuclideanLin Q (WithLp.ofLp p).1).ofLp j +
                  (∑ i : Fin m, μ i • a i).ofLp j) = -q.ofLp j
                linarith
              rcases idx with j | j
              · change (Matrix.toEuclideanLin Q (WithLp.ofLp p).1 +
                  ∑ i : Fin m, (if i ∈ I then (WithLp.ofLp p).2 i else 0) • a i) j ≤ -q j
                rw [hsum_eq, hcoord j]
              · change -(Matrix.toEuclideanLin Q (WithLp.ofLp p).1 +
                  ∑ i : Fin m, (if i ∈ I then (WithLp.ofLp p).2 i else 0) • a i) j ≤ q j
                rw [hsum_eq, hcoord j, neg_neg]
  have hviol_eq : ∀ (z : EuclideanSpace ℝ (Fin n)) (ν : Fin m → ℝ),
      (∀ i, ⟪a i, z⟫_ℝ ≤ b i) → (∀ i ∈ I, ⟪a i, z⟫_ℝ = b i) →
      (∀ i, 0 ≤ ν i) → (∀ i, i ∉ I → ν i = 0) →
      let p : H := WithLp.toLp 2 (z, WithLp.toLp 2 ν)
      let r : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin Q z + q + ∑ i : Fin m, ν i • a i
      ∑ idx, (max 0 (⟪vecA idx, p⟫_ℝ - rhsB idx)) ^ 2 = ‖r‖ ^ 2 := by
    intro z ν hz hz_eq hν_nn hν_zero p r
    have hp1 : (WithLp.ofLp p).1 = z := rfl
    have hzero1 : ∀ i : Fin m, max 0 (⟪vecA (.inl i), p⟫_ℝ - rhsB (.inl i)) = 0 := fun i ↦ by
      rw [hinner_single]
      dsimp only
      rw [hp1]
      exact max_eq_left (sub_nonpos.mpr (hz i))
    have hzero2 : ∀ i : Fin m,
        max 0 (⟪vecA (.inr (.inl i)), p⟫_ℝ - rhsB (.inr (.inl i))) = 0 := fun i ↦ by
      rw [hinner_single]
      dsimp only
      by_cases hi : i ∈ I
      · simp only [rhsB, Sum.elim_inr, Sum.elim_inl, hi, ↓reduceIte]
        rw [hp1, hz_eq i hi, sub_self, max_self]
      · simp [rhsB, hi]
    have hzero3 : ∀ i : Fin m,
        max 0 (⟪vecA (.inr (.inr (.inl i))), p⟫_ℝ - rhsB (.inr (.inr (.inl i)))) = 0 := fun i ↦ by
      rw [hinner_single]
      simp [rhsB, p, hν_nn i]
    have hzero4 : ∀ i : Fin m,
        max 0 (⟪vecA (.inr (.inr (.inr (.inl i)))), p⟫_ℝ -
          rhsB (.inr (.inr (.inr (.inl i))))) = 0 := fun i ↦ by
      rw [hinner_single]
      by_cases hi : i ∈ I
      · simp [rhsB, hi]
      · simp [rhsB, p, hi, hν_zero i hi]
    have hsum_eq : ∑ i : Fin m, (if i ∈ I then (WithLp.ofLp p).2 i else 0) • a i =
        ∑ i : Fin m, ν i • a i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ I
      · simp only [p, hi, ↓reduceIte]
      · simp only [hi, ↓reduceIte, hν_zero i hi, zero_smul]
    have hquad_pair : ∀ j : Fin n,
        (max 0 (⟪vecA (.inr (.inr (.inr (.inr (.inl j))))), p⟫_ℝ -
            rhsB (.inr (.inr (.inr (.inr (.inl j))))))) ^ 2 +
          (max 0 (⟪vecA (.inr (.inr (.inr (.inr (.inr j))))), p⟫_ℝ -
            rhsB (.inr (.inr (.inr (.inr (.inr j))))))) ^ 2 = (r j) ^ 2 := by
      intro j
      rw [hinner_single, hinner_single]
      dsimp only
      rw [hsum_eq]
      have h1 :
          (Matrix.toEuclideanLin Q (WithLp.ofLp p).1 + ∑ i : Fin m, ν i • a i) j -
            rhsB (.inr (.inr (.inr (.inr (.inl j))))) = r j := by
        simp only [hp1, r, rhsB, Sum.elim_inr, Sum.elim_inl, PiLp.add_apply]
        ring
      have h2 :
          -((Matrix.toEuclideanLin Q (WithLp.ofLp p).1 + ∑ i : Fin m, ν i • a i) j) -
            rhsB (.inr (.inr (.inr (.inr (.inr j))))) = -(r j) := by
        simp only [hp1, r, rhsB, Sum.elim_inr, PiLp.add_apply]
        ring
      rw [h1, h2]
      rcases le_total 0 (r j) with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
        ring
      · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h)]
        ring
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [hzero1, hzero2, hzero3, hzero4, zero_pow (OfNat.ofNat_ne_zero 2),
      Finset.sum_const_zero, zero_add]
    rw [← Finset.sum_add_distrib]
    have hnorm : ‖r‖ ^ 2 = ∑ j : Fin n, (r j) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs]
    calc
      ∑ x : Fin n,
          (max 0 (⟪vecA (.inr (.inr (.inr (.inr (.inl x))))), p⟫_ℝ -
              rhsB (.inr (.inr (.inr (.inr (.inl x)))))) ^ 2 +
            max 0 (⟪vecA (.inr (.inr (.inr (.inr (.inr x))))), p⟫_ℝ -
              rhsB (.inr (.inr (.inr (.inr (.inr x)))))) ^ 2)
          = ∑ j : Fin n, (r j) ^ 2 := Finset.sum_congr rfl fun j _ ↦ hquad_pair j
      _ = ‖r‖ ^ 2 := hnorm.symm
  constructor
  · by_cases hne : ∃ y μ, kktFacePred Q q a b I y μ
    · have hneH : ({p : H | ∀ idx, ⟪vecA idx, p⟫_ℝ ≤ rhsB idx}).Nonempty := by
        rcases hne with ⟨y, μ, hface⟩
        exact ⟨WithLp.toLp 2 (y, WithLp.toLp 2 μ), (hiff _).mpr hface⟩
      obtain ⟨c, hc_pos, hc⟩ := TauCeti.exists_hoffman_bound vecA rhsB hneH
      refine ⟨c, hc_pos, fun z ν hz hz_eq hν_nn hν_zero _ ↦ ?_⟩
      let p : H := WithLp.toLp 2 (z, WithLp.toLp 2 ν)
      let pProj : H :=
        GameTheory.hilbertProjection {p : H | ∀ idx, ⟪vecA idx, p⟫_ℝ ≤ rhsB idx} hneH
          (TauCeti.isConvexPolyhedron_halfspaceInter vecA rhsB).isClosed.isComplete
          (TauCeti.isConvexPolyhedron_halfspaceInter vecA rhsB).convex p
      have hpProj_mem : ∀ idx, ⟪vecA idx, pProj⟫_ℝ ≤ rhsB idx :=
        GameTheory.hilbertProjection_mem _ hneH
          (TauCeti.isConvexPolyhedron_halfspaceInter vecA rhsB).isClosed.isComplete
          (TauCeti.isConvexPolyhedron_halfspaceInter vecA rhsB).convex p
      refine ⟨(WithLp.ofLp pProj).1, fun i ↦ (WithLp.ofLp pProj).2 i,
        (hiff pProj).mp hpProj_mem, ?_⟩
      have hdist_fst : ‖z - (WithLp.ofLp pProj).1‖ ≤ ‖p - pProj‖ := by
        have hsq : ‖z - (WithLp.ofLp pProj).1‖ ^ 2 ≤ ‖p - pProj‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          exact le_add_of_le_of_nonneg (by rfl) (sq_nonneg _)
        rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (p - pProj))]
        exact Real.sqrt_le_sqrt hsq
      have hbound := hc p
      have hv := hviol_eq z ν hz hz_eq hν_nn hν_zero
      dsimp only at hv
      rw [hv, Real.sqrt_sq (norm_nonneg _)] at hbound
      exact hdist_fst.trans hbound
    · refine ⟨1, zero_lt_one, fun z ν _ _ _ _ hne' ↦ absurd hne' hne⟩
  · intro hno
    let Idx := Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin n ⊕ Fin n
    let Var := Fin n ⊕ Fin m
    let coord : Var → H :=
      Sum.elim
        (fun j ↦ WithLp.toLp 2 (EuclideanSpace.single j 1, 0))
        (fun i ↦ WithLp.toLp 2 (0, EuclideanSpace.single i 1))
    let D : Matrix Idx Var ℝ := Matrix.of fun idx v ↦ ⟪vecA idx, coord v⟫_ℝ
    have hD_mul : ∀ (w : Var → ℝ),
        let p : H := WithLp.toLp 2
          (WithLp.toLp 2 (fun j ↦ w (.inl j)), WithLp.toLp 2 (fun i ↦ w (.inr i)))
        ∀ idx, (D *ᵥ w) idx = ⟪vecA idx, p⟫_ℝ := by
      intro w p idx
      rw [mulVec, dotProduct, Fintype.sum_sum_type]
      have hvec_decomp :
          p = (∑ j : Fin n, w (.inl j) • coord (.inl j)) +
            ∑ i : Fin m, w (.inr i) • coord (.inr i) := by
        apply WithLp.ofLp_injective
        refine Prod.ext ?_ ?_
        · ext j
          have hsum_coord :
              ∀ (s : Finset (Fin n)) (f : Fin n → H),
                ((WithLp.ofLp (∑ a ∈ s, f a)).1 : EuclideanSpace ℝ (Fin n)) j =
                  ∑ a ∈ s, ((WithLp.ofLp (f a)).1 : EuclideanSpace ℝ (Fin n)) j := by
            intro s f
            induction s using Finset.induction with
            | empty => simp
            | @insert x s hx ih =>
              rw [Finset.sum_insert hx, Finset.sum_insert hx, WithLp.ofLp_add, Prod.fst_add,
                PiLp.add_apply, ih]
          have hsum_coord2 :
              ∀ (s : Finset (Fin m)) (f : Fin m → H),
                ((WithLp.ofLp (∑ a ∈ s, f a)).1 : EuclideanSpace ℝ (Fin n)) j =
                  ∑ a ∈ s, ((WithLp.ofLp (f a)).1 : EuclideanSpace ℝ (Fin n)) j := by
            intro s f
            induction s using Finset.induction with
            | empty => simp
            | @insert x s hx ih =>
              rw [Finset.sum_insert hx, Finset.sum_insert hx, WithLp.ofLp_add, Prod.fst_add,
                PiLp.add_apply, ih]
          change w (.inl j) =
            ((WithLp.ofLp (∑ k : Fin n, w (.inl k) • coord (.inl k))).1 j +
              (WithLp.ofLp (∑ i : Fin m, w (.inr i) • coord (.inr i))).1 j)
          rw [hsum_coord, hsum_coord2]
          have hz2 :
              ∑ i : Fin m, (WithLp.ofLp (w (.inr i) • coord (.inr i))).1 j = 0 := by
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            change ((WithLp.ofLp (w (.inr i) •
              WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)),
                EuclideanSpace.single i (1 : ℝ)))).1) j = 0
            rw [WithLp.ofLp_smul, Prod.smul_fst, smul_zero, PiLp.zero_apply]
          rw [hz2, add_zero, Finset.sum_eq_single j]
          · change w (.inl j) = ((WithLp.ofLp (w (.inl j) •
              WithLp.toLp 2 (EuclideanSpace.single j (1 : ℝ),
                (0 : EuclideanSpace ℝ (Fin m))))).1) j
            rw [WithLp.ofLp_smul, Prod.smul_fst, PiLp.smul_apply, smul_eq_mul]
            change w (.inl j) = w (.inl j) * (EuclideanSpace.single j (1 : ℝ)) j
            rw [EuclideanSpace.single, PiLp.single_eq_same, mul_one]
          · intro k _ hkj
            change ((WithLp.ofLp (w (.inl k) •
              WithLp.toLp 2 (EuclideanSpace.single k (1 : ℝ),
                (0 : EuclideanSpace ℝ (Fin m))))).1) j = 0
            rw [WithLp.ofLp_smul, Prod.smul_fst, PiLp.smul_apply, smul_eq_mul]
            change w (.inl k) * (EuclideanSpace.single k (1 : ℝ)) j = 0
            rw [EuclideanSpace.single, PiLp.single_eq_of_ne 2 (Ne.symm hkj), mul_zero]
          · intro hj
            exact False.elim (hj (Finset.mem_univ j))
        · ext i
          have hsum_coord :
              ∀ (s : Finset (Fin n)) (f : Fin n → H),
                ((WithLp.ofLp (∑ a ∈ s, f a)).2 : EuclideanSpace ℝ (Fin m)) i =
                  ∑ a ∈ s, ((WithLp.ofLp (f a)).2 : EuclideanSpace ℝ (Fin m)) i := by
            intro s f
            induction s using Finset.induction with
            | empty => simp
            | @insert x s hx ih =>
              rw [Finset.sum_insert hx, Finset.sum_insert hx, WithLp.ofLp_add, Prod.snd_add,
                PiLp.add_apply, ih]
          have hsum_coord2 :
              ∀ (s : Finset (Fin m)) (f : Fin m → H),
                ((WithLp.ofLp (∑ a ∈ s, f a)).2 : EuclideanSpace ℝ (Fin m)) i =
                  ∑ a ∈ s, ((WithLp.ofLp (f a)).2 : EuclideanSpace ℝ (Fin m)) i := by
            intro s f
            induction s using Finset.induction with
            | empty => simp
            | @insert x s hx ih =>
              rw [Finset.sum_insert hx, Finset.sum_insert hx, WithLp.ofLp_add, Prod.snd_add,
                PiLp.add_apply, ih]
          change w (.inr i) =
            ((WithLp.ofLp (∑ k : Fin n, w (.inl k) • coord (.inl k))).2 i +
              (WithLp.ofLp (∑ l : Fin m, w (.inr l) • coord (.inr l))).2 i)
          rw [hsum_coord, hsum_coord2]
          have hz1 :
              ∑ k : Fin n, (WithLp.ofLp (w (.inl k) • coord (.inl k))).2 i = 0 := by
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            change ((WithLp.ofLp (w (.inl k) •
              WithLp.toLp 2 (EuclideanSpace.single k (1 : ℝ),
                (0 : EuclideanSpace ℝ (Fin m))))).2) i = 0
            rw [WithLp.ofLp_smul, Prod.smul_snd, smul_zero, PiLp.zero_apply]
          rw [hz1, zero_add, Finset.sum_eq_single i]
          · change w (.inr i) = ((WithLp.ofLp (w (.inr i) •
              WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)),
                EuclideanSpace.single i (1 : ℝ)))).2) i
            rw [WithLp.ofLp_smul, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]
            change w (.inr i) = w (.inr i) * (EuclideanSpace.single i (1 : ℝ)) i
            rw [EuclideanSpace.single, PiLp.single_eq_same, mul_one]
          · intro l _ hli
            change ((WithLp.ofLp (w (.inr l) •
              WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)),
                EuclideanSpace.single l (1 : ℝ)))).2) i = 0
            rw [WithLp.ofLp_smul, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]
            change w (.inr l) * (EuclideanSpace.single l (1 : ℝ)) i = 0
            rw [EuclideanSpace.single, PiLp.single_eq_of_ne 2 (Ne.symm hli), mul_zero]
          · intro hi
            exact False.elim (hi (Finset.mem_univ i))
      conv_rhs => rw [hvec_decomp]
      rw [inner_add_right, inner_sum, inner_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_smul_right, mul_comm]
        rfl
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_smul_right, mul_comm]
        rfl
    have hno_D : ¬ ∃ w : Var → ℝ, D *ᵥ w ≤ rhsB := by
      rintro ⟨w, hw⟩
      apply hno
      let p : H := WithLp.toLp 2
        (WithLp.toLp 2 (fun j ↦ w (.inl j)), WithLp.toLp 2 (fun i ↦ w (.inr i)))
      have hp_ineq : ∀ idx, ⟪vecA idx, p⟫_ℝ ≤ rhsB idx := fun idx ↦ by
        rw [← hD_mul w idx]
        exact hw idx
      exact ⟨(WithLp.ofLp p).1, fun i ↦ (WithLp.ofLp p).2 i, (hiff p).mp hp_ineq⟩
    have hdual_exists : ∃ w : Idx → ℝ, 0 ≤ w ∧ Dᵀ *ᵥ w = 0 ∧ w ⬝ᵥ rhsB < 0 := by
      by_contra hnot
      exact hno_D ((D.exists_mulVec_le_iff_not_exists_dual rhsB).mpr hnot)
    obtain ⟨u, hu_nn, hDu, hurhs⟩ := hdual_exists
    let W : ℝ := ∑ j : Fin n,
      (u (.inr (.inr (.inr (.inr (.inl j))))) + u (.inr (.inr (.inr (.inr (.inr j))))))
    have hu_inner : ∀ (p : H), ∑ idx : Idx, u idx * ⟪vecA idx, p⟫_ℝ = 0 := by
      intro p
      let w : Var → ℝ :=
        Sum.elim (fun j ↦ (WithLp.ofLp p).1 j) (fun i ↦ (WithLp.ofLp p).2 i)
      have hp_eq : p = WithLp.toLp 2
          (WithLp.toLp 2 (fun j ↦ w (.inl j)), WithLp.toLp 2 (fun i ↦ w (.inr i))) := by
        apply WithLp.ofLp_injective
        exact Prod.ext (by ext j; rfl) (by ext i; rfl)
      have hmul : ∀ idx, ⟪vecA idx, p⟫_ℝ = (D *ᵥ w) idx := fun idx ↦ by
        conv_lhs => rw [hp_eq]
        exact (hD_mul w idx).symm
      simp_rw [hmul]
      change u ⬝ᵥ (D *ᵥ w) = 0
      rw [dotProduct_mulVec, ← mulVec_transpose, hDu, zero_dotProduct]
    have hgap : ∀ (z : EuclideanSpace ℝ (Fin n)) (ν : Fin m → ℝ),
        (∀ i, ⟪a i, z⟫_ℝ ≤ b i) → (∀ i ∈ I, ⟪a i, z⟫_ℝ = b i) →
        (∀ i, 0 ≤ ν i) → (∀ i, i ∉ I → ν i = 0) →
        -(u ⬝ᵥ rhsB) ≤ ‖Matrix.toEuclideanLin Q z + q + ∑ i : Fin m, ν i • a i‖ * W := by
      intro z ν hz hz_eq hν_nn hν_zero
      let p : H := WithLp.toLp 2 (z, WithLp.toLp 2 ν)
      let r : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin Q z + q + ∑ i : Fin m, ν i • a i
      have hp1 : (WithLp.ofLp p).1 = z := rfl
      have hsum0 := hu_inner p
      have hdiff_sum :
          ∑ idx : Idx, u idx * (⟪vecA idx, p⟫_ℝ - rhsB idx) = -(u ⬝ᵥ rhsB) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, hsum0, zero_sub]
        rfl
      have hle_sum :
          ∑ idx : Idx, u idx * (⟪vecA idx, p⟫_ℝ - rhsB idx) ≤ ‖r‖ * W := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
          Fintype.sum_sum_type, Fintype.sum_sum_type]
        have hle1 : ∑ i : Fin m, u (.inl i) * (⟪vecA (.inl i), p⟫_ℝ - rhsB (.inl i)) ≤ 0 :=
          Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hu_nn (.inl i)) (by
            rw [hinner_single]
            dsimp only
            rw [hp1]
            exact sub_nonpos.mpr (hz i))
        have hle2 : ∑ i : Fin m,
            u (.inr (.inl i)) * (⟪vecA (.inr (.inl i)), p⟫_ℝ - rhsB (.inr (.inl i))) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            rw [hinner_single]
            dsimp only
            by_cases hi : i ∈ I
            · simp only [rhsB, Sum.elim_inr, Sum.elim_inl, hi, ↓reduceIte]
              rw [hp1, hz_eq i hi, sub_self, mul_zero]
            · simp [rhsB, hi]
        have hle3 : ∑ i : Fin m,
            u (.inr (.inr (.inl i))) *
              (⟪vecA (.inr (.inr (.inl i))), p⟫_ℝ - rhsB (.inr (.inr (.inl i)))) ≤ 0 :=
          Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos
            (hu_nn (.inr (.inr (.inl i)))) (by
              rw [hinner_single]
              simp [rhsB, p, hν_nn i])
        have hle4 : ∑ i : Fin m,
            u (.inr (.inr (.inr (.inl i)))) *
              (⟪vecA (.inr (.inr (.inr (.inl i)))), p⟫_ℝ -
                rhsB (.inr (.inr (.inr (.inl i))))) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            rw [hinner_single]
            by_cases hi : i ∈ I
            · simp [rhsB, hi]
            · simp [rhsB, p, hi, hν_zero i hi]
        have hsum_eq : ∑ i : Fin m, (if i ∈ I then (WithLp.ofLp p).2 i else 0) • a i =
            ∑ i : Fin m, ν i • a i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : i ∈ I
          · simp only [p, hi, ↓reduceIte]
          · simp only [hi, ↓reduceIte, hν_zero i hi, zero_smul]
        have hle5 :
            ∑ j : Fin n,
              u (.inr (.inr (.inr (.inr (.inl j))))) *
                (⟪vecA (.inr (.inr (.inr (.inr (.inl j))))), p⟫_ℝ -
                  rhsB (.inr (.inr (.inr (.inr (.inl j)))))) +
            ∑ j : Fin n,
              u (.inr (.inr (.inr (.inr (.inr j))))) *
                (⟪vecA (.inr (.inr (.inr (.inr (.inr j))))), p⟫_ℝ -
                  rhsB (.inr (.inr (.inr (.inr (.inr j)))))) ≤ ‖r‖ * W := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [hinner_single, hinner_single]
          dsimp only
          rw [hsum_eq, hp1]
          have h1 :
              (Matrix.toEuclideanLin Q z + ∑ i : Fin m, ν i • a i) j -
                rhsB (.inr (.inr (.inr (.inr (.inl j))))) = r j := by
            simp only [r, rhsB, Sum.elim_inr, Sum.elim_inl, PiLp.add_apply]
            ring
          have h2 :
              -((Matrix.toEuclideanLin Q z + ∑ i : Fin m, ν i • a i) j) -
                rhsB (.inr (.inr (.inr (.inr (.inr j))))) = -(r j) := by
            simp only [r, rhsB, Sum.elim_inr, PiLp.add_apply]
            ring
          rw [h1, h2]
          have hrj_le : |r j| ≤ ‖r‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le r j
          have hleft :
              u (.inr (.inr (.inr (.inr (.inl j))))) * r j ≤
                ‖r‖ * u (.inr (.inr (.inr (.inr (.inl j))))) := by
            calc u (.inr (.inr (.inr (.inr (.inl j))))) * r j
                ≤ u (.inr (.inr (.inr (.inr (.inl j))))) * |r j| :=
                  mul_le_mul_of_nonneg_left (le_abs_self _) (hu_nn _)
              _ ≤ u (.inr (.inr (.inr (.inr (.inl j))))) * ‖r‖ :=
                  mul_le_mul_of_nonneg_left hrj_le (hu_nn _)
              _ = ‖r‖ * u (.inr (.inr (.inr (.inr (.inl j))))) := mul_comm _ _
          have hright :
              u (.inr (.inr (.inr (.inr (.inr j))))) * (-r j) ≤
                ‖r‖ * u (.inr (.inr (.inr (.inr (.inr j))))) := by
            calc u (.inr (.inr (.inr (.inr (.inr j))))) * (-r j)
                ≤ u (.inr (.inr (.inr (.inr (.inr j))))) * |r j| :=
                  mul_le_mul_of_nonneg_left (neg_le_abs _) (hu_nn _)
              _ ≤ u (.inr (.inr (.inr (.inr (.inr j))))) * ‖r‖ :=
                  mul_le_mul_of_nonneg_left hrj_le (hu_nn _)
              _ = ‖r‖ * u (.inr (.inr (.inr (.inr (.inr j))))) := mul_comm _ _
          linarith
        linarith
      linarith
    have hW_nn : 0 ≤ W := Finset.sum_nonneg fun j _ ↦ add_nonneg (hu_nn _) (hu_nn _)
    by_cases hW_pos : 0 < W
    · refine ⟨(-(u ⬝ᵥ rhsB)) / W, div_pos (neg_pos.mpr hurhs) hW_pos,
        fun z ν hz hz_eq hν_nn hν_zero ↦ ?_⟩
      exact (div_le_iff₀ hW_pos).mpr (hgap z ν hz hz_eq hν_nn hν_zero)
    · have hW0 : W = 0 := le_antisymm (not_lt.mp hW_pos) hW_nn
      refine ⟨1, zero_lt_one, fun z ν hz hz_eq hν_nn hν_zero ↦ ?_⟩
      have hg := hgap z ν hz hz_eq hν_nn hν_zero
      rw [hW0, mul_zero] at hg
      linarith

private lemma rLinear_of_polyhedral_kkt_sequence {n m : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (q : EuclideanSpace ℝ (Fin n)) (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx_mem : ∀ k : ℕ, ∀ i : Fin m, ⟪a i, x k⟫_ℝ ≤ b i)
    {c₀ : ℝ} (hc₀_pos : 0 < c₀)
    (hdec : ∀ k : ℕ,
      quadProgObjective Q q (x (k + 1)) + c₀ * ‖x (k + 1) - x k‖ ^ 2 ≤ quadProgObjective Q q (x k))
    (hx_bdd : ∃ m₀ : ℝ, ∀ k : ℕ, m₀ ≤ quadProgObjective Q q (x k))
    {c₁ : ℝ} (hc₁_pos : 0 < c₁)
    (hdual : ∀ k : ℕ,
      ∃ r : EuclideanSpace ℝ (Fin n), ‖r‖ ≤ c₁ * ‖x (k + 1) - x k‖ ∧
        ∀ y : EuclideanSpace ℝ (Fin n), (∀ i, ⟪a i, y⟫_ℝ ≤ b i) →
          ⟪-(Matrix.toEuclideanLin Q (x (k + 1)) + q + r), y - x (k + 1)⟫_ℝ ≤ 0) :
    ∃ xBar ∈ kktPointSet Q q {z | ∀ i, ⟪a i, z⟫_ℝ ≤ b i}, ConvergesRLinearlyTo x xBar := by
  classical
  let C : Set (EuclideanSpace ℝ (Fin n)) := {z | ∀ i, ⟪a i, z⟫_ℝ ≤ b i}
  -- Step 1: Convergence of f(x^k) to f_inf and ‖x^{k+1} - x^k‖ → 0
  let f := quadProgObjective Q q
  have hf_anti : Antitone (fun k ↦ f (x k)) := antitone_nat_of_succ_le fun k ↦ by
    have hk := hdec k
    linarith [mul_nonneg hc₀_pos.le (sq_nonneg ‖x (k + 1) - x k‖)]
  rcases hx_bdd with ⟨m₀, hm₀⟩
  have hf_bdd : BddBelow (range fun k ↦ f (x k)) := ⟨m₀, fun _ ⟨k, hk⟩ ↦ hk ▸ hm₀ k⟩
  let fInf : ℝ := ⨅ k, f (x k)
  have hf_lim : Tendsto (fun k ↦ f (x k)) atTop (𝓝 fInf) :=
    tendsto_atTop_ciInf hf_anti hf_bdd
  have hf_ge : ∀ k, fInf ≤ f (x k) := fun k ↦ ciInf_le hf_bdd k
  have hstep_sq_zero : Tendsto (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) atTop (𝓝 0) := by
    have hdiff_lim : Tendsto (fun k ↦ f (x k) - f (x (k + 1))) atTop (𝓝 (fInf - fInf)) :=
      hf_lim.sub (hf_lim.comp (tendsto_add_atTop_nat 1))
    rw [sub_self] at hdiff_lim
    have hdiv_lim : Tendsto (fun k ↦ (f (x k) - f (x (k + 1))) / c₀) atTop (𝓝 (0 / c₀)) :=
      hdiff_lim.div_const c₀
    rw [zero_div] at hdiv_lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv_lim
      (fun k ↦ sq_nonneg _) (fun k ↦ by
        rw [le_div_iff₀ hc₀_pos]
        linarith [hdec k])
  have hstep_zero : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
    have hsqrt := hstep_sq_zero.sqrt
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  -- Step 2: Uniform Hoffman constant cMax and empty-face gap deltaMin across all I : Finset (Fin m)
  have hface_data : ∀ I : Finset (Fin m),
      ∃ (cI δI : ℝ), 0 < cI ∧ 0 < δI ∧
        (∀ (z : EuclideanSpace ℝ (Fin n)) (ν : Fin m → ℝ),
          (∀ i, ⟪a i, z⟫_ℝ ≤ b i) → (∀ i ∈ I, ⟪a i, z⟫_ℝ = b i) →
          (∀ i, 0 ≤ ν i) → (∀ i, i ∉ I → ν i = 0) →
          (∃ y μ, kktFacePred Q q a b I y μ) →
          ∃ y μ, kktFacePred Q q a b I y μ ∧
            ‖z - y‖ ≤ cI * ‖Matrix.toEuclideanLin Q z + q + ∑ i : Fin m, ν i • a i‖) ∧
        (¬ (∃ y μ, kktFacePred Q q a b I y μ) →
          ∀ (z : EuclideanSpace ℝ (Fin n)) (ν : Fin m → ℝ),
            (∀ i, ⟪a i, z⟫_ℝ ≤ b i) → (∀ i ∈ I, ⟪a i, z⟫_ℝ = b i) →
            (∀ i, 0 ≤ ν i) → (∀ i, i ∉ I → ν i = 0) →
            δI ≤ ‖Matrix.toEuclideanLin Q z + q + ∑ i : Fin m, ν i • a i‖) := by
    intro I
    obtain ⟨⟨cI, hcI, hhoff⟩, hemp⟩ := hoffman_and_empty_gap_on_kkt_face Q q a b I
    by_cases hneI : ∃ y μ, kktFacePred Q q a b I y μ
    · exact ⟨cI, 1, hcI, zero_lt_one, hhoff, fun hno ↦ False.elim (hno hneI)⟩
    · obtain ⟨δI, hδI, hgapI⟩ := hemp hneI
      exact ⟨cI, δI, hcI, hδI, hhoff, fun _ ↦ hgapI⟩
  choose cI δI hcI_pos hδI_pos hhoffI hgapI using hface_data
  let cMax : ℝ := 1 + Finset.univ.sup' Finset.univ_nonempty cI
  have hcMax_pos : 0 < cMax := by
    have hmem := Finset.mem_univ (∅ : Finset (Fin m))
    have hsup := Finset.le_sup' cI hmem
    linarith [hcI_pos ∅]
  have hcI_le : ∀ I : Finset (Fin m), cI I ≤ cMax := fun I ↦ by
    have hsup := Finset.le_sup' cI (Finset.mem_univ I)
    linarith
  let δMin : ℝ := Finset.univ.inf' Finset.univ_nonempty δI
  have hδMin_pos : 0 < δMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun I _ ↦ hδI_pos I
  have hδMin_le : ∀ I : Finset (Fin m), δMin ≤ δI I := fun I ↦
    Finset.inf'_le δI (Finset.mem_univ I)
  -- Step 3: Finite set of KKT face objective values and positive gap Δ between distinct values
  let nonemptyFaces : Finset (Finset (Fin m)) :=
    Finset.univ.filter fun I ↦ ∃ y μ, kktFacePred Q q a b I y μ
  let faceVal : Finset (Fin m) → ℝ := fun I ↦
    if h : ∃ y μ, kktFacePred Q q a b I y μ then f h.choose else fInf
  let vals : Finset ℝ := insert fInf (nonemptyFaces.image faceVal)
  let otherVals : Finset ℝ := vals.filter (· ≠ fInf)
  let gapInf : ℝ :=
    if h : otherVals.Nonempty then
      otherVals.inf' h (fun v ↦ |v - fInf|)
    else 1
  have hgapInf_pos : 0 < gapInf := by
    by_cases h : otherVals.Nonempty
    · simp only [gapInf, h, ↓reduceDIte, Finset.lt_inf'_iff]
      intro v hv
      have hne : v ≠ fInf := (Finset.mem_filter.mp hv).2
      exact abs_pos.mpr (sub_ne_zero.mpr hne)
    · simp [gapInf, h]
  have hval_const : ∀ I (y : EuclideanSpace ℝ (Fin n)) (μ : Fin m → ℝ),
      kktFacePred Q q a b I y μ → f y = faceVal I ∧ f y ∈ vals := by
    intro I y μ hface
    have hex : ∃ y μ, kktFacePred Q q a b I y μ := ⟨y, μ, hface⟩
    let y₀ := hex.choose
    let μ₀ := hex.choose_spec.choose
    have hface₀ : kktFacePred Q q a b I y₀ μ₀ := hex.choose_spec.choose_spec
    have heq : f y = f y₀ :=
      quadProgObjective_eq_of_mem_same_kkt_face hQ q a b I hface.2.1 hface₀.2.1
        hface.2.2.2.1 hface₀.2.2.2.1 hface.2.2.2.2 hface₀.2.2.2.2
    have hfv : faceVal I = f y₀ := by simp [faceVal, hex, y₀]
    refine ⟨heq.trans hfv.symm, Finset.mem_insert_of_mem ?_⟩
    exact Finset.mem_image.mpr ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ I, hex⟩,
      hfv.trans heq.symm⟩
  -- Step 4: Dual multiplier + residual for each x (k + 1)
  have hstep_res : ∀ k : ℕ, ∃ (I : Finset (Fin m)) (ν : Fin m → ℝ),
      (∀ i ∈ I, ⟪a i, x (k + 1)⟫_ℝ = b i) ∧ (∀ i, 0 ≤ ν i) ∧ (∀ i, i ∉ I → ν i = 0) ∧
      ‖Matrix.toEuclideanLin Q (x (k + 1)) + q + ∑ i : Fin m, ν i • a i‖ ≤
        c₁ * ‖x (k + 1) - x k‖ := by
    intro k
    obtain ⟨r, hr_norm, hr_dual⟩ := hdual k
    obtain ⟨ν, hν_nn, hν_inact, hr_sum⟩ :=
      TauCeti.mem_active_cone_of_forall_inner_le_zero a b (hx_mem (k + 1)) hr_dual
    let I : Finset (Fin m) := Finset.univ.filter fun i ↦ ⟪a i, x (k + 1)⟫_ℝ = b i
    have hν_zero : ∀ i, i ∉ I → ν i = 0 := fun i hi ↦ by
      have hlt : ⟪a i, x (k + 1)⟫_ℝ < b i :=
        lt_of_le_of_ne (hx_mem (k + 1) i) fun heq ↦
          hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
      exact hν_inact i hlt
    have hsum_eq : Matrix.toEuclideanLin Q (x (k + 1)) + q + ∑ i : Fin m, ν i • a i = -r := by
      have hsub : -(Matrix.toEuclideanLin Q (x (k + 1)) + q + r) = ∑ i : Fin m, ν i • a i := hr_sum
      have h1 : Matrix.toEuclideanLin Q (x (k + 1)) + q + ∑ i : Fin m, ν i • a i =
          (Matrix.toEuclideanLin Q (x (k + 1)) + q) -
            (Matrix.toEuclideanLin Q (x (k + 1)) + q + r) := by
        rw [← hsub]
        abel
      rw [h1]
      have h2 :
          (Matrix.toEuclideanLin Q (x (k + 1)) + q) -
            (Matrix.toEuclideanLin Q (x (k + 1)) + q + r) = -r := by
        abel
      rw [h2]
    refine ⟨I, ν, fun i hi ↦ (Finset.mem_filter.mp hi).2, hν_nn, hν_zero, ?_⟩
    rw [hsum_eq, norm_neg]
    exact hr_norm
  choose Ik νk hIk_eq hνk_nn hνk_zero hk_res_norm using hstep_res
  -- Step 5: Pick tail N so that empty faces are avoided and Hoffman projection has value fInf
  let Qop : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin Q).toContinuousLinearMap
  let C₂ : ℝ := (1 / 2 : ℝ) * (‖Qop‖ + 1) * (cMax * c₁) ^ 2 + 1
  have hC₂_pos : 0 < C₂ := by positivity
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hstep_zero (δMin / c₁) (div_pos hδMin_pos hc₁_pos)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hstep_zero
    (Real.sqrt ((gapInf / 2) / C₂)) (Real.sqrt_pos.mpr (div_pos (half_pos hgapInf_pos) hC₂_pos))
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hf_lim (gapInf / 2) (half_pos hgapInf_pos)
  let N : ℕ := max N₁ (max N₂ N₃)
  have hface_approx : ∀ k ≥ N, ∃ y : EuclideanSpace ℝ (Fin n),
      isKKTPoint Q q C y ∧
      f y = fInf ∧
      ‖x (k + 1) - y‖ ≤ cMax * c₁ * ‖x (k + 1) - x k‖ ∧
      f (x (k + 1)) - fInf ≤ C₂ * ‖x (k + 1) - x k‖ ^ 2 := by
    intro k hkN
    have hk1 : N₁ ≤ k := (le_max_left _ _).trans hkN
    have hk2 : N₂ ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hkN
    have hk3 : N₃ ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hkN
    have hstep_small1 : ‖x (k + 1) - x k‖ < δMin / c₁ := by
      have h1 := hN₁ k hk1
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
    have hres_lt : ‖Matrix.toEuclideanLin Q (x (k + 1)) + q + ∑ i : Fin m, νk k i • a i‖ <
        δMin := by
      calc ‖Matrix.toEuclideanLin Q (x (k + 1)) + q + ∑ i : Fin m, νk k i • a i‖
          ≤ c₁ * ‖x (k + 1) - x k‖ := hk_res_norm k
        _ < c₁ * (δMin / c₁) := mul_lt_mul_of_pos_left hstep_small1 hc₁_pos
        _ = δMin := mul_div_cancel₀ _ hc₁_pos.ne'
    have hne_face : ∃ y μ, kktFacePred Q q a b (Ik k) y μ := by
      by_contra hno
      have hge := hgapI (Ik k) hno (x (k + 1)) (νk k) (hx_mem (k + 1)) (hIk_eq k) (hνk_nn k)
        (hνk_zero k)
      linarith [hδMin_le (Ik k)]
    obtain ⟨y, μ, hface_y, hy_dist⟩ :=
      hhoffI (Ik k) (x (k + 1)) (νk k) (hx_mem (k + 1)) (hIk_eq k) (hνk_nn k) (hνk_zero k) hne_face
    have hy_kkt : isKKTPoint Q q C y :=
      kkt_of_active_multipliers q a b (Ik k) hface_y.1 hface_y.2.1 hface_y.2.2.1
        hface_y.2.2.2.1 hface_y.2.2.2.2
    have hdist_le : ‖x (k + 1) - y‖ ≤ cMax * c₁ * ‖x (k + 1) - x k‖ := by
      calc ‖x (k + 1) - y‖
          ≤ cI (Ik k) * ‖Matrix.toEuclideanLin Q (x (k + 1)) + q + ∑ i : Fin m, νk k i • a i‖ :=
            hy_dist
        _ ≤ cMax * (c₁ * ‖x (k + 1) - x k‖) :=
            mul_le_mul (hcI_le (Ik k)) (hk_res_norm k) (norm_nonneg _) hcMax_pos.le
        _ = cMax * c₁ * ‖x (k + 1) - x k‖ := by ring
    have hsq2 : ‖x (k + 1) - y‖ ^ 2 ≤ (cMax * c₁ * ‖x (k + 1) - x k‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdist_le 2
    have hconst :=
      quadProgObjective_const_on_kkt_face hQ q a b (Ik k) hface_y.2.1 (hIk_eq k)
        hface_y.2.2.2.1 hface_y.2.2.2.2
    have hcs_abs :
        |⟪Matrix.toEuclideanLin Q (x (k + 1) - y), x (k + 1) - y⟫_ℝ| ≤
          ‖Qop (x (k + 1) - y)‖ * ‖x (k + 1) - y‖ :=
      abs_real_inner_le_norm (Qop (x (k + 1) - y)) _
    have hqop_le : ‖Qop (x (k + 1) - y)‖ ≤ (‖Qop‖ + 1) * ‖x (k + 1) - y‖ :=
      (Qop.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
    have hquad_abs :
        (1 / 2 : ℝ) * |⟪Matrix.toEuclideanLin Q (x (k + 1) - y), x (k + 1) - y⟫_ℝ| ≤
          C₂ * ‖x (k + 1) - x k‖ ^ 2 := by
      have h1 :
          |⟪Matrix.toEuclideanLin Q (x (k + 1) - y), x (k + 1) - y⟫_ℝ| ≤
            (‖Qop‖ + 1) * ‖x (k + 1) - y‖ ^ 2 := by
        calc |⟪Matrix.toEuclideanLin Q (x (k + 1) - y), x (k + 1) - y⟫_ℝ|
            ≤ ‖Qop (x (k + 1) - y)‖ * ‖x (k + 1) - y‖ := hcs_abs
          _ ≤ ((‖Qop‖ + 1) * ‖x (k + 1) - y‖) * ‖x (k + 1) - y‖ :=
              mul_le_mul_of_nonneg_right hqop_le (norm_nonneg _)
          _ = (‖Qop‖ + 1) * ‖x (k + 1) - y‖ ^ 2 := by ring
      have h2 :
          (1 / 2 : ℝ) * |⟪Matrix.toEuclideanLin Q (x (k + 1) - y), x (k + 1) - y⟫_ℝ| ≤
            (1 / 2 : ℝ) * (‖Qop‖ + 1) * (cMax * c₁) ^ 2 * ‖x (k + 1) - x k‖ ^ 2 := by
        calc (1 / 2 : ℝ) * |⟪Matrix.toEuclideanLin Q (x (k + 1) - y), x (k + 1) - y⟫_ℝ|
            ≤ (1 / 2 : ℝ) * ((‖Qop‖ + 1) * ‖x (k + 1) - y‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ ≤ (1 / 2 : ℝ) * ((‖Qop‖ + 1) * (cMax * c₁ * ‖x (k + 1) - x k‖) ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsq2 (by positivity)) (by norm_num)
          _ = (1 / 2 : ℝ) * (‖Qop‖ + 1) * (cMax * c₁) ^ 2 * ‖x (k + 1) - x k‖ ^ 2 := by ring
      refine h2.trans ?_
      dsimp [C₂]
      linarith [sq_nonneg ‖x (k + 1) - x k‖]
    have hdiff_abs : |f y - f (x (k + 1))| ≤ C₂ * ‖x (k + 1) - x k‖ ^ 2 := by
      have habs : |f (x (k + 1)) - f y| ≤ C₂ * ‖x (k + 1) - x k‖ ^ 2 := by
        change |quadProgObjective Q q (x (k + 1)) - quadProgObjective Q q y| ≤
          C₂ * ‖x (k + 1) - x k‖ ^ 2
        rw [hconst, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact hquad_abs
      rwa [abs_sub_comm]
    have hdiff_obj : f (x (k + 1)) - f y ≤ C₂ * ‖x (k + 1) - x k‖ ^ 2 :=
      (le_abs_self _).trans (by simpa [abs_sub_comm] using hdiff_abs)
    have hstep_small2 : ‖x (k + 1) - x k‖ < Real.sqrt ((gapInf / 2) / C₂) := by
      have h2 := hN₂ k hk2
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h2
    have hC₂_lt : C₂ * ‖x (k + 1) - x k‖ ^ 2 < gapInf / 2 := by
      have hsq_lt : ‖x (k + 1) - x k‖ ^ 2 < (gapInf / 2) / C₂ := by
        have hsq' : ‖x (k + 1) - x k‖ ^ 2 < (Real.sqrt ((gapInf / 2) / C₂)) ^ 2 :=
          pow_lt_pow_left₀ hstep_small2 (norm_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt (div_nonneg (half_pos hgapInf_pos).le hC₂_pos.le)] at hsq'
      calc C₂ * ‖x (k + 1) - x k‖ ^ 2
          < C₂ * ((gapInf / 2) / C₂) := mul_lt_mul_of_pos_left hsq_lt hC₂_pos
        _ = gapInf / 2 := mul_div_cancel₀ _ hC₂_pos.ne'
    have hf_small : |f (x (k + 1)) - fInf| < gapInf / 2 := by
      have h3 := hN₃ (k + 1) (by omega)
      rwa [Real.dist_eq] at h3
    have hy_close : |f y - fInf| < gapInf := by
      have htri : |f y - fInf| ≤ |f y - f (x (k + 1))| + |f (x (k + 1)) - fInf| := by
        have h := abs_add_le (f y - f (x (k + 1))) (f (x (k + 1)) - fInf)
        simpa [sub_add_sub_cancel] using h
      linarith
    have hy_val : f y = fInf := by
      by_contra hne_f
      have hy_mem_vals : f y ∈ vals := (hval_const (Ik k) y μ hface_y).2
      have hy_mem_other : f y ∈ otherVals := Finset.mem_filter.mpr ⟨hy_mem_vals, hne_f⟩
      have hgap_le : gapInf ≤ |f y - fInf| := by
        have hnon : otherVals.Nonempty := ⟨f y, hy_mem_other⟩
        simp only [gapInf, hnon, ↓reduceDIte]
        exact Finset.inf'_le (fun v ↦ |v - fInf|) hy_mem_other
      linarith
    refine ⟨y, hy_kkt, hy_val, hdist_le, ?_⟩
    rw [hy_val] at hdiff_obj
    exact hdiff_obj
  -- Step 6: Geometric energy decay and Cauchy geometric convergence
  let E : ℕ → ℝ := fun k ↦ f (x k) - fInf
  have hE_nn : ∀ k, 0 ≤ E k := fun k ↦ sub_nonneg.mpr (hf_ge k)
  let θE : ℝ := C₂ / (C₂ + c₀)
  have hθE_pos : 0 < θE := div_pos hC₂_pos (by positivity)
  have hθE_lt : θE < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hE_decay : ∀ k ≥ N, E (k + 1) ≤ θE * E k := fun k hkN ↦ by
    obtain ⟨_, _, _, _, hE_step⟩ := hface_approx k hkN
    have hE_diff : c₀ * ‖x (k + 1) - x k‖ ^ 2 ≤ E k - E (k + 1) := by
      dsimp [E]
      linarith [hdec k]
    have hC₂E : c₀ * E (k + 1) ≤ C₂ * (E k - E (k + 1)) := by
      calc c₀ * E (k + 1) ≤ c₀ * (C₂ * ‖x (k + 1) - x k‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hE_step hc₀_pos.le
        _ = C₂ * (c₀ * ‖x (k + 1) - x k‖ ^ 2) := by ring
        _ ≤ C₂ * (E k - E (k + 1)) := mul_le_mul_of_nonneg_left hE_diff hC₂_pos.le
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < C₂ + c₀)]
    linarith
  have hE_geom : ∀ k : ℕ, E (N + k) ≤ E N * θE ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, pow_succ]
      calc E (N + k + 1) ≤ θE * E (N + k) := hE_decay (N + k) (Nat.le_add_right N k)
        _ ≤ θE * (E N * θE ^ k) := mul_le_mul_of_nonneg_left ih hθE_pos.le
        _ = E N * (θE ^ k * θE) := by ring
  let θ : ℝ := Real.sqrt θE
  have hθ_pos : 0 < θ := Real.sqrt_pos.mpr hθE_pos
  have hθ_lt : θ < 1 := by
    rw [Real.sqrt_lt' one_pos]
    simpa using hθE_lt
  let M₀ : ℝ := Real.sqrt (E N / c₀)
  have hstep_geom : ∀ k : ℕ, ‖x (N + k + 1) - x (N + k)‖ ≤ M₀ * θ ^ k := fun k ↦ by
    have hdiff_le : c₀ * ‖x (N + k + 1) - x (N + k)‖ ^ 2 ≤ E (N + k) := by
      have hdec_k := hdec (N + k)
      have hnn := hE_nn (N + k + 1)
      dsimp [E] at hnn ⊢
      linarith
    have hsq_le : ‖x (N + k + 1) - x (N + k)‖ ^ 2 ≤ (E N / c₀) * θE ^ k := by
      calc ‖x (N + k + 1) - x (N + k)‖ ^ 2
          ≤ E (N + k) / c₀ := (le_div_iff₀' hc₀_pos).mpr hdiff_le
        _ ≤ (E N * θE ^ k) / c₀ := div_le_div_of_nonneg_right (hE_geom k) hc₀_pos.le
        _ = (E N / c₀) * θE ^ k := by ring
    have hθ_pow_sq : θE ^ k = (θ ^ k) ^ 2 := by
      have hsq : θE = θ ^ 2 := (Real.sq_sqrt hθE_pos.le).symm
      rw [hsq, ← pow_mul, mul_comm 2 k, pow_mul]
    have hM₀_sq : E N / c₀ = M₀ ^ 2 :=
      (Real.sq_sqrt (div_nonneg (hE_nn N) hc₀_pos.le)).symm
    rw [hM₀_sq, hθ_pow_sq, ← mul_pow] at hsq_le
    exact le_of_sq_le_sq hsq_le (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hθ_pos.le k))
  have hsummable : Summable (fun k : ℕ ↦ ‖x (k + 1) - x k‖) := by
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one hθ_pos.le hθ_lt).mul_left M₀)
    have hk1 : k + N + 1 = N + k + 1 := by omega
    have hk2 : k + N = N + k := by omega
    simpa [hk1, hk2] using hstep_geom k
  have hcauchy : CauchySeq x := cauchySeq_of_summable_dist (by
    simpa [dist_eq_norm, norm_sub_rev] using hsummable)
  obtain ⟨xBar, hxBar_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- Tail geometric bound on ‖x (N + k) - xBar‖
  have htail_bound : ∀ k : ℕ,
      ‖x (N + k) - xBar‖ ≤ (M₀ / (1 - θ)) * θ ^ k := by
    intro k
    have hpartial : ∀ m : ℕ,
        ‖x (N + k) - x (N + k + m)‖ ≤
          ∑ j ∈ Finset.range m, ‖x (N + k + j + 1) - x (N + k + j)‖ := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ]
        have htri :
            ‖x (N + k) - x (N + k + (m + 1))‖ ≤
              ‖x (N + k) - x (N + k + m)‖ + ‖x (N + k + m + 1) - x (N + k + m)‖ := by
          calc ‖x (N + k) - x (N + k + (m + 1))‖
              = ‖(x (N + k) - x (N + k + m)) - (x (N + k + m + 1) - x (N + k + m))‖ := by
                congr 1; abel
            _ ≤ ‖x (N + k) - x (N + k + m)‖ + ‖x (N + k + m + 1) - x (N + k + m)‖ :=
                norm_sub_le _ _
        linarith
    have hgeom_sum : ∀ m : ℕ,
        ∑ j ∈ Finset.range m, ‖x (N + k + j + 1) - x (N + k + j)‖ ≤
          (M₀ / (1 - θ)) * θ ^ k := fun m ↦ by
      have hgeom_fin : ∑ j ∈ Finset.range m, θ ^ j ≤ (1 - θ)⁻¹ := by
        have hsum_eq := geom_sum_eq hθ_lt.ne m
        have hnonneg : 0 ≤ θ ^ m := pow_nonneg hθ_pos.le m
        have hpos_den : 0 < 1 - θ := sub_pos.mpr hθ_lt
        have hneg_den : θ - 1 ≠ 0 := sub_ne_zero.mpr hθ_lt.ne
        have hrew : (θ ^ m - 1) / (θ - 1) = (1 - θ ^ m) / (1 - θ) := by
          field_simp [hpos_den.ne', hneg_den]
          ring
        rw [hsum_eq, hrew, div_le_iff₀ hpos_den, inv_mul_cancel₀ hpos_den.ne']
        linarith
      calc ∑ j ∈ Finset.range m, ‖x (N + k + j + 1) - x (N + k + j)‖
          ≤ ∑ j ∈ Finset.range m, M₀ * θ ^ (k + j) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have h := hstep_geom (k + j)
            simpa [Nat.add_assoc] using h
        _ = (M₀ * θ ^ k) * ∑ j ∈ Finset.range m, θ ^ j := by
            simp only [pow_add, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ (M₀ * θ ^ k) * (1 - θ)⁻¹ :=
            mul_le_mul_of_nonneg_left hgeom_fin
              (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hθ_pos.le k))
        _ = (M₀ / (1 - θ)) * θ ^ k := by rw [div_eq_mul_inv]; ring
    have hshift : Tendsto (fun m ↦ x (N + k + m)) atTop (𝓝 xBar) := by
      have h1 : (fun m : ℕ ↦ x (N + k + m)) = fun m : ℕ ↦ x (m + (N + k)) := by
        funext m
        rw [Nat.add_comm]
      rw [h1]
      exact hxBar_lim.comp (tendsto_add_atTop_nat (N + k))
    have hlim_norm :
        Tendsto (fun m ↦ ‖x (N + k) - x (N + k + m)‖) atTop (𝓝 ‖x (N + k) - xBar‖) :=
      (Continuous.tendsto (continuous_const.sub continuous_id).norm xBar).comp hshift
    exact le_of_tendsto hlim_norm (Eventually.of_forall fun m ↦ (hpartial m).trans (hgeom_sum m))
  -- Prove xBar ∈ kktPointSet Q q C via approximating sequence y_k → xBar
  have hxBar_kkt : xBar ∈ kktPointSet Q q C := by
    have hclosedC : IsClosed C :=
      (TauCeti.isConvexPolyhedron_halfspaceInter a b).isClosed
    have hxBar_mem : xBar ∈ C :=
      hclosedC.mem_of_tendsto hxBar_lim (Eventually.of_forall fun k ↦ hx_mem k)
    refine ⟨hxBar_mem, fun z hz ↦ ?_⟩
    have hineq : ∀ k : ℕ,
        0 ≤ ⟪Matrix.toEuclideanLin Q (x (k + 1)) + q +
          (Classical.choose (hdual k)), z - x (k + 1)⟫_ℝ := by
      intro k
      have hr := (Classical.choose_spec (hdual k)).2 z hz
      rw [inner_neg_left, neg_nonpos] at hr
      exact hr
    have hr_zero : Tendsto (fun k ↦ Classical.choose (hdual k)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hmul : Tendsto (fun k ↦ c₁ * ‖x (k + 1) - x k‖) atTop (𝓝 (c₁ * 0)) :=
        hstep_zero.const_mul c₁
      rw [mul_zero] at hmul
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
        (fun _ ↦ norm_nonneg _) (fun k ↦ (Classical.choose_spec (hdual k)).1)
    have hgrad_lim :
        Tendsto
          (fun k ↦ Matrix.toEuclideanLin Q (x (k + 1)) + q + Classical.choose (hdual k))
          atTop (𝓝 (Matrix.toEuclideanLin Q xBar + q)) := by
      have hx_succ := hxBar_lim.comp (tendsto_add_atTop_nat 1)
      have hQ_lim :
          Tendsto (fun k ↦ Qop (x (k + 1)) + q + Classical.choose (hdual k))
            atTop (𝓝 (Qop xBar + q + 0)) :=
        (((Qop.continuous.tendsto xBar).comp hx_succ).add tendsto_const_nhds).add hr_zero
      simpa [Qop] using hQ_lim
    have hz_lim : Tendsto (fun k ↦ z - x (k + 1)) atTop (𝓝 (z - xBar)) :=
      tendsto_const_nhds.sub (hxBar_lim.comp (tendsto_add_atTop_nat 1))
    exact ge_of_tendsto (hgrad_lim.inner hz_lim) (Eventually.of_forall hineq)
  -- Convert tail bound to ConvergesRLinearlyTo x xBar
  refine ⟨xBar, hxBar_kkt, convergesRLinearlyTo_of_eventually_le hθ_pos hθ_lt
    (C := (M₀ / (1 - θ)) / θ ^ N) (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [dist_eq_norm]
  have hθN : 0 < θ ^ N := pow_pos hθ_pos N
  calc ‖x (N + j) - xBar‖
      ≤ (M₀ / (1 - θ)) * θ ^ j := htail_bound j
    _ = ((M₀ / (1 - θ)) / θ ^ N) * θ ^ (N + j) := by
        rw [pow_add]
        field_simp [hθN.ne']

end PolyhedralDCAShared

section PolyhedralConvergenceTheorems

private lemma explicitDCAStep_sufficient_decrease {n : ℕ} [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (q : EuclideanSpace ℝ (Fin n)) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) :
    let y : EuclideanSpace ℝ (Fin n) := explicitDCAStep Q q C ρ x
    let c₀ : ℝ := (ρ - max hQ.maxEigenvalue 0) / 2
    quadProgObjective Q q y + c₀ * ‖y - x‖ ^ 2 ≤ quadProgObjective Q q x := by
  intro y c₀
  have hproj_ineq :
      ⟪x - ρ⁻¹ • (Matrix.toEuclideanLin Q x + q) - y, x - y⟫_ℝ ≤ 0 := by
    simpa [y, explicitDCAStep_def] using
      inner_sub_metricProj_le_zero hne hclosed hconv (x - ρ⁻¹ • (Matrix.toEuclideanLin Q x + q)) hx
  have hlin :
      ⟪Matrix.toEuclideanLin Q x + q, y - x⟫_ℝ ≤ -ρ * ‖y - x‖ ^ 2 := by
    have hsplit :
        ⟪x - ρ⁻¹ • (Matrix.toEuclideanLin Q x + q) - y, x - y⟫_ℝ =
          ‖y - x‖ ^ 2 + ρ⁻¹ * ⟪Matrix.toEuclideanLin Q x + q, y - x⟫_ℝ := by
      have hvec :
          x - ρ⁻¹ • (Matrix.toEuclideanLin Q x + q) - y =
            -(y - x) - ρ⁻¹ • (Matrix.toEuclideanLin Q x + q) := by
        abel
      have hxy : x - y = -(y - x) := by abel
      rw [hvec, hxy, inner_sub_left, inner_neg_left, inner_neg_right, neg_neg,
        real_inner_self_eq_norm_sq, inner_smul_left, inner_neg_right, starRingEnd_apply,
        star_trivial]
      ring
    rw [hsplit] at hproj_ineq
    have hmul := mul_le_mul_of_nonneg_left hproj_ineq hρ_pos.le
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hρ_pos.ne', one_mul, mul_zero] at hmul
    linarith
  have hquad := quadProgObjective_sub_eq (Matrix.isHermitian_iff_isSymm.mp hQ) q x y
  have hray := hQ.re_inner_le_maxEigenvalue_mul_norm_sq (y - x)
  rw [RCLike.re_to_real, real_inner_comm] at hray
  have hcomm := real_inner_comm (y - x) (Matrix.toEuclideanLin Q (y - x))
  have hmax : hQ.maxEigenvalue ≤ max hQ.maxEigenvalue 0 := le_max_left _ _
  have hquad_max :
      (1 / 2 : ℝ) * ⟪Matrix.toEuclideanLin Q (y - x), y - x⟫_ℝ ≤
        (1 / 2 : ℝ) * max hQ.maxEigenvalue 0 * ‖y - x‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hray (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 :
        (1 / 2 : ℝ) * (hQ.maxEigenvalue * ‖y - x‖ ^ 2) ≤
          (1 / 2 : ℝ) * (max hQ.maxEigenvalue 0 * ‖y - x‖ ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact mul_le_mul_of_nonneg_right hmax (sq_nonneg _)
    linarith [h1, h2]
  have hc_eq : -ρ + (1 / 2 : ℝ) * max hQ.maxEigenvalue 0 ≤ -c₀ := by
    dsimp [c₀]
    linarith
  have hc_mul :
      (-ρ + (1 / 2 : ℝ) * max hQ.maxEigenvalue 0) * ‖y - x‖ ^ 2 ≤
        (-c₀) * ‖y - x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hc_eq (sq_nonneg _)
  linarith

/-- **Global $R$-linear convergence of explicit DCA on polyhedral convex sets** (H. N. Tuan,
*Linear convergence of a type of DCA sequences in nonconvex quadratic programming*, J. Math. Anal.
Appl. 423 (2015), 1311–1319, Theorem 2.1): if `Q` is a real symmetric `n × n` matrix (`n ≥ 1`), `C`
is a nonempty closed convex polyhedron (`TauCeti.IsConvexPolyhedron C`), `ρ > 0` satisfies
`hQ.maxEigenvalue < ρ`, and `Optimization.quadProgObjective Q q` admits a global minimizer on `C`,
then for every initial point `x0 ∈ C` the explicit DCA sequence `explicitDCASeq Q q C ρ x0`
converges $R$-linearly (`Optimization.ConvergesRLinearlyTo`) to a Karush–Kuhn–Tucker point
`xBar ∈ kktPointSet Q q C`. -/
theorem tuan_dca_explicit_polyhedral_rLinear
    {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (q : EuclideanSpace ℝ (Fin n)) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (hpoly : TauCeti.IsConvexPolyhedron C) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_eig : hQ.maxEigenvalue < ρ)
    (hexists_min : ∃ xStar ∈ C, IsMinOn (quadProgObjective Q q) C xStar)
    {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ C) :
    ∃ xBar ∈ kktPointSet Q q C, ConvergesRLinearlyTo (explicitDCASeq Q q C ρ x0) xBar := by
  obtain ⟨m, a, b, hC_eq⟩ := TauCeti.isConvexPolyhedron_iff_exists_inner_le.mp hpoly
  subst hC_eq
  let C : Set (EuclideanSpace ℝ (Fin n)) := {z | ∀ i, ⟪a i, z⟫_ℝ ≤ b i}
  let x : ℕ → EuclideanSpace ℝ (Fin n) := explicitDCASeq Q q C ρ x0
  have hx_mem : ∀ k : ℕ, ∀ i : Fin m, ⟪a i, x k⟫_ℝ ≤ b i := fun k ↦
    explicitDCASeq_mem Q q hne hclosed hconv ρ hx0 k
  let c₀ : ℝ := (ρ - max hQ.maxEigenvalue 0) / 2
  have hc₀_pos : 0 < c₀ := by
    have hmax : max hQ.maxEigenvalue 0 < ρ := max_lt hρ_eig hρ_pos
    dsimp [c₀]
    linarith
  have hdec : ∀ k : ℕ, quadProgObjective Q q (x (k + 1)) + c₀ * ‖x (k + 1) - x k‖ ^ 2 ≤
      quadProgObjective Q q (x k) := fun k ↦ by
    simpa [x, explicitDCASeq_succ] using
      explicitDCAStep_sufficient_decrease hQ q hne hclosed hconv hρ_pos (hx_mem k)
  obtain ⟨xStar, _hxStar_mem, hxStar_min⟩ := hexists_min
  have hx_bdd : ∃ m₀ : ℝ, ∀ k : ℕ, m₀ ≤ quadProgObjective Q q (x k) :=
    ⟨quadProgObjective Q q xStar, fun k ↦ hxStar_min (hx_mem k)⟩
  let Qop : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin Q).toContinuousLinearMap
  let c₁ : ℝ := ‖Qop‖ + ρ + 1
  have hc₁_pos : 0 < c₁ := by positivity
  have hdual : ∀ k : ℕ,
      ∃ r : EuclideanSpace ℝ (Fin n), ‖r‖ ≤ c₁ * ‖x (k + 1) - x k‖ ∧
        ∀ y : EuclideanSpace ℝ (Fin n), (∀ i, ⟪a i, y⟫_ℝ ≤ b i) →
          ⟪-(Matrix.toEuclideanLin Q (x (k + 1)) + q + r), y - x (k + 1)⟫_ℝ ≤ 0 := by
    intro k
    let r : EuclideanSpace ℝ (Fin n) :=
      ρ • (x (k + 1) - x k) - Matrix.toEuclideanLin Q (x (k + 1) - x k)
    refine ⟨r, ?_, fun y hy ↦ ?_⟩
    · calc ‖r‖
          ≤ ‖ρ • (x (k + 1) - x k)‖ + ‖Qop (x (k + 1) - x k)‖ := norm_sub_le _ _
        _ ≤ ρ * ‖x (k + 1) - x k‖ + ‖Qop‖ * ‖x (k + 1) - x k‖ := by
            gcongr
            · rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]
            · exact Qop.le_opNorm _
        _ ≤ c₁ * ‖x (k + 1) - x k‖ := by
            dsimp [c₁]
            nlinarith [norm_nonneg (x (k + 1) - x k)]
    · have hproj :=
        inner_sub_metricProj_le_zero hne hclosed hconv
          (x k - ρ⁻¹ • (Matrix.toEuclideanLin Q (x k) + q)) hy
      have hx_succ :
          metricProj C (x k - ρ⁻¹ • (Matrix.toEuclideanLin Q (x k) + q)) = x (k + 1) := by
        simp [x, explicitDCASeq_succ, explicitDCAStep_def]
      rw [hx_succ] at hproj
      have hvec :
          -(Matrix.toEuclideanLin Q (x (k + 1)) + q + r) =
            ρ • (x k - ρ⁻¹ • (Matrix.toEuclideanLin Q (x k) + q) - x (k + 1)) := by
        dsimp [r]
        simp only [smul_sub]
        have hinv : ρ • (ρ⁻¹ • (Matrix.toEuclideanLin Q (x k) + q)) =
            Matrix.toEuclideanLin Q (x k) + q := by
          rw [smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul]
        rw [hinv, map_sub]
        module
      rw [hvec, real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos hρ_pos.le hproj
  exact rLinear_of_polyhedral_kkt_sequence hQ q a b hx_mem hc₀_pos hdec hx_bdd hc₁_pos hdual

/-- **Global $R$-linear convergence of implicit DCA on polyhedral convex sets** (T. H. Cuong,
Y. Lim, and N. D. Yen, *On a solution method in indefinite quadratic programming under linear
constraints*, Optimization 73 (2024), 1087–1112, Theorem 3.3): if `Q` is a real symmetric `n × n`
matrix (`n ≥ 1`), `C` is a nonempty closed convex polyhedron (`TauCeti.IsConvexPolyhedron C`),
`ρ > 0` satisfies `-hQ.minEigenvalue < ρ`, and `Optimization.quadProgObjective Q q` admits a global
minimizer on `C`, then for every initial point `x0 ∈ C` the implicit DCA sequence
`implicitDCASeq Q q C ρ x0` converges $R$-linearly (`Optimization.ConvergesRLinearlyTo`) to a
Karush–Kuhn–Tucker point `xBar ∈ kktPointSet Q q C`. -/
theorem cuong_lim_yen_dca_implicit_polyhedral_rLinear
    {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (q : EuclideanSpace ℝ (Fin n)) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (hpoly : TauCeti.IsConvexPolyhedron C) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_eig : -hQ.minEigenvalue < ρ)
    (hexists_min : ∃ xStar ∈ C, IsMinOn (quadProgObjective Q q) C xStar)
    {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ C) :
    ∃ xBar ∈ kktPointSet Q q C, ConvergesRLinearlyTo (implicitDCASeq Q q C ρ x0) xBar := by
  obtain ⟨m, a, b, hC_eq⟩ := TauCeti.isConvexPolyhedron_iff_exists_inner_le.mp hpoly
  subst hC_eq
  let C : Set (EuclideanSpace ℝ (Fin n)) := {z | ∀ i, ⟪a i, z⟫_ℝ ≤ b i}
  have hρ_sym : -(Matrix.isHermitian_symPart Q).minEigenvalue < ρ := by
    have hsym := symPart_eq_self_of_isHermitian hQ
    have heig : (Matrix.isHermitian_symPart Q).minEigenvalue = hQ.minEigenvalue :=
      Matrix.IsHermitian.minEigenvalue_congr hsym (Matrix.isHermitian_symPart Q) hQ
    linarith
  let x : ℕ → EuclideanSpace ℝ (Fin n) := implicitDCASeq Q q C ρ x0
  have hx_mem : ∀ k : ℕ, ∀ i : Fin m, ⟪a i, x k⟫_ℝ ≤ b i := fun k ↦
    implicitDCASeq_mem Q q hne hclosed hconv hρ_sym hx0 k
  have hdec : ∀ k : ℕ, quadProgObjective Q q (x (k + 1)) + (ρ / 2 : ℝ) * ‖x (k + 1) - x k‖ ^ 2 ≤
      quadProgObjective Q q (x k) := fun k ↦ by
    simpa [x, implicitDCASeq_succ] using
      implicitDCAStep_sufficient_decrease hQ q hne hclosed hconv hρ_eig (hx_mem k)
  obtain ⟨xStar, _hxStar_mem, hxStar_min⟩ := hexists_min
  have hx_bdd : ∃ m₀ : ℝ, ∀ k : ℕ, m₀ ≤ quadProgObjective Q q (x k) :=
    ⟨quadProgObjective Q q xStar, fun k ↦ hxStar_min (hx_mem k)⟩
  have hdual : ∀ k : ℕ,
      ∃ r : EuclideanSpace ℝ (Fin n), ‖r‖ ≤ ρ * ‖x (k + 1) - x k‖ ∧
        ∀ y : EuclideanSpace ℝ (Fin n), (∀ i, ⟪a i, y⟫_ℝ ≤ b i) →
          ⟪-(Matrix.toEuclideanLin Q (x (k + 1)) + q + r), y - x (k + 1)⟫_ℝ ≤ 0 := by
    intro k
    refine ⟨ρ • (x (k + 1) - x k), ?_, fun y hy ↦ ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]
    · have hvi :=
        inner_implicitDCAStep_nonneg Q q hne hclosed hconv hρ_sym (x k) hy
      have hsym := symPart_eq_self_of_isHermitian hQ
      rw [hsym] at hvi
      change 0 ≤ ⟪Matrix.toEuclideanLin Q (x (k + 1)) + q + ρ • (x (k + 1) - x k),
        y - x (k + 1)⟫_ℝ at hvi
      rw [inner_neg_left, neg_nonpos]
      exact hvi
  exact rLinear_of_polyhedral_kkt_sequence hQ q a b hx_mem (half_pos hρ_pos) hdec hx_bdd hρ_pos
    hdual

end PolyhedralConvergenceTheorems

end PaperLib.Optimization
