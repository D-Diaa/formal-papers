/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SymplecticSpinorCharpoly
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Infinitesimal Symplectic Rank, Trace Nondegeneracy, and Polynomial Borel Contraction

Establishes the $10$-parameter $R$-linear coordinate equivalence on the genus-$2$ symplectic Lie
submodule $\mathfrak{sp}_4(R)$, proves rank $10$ and nondegeneracy of the matrix trace pairing
$(X, Y) \mapsto \mathrm{tr}(X Y)$ whenever $2$ is regular, and shows that the polynomial torus
contraction `borelContract4` deforms any upper-triangular symplectic Borel matrix $B$ through
symplectic similitudes over $R[X]$ from $B$ at $X = 1$ to its diagonal torus component at $X = 0$,
proved under standard Lean axioms.

## Main definitions

* `sp4LieSubmodule`: Lie algebra $\mathfrak{sp}_4(R) = \{X \in M_4(R) \mid X^T J_4 + J_4 X = 0\}$
  as an $R$-submodule of $M_4(R)$.
* `IsUpperSymplecticBorel4`: upper-triangular symplectic Borel similitude predicate on $4 \times 4$
  matrices.
* `borelContract4`: polynomial torus contraction $B(X)_{i, j} = B_{i, j} X^{j - i}$ ($i \le j$) in
  $M_4(R[X])$.

## Main results

* `exists_sp4_coord_equiv`: $R$-linear coordinate isomorphism $R^{10} \simeq_R \mathfrak{sp}_4(R)$
  and split quadratic trace identity.
* `finrank_sp4LieSubmodule`: rank $10$ of $\mathfrak{sp}_4(R)$ under the strong rank condition.
* `eq_zero_of_sp4_trace_zero`: trace-pairing nondegeneracy on $\mathfrak{sp}_4(R)$ when $2 \ne 0$.
* `borelContract4_symplectic`, `borelContract4_eval_one`, `borelContract4_eval_zero`: symplectic
  similitude preservation and endpoint specializations at $X = 1$ and $X = 0$.
* `sp4Lie_finrank_and_borelContract_similitude`: combined $\mathfrak{sp}_4(\mathbb{F}_\ell)$
  ($\ell \ge 5$) rank, trace nondegeneracy, and Borel torus contraction theorem.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course*, Springer, 2004, Lecture 16.
* R. Weissauer, *Endoscopy for $\mathrm{GSp}(4)$ and the Cohomology of Siegel Modular Threefolds*,
  Lecture Notes in Mathematics **1968**, Springer-Verlag, Berlin, 2009,
  DOI 10.1007/978-3-540-89306-6.
* B. Roberts and R. Schmidt, *Local Newforms for $\mathrm{GSp}(4)$*, Lecture Notes in Mathematics
  **1918**, Springer, 2007, Chapter 2.
-/

public section

noncomputable section

namespace PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SiegelBorelContraction

open Matrix SymplecticSpinorCharpoly
open scoped BigOperators Polynomial

/-! ### 1. Symplectic Lie Submodule, Upper Borel Predicate, and Torus Contraction -/

/-- Lie algebra $\mathfrak{sp}_4(R) = \{X \in M_4(R) \mid X^T J_4 + J_4 X = 0\}$ as an
`R`-submodule of `Matrix (Fin 4) (Fin 4) R`. -/
@[expose]
def sp4LieSubmodule (R : Type*) [CommRing R] : Submodule R (Matrix (Fin 4) (Fin 4) R) where
  carrier := {X | X.transpose * symplecticJ4 R + symplecticJ4 R * X = 0}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change (X + Y).transpose * symplecticJ4 R + symplecticJ4 R * (X + Y) = 0
    have hexp :
        (X + Y).transpose * symplecticJ4 R + symplecticJ4 R * (X + Y) =
          (X.transpose * symplecticJ4 R + symplecticJ4 R * X) +
            (Y.transpose * symplecticJ4 R + symplecticJ4 R * Y) := by
      rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
      abel
    rw [hexp, hX, hY, add_zero]
  smul_mem' c {X} hX := by
    change (c • X).transpose * symplecticJ4 R + symplecticJ4 R * (c • X) = 0
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX, smul_zero]

/-- Upper-triangular symplectic Borel predicate on $4 \times 4$ matrices with unit similitude. -/
@[expose]
def IsUpperSymplecticBorel4 {R : Type*} [CommRing R] (B : Matrix (Fin 4) (Fin 4) R) (ν : Rˣ) :
    Prop :=
  (∀ i j : Fin 4, j < i → B i j = 0) ∧ IsSymplecticSimilitude4 B (ν : R)

/-- Identity matrix producer for `IsUpperSymplecticBorel4` over any commutative ring `R`. -/
theorem isUpperSymplecticBorel4_one (R : Type*) [CommRing R] :
    IsUpperSymplecticBorel4 (1 : Matrix (Fin 4) (Fin 4) R) 1 := by
  refine ⟨fun i j hij ↦ Matrix.one_apply_ne (ne_of_gt hij), ?_⟩
  change (1 : Matrix (Fin 4) (Fin 4) R).transpose * symplecticJ4 R * 1 =
    ((1 : Rˣ) : R) • symplecticJ4 R
  rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Units.val_one, one_smul]

/-- Polynomial torus contraction mapping an upper-triangular $4 \times 4$ matrix $B$ over $R$ to
$B(X)_{i, j} = B_{i, j} X^{j - i}$ ($i \le j$) in `Matrix (Fin 4) (Fin 4) R[X]`. -/
@[expose]
def borelContract4 {R : Type*} [CommRing R] (B : Matrix (Fin 4) (Fin 4) R) :
    Matrix (Fin 4) (Fin 4) R[X] :=
  Matrix.of fun i j ↦ if i ≤ j then Polynomial.C (B i j) * Polynomial.X ^ (j.1 - i.1) else 0

/-! ### 2. Coordinate Equivalence, Rank $10$, and Trace Pairing Nondegeneracy -/

private theorem of_fin_four {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i := by
  intro i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3

private theorem of_fin_ten {P : Fin 10 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) : ∀ i : Fin 10, P i := by
  intro i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3
  | ⟨4, _⟩ => exact h4
  | ⟨5, _⟩ => exact h5
  | ⟨6, _⟩ => exact h6
  | ⟨7, _⟩ => exact h7
  | ⟨8, _⟩ => exact h8
  | ⟨9, _⟩ => exact h9

private theorem j4_mul_apply {R : Type*} [CommRing R] (X : Matrix (Fin 4) (Fin 4) R) :
    (∀ j : Fin 4, (symplecticJ4 R * X) 0 j = X 3 j) ∧
    (∀ j : Fin 4, (symplecticJ4 R * X) 1 j = X 2 j) ∧
    (∀ j : Fin 4, (symplecticJ4 R * X) 2 j = -X 1 j) ∧
    (∀ j : Fin 4, (symplecticJ4 R * X) 3 j = -X 0 j) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_four]
    change (0 : R) * X 0 j + 0 * X 1 j + 0 * X 2 j + 1 * X 3 j = X 3 j
    ring
  · rw [Matrix.mul_apply, Fin.sum_univ_four]
    change (0 : R) * X 0 j + 0 * X 1 j + 1 * X 2 j + 0 * X 3 j = X 2 j
    ring
  · rw [Matrix.mul_apply, Fin.sum_univ_four]
    change (0 : R) * X 0 j + (-1) * X 1 j + 0 * X 2 j + 0 * X 3 j = -X 1 j
    ring
  · rw [Matrix.mul_apply, Fin.sum_univ_four]
    change (-1 : R) * X 0 j + 0 * X 1 j + 0 * X 2 j + 0 * X 3 j = -X 0 j
    ring

private theorem mul_j4_apply {R : Type*} [CommRing R] (X : Matrix (Fin 4) (Fin 4) R) :
    (∀ i : Fin 4, (X.transpose * symplecticJ4 R) i 0 = -X 3 i) ∧
    (∀ i : Fin 4, (X.transpose * symplecticJ4 R) i 1 = -X 2 i) ∧
    (∀ i : Fin 4, (X.transpose * symplecticJ4 R) i 2 = X 1 i) ∧
    (∀ i : Fin 4, (X.transpose * symplecticJ4 R) i 3 = X 0 i) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_four]
    change X 0 i * (0 : R) + X 1 i * 0 + X 2 i * 0 + X 3 i * (-1) = -X 3 i
    ring
  · rw [Matrix.mul_apply, Fin.sum_univ_four]
    change X 0 i * (0 : R) + X 1 i * 0 + X 2 i * (-1) + X 3 i * 0 = -X 2 i
    ring
  · rw [Matrix.mul_apply, Fin.sum_univ_four]
    change X 0 i * (0 : R) + X 1 i * 1 + X 2 i * 0 + X 3 i * 0 = X 1 i
    ring
  · rw [Matrix.mul_apply, Fin.sum_univ_four]
    change X 0 i * (1 : R) + X 1 i * 0 + X 2 i * 0 + X 3 i * 0 = X 0 i
    ring

private theorem transpose_mul_j4_apply {R : Type*} [CommRing R]
    (X : Matrix (Fin 4) (Fin 4) R) (i : Fin 4) :
    ∀ j : Fin 4, (X.transpose * symplecticJ4 R) i j = -(symplecticJ4 R * X) j i := by
  have hmul := mul_j4_apply X
  have hj := j4_mul_apply X
  refine of_fin_four ?_ ?_ ?_ ?_
  · rw [hmul.1 i, hj.1 i]
  · rw [hmul.2.1 i, hj.2.1 i]
  · rw [hmul.2.2.1 i, hj.2.2.1 i, neg_neg]
  · rw [hmul.2.2.2 i, hj.2.2.2 i, neg_neg]

private theorem eq_of_j4_mul_eq {R : Type*} [CommRing R]
    {M N : Matrix (Fin 4) (Fin 4) R} (h : symplecticJ4 R * M = symplecticJ4 R * N) :
    M = N := by
  have hM := j4_mul_apply M
  have hN := j4_mul_apply N
  apply Matrix.ext
  refine of_fin_four (fun j ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_)
  · have h3 : (symplecticJ4 R * M) 3 j = (symplecticJ4 R * N) 3 j := congrFun (congrFun h 3) j
    rw [hM.2.2.2 j, hN.2.2.2 j] at h3
    exact neg_inj.mp h3
  · have h2 : (symplecticJ4 R * M) 2 j = (symplecticJ4 R * N) 2 j := congrFun (congrFun h 2) j
    rw [hM.2.2.1 j, hN.2.2.1 j] at h2
    exact neg_inj.mp h2
  · have h1 : (symplecticJ4 R * M) 1 j = (symplecticJ4 R * N) 1 j := congrFun (congrFun h 1) j
    rw [hM.2.1 j, hN.2.1 j] at h1
    exact h1
  · have h0 : (symplecticJ4 R * M) 0 j = (symplecticJ4 R * N) 0 j := congrFun (congrFun h 0) j
    rw [hM.1 j, hN.1 j] at h0
    exact h0

private theorem mem_sp4LieSubmodule_iff {R : Type*} [CommRing R]
    (X : Matrix (Fin 4) (Fin 4) R) :
    X ∈ sp4LieSubmodule R ↔
      ∀ i j : Fin 4, (symplecticJ4 R * X) i j = (symplecticJ4 R * X) j i := by
  constructor
  · intro hX i j
    have hij : (X.transpose * symplecticJ4 R + symplecticJ4 R * X) i j = 0 :=
      congrFun (congrFun hX i) j
    rw [Matrix.add_apply, transpose_mul_j4_apply X i j] at hij
    exact (neg_add_eq_zero.mp hij).symm
  · intro hsym
    change X.transpose * symplecticJ4 R + symplecticJ4 R * X = 0
    apply Matrix.ext
    intro i j
    rw [Matrix.add_apply, transpose_mul_j4_apply X i j, hsym i j, neg_add_cancel]
    rfl

/-- Explicit $R$-linear coordinate equivalence $R^{10} \simeq_R \mathfrak{sp}_4(R)$ over any
commutative ring $R$, together with the split quadratic expression for the matrix trace pairing
$\mathrm{tr}(e(v) e(w))$. -/
theorem exists_sp4_coord_equiv (R : Type*) [CommRing R] :
    ∃ e : (Fin 10 → R) ≃ₗ[R] sp4LieSubmodule R,
      ∀ v w : Fin 10 → R,
        ((e v : Matrix (Fin 4) (Fin 4) R) * (e w : Matrix (Fin 4) (Fin 4) R)).trace =
          -(v 0 * w 9) - 2 * (v 1 * w 8) + 2 * (v 2 * w 6) + 2 * (v 3 * w 3) -
            v 4 * w 7 + 2 * (v 5 * w 5) + 2 * (v 6 * w 2) - v 7 * w 4 -
            2 * (v 8 * w 1) - v 9 * w 0 := by
  let matOf : (Fin 10 → R) → Matrix (Fin 4) (Fin 4) R := fun v ↦
    Matrix.of ![![-v 3, -v 6, -v 8, -v 9],
                ![-v 2, -v 5, -v 7, -v 8],
                ![ v 1,  v 4,  v 5,  v 6],
                ![ v 0,  v 1,  v 2,  v 3]]
  let symOf : (Fin 10 → R) → Matrix (Fin 4) (Fin 4) R := fun v ↦
    Matrix.of ![![v 0, v 1, v 2, v 3],
                ![v 1, v 4, v 5, v 6],
                ![v 2, v 5, v 7, v 8],
                ![v 3, v 6, v 8, v 9]]
  let coordOf : Matrix (Fin 4) (Fin 4) R → (Fin 10 → R) := fun X ↦
    ![X 3 0, X 3 1, X 3 2, X 3 3, X 2 1, X 2 2, X 2 3, -X 1 2, -X 1 3, -X 0 3]
  have hj_matOf : ∀ v : Fin 10 → R, symplecticJ4 R * matOf v = symOf v := by
    intro v
    have hj := j4_mul_apply (matOf v)
    apply Matrix.ext
    refine of_fin_four ?_ ?_ ?_ ?_
    · exact of_fin_four (hj.1 0) (hj.1 1) (hj.1 2) (hj.1 3)
    · exact of_fin_four (hj.2.1 0) (hj.2.1 1) (hj.2.1 2) (hj.2.1 3)
    · exact of_fin_four
        ((hj.2.2.1 0).trans (neg_neg _)) ((hj.2.2.1 1).trans (neg_neg _))
        ((hj.2.2.1 2).trans (neg_neg _)) ((hj.2.2.1 3).trans (neg_neg _))
    · exact of_fin_four
        ((hj.2.2.2 0).trans (neg_neg _)) ((hj.2.2.2 1).trans (neg_neg _))
        ((hj.2.2.2 2).trans (neg_neg _)) ((hj.2.2.2 3).trans (neg_neg _))
  have hsymOf : ∀ (v : Fin 10 → R) (i j : Fin 4), symOf v i j = symOf v j i := by
    intro v
    exact of_fin_four
      (of_fin_four rfl rfl rfl rfl)
      (of_fin_four rfl rfl rfl rfl)
      (of_fin_four rfl rfl rfl rfl)
      (of_fin_four rfl rfl rfl rfl)
  have hmem : ∀ v : Fin 10 → R, matOf v ∈ sp4LieSubmodule R := by
    intro v
    rw [mem_sp4LieSubmodule_iff, hj_matOf v]
    exact hsymOf v
  have hleft : ∀ X : sp4LieSubmodule R,
      (⟨matOf (coordOf X.1), hmem (coordOf X.1)⟩ : sp4LieSubmodule R) = X := by
    intro X
    apply Subtype.ext
    apply eq_of_j4_mul_eq
    rw [hj_matOf (coordOf X.1)]
    have hsym := (mem_sp4LieSubmodule_iff X.1).mp X.2
    have hj := j4_mul_apply X.1
    apply Matrix.ext
    refine of_fin_four ?_ ?_ ?_ ?_
    · exact of_fin_four (hj.1 0).symm (hj.1 1).symm (hj.1 2).symm (hj.1 3).symm
    · refine of_fin_four ?_ (hj.2.1 1).symm (hj.2.1 2).symm (hj.2.1 3).symm
      exact ((hsym 1 0).trans (hj.1 1)).symm
    · refine of_fin_four ?_ ?_ (hj.2.2.1 2).symm (hj.2.2.1 3).symm
      · exact ((hsym 2 0).trans (hj.1 2)).symm
      · exact ((hsym 2 1).trans (hj.2.1 2)).symm
    · refine of_fin_four ?_ ?_ ?_ (hj.2.2.2 3).symm
      · exact ((hsym 3 0).trans (hj.1 3)).symm
      · exact ((hsym 3 1).trans (hj.2.1 3)).symm
      · exact ((hsym 3 2).trans (hj.2.2.1 3)).symm
  have hright : ∀ v : Fin 10 → R, coordOf (matOf v) = v := by
    intro v
    apply funext
    exact of_fin_ten rfl rfl rfl rfl rfl rfl rfl (neg_neg _) (neg_neg _) (neg_neg _)
  let toCoordEquiv : sp4LieSubmodule R ≃ₗ[R] (Fin 10 → R) :=
    { toFun := fun X ↦ coordOf X.1
      map_add' := fun X Y ↦ by
        apply funext
        exact of_fin_ten rfl rfl rfl rfl rfl rfl rfl (neg_add _ _) (neg_add _ _) (neg_add _ _)
      map_smul' := fun c X ↦ by
        apply funext
        exact of_fin_ten rfl rfl rfl rfl rfl rfl rfl
          (smul_neg c _).symm (smul_neg c _).symm (smul_neg c _).symm
      invFun := fun v ↦ ⟨matOf v, hmem v⟩
      left_inv := hleft
      right_inv := hright }
  refine ⟨toCoordEquiv.symm, fun v w ↦ ?_⟩
  change (matOf v * matOf w).trace = _
  rw [Matrix.trace, Fin.sum_univ_four]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four]
  change (-v 3 * -w 3 + -v 6 * -w 2 + -v 8 * w 1 + -v 9 * w 0) +
      (-v 2 * -w 6 + -v 5 * -w 5 + -v 7 * w 4 + -v 8 * w 1) +
      (v 1 * -w 8 + v 4 * -w 7 + v 5 * w 5 + v 6 * w 2) +
      (v 0 * -w 9 + v 1 * -w 8 + v 2 * w 6 + v 3 * w 3) = _
  ring

/-- Over any commutative ring satisfying the strong rank condition, the symplectic Lie submodule
$\mathfrak{sp}_4(R)$ is free of rank $10$. -/
theorem finrank_sp4LieSubmodule (R : Type*) [CommRing R] [StrongRankCondition R] :
    Module.finrank R (sp4LieSubmodule R) = 10 := by
  obtain ⟨e, -⟩ := exists_sp4_coord_equiv R
  rw [← e.finrank_eq, Module.finrank_fin_fun]

/-- Over any commutative domain in which $2 \ne 0$, the trace bilinear pairing $(X, Y) \mapsto
\mathrm{tr}(X Y)$ on $\mathfrak{sp}_4(R)$ has trivial left radical. -/
theorem eq_zero_of_sp4_trace_zero {R : Type*} [CommRing R]
    [NoZeroDivisors R] (htwo : (2 : R) ≠ 0) {X : Matrix (Fin 4) (Fin 4) R}
    (hX : X ∈ sp4LieSubmodule R)
    (htr : ∀ Y ∈ sp4LieSubmodule R, (X * Y).trace = 0) :
    X = 0 := by
  obtain ⟨e, hform⟩ := exists_sp4_coord_equiv R
  let v : Fin 10 → R := e.symm ⟨X, hX⟩
  have hev : (e v : Matrix (Fin 4) (Fin 4) R) = X :=
    congrArg Subtype.val (e.apply_symm_apply ⟨X, hX⟩)
  have hpair : ∀ w : Fin 10 → R,
      -(v 0 * w 9) - 2 * (v 1 * w 8) + 2 * (v 2 * w 6) + 2 * (v 3 * w 3) -
        v 4 * w 7 + 2 * (v 5 * w 5) + 2 * (v 6 * w 2) - v 7 * w 4 -
        2 * (v 8 * w 1) - v 9 * w 0 = 0 := by
    intro w
    rw [← hform v w, hev]
    exact htr (e w).1 (e w).2
  have hlin : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : R,
      -(v 0 * a9) - 2 * (v 1 * a8) + 2 * (v 2 * a6) + 2 * (v 3 * a3) -
        v 4 * a7 + 2 * (v 5 * a5) + 2 * (v 6 * a2) - v 7 * a4 -
        2 * (v 8 * a1) - v 9 * a0 = 0 :=
    fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 ↦ hpair ![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
  have eq_zero_of_two_mul : ∀ x : R, 2 * x = 0 → x = 0 := fun x hx ↦
    (mul_eq_zero.mp hx).resolve_left htwo
  have hv0 : v 0 = 0 := by linear_combination -hlin 0 0 0 0 0 0 0 0 0 1
  have hv1 : v 1 = 0 := eq_zero_of_two_mul _ (by linear_combination -hlin 0 0 0 0 0 0 0 0 1 0)
  have hv2 : v 2 = 0 := eq_zero_of_two_mul _ (by linear_combination hlin 0 0 0 0 0 0 1 0 0 0)
  have hv3 : v 3 = 0 := eq_zero_of_two_mul _ (by linear_combination hlin 0 0 0 1 0 0 0 0 0 0)
  have hv4 : v 4 = 0 := by linear_combination -hlin 0 0 0 0 0 0 0 1 0 0
  have hv5 : v 5 = 0 := eq_zero_of_two_mul _ (by linear_combination hlin 0 0 0 0 0 1 0 0 0 0)
  have hv6 : v 6 = 0 := eq_zero_of_two_mul _ (by linear_combination hlin 0 0 1 0 0 0 0 0 0 0)
  have hv7 : v 7 = 0 := by linear_combination -hlin 0 0 0 0 1 0 0 0 0 0
  have hv8 : v 8 = 0 := eq_zero_of_two_mul _ (by linear_combination -hlin 0 1 0 0 0 0 0 0 0 0)
  have hv9 : v 9 = 0 := by linear_combination -hlin 1 0 0 0 0 0 0 0 0 0
  have hv : v = 0 := by
    apply funext
    exact of_fin_ten hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 hv9
  rw [← hev, hv, map_zero, Submodule.coe_zero]

/-! ### 3. Polynomial Borel Contraction and Endpoint Specializations -/

private theorem symplecticJ4_eq_zero_of_add_ne_three {R : Type*} [CommRing R] :
    ∀ i j : Fin 4, i.1 + j.1 ≠ 3 → symplecticJ4 R i j = 0 :=
  of_fin_four
    (of_fin_four (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ False.elim (h rfl)))
    (of_fin_four (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ False.elim (h rfl)) (fun _ ↦ rfl))
    (of_fin_four (fun _ ↦ rfl) (fun h ↦ False.elim (h rfl)) (fun _ ↦ rfl) (fun _ ↦ rfl))
    (of_fin_four (fun h ↦ False.elim (h rfl)) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl))

private theorem symplecticJ4_map_C (R : Type*) [CommRing R] :
    (symplecticJ4 R).map Polynomial.C = symplecticJ4 R[X] := by
  have h0 : Polynomial.C (0 : R) = (0 : R[X]) := map_zero Polynomial.C
  have h1 : Polynomial.C (1 : R) = (1 : R[X]) := map_one Polynomial.C
  have hneg : Polynomial.C (-1 : R) = (-1 : R[X]) := by
    rw [map_neg, map_one]
  apply Matrix.ext
  exact of_fin_four
    (of_fin_four h0 h0 h0 h1)
    (of_fin_four h0 h0 h1 h0)
    (of_fin_four h0 hneg h0 h0)
    (of_fin_four hneg h0 h0 h0)

private theorem x_pow_j4_entry {R : Type*} [CommRing R] (i j : Fin 4) :
    ((Polynomial.X : R[X]) ^ i.1 * symplecticJ4 R[X] i j) *
        (Polynomial.X : R[X]) ^ j.1 =
      (Polynomial.X : R[X]) ^ 3 * symplecticJ4 R[X] i j := by
  by_cases h : i.1 + j.1 = 3
  · calc ((Polynomial.X : R[X]) ^ i.1 * symplecticJ4 R[X] i j) * (Polynomial.X : R[X]) ^ j.1
        = ((Polynomial.X : R[X]) ^ i.1 * (Polynomial.X : R[X]) ^ j.1) *
            symplecticJ4 R[X] i j := by ring
      _ = (Polynomial.X : R[X]) ^ (i.1 + j.1) * symplecticJ4 R[X] i j := by rw [← pow_add]
      _ = (Polynomial.X : R[X]) ^ 3 * symplecticJ4 R[X] i j := by rw [h]
  · rw [symplecticJ4_eq_zero_of_add_ne_three i j h]
    ring

private theorem eq_of_X_pow_three_smul_eq {R : Type*} [CommRing R]
    {M N : Matrix (Fin 4) (Fin 4) R[X]}
    (h : (Polynomial.X ^ 3 : R[X]) • M = (Polynomial.X ^ 3 : R[X]) • N) :
    M = N := by
  apply Matrix.ext
  intro i j
  ext n
  have hij : (Polynomial.X : R[X]) ^ 3 * M i j = (Polynomial.X : R[X]) ^ 3 * N i j :=
    congrFun (congrFun h i) j
  rw [← Polynomial.coeff_X_pow_mul (M i j) 3 n, hij, Polynomial.coeff_X_pow_mul]

/-- For every upper-triangular symplectic Borel matrix $B \in \mathrm{GSp}_4(R)$ with similitude
multiplier $\nu \in R^\times$, the polynomial torus contraction `borelContract4 B` is a
symplectic similitude over $R[X]$ with constant multiplier $C(\nu)$. -/
theorem borelContract4_symplectic {R : Type*} [CommRing R]
    (B : Matrix (Fin 4) (Fin 4) R) (ν : Rˣ) (hB : IsUpperSymplecticBorel4 B ν) :
    IsSymplecticSimilitude4 (borelContract4 B) (Polynomial.C (ν : R)) := by
  let T : Matrix (Fin 4) (Fin 4) R[X] :=
    Matrix.diagonal (fun i : Fin 4 ↦ (Polynomial.X : R[X]) ^ i.1)
  have hinter : T * borelContract4 B = B.map Polynomial.C * T := by
    apply Matrix.ext
    intro i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    change (Polynomial.X : R[X]) ^ i.1 *
        (if i ≤ j then Polynomial.C (B i j) * Polynomial.X ^ (j.1 - i.1) else 0) =
      Polynomial.C (B i j) * (Polynomial.X : R[X]) ^ j.1
    by_cases hij : i ≤ j
    · simp only [hij, ↓reduceIte]
      have hle : i.1 ≤ j.1 := hij
      calc (Polynomial.X : R[X]) ^ i.1 *
              (Polynomial.C (B i j) * (Polynomial.X : R[X]) ^ (j.1 - i.1))
          = Polynomial.C (B i j) *
              ((Polynomial.X : R[X]) ^ i.1 * (Polynomial.X : R[X]) ^ (j.1 - i.1)) := by ring
        _ = Polynomial.C (B i j) * (Polynomial.X : R[X]) ^ (i.1 + (j.1 - i.1)) := by
            rw [← pow_add]
        _ = Polynomial.C (B i j) * (Polynomial.X : R[X]) ^ j.1 := by
            rw [Nat.add_sub_of_le hle]
    · simp only [hij, ↓reduceIte, hB.1 i j (lt_of_not_ge hij), map_zero, mul_zero, zero_mul]
  have hTJ : T.transpose * symplecticJ4 R[X] * T =
      (Polynomial.X ^ 3 : R[X]) • symplecticJ4 R[X] := by
    apply Matrix.ext
    intro i j
    rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact x_pow_j4_entry i j
  have hBC : (B.map Polynomial.C).transpose * symplecticJ4 R[X] * B.map Polynomial.C =
      Polynomial.C (ν : R) • symplecticJ4 R[X] := by
    have hsim : B.transpose * symplecticJ4 R * B = (ν : R) • symplecticJ4 R := hB.2
    rw [← symplecticJ4_map_C R, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hsim]
    apply Matrix.ext
    intro i j
    change Polynomial.C ((ν : R) * symplecticJ4 R i j) =
      Polynomial.C (ν : R) * Polynomial.C (symplecticJ4 R i j)
    exact map_mul Polynomial.C (ν : R) (symplecticJ4 R i j)
  change (borelContract4 B).transpose * symplecticJ4 R[X] * borelContract4 B =
    Polynomial.C (ν : R) • symplecticJ4 R[X]
  apply eq_of_X_pow_three_smul_eq
  calc (Polynomial.X ^ 3 : R[X]) •
          ((borelContract4 B).transpose * symplecticJ4 R[X] * borelContract4 B)
      = (borelContract4 B).transpose *
          ((Polynomial.X ^ 3 : R[X]) • symplecticJ4 R[X]) * borelContract4 B := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = (borelContract4 B).transpose * (T.transpose * symplecticJ4 R[X] * T) *
          borelContract4 B := by
        rw [hTJ]
    _ = (T * borelContract4 B).transpose * symplecticJ4 R[X] *
          (T * borelContract4 B) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (B.map Polynomial.C * T).transpose * symplecticJ4 R[X] *
          (B.map Polynomial.C * T) := by
        rw [hinter]
    _ = T.transpose *
          ((B.map Polynomial.C).transpose * symplecticJ4 R[X] * B.map Polynomial.C) * T := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = T.transpose * (Polynomial.C (ν : R) • symplecticJ4 R[X]) * T := by
        rw [hBC]
    _ = Polynomial.C (ν : R) • (T.transpose * symplecticJ4 R[X] * T) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = Polynomial.C (ν : R) • ((Polynomial.X ^ 3 : R[X]) • symplecticJ4 R[X]) := by
        rw [hTJ]
    _ = (Polynomial.X ^ 3 : R[X]) • (Polynomial.C (ν : R) • symplecticJ4 R[X]) :=
        smul_comm _ _ _

/-- Specializing `borelContract4 B` at $X = 1$ recovers any upper-triangular matrix $B$. -/
theorem borelContract4_eval_one {R : Type*} [CommRing R]
    (B : Matrix (Fin 4) (Fin 4) R) (hupper : ∀ i j : Fin 4, j < i → B i j = 0) :
    Matrix.map (borelContract4 B) (Polynomial.evalRingHom 1) = B := by
  apply Matrix.ext
  intro i j
  change Polynomial.eval 1
      (if i ≤ j then Polynomial.C (B i j) * Polynomial.X ^ (j.1 - i.1) else 0) = B i j
  by_cases hij : i ≤ j
  · simp only [hij, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, mul_one]
  · simp only [hij, ↓reduceIte, Polynomial.eval_zero, hupper i j (lt_of_not_ge hij)]

/-- Specializing `borelContract4 B` at $X = 0$ projects $B$ onto its diagonal torus
component $\mathrm{diag}(B_{0, 0}, B_{1, 1}, B_{2, 2}, B_{3, 3})$. -/
theorem borelContract4_eval_zero {R : Type*} [CommRing R]
    (B : Matrix (Fin 4) (Fin 4) R) :
    Matrix.map (borelContract4 B) (Polynomial.evalRingHom 0) =
      Matrix.diagonal (fun i ↦ B i i) := by
  apply Matrix.ext
  intro i j
  change Polynomial.eval 0
      (if i ≤ j then Polynomial.C (B i j) * Polynomial.X ^ (j.1 - i.1) else 0) =
    Matrix.diagonal (fun k ↦ B k k) i j
  by_cases heq : i = j
  · subst heq
    simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero, mul_one, Polynomial.eval_C,
      Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ heq]
    by_cases hij : i ≤ j
    · have hlt : i.1 < j.1 := lt_of_le_of_ne hij (fun hval ↦ heq (Fin.ext hval))
      have hsub_ne : j.1 - i.1 ≠ 0 := by omega
      simp only [hij, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, zero_pow hsub_ne, mul_zero]
    · simp only [hij, ↓reduceIte, Polynomial.eval_zero]

/-- Simp-normal-form evaluation of `borelContract4 B` at $X = 0$ via `Polynomial.eval 0`. -/
@[simp]
theorem borelContract4_map_eval_zero {R : Type*} [CommRing R]
    (B : Matrix (Fin 4) (Fin 4) R) :
    Matrix.map (borelContract4 B) (Polynomial.eval 0) =
      Matrix.diagonal (fun i ↦ B i i) :=
  borelContract4_eval_zero B

/-- For every prime $\ell \ge 5$, the symplectic Lie submodule $\mathfrak{sp}_4(\mathbb{F}_\ell)$
has rank $10$ with nondegenerate trace pairing, and over any commutative ring $R$, the polynomial
torus contraction `borelContract4 B` deforms any upper-triangular symplectic Borel matrix $B$
through symplectic similitudes of constant multiplier $C(\nu)$ from $B$ at $X = 1$ to
$\mathrm{diag}(B_{0, 0}, \dots, B_{3, 3})$ at $X = 0$. -/
theorem sp4Lie_finrank_and_borelContract_similitude (ℓ : ℕ) [Fact ℓ.Prime] :
    5 ≤ ℓ →
      Module.finrank (ZMod ℓ) (sp4LieSubmodule (ZMod ℓ)) = 10 ∧
      (∀ X ∈ sp4LieSubmodule (ZMod ℓ),
        (∀ Y ∈ sp4LieSubmodule (ZMod ℓ), (X * Y).trace = 0) → X = 0) ∧
      ∀ {R : Type*} [CommRing R] (B : Matrix (Fin 4) (Fin 4) R) (ν : Rˣ),
        IsUpperSymplecticBorel4 B ν →
          IsSymplecticSimilitude4 (borelContract4 B) (Polynomial.C (ν : R)) ∧
          Matrix.map (borelContract4 B) (Polynomial.evalRingHom 1) = B ∧
          Matrix.map (borelContract4 B) (Polynomial.evalRingHom 0) =
            Matrix.diagonal (fun i ↦ B i i) := by
  intro hℓ
  have htwo : (2 : ZMod ℓ) ≠ 0 := by
    intro hzero
    have hdvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp hzero
    have hle : ℓ ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  refine ⟨finrank_sp4LieSubmodule (ZMod ℓ),
    fun X hX htr ↦ eq_zero_of_sp4_trace_zero htwo hX htr,
    fun B ν hB ↦ ⟨borelContract4_symplectic B ν hB,
      borelContract4_eval_one B hB.1,
      borelContract4_eval_zero B⟩⟩

end PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SiegelBorelContraction

end
