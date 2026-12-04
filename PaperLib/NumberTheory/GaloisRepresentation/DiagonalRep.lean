/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.ModularityLifting.BigImage

import Mathlib.Tactic.FinCases

/-!
# Diagonal Two-Dimensional Representations and Absolute Irreducibility Obstructions

This module develops, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
the canonical diagonal two-dimensional representation $\chi_1 \oplus \chi_2 : G \to
\mathrm{GL}_2(R)$ attached to a pair of multiplicative characters $\chi_1, \chi_2 : G \to R^\times$
on a monoid $G$ with values in a commutative ring $R$, its trace and determinant identities, its
universal failure of absolute irreducibility over arbitrary fields and proper $R$-linear matrix span
over arbitrary nontrivial commutative rings, a concrete odd-determinant realization on $\mathbb{Z}$
over $\mathbb{Q}$, and the converse sharpness showing that $\mathrm{GL}_2(R)$ spans all of
$M_2(R)$ over every commutative ring $R$.

## Main declarations

- `PaperLib.NumberTheory.GaloisRepresentation.diagRep`,
  `PaperLib.NumberTheory.GaloisRepresentation.diagRep_apply`:
  construction and matrix evaluation of $\chi_1 \oplus \chi_2 : G \to \mathrm{GL}_2(R)$ for any
  monoid $G$ and commutative ring $R$.
- `PaperLib.NumberTheory.GaloisRepresentation.trace_diagRep_apply`,
  `PaperLib.NumberTheory.GaloisRepresentation.det_diagRep_apply`:
  trace $\chi_1(g) + \chi_2(g)$ and determinant $\chi_1(g)\chi_2(g)$ of diagonal representations.
- `PaperLib.NumberTheory.GaloisRepresentation.not_isAbsIrreducibleOnSubgroup_diagRep`,
  `PaperLib.NumberTheory.GaloisRepresentation.span_range_diagRep_ne_top`:
  failure of absolute irreducibility on every subgroup $H \le G$ over any field $k$, and proper
  $R$-linear span in $M_2(R)$ over any nontrivial commutative ring $R$.
- `PaperLib.NumberTheory.GaloisRepresentation.exists_reducible_diagRep_multiplicativeInt_rat`,
  `PaperLib.NumberTheory.GaloisRepresentation.span_range_id_eq_top`:
  concrete realization on `Multiplicative ℤ` over $\mathbb{Q}$ with trace $0$ and determinant $-1$,
  and converse sharpness showing that $\mathrm{GL}_2(R)$ spans $M_2(R)$ over every commutative ring
  $R$.

## References

- F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, 2005.
- H. Hida, *Modular Forms and Galois Cohomology*, Cambridge Studies in Advanced Mathematics 69,
  Cambridge University Press, 2000.
-/

public section

open Matrix Matrix.GeneralLinearGroup
open scoped MatrixGroups

namespace PaperLib.NumberTheory.GaloisRepresentation

universe u

section DiagonalRepresentations

variable {G R : Type*} [Monoid G] [CommRing R]

/-- The diagonal $2$-dimensional representation $\chi_1 \oplus \chi_2 : G \to \mathrm{GL}_2(R)$
attached to two multiplicative characters $\chi_1, \chi_2 : G \to R^\times$. -/
@[expose]
def diagRep (χ₁ χ₂ : G →* Rˣ) : G →* GL (Fin 2) R where
  toFun g :=
    { val := Matrix.of ![![(χ₁ g : R), 0], ![0, (χ₂ g : R)]]
      inv := Matrix.of ![![((χ₁ g)⁻¹ : Rˣ), 0], ![0, ((χ₂ g)⁻¹ : Rˣ)]]
      val_inv := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] }
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' g h := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Matrix coercion of `diagRep χ₁ χ₂ g`. -/
@[simp, grind =]
theorem diagRep_apply (χ₁ χ₂ : G →* Rˣ) (g : G) :
    ((diagRep χ₁ χ₂ g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      Matrix.of ![![(χ₁ g : R), 0], ![0, (χ₂ g : R)]] := rfl

/-- Trace of `diagRep χ₁ χ₂ g`. -/
@[grind =]
theorem trace_diagRep_apply (χ₁ χ₂ : G →* Rˣ) (g : G) :
    ((diagRep χ₁ χ₂ g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).trace =
      (χ₁ g : R) + (χ₂ g : R) := by simp [Matrix.trace_fin_two]

/-- Determinant of `diagRep χ₁ χ₂ g`. -/
@[grind =]
theorem det_diagRep_apply (χ₁ χ₂ : G →* Rˣ) (g : G) :
    ((diagRep χ₁ χ₂ g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).det =
      (χ₁ g : R) * (χ₂ g : R) := by simp [Matrix.det_fin_two]

end DiagonalRepresentations

/-- Over any field $k$, no diagonal representation $\chi_1 \oplus \chi_2 : G \to \mathrm{GL}_2(k)$
is absolutely irreducible on any subgroup $H \le G$, since $k e_1$ (corresponding to `![1, 0]` in
$0$-based `Fin 2` indexing) is a $1$-dimensional $H$-invariant subspace. -/
theorem not_isAbsIrreducibleOnSubgroup_diagRep {G : Type*} [Group G] {k : Type u} [Field k]
    (H : Subgroup G) (χ₁ χ₂ : G →* kˣ) : ¬ IsAbsIrreducibleOnSubgroup H (diagRep χ₁ χ₂) := by
  intro hirr
  have he₀ : (![1, 0] : Fin 2 → k) ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
  refine hirr k (Submodule.span k {![1, 0]}) (finrank_span_singleton he₀) fun g _ v hv ↦ ?_
  rw [Submodule.mem_span_singleton] at hv ⊢
  rcases hv with ⟨c, rfl⟩
  refine ⟨(χ₁ g : k) * c, ?_⟩
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

/-- Over any nontrivial commutative ring $R$, the $R$-linear span of the image of `diagRep χ₁ χ₂`
in $M_2(R)$ is strictly contained in $M_2(R)$, because every diagonal matrix has vanishing upper
off-diagonal entry (entry `(0, 1)` in $0$-based `Fin 2` indexing). -/
theorem span_range_diagRep_ne_top {G : Type*} [Monoid G] {R : Type u} [CommRing R] [Nontrivial R]
    (χ₁ χ₂ : G →* Rˣ) :
    Submodule.span R
      (Set.range fun g : G ↦ (diagRep χ₁ χ₂ g : Matrix (Fin 2) (Fin 2) R)) ≠ ⊤ := by
  intro htop
  let S : Submodule R (Matrix (Fin 2) (Fin 2) R) :=
    { carrier := {M | M 0 1 = 0}
      add_mem' := fun {A B} hA hB ↦ by
        change A 0 1 + B 0 1 = 0
        rw [show A 0 1 = 0 from hA, show B 0 1 = 0 from hB, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c A hA ↦ by
        change c * A 0 1 = 0
        rw [show A 0 1 = 0 from hA, mul_zero] }
  have hle : Submodule.span R
      (Set.range fun g : G ↦ (diagRep χ₁ χ₂ g : Matrix (Fin 2) (Fin 2) R)) ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    change (diagRep χ₁ χ₂ g : Matrix (Fin 2) (Fin 2) R) 0 1 = 0
    simp [diagRep_apply]
  have hmem : Matrix.of ![![(0 : R), 1], ![0, 0]] ∈ S := hle (htop ▸ Submodule.mem_top)
  exact one_ne_zero (show (1 : R) = 0 from hmem)

/-- Over $\mathbb{Q}$, the direct sum $1 \oplus \chi_{-1}$ on `Multiplicative ℤ` has trace $0$ and
determinant $-1$ on the generator `Multiplicative.ofAdd 1` while failing absolute irreducibility
on $\top$. -/
theorem exists_reducible_diagRep_multiplicativeInt_rat :
    ∃ (χ₁ χ₂ : Multiplicative ℤ →* ℚˣ),
      ((diagRep χ₁ χ₂ (Multiplicative.ofAdd (1 : ℤ)) : GL (Fin 2) ℚ) :
        Matrix (Fin 2) (Fin 2) ℚ).trace = 0 ∧
      ((diagRep χ₁ χ₂ (Multiplicative.ofAdd (1 : ℤ)) : GL (Fin 2) ℚ) :
        Matrix (Fin 2) (Fin 2) ℚ).det = -1 ∧
      ¬ IsAbsIrreducibleOnSubgroup ⊤ (diagRep χ₁ χ₂) := by
  let χ : Multiplicative ℤ →* ℚˣ :=
    { toFun := fun g ↦ (-1 : ℚˣ) ^ (Multiplicative.toAdd g)
      map_one' := by simp
      map_mul' := fun g h ↦ by simp [_root_.zpow_add] }
  refine ⟨1, χ, ?_, ?_, not_isAbsIrreducibleOnSubgroup_diagRep ⊤ 1 χ⟩
  · rw [trace_diagRep_apply]
    simp [χ]
  · rw [det_diagRep_apply]
    simp [χ]

/-- **Sharpness of the diagonal hypothesis**: dropping diagonality makes the matrix span equal
$\top$ over every commutative ring $R$ (in particular, over every field $k$ in arbitrary
characteristic): the four standard matrix units lie in the $R$-linear span of five explicit
elements of $\mathrm{GL}_2(R)$. -/
theorem span_range_id_eq_top (R : Type u) [CommRing R] :
    Submodule.span R
      (Set.range (fun g : GL (Fin 2) R ↦ (g : Matrix (Fin 2) (Fin 2) R))) = ⊤ := by
  let S := Submodule.span R (Set.range (fun g : GL (Fin 2) R ↦ (g : Matrix (Fin 2) (Fin 2) R)))
  have mem_of_inv (A B : Matrix (Fin 2) (Fin 2) R)
      (h00 : A 0 0 * B 0 0 + A 0 1 * B 1 0 = 1) (h01 : A 0 0 * B 0 1 + A 0 1 * B 1 1 = 0)
      (h10 : A 1 0 * B 0 0 + A 1 1 * B 1 0 = 0) (h11 : A 1 0 * B 0 1 + A 1 1 * B 1 1 = 1)
      (k00 : B 0 0 * A 0 0 + B 0 1 * A 1 0 = 1) (k01 : B 0 0 * A 0 1 + B 0 1 * A 1 1 = 0)
      (k10 : B 1 0 * A 0 0 + B 1 1 * A 1 0 = 0) (k11 : B 1 0 * A 0 1 + B 1 1 * A 1 1 = 1) :
      A ∈ S := by
    refine Submodule.subset_span ⟨⟨A, B, ?_, ?_⟩, rfl⟩
    · ext i j
      match i, j with
      | 0, 0 => simpa [Matrix.mul_apply, Fin.sum_univ_two] using h00
      | 0, 1 => simpa [Matrix.mul_apply, Fin.sum_univ_two] using h01
      | 1, 0 => simpa [Matrix.mul_apply, Fin.sum_univ_two] using h10
      | 1, 1 => simpa [Matrix.mul_apply, Fin.sum_univ_two] using h11
    · ext i j
      match i, j with
      | 0, 0 => simpa [Matrix.mul_apply, Fin.sum_univ_two] using k00
      | 0, 1 => simpa [Matrix.mul_apply, Fin.sum_univ_two] using k01
      | 1, 0 => simpa [Matrix.mul_apply, Fin.sum_univ_two] using k10
      | 1, 1 => simpa [Matrix.mul_apply, Fin.sum_univ_two] using k11
  have hI : (1 : Matrix (Fin 2) (Fin 2) R) ∈ S := Submodule.subset_span ⟨1, rfl⟩
  have hUpper : Matrix.of ![![(1 : R), 1], ![0, 1]] ∈ S :=
    mem_of_inv _ (Matrix.of ![![1, -1], ![0, 1]])
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hLower : Matrix.of ![![(1 : R), 0], ![1, 1]] ∈ S :=
    mem_of_inv _ (Matrix.of ![![1, 0], ![-1, 1]])
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hSwap : Matrix.of ![![(0 : R), 1], ![1, 0]] ∈ S :=
    mem_of_inv _ (Matrix.of ![![0, 1], ![1, 0]])
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hFib : Matrix.of ![![(1 : R), 1], ![1, 0]] ∈ S :=
    mem_of_inv _ (Matrix.of ![![0, 1], ![1, -1]])
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hE00 : Matrix.of ![![(1 : R), 0], ![0, 0]] ∈ S := by
    have heq : Matrix.of ![![(1 : R), 0], ![0, 0]] =
        Matrix.of ![![(1 : R), 1], ![1, 0]] - Matrix.of ![![(0 : R), 1], ![1, 0]] := by
      ext i j; match i, j with | 0, 0 => simp | 0, 1 => simp | 1, 0 => simp | 1, 1 => simp
    exact heq ▸ S.sub_mem hFib hSwap
  have hE01 : Matrix.of ![![(0 : R), 1], ![0, 0]] ∈ S := by
    have heq : Matrix.of ![![(0 : R), 1], ![0, 0]] =
        Matrix.of ![![(1 : R), 1], ![0, 1]] - 1 := by
      ext i j; match i, j with | 0, 0 => simp | 0, 1 => simp | 1, 0 => simp | 1, 1 => simp
    exact heq ▸ S.sub_mem hUpper hI
  have hE10 : Matrix.of ![![(0 : R), 0], ![1, 0]] ∈ S := by
    have heq : Matrix.of ![![(0 : R), 0], ![1, 0]] =
        Matrix.of ![![(1 : R), 0], ![1, 1]] - 1 := by
      ext i j; match i, j with | 0, 0 => simp | 0, 1 => simp | 1, 0 => simp | 1, 1 => simp
    exact heq ▸ S.sub_mem hLower hI
  have hE11 : Matrix.of ![![(0 : R), 0], ![0, 1]] ∈ S := by
    have heq : Matrix.of ![![(0 : R), 0], ![0, 1]] =
        1 - Matrix.of ![![(1 : R), 0], ![0, 0]] := by
      ext i j; match i, j with | 0, 0 => simp | 0, 1 => simp | 1, 0 => simp | 1, 1 => simp
    exact heq ▸ S.sub_mem hI hE00
  rw [eq_top_iff]
  intro M _
  have hdecomp :
      M = M 0 0 • Matrix.of ![![(1 : R), 0], ![0, 0]] +
        M 0 1 • Matrix.of ![![(0 : R), 1], ![0, 0]] +
        M 1 0 • Matrix.of ![![(0 : R), 0], ![1, 0]] +
        M 1 1 • Matrix.of ![![(0 : R), 0], ![0, 1]] := by
    ext i j
    match i, j with
    | 0, 0 => simp
    | 0, 1 => simp
    | 1, 0 => simp
    | 1, 1 => simp
  rw [hdecomp]
  exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ hE00) (S.smul_mem _ hE01))
    (S.smul_mem _ hE10)) (S.smul_mem _ hE11)

end PaperLib.NumberTheory.GaloisRepresentation
