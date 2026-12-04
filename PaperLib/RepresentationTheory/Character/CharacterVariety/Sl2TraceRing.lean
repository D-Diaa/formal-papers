module

public import PaperLib.RepresentationTheory.Character.CharacterVariety.ParabolicIrreducibility
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-!
# Universal $\mathrm{SL}_2$ Trace Rings and Finite Generation

Universal $\mathrm{SL}_2$ trace algebra
$R_A(\pi) = A[\mathrm{tr}_a : a \in \pi] / (\mathrm{tr}_1 - 2,
\mathrm{tr}_a \mathrm{tr}_b - \mathrm{tr}_{ab} - \mathrm{tr}_{ab^{-1}})$
for an arbitrary group $\pi$ and commutative ring $A$, together with $2 \times 2$ Cayley–Hamilton
trace identities, universal lifting, conjugation-invariant representation evaluation via
`PaperLib.MonoidHom.conjBy`, functoriality, character points, and finite-generation theorems
(length-$\le 3$ when $2$ is invertible, and strictly ordered generators over arbitrary $A$,
including $\mathbb{Z}$). All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `PaperLib.CharacterVariety.sl2Trace`,
  `PaperLib.CharacterVariety.matrix_two_trace_mul_eq_trace_mul_add_trace_mul_adjugate`,
  `PaperLib.CharacterVariety.sl2Trace_one`, `PaperLib.CharacterVariety.sl2Trace_mul_add_mul_inv`,
  `PaperLib.CharacterVariety.sl2Trace_inv`, `PaperLib.CharacterVariety.sl2Trace_mul_comm`,
  `PaperLib.CharacterVariety.sl2Trace_conj`, `PaperLib.CharacterVariety.sl2Trace_sq`,
  `PaperLib.CharacterVariety.sl2Trace_commutator`: matrix trace on $\mathrm{SL}_2(A)$ and trace
  identities.
- `PaperLib.CharacterVariety.traceRelSet`, `PaperLib.CharacterVariety.traceIdeal`,
  `PaperLib.CharacterVariety.TraceRing`, `PaperLib.CharacterVariety.trGen`: universal trace
  algebra $R_A(\pi)$ with `trGen_one`, `trGen_mul`, `trGen_inv`, `trGen_mul_comm`, `trGen_conj`,
  `trGen_eq_of_conjClasses_eq`, `trGen_sq`, `trGen_commutator`, `trGen_three_sum`,
  `trGen_three_prod`, `trGen_four_twice`.
- `PaperLib.CharacterVariety.TraceRing.liftAlg`, `PaperLib.CharacterVariety.TraceRing.algHom_ext`,
  `PaperLib.CharacterVariety.evalRepAlg`, `PaperLib.CharacterVariety.evalRepAlg_conjBy`,
  `PaperLib.CharacterVariety.TraceRing.map`, `PaperLib.CharacterVariety.CharPoint`,
  `PaperLib.CharacterVariety.charTrace`, `PaperLib.CharacterVariety.repToCharPoint`,
  `PaperLib.CharacterVariety.pullbackCharPoint`: universal property, evaluation, functoriality,
  and character points.
- `PaperLib.CharacterVariety.IsOrderedWordIdx`, `PaperLib.CharacterVariety.orderedGenWord`,
  `PaperLib.CharacterVariety.orderedTripleGenerators`,
  `PaperLib.CharacterVariety.orderedTripleGenerators_finite`,
  `PaperLib.CharacterVariety.adjoin_orderedTripleGenerators_eq_top`,
  `PaperLib.CharacterVariety.adjoin_orderedTripleGenerators_field_eq_top`,
  `PaperLib.CharacterVariety.strictOrderedGenerators`,
  `PaperLib.CharacterVariety.strictOrderedGenerators_finite`,
  `PaperLib.CharacterVariety.adjoin_strictOrderedGenerators_eq_top`: finite generation of
  $R_A(\pi)$.

## References

- M. Culler and P. B. Shalen, *Varieties of Group Representations and Splittings of 3-Manifolds*,
  Ann. of Math. (2) **117** (1983), 109–146. DOI: `10.2307/2006973`.
- C. Procesi, *The invariant theory of $n \times n$ matrices*, Adv. Math. **19** (1976), 306–381.
  DOI: `10.1016/0001-8708(76)90027-x`.
- R. D. Horowitz, *Characters of free groups represented in the two-dimensional special linear
  group*, Comm. Pure Appl. Math. **25** (1972), 635–649. DOI: `10.1002/cpa.3160250602`.
- W. Magnus, *Rings of Fricke characters and automorphism groups of free groups*, Math. Z.
  **170** (1980), 91–103. DOI: `10.1007/bf01214715`.
- F. González-Acuña and J. M. Montesinos-Amilibia, *On the character variety of group
  representations in $\mathrm{SL}(2, \mathbb{C})$ and $\mathrm{PSL}(2, \mathbb{C})$*, Math. Z.
  **214** (1993), 627–652. DOI: `10.1007/bf02572429`.
- A. Lubotzky and A. R. Magid, *Varieties of representations of finitely generated groups*, Mem.
  Amer. Math. Soc. **58** (1985), no. 336. DOI: `10.1090/memo/0336`.
-/

public section

namespace PaperLib.CharacterVariety

open Matrix

section SL2TraceIdentities

variable {A : Type*} [CommRing A]

/-- The matrix trace of an element of $\mathrm{SL}_2(A)$. -/
def sl2Trace (M : SpecialLinearGroup (Fin 2) A) : A :=
  Matrix.trace (M : Matrix (Fin 2) (Fin 2) A)

/-- Definitional unfolding of `PaperLib.CharacterVariety.sl2Trace`. -/
lemma sl2Trace_def (M : SpecialLinearGroup (Fin 2) A) :
    sl2Trace M = Matrix.trace (M : Matrix (Fin 2) (Fin 2) A) := by rfl

private lemma matrix_two_trace_eq (M : Matrix (Fin 2) (Fin 2) A) :
    Matrix.trace M = M 0 0 + M 1 1 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]

/-- For any $2 \times 2$ matrices $M$ and $N$ over a commutative ring $A$,
$\mathrm{tr}(M)\mathrm{tr}(N) = \mathrm{tr}(MN) + \mathrm{tr}(MN^*)$, where $N^*$ is the
adjugate of $N$. -/
theorem matrix_two_trace_mul_eq_trace_mul_add_trace_mul_adjugate
    (M N : Matrix (Fin 2) (Fin 2) A) :
    Matrix.trace M * Matrix.trace N =
      Matrix.trace (M * N) + Matrix.trace (M * Matrix.adjugate N) := by
  rw [matrix_two_trace_eq, matrix_two_trace_eq, matrix_two_trace_eq, matrix_two_trace_eq,
    Matrix.adjugate_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

@[simp, grind =] lemma sl2Trace_one : sl2Trace (1 : SpecialLinearGroup (Fin 2) A) = 2 := by
  simp [sl2Trace_def]

/-- For any $M, N \in \mathrm{SL}_2(A)$,
$\mathrm{tr}(MN) + \mathrm{tr}(MN^{-1}) = \mathrm{tr}(M)\mathrm{tr}(N)$. -/
theorem sl2Trace_mul_add_mul_inv (M N : SpecialLinearGroup (Fin 2) A) :
    sl2Trace (M * N) + sl2Trace (M * N⁻¹) = sl2Trace M * sl2Trace N := by
  simp only [sl2Trace_def, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv]
  exact (matrix_two_trace_mul_eq_trace_mul_add_trace_mul_adjugate
    (M : Matrix (Fin 2) (Fin 2) A) (N : Matrix (Fin 2) (Fin 2) A)).symm

@[simp, grind =] lemma sl2Trace_inv (M : SpecialLinearGroup (Fin 2) A) :
    sl2Trace M⁻¹ = sl2Trace M := by
  have h := sl2Trace_mul_add_mul_inv (1 : SpecialLinearGroup (Fin 2) A) M
  simp only [one_mul, sl2Trace_one] at h; linear_combination h

/-- Matrix trace on $\mathrm{SL}_2(A)$ is symmetric: $\mathrm{tr}(MN) = \mathrm{tr}(NM)$. -/
theorem sl2Trace_mul_comm (M N : SpecialLinearGroup (Fin 2) A) :
    sl2Trace (M * N) = sl2Trace (N * M) :=
  Matrix.trace_mul_comm (M : Matrix (Fin 2) (Fin 2) A) (N : Matrix (Fin 2) (Fin 2) A)

@[simp, grind =] lemma sl2Trace_conj (g M : SpecialLinearGroup (Fin 2) A) :
    sl2Trace (g * M * g⁻¹) = sl2Trace M := by
  rw [sl2Trace_mul_comm (g * M) g⁻¹, ← mul_assoc, inv_mul_cancel, one_mul]

/-- For every $M \in \mathrm{SL}_2(A)$, $\mathrm{tr}(M^2) = \mathrm{tr}(M)^2 - 2$. -/
@[simp] theorem sl2Trace_sq (M : SpecialLinearGroup (Fin 2) A) :
    sl2Trace (M ^ 2) = sl2Trace M ^ 2 - 2 := by
  have h := sl2Trace_mul_add_mul_inv M M
  rw [← sq, mul_inv_cancel, sl2Trace_one] at h; linear_combination h

/-- Trace of a commutator in $\mathrm{SL}_2(A)$:
$\mathrm{tr}(M N M^{-1} N^{-1}) = \mathrm{tr}(M)^2 + \mathrm{tr}(N)^2 + \mathrm{tr}(MN)^2 -
\mathrm{tr}(M)\mathrm{tr}(N)\mathrm{tr}(MN) - 2$. -/
theorem sl2Trace_commutator (M N : SpecialLinearGroup (Fin 2) A) :
    sl2Trace (M * N * M⁻¹ * N⁻¹) =
      sl2Trace M ^ 2 + sl2Trace N ^ 2 + sl2Trace (M * N) ^ 2 -
        sl2Trace M * sl2Trace N * sl2Trace (M * N) - 2 := by
  have h1 := sl2Trace_mul_add_mul_inv (M * N * M⁻¹) N⁻¹
  rw [show M * N * M⁻¹ * (N⁻¹)⁻¹ = M * N * M⁻¹ * N by group, sl2Trace_conj, sl2Trace_inv] at h1
  have h2 : sl2Trace (M * N * M⁻¹ * N) = sl2Trace (N * M * N * M⁻¹) := by
    simpa [mul_assoc] using sl2Trace_mul_comm (M * N * M⁻¹) N
  have h3 := sl2Trace_mul_add_mul_inv (N * M * N) M⁻¹
  rw [show N * M * N * (M⁻¹)⁻¹ = (N * M) ^ 2 by rw [sq]; group,
    sl2Trace_inv, sl2Trace_sq, sl2Trace_mul_comm N M] at h3
  have h4 : sl2Trace (N * M * N) = sl2Trace (M * N * N) := by
    simpa [mul_assoc] using sl2Trace_mul_comm N (M * N)
  have h5 := sl2Trace_mul_add_mul_inv (M * N) N
  rw [show M * N * N⁻¹ = M by group] at h5
  linear_combination h1 - h2 - h3 + sl2Trace M * (-h4 - h5)

end SL2TraceIdentities

section UniversalTraceRing

variable (π : Type*) [Group π] (A : Type*) [CommRing A]

/-- The generating relations of the universal trace algebra $R_A(\pi)$:
$\mathrm{tr}_1 - 2$ and $\mathrm{tr}_a \mathrm{tr}_b - \mathrm{tr}_{ab} - \mathrm{tr}_{ab^{-1}}$. -/
@[expose] noncomputable def traceRelSet : Set (MvPolynomial π A) :=
  {MvPolynomial.X (1 : π) - 2} ∪
    Set.range fun p : π × π ↦
      MvPolynomial.X p.1 * MvPolynomial.X p.2 - MvPolynomial.X (p.1 * p.2) -
        MvPolynomial.X (p.1 * p.2⁻¹)

lemma traceRelSet_def :
    traceRelSet π A =
      {MvPolynomial.X (1 : π) - 2} ∪
        Set.range fun p : π × π ↦
          MvPolynomial.X p.1 * MvPolynomial.X p.2 - MvPolynomial.X (p.1 * p.2) -
            MvPolynomial.X (p.1 * p.2⁻¹) := rfl

/-- The ideal of `MvPolynomial π A` generated by `traceRelSet π A`. -/
@[expose] noncomputable def traceIdeal : Ideal (MvPolynomial π A) := Ideal.span (traceRelSet π A)

lemma traceIdeal_def : traceIdeal π A = Ideal.span (traceRelSet π A) := rfl

/-- The universal $\mathrm{SL}_2$ trace algebra
$R_A(\pi) = A[\mathrm{tr}_a : a \in \pi] / (\mathrm{tr}_1 - 2,
\mathrm{tr}_a \mathrm{tr}_b - \mathrm{tr}_{ab} - \mathrm{tr}_{ab^{-1}})$. -/
abbrev TraceRing : Type _ := MvPolynomial π A ⧸ traceIdeal π A

variable {π A}

/-- The canonical trace generator $\mathrm{tr}_a \in R_A(\pi)$ associated to $a \in \pi$. -/
@[expose] noncomputable def trGen (a : π) : TraceRing π A :=
  Ideal.Quotient.mk (traceIdeal π A) (MvPolynomial.X a)

lemma trGen_def (a : π) :
    (trGen a : TraceRing π A) = Ideal.Quotient.mk (traceIdeal π A) (MvPolynomial.X a) := rfl

/-- In $R_A(\pi)$, $\mathrm{tr}_1 = 2$. -/
@[simp, grind =] theorem trGen_one : (trGen (1 : π) : TraceRing π A) = 2 := by
  have hq : Ideal.Quotient.mk (traceIdeal π A) (MvPolynomial.X (1 : π) - 2) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl rfl))
  rw [map_sub, map_ofNat] at hq; exact sub_eq_zero.mp hq

/-- In $R_A(\pi)$, $\mathrm{tr}_a \mathrm{tr}_b = \mathrm{tr}_{ab} + \mathrm{tr}_{ab^{-1}}$. -/
theorem trGen_mul (a b : π) :
    (trGen a : TraceRing π A) * trGen b = trGen (a * b) + trGen (a * b⁻¹) := by
  have hq : Ideal.Quotient.mk (traceIdeal π A)
      (MvPolynomial.X a * MvPolynomial.X b - MvPolynomial.X (a * b) -
        MvPolynomial.X (a * b⁻¹)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr ⟨(a, b), rfl⟩))
  simp only [map_sub, map_mul] at hq
  change (trGen a : TraceRing π A) * trGen b - trGen (a * b) - trGen (a * b⁻¹) = 0 at hq
  linear_combination hq

/-- In $R_A(\pi)$, $\mathrm{tr}_{a^{-1}} = \mathrm{tr}_a$. -/
@[simp, grind =] theorem trGen_inv (a : π) : (trGen a⁻¹ : TraceRing π A) = trGen a := by
  have h := trGen_mul (A := A) (1 : π) a
  simp only [one_mul, trGen_one] at h; linear_combination -h

/-- In $R_A(\pi)$, $\mathrm{tr}_{ab} = \mathrm{tr}_{ba}$. -/
theorem trGen_mul_comm (a b : π) : (trGen (a * b) : TraceRing π A) = trGen (b * a) := by
  have hinv : (trGen (b * a⁻¹) : TraceRing π A) = trGen (a * b⁻¹) := by
    rw [← trGen_inv (b * a⁻¹), _root_.mul_inv_rev, inv_inv]
  linear_combination -trGen_mul (A := A) a b + trGen_mul (A := A) b a + hinv

/-- In $R_A(\pi)$, $\mathrm{tr}_{g a g^{-1}} = \mathrm{tr}_a$. -/
@[simp, grind =] theorem trGen_conj (g a : π) :
    (trGen (g * a * g⁻¹) : TraceRing π A) = trGen a := by
  rw [trGen_mul_comm (g * a) g⁻¹, ← mul_assoc, inv_mul_cancel, one_mul]

/-- In $R_A(\pi)$, conjugate elements of $\pi$ have equal trace generators. -/
theorem trGen_eq_of_conjClasses_eq {a b : π} (h : ConjClasses.mk a = ConjClasses.mk b) :
    (trGen a : TraceRing π A) = trGen b := by
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at h
  rcases h with ⟨g, rfl⟩; exact (trGen_conj (A := A) g a).symm

/-- In $R_A(\pi)$, $\mathrm{tr}_{a^2} = \mathrm{tr}_a^2 - 2$. -/
@[simp] theorem trGen_sq (a : π) : (trGen (a ^ 2) : TraceRing π A) = trGen a ^ 2 - 2 := by
  have h := trGen_mul (A := A) a a
  rw [← sq a, mul_inv_cancel, trGen_one] at h; linear_combination -h

private theorem trGen_mul_right_repeat (u v x : π) :
    (trGen (u * x * (v * x)) : TraceRing π A) =
      trGen (u * x) * trGen (v * x) - trGen (u * v⁻¹) := by
  have h := trGen_mul (A := A) (u * x) (v * x)
  rw [show u * x * (v * x)⁻¹ = u * v⁻¹ by group] at h; linear_combination -h

/-- Universal commutator trace identity in $R_A(\pi)$:
$\mathrm{tr}_{aba^{-1}b^{-1}} = \mathrm{tr}_a^2 + \mathrm{tr}_b^2 + \mathrm{tr}_{ab}^2 -
\mathrm{tr}_a \mathrm{tr}_b \mathrm{tr}_{ab} - 2$. -/
theorem trGen_commutator (a b : π) :
    (trGen (a * b * a⁻¹ * b⁻¹) : TraceRing π A) =
      trGen a ^ 2 + trGen b ^ 2 + trGen (a * b) ^ 2 -
        trGen a * trGen b * trGen (a * b) - 2 := by
  have h1 := trGen_mul (A := A) (a * b * a⁻¹) b⁻¹
  rw [show a * b * a⁻¹ * (b⁻¹)⁻¹ = a * b * a⁻¹ * b by group, trGen_conj, trGen_inv] at h1
  have h2 : (trGen (a * b * a⁻¹ * b) : TraceRing π A) = trGen (b * a * b * a⁻¹) := by
    simpa [mul_assoc] using trGen_mul_comm (A := A) (a * b * a⁻¹) b
  have h3 := trGen_mul (A := A) (b * a * b) a⁻¹
  rw [show b * a * b * (a⁻¹)⁻¹ = (b * a) ^ 2 by rw [sq]; group,
    trGen_inv, trGen_sq, trGen_mul_comm b a] at h3
  have h4 : (trGen (b * a * b) : TraceRing π A) = trGen (a * b * b) := by
    simpa [mul_assoc] using trGen_mul_comm (A := A) b (a * b)
  have h5 := trGen_mul (A := A) (a * b) b
  rw [show a * b * b⁻¹ = a by group] at h5
  linear_combination -h1 - h2 + h3 + (trGen a : TraceRing π A) * (-h4 + h5)

/-- The Fricke–Vogt three-element sum trace identity in $R_A(\pi)$:
$\mathrm{tr}_{abc} + \mathrm{tr}_{acb} = \mathrm{tr}_{ab}\mathrm{tr}_c +
\mathrm{tr}_{ac}\mathrm{tr}_b + \mathrm{tr}_{bc}\mathrm{tr}_a -
\mathrm{tr}_a\mathrm{tr}_b\mathrm{tr}_c$. -/
theorem trGen_three_sum (a b c : π) :
    (trGen (a * b * c) : TraceRing π A) + trGen (a * c * b) =
      trGen (a * b) * trGen c + trGen (a * c) * trGen b + trGen (b * c) * trGen a -
        trGen a * trGen b * trGen c := by
  have h1 := trGen_mul (A := A) (a * b) c
  have h2 := trGen_mul (A := A) (c⁻¹ * a) b
  rw [show c⁻¹ * a * b = c⁻¹ * (a * b) by group,
    show c⁻¹ * a * b⁻¹ = c⁻¹ * (a * b⁻¹) by group] at h2
  have h4 : (trGen (c⁻¹ * (a * b⁻¹)) : TraceRing π A) = trGen (b * a⁻¹ * c) := by
    rw [← trGen_inv (c⁻¹ * (a * b⁻¹)), show (c⁻¹ * (a * b⁻¹))⁻¹ = b * a⁻¹ * c by group]
  have h5 := trGen_mul (A := A) (c * b) a⁻¹
  rw [show c * b * (a⁻¹)⁻¹ = c * b * a by group, show c * b * a⁻¹ = c * (b * a⁻¹) by group,
    trGen_inv a] at h5
  have h7 : (trGen (c * b * a) : TraceRing π A) = trGen (a * c * b) := by
    simpa [mul_assoc] using trGen_mul_comm (c * b) a
  have h9 : (trGen (c * a⁻¹) : TraceRing π A) = trGen (c⁻¹ * a) := by
    rw [← trGen_inv (c * a⁻¹), show (c * a⁻¹)⁻¹ = a * c⁻¹ by group, trGen_mul_comm a c⁻¹]
  linear_combination -h1 + h2 + trGen_mul_comm (A := A) c⁻¹ (a * b) + h4 - h5 -
    trGen_mul_comm (A := A) c (b * a⁻¹) - h7 +
    (trGen b : TraceRing π A) * (trGen_mul (A := A) c a + h9 + trGen_mul_comm (A := A) c a) +
    (trGen a : TraceRing π A) * trGen_mul_comm (A := A) c b

/-- The Fricke–Vogt three-element product trace identity in $R_A(\pi)$. -/
theorem trGen_three_prod (a b c : π) :
    (trGen (a * b * c) : TraceRing π A) * trGen (a * c * b) =
      (trGen a ^ 2 + trGen b ^ 2 + trGen c ^ 2) +
        (trGen (a * b) ^ 2 + trGen (b * c) ^ 2 + trGen (a * c) ^ 2) -
        (trGen a * trGen b * trGen (a * b) + trGen b * trGen c * trGen (b * c) +
          trGen a * trGen c * trGen (a * c)) +
        trGen (a * b) * trGen (b * c) * trGen (a * c) - 4 := by
  have h1 := trGen_mul_right_repeat (A := A) (b * c) (c * b) a
  have h1b : (trGen (b * c * a) : TraceRing π A) = trGen (a * b * c) := by
    simpa [mul_assoc] using trGen_mul_comm (b * c) a
  have h1c : (trGen (c * b * a) : TraceRing π A) = trGen (a * c * b) := by
    simpa [mul_assoc] using trGen_mul_comm (c * b) a
  have h1d : (trGen (b * c * a * (c * b * a)) : TraceRing π A) = trGen (a * b * c * a * c * b) := by
    simpa [mul_assoc] using trGen_mul_comm (b * c * a * c * b) a
  rw [show b * c * (c * b)⁻¹ = b * c * b⁻¹ * c⁻¹ by group, h1b, h1c, h1d] at h1
  have h3 := trGen_mul (A := A) (a * b * c) (a * c)
  rw [show a * b * c * (a * c)⁻¹ = a * b * a⁻¹ by group,
    show a * b * c * (a * c) = a * b * c * a * c by group, trGen_conj a b] at h3
  have h4 : (trGen (a * b * c * a * c * b⁻¹) : TraceRing π A) =
      trGen (b⁻¹ * a * b * c * (a * c)) := by
    simpa [mul_assoc] using trGen_mul_comm (a * b * c * a * c) b⁻¹
  have h5 := trGen_mul (A := A) (b⁻¹ * a * b * c) (a * c)
  rw [show b⁻¹ * a * b * c * (a * c)⁻¹ = b⁻¹ * (a * b * a⁻¹) by group] at h5
  have h6 : (trGen (b⁻¹ * (a * b * a⁻¹)) : TraceRing π A) = trGen (a * b * a⁻¹ * b⁻¹) := by
    simpa [mul_assoc] using trGen_mul_comm b⁻¹ (a * b * a⁻¹)
  have h7 : (trGen (b⁻¹ * a * b * c) : TraceRing π A) = trGen (a * b * c * b⁻¹) := by
    simpa [mul_assoc] using trGen_mul_comm b⁻¹ (a * b * c)
  have h9 : (trGen (a * b * c * b) : TraceRing π A) = trGen (c * b * (a * b)) := by
    simpa [mul_assoc] using trGen_mul_comm (a * b) (c * b)
  linear_combination -h1 - trGen_mul (A := A) (a * b * c * a * c) b -
    (trGen b : TraceRing π A) * h3 - h4 + h5 + h6 +
    (trGen (a * c) : TraceRing π A) * (-h7 + trGen_mul (A := A) (a * b * c) b + h9 +
      trGen_mul_right_repeat (A := A) c a b + trGen_mul (A := A) c a +
      trGen_mul_comm (A := A) c a) +
    (trGen (a * b) : TraceRing π A) * (trGen (a * c) : TraceRing π A) *
      trGen_mul_comm (A := A) c b +
    trGen_commutator (A := A) a b + trGen_commutator (A := A) b c

/-- Universal four-element trace reduction identity in $R_A(\pi)$:
$2 \mathrm{tr}_{abcd}$ is an explicit polynomial in traces of words of length at most $3$ in
$\{a, b, c, d\}$. -/
theorem trGen_four_twice (a b c d : π) :
    2 * (trGen (a * b * c * d) : TraceRing π A) =
      (trGen (a * b * c) * trGen d + trGen (a * b * d) * trGen c +
          trGen (c * d) * trGen (a * b) - trGen (a * b) * trGen c * trGen d) +
        (trGen (a * b * d) * trGen c + trGen (a * c * d) * trGen b +
          trGen (b * c) * trGen (a * d) - trGen (a * d) * trGen b * trGen c) -
        (trGen (a * b * d) * trGen c + trGen (c * b * d) * trGen a +
          trGen (a * c) * trGen (b * d) - trGen (b * d) * trGen a * trGen c) := by
  have h1 := trGen_three_sum (A := A) (a * b) c d
  have h2 := trGen_three_sum (A := A) (d * a) b c
  have h3 := trGen_three_sum (A := A) (b * d) a c
  have hc1 : (trGen (d * a * b * c) : TraceRing π A) = trGen (a * b * c * d) := by
    simpa [mul_assoc] using trGen_mul_comm d (a * b * c)
  have hc2 : (trGen (d * a * c * b) : TraceRing π A) = trGen (b * d * a * c) := by
    simpa [mul_assoc] using trGen_mul_comm (d * a * c) b
  have hc3 : (trGen (b * d * c * a) : TraceRing π A) = trGen (a * b * d * c) := by
    simpa [mul_assoc] using trGen_mul_comm (b * d * c) a
  have hc4 : (trGen (d * a * b) : TraceRing π A) = trGen (a * b * d) := by
    simpa [mul_assoc] using trGen_mul_comm d (a * b)
  have hc5 : (trGen (d * a * c) : TraceRing π A) = trGen (a * c * d) := by
    simpa [mul_assoc] using trGen_mul_comm d (a * c)
  have hc7 : (trGen (b * d * a) : TraceRing π A) = trGen (a * b * d) := by
    simpa [mul_assoc] using trGen_mul_comm (b * d) a
  have hc8 : (trGen (b * d * c) : TraceRing π A) = trGen (c * b * d) := by
    simpa [mul_assoc] using trGen_mul_comm (b * d) c
  rw [hc1, hc2, hc4, hc5, trGen_mul_comm d a] at h2; rw [hc3, hc7, hc8] at h3
  linear_combination h1 + h2 - h3

end UniversalTraceRing

section FunctorialityAndPoints

variable {π π₁ π₂ π₃ : Type*} [Group π] [Group π₁] [Group π₂] [Group π₃]
variable {A B : Type*} [CommRing A] [CommRing B]

/-- Universal lifting property of `TraceRing π A`: any function $f : \pi \to B$ into a commutative
$A$-algebra $B$ satisfying $f(1) = 2$ and $f(a) f(b) = f(ab) + f(ab^{-1})$ induces a unique
$A$-algebra homomorphism $R_A(\pi) \to_A B$ sending $\mathrm{tr}_a \mapsto f(a)$. -/
@[expose] noncomputable def TraceRing.liftAlg [Algebra A B] (f : π → B)
    (hone : f 1 = 2) (hmul : ∀ a b : π, f a * f b = f (a * b) + f (a * b⁻¹)) :
    TraceRing π A →ₐ[A] B :=
  Ideal.Quotient.liftₐ (traceIdeal π A) (MvPolynomial.aeval f) fun p hp ↦ by
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ hy ↦ by simp [hy]) hp
    rcases hx with rfl | ⟨⟨a, b⟩, rfl⟩
    · simp [hone]
    · simp only [map_sub, map_mul, MvPolynomial.aeval_X]; linear_combination hmul a b

@[simp, grind =] lemma TraceRing.liftAlg_trGen [Algebra A B] (f : π → B)
    (hone : f 1 = 2) (hmul : ∀ a b : π, f a * f b = f (a * b) + f (a * b⁻¹)) (a : π) :
    TraceRing.liftAlg (A := A) f hone hmul (trGen a) = f a := MvPolynomial.aeval_X f a

/-- Two $A$-algebra homomorphisms out of `TraceRing π A` agree iff they agree on every `trGen a`. -/
@[ext] theorem TraceRing.algHom_ext [Algebra A B] {φ ψ : TraceRing π A →ₐ[A] B}
    (h : ∀ a : π, φ (trGen a) = ψ (trGen a)) : φ = ψ := by
  have hcomp : φ.comp (Ideal.Quotient.mkₐ A (traceIdeal π A)) =
      ψ.comp (Ideal.Quotient.mkₐ A (traceIdeal π A)) := MvPolynomial.algHom_ext fun a ↦ h a
  ext x; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x; exact AlgHom.congr_fun hcomp p

/-- Two ring homomorphisms out of `TraceRing π ℤ` agree iff they agree on every `trGen a`. -/
@[ext] theorem TraceRing.intRingHom_ext {φ ψ : TraceRing π ℤ →+* A}
    (h : ∀ a : π, φ (trGen a) = ψ (trGen a)) : φ = ψ :=
  RingHom.toIntAlgHom_injective (TraceRing.algHom_ext fun a ↦ h a)

/-- Every representation $\rho : \pi \to \mathrm{SL}_2(B)$ into a commutative $A$-algebra $B$
induces a canonical $A$-algebra homomorphism `evalRepAlg ρ : TraceRing π A →ₐ[A] B` sending
$\mathrm{tr}_a \mapsto \mathrm{tr}(\rho(a))$. -/
@[expose] noncomputable def evalRepAlg [Algebra A B] (ρ : π →* SpecialLinearGroup (Fin 2) B) :
    TraceRing π A →ₐ[A] B :=
  TraceRing.liftAlg (A := A) (fun a ↦ sl2Trace (ρ a)) (by simp)
    fun a b ↦ by simpa [map_mul, map_inv] using (sl2Trace_mul_add_mul_inv (ρ a) (ρ b)).symm

@[simp, grind =]
lemma evalRepAlg_trGen [Algebra A B] (ρ : π →* SpecialLinearGroup (Fin 2) B) (a : π) :
    evalRepAlg (A := A) ρ (trGen a) = sl2Trace (ρ a) :=
  TraceRing.liftAlg_trGen (A := A) _ _ _ a

/-- The trace evaluation homomorphism `evalRepAlg` is invariant under $\mathrm{SL}_2(B)$-conjugation
via `PaperLib.MonoidHom.conjBy`. -/
@[simp, grind =] theorem evalRepAlg_conjBy [Algebra A B]
    (g : SpecialLinearGroup (Fin 2) B) (ρ : π →* SpecialLinearGroup (Fin 2) B) :
    evalRepAlg (A := A) (PaperLib.MonoidHom.conjBy g ρ) = evalRepAlg (A := A) ρ := by
  apply TraceRing.algHom_ext; intro a; simp

variable (A) in
/-- Covariant functoriality $R_A(\pi_1) \to_A R_A(\pi_2)$ along $f : \pi_1 \to \pi_2$. -/
@[expose] noncomputable def TraceRing.map (f : π₁ →* π₂) : TraceRing π₁ A →ₐ[A] TraceRing π₂ A :=
  TraceRing.liftAlg (A := A) (fun a ↦ trGen (f a)) (by simp)
    fun a b ↦ by simp [map_mul, map_inv, trGen_mul]

variable (A) in
@[simp, grind =] lemma TraceRing.map_trGen (f : π₁ →* π₂) (a : π₁) :
    TraceRing.map A f (trGen a) = trGen (f a) := TraceRing.liftAlg_trGen (A := A) _ _ _ a

variable (π A) in
/-- `TraceRing.map` preserves the identity homomorphism. -/
@[simp] theorem TraceRing.map_id :
    TraceRing.map A (MonoidHom.id π) = AlgHom.id A (TraceRing π A) := by
  apply TraceRing.algHom_ext; intro a; simp

variable (A) in
/-- `TraceRing.map` preserves composition of group homomorphisms. -/
@[simp] theorem TraceRing.map_comp (g : π₂ →* π₃) (f : π₁ →* π₂) :
    TraceRing.map A (g.comp f) = (TraceRing.map A g).comp (TraceRing.map A f) := by
  apply TraceRing.algHom_ext; intro a; simp

variable (π A) in
/-- An $A$-valued point of the $\mathrm{SL}_2$ character variety
$X(\pi) = \mathrm{Spec}\,R_{\mathbb{Z}}(\pi)$, modeled as `TraceRing π ℤ →+* A`. -/
abbrev CharPoint : Type _ := TraceRing π ℤ →+* A

/-- Evaluation of the regular trace function $\mathrm{tr}_a$ at $\chi \in X(\pi)(A)$. -/
noncomputable def charTrace (χ : CharPoint π A) (a : π) : A := χ (trGen a)

lemma charTrace_def (χ : CharPoint π A) (a : π) : charTrace χ a = χ (trGen a) := by rfl

@[simp, grind =]
lemma charTrace_one (χ : CharPoint π A) : charTrace χ 1 = 2 := by simp [charTrace_def, map_ofNat]

/-- At every $\chi \in X(\pi)(A)$,
$\mathrm{tr}_a(\chi)\mathrm{tr}_b(\chi) = \mathrm{tr}_{ab}(\chi) + \mathrm{tr}_{ab^{-1}}(\chi)$. -/
theorem charTrace_mul (χ : CharPoint π A) (a b : π) :
    charTrace χ a * charTrace χ b = charTrace χ (a * b) + charTrace χ (a * b⁻¹) := by
  simp only [charTrace_def, ← map_mul, ← map_add, trGen_mul]

@[simp, grind =]
lemma charTrace_inv (χ : CharPoint π A) (a : π) : charTrace χ a⁻¹ = charTrace χ a := by
  simp [charTrace_def]

/-- The character point in $X(\pi)(A)$ attached to $\rho : \pi \to \mathrm{SL}_2(A)$. -/
noncomputable def repToCharPoint (ρ : π →* SpecialLinearGroup (Fin 2) A) : CharPoint π A :=
  (evalRepAlg (A := ℤ) ρ).toRingHom

lemma repToCharPoint_def (ρ : π →* SpecialLinearGroup (Fin 2) A) :
    repToCharPoint ρ = (evalRepAlg (A := ℤ) ρ).toRingHom := by rfl

@[simp, grind =]
lemma charTrace_repToCharPoint (ρ : π →* SpecialLinearGroup (Fin 2) A) (a : π) :
    charTrace (repToCharPoint ρ) a = sl2Trace (ρ a) := by
  simp [charTrace_def, repToCharPoint_def]

/-- `repToCharPoint` is invariant under $\mathrm{SL}_2(A)$-conjugation via
`PaperLib.MonoidHom.conjBy`. -/
@[simp, grind =] theorem repToCharPoint_conjBy
    (g : SpecialLinearGroup (Fin 2) A) (ρ : π →* SpecialLinearGroup (Fin 2) A) :
    repToCharPoint (PaperLib.MonoidHom.conjBy g ρ) = repToCharPoint ρ := by
  apply TraceRing.intRingHom_ext; intro a; simp [repToCharPoint_def]

/-- Contravariant pullback $f^* : X(\pi_2)(A) \to X(\pi_1)(A)$ along $f : \pi_1 \to \pi_2$. -/
noncomputable def pullbackCharPoint (f : π₁ →* π₂) (χ : CharPoint π₂ A) : CharPoint π₁ A :=
  χ.comp (TraceRing.map ℤ f).toRingHom

lemma pullbackCharPoint_def (f : π₁ →* π₂) (χ : CharPoint π₂ A) :
    pullbackCharPoint f χ = χ.comp (TraceRing.map ℤ f).toRingHom := by rfl

@[simp, grind =]
lemma charTrace_pullbackCharPoint (f : π₁ →* π₂) (χ : CharPoint π₂ A) (a : π₁) :
    charTrace (pullbackCharPoint f χ) a = charTrace χ (f a) := by
  simp [charTrace_def, pullbackCharPoint_def]

/-- `pullbackCharPoint` preserves the identity homomorphism. -/
@[simp] theorem pullbackCharPoint_id (χ : CharPoint π A) :
    pullbackCharPoint (MonoidHom.id π) χ = χ := by
  apply TraceRing.intRingHom_ext; intro a; simp [pullbackCharPoint_def]

/-- `pullbackCharPoint` is contravariant with respect to composition. -/
@[simp] theorem pullbackCharPoint_comp (g : π₂ →* π₃) (f : π₁ →* π₂) (χ : CharPoint π₃ A) :
    pullbackCharPoint (g.comp f) χ = pullbackCharPoint f (pullbackCharPoint g χ) := by
  apply TraceRing.intRingHom_ext; intro a; simp [pullbackCharPoint_def]

/-- On representation points, `pullbackCharPoint f` agrees with precomposition `ρ.comp f`. -/
@[simp] theorem pullbackCharPoint_repToCharPoint (f : π₁ →* π₂)
    (ρ : π₂ →* SpecialLinearGroup (Fin 2) A) :
    pullbackCharPoint f (repToCharPoint ρ) = repToCharPoint (ρ.comp f) := by
  apply TraceRing.intRingHom_ext; intro a; simp [pullbackCharPoint_def, repToCharPoint_def]

end FunctorialityAndPoints

section FiniteGeneration

variable {π : Type*} [Group π] {A : Type*} [CommRing A] {m : ℕ}

/-- A list `l : List (Fin m)` is an ordered word index of length at most $3$ if it is strictly
increasing and satisfies $1 \le |l| \le 3$. -/
def IsOrderedWordIdx (l : List (Fin m)) : Prop :=
  l.Pairwise (· < ·) ∧ 1 ≤ l.length ∧ l.length ≤ 3

lemma isOrderedWordIdx_def (l : List (Fin m)) :
    IsOrderedWordIdx l ↔ l.Pairwise (· < ·) ∧ 1 ≤ l.length ∧ l.length ≤ 3 := by rfl

@[grind =]
theorem isOrderedWordIdx_iff (l : List (Fin m)) :
    IsOrderedWordIdx l ↔ l.Pairwise (· < ·) ∧ 1 ≤ l.length ∧ l.length ≤ 3 := by rfl

/-- The empty list is not a valid ordered word index (non-tautology witness). -/
theorem not_isOrderedWordIdx_nil : ¬ IsOrderedWordIdx ([] : List (Fin m)) := by
  simp [isOrderedWordIdx_iff]

/-- The product $a_{i_1} \cdots a_{i_k} \in \pi$ attached to `gen : Fin m → π` and
`l : List (Fin m)`. -/
def orderedGenWord (gen : Fin m → π) (l : List (Fin m)) : π := (l.map gen).prod

lemma orderedGenWord_def (gen : Fin m → π) (l : List (Fin m)) :
    orderedGenWord gen l = (l.map gen).prod := by rfl

@[simp, grind =]
lemma orderedGenWord_nil (gen : Fin m → π) : orderedGenWord gen [] = 1 := by rfl

@[simp, grind =]
lemma orderedGenWord_cons (gen : Fin m → π) (i : Fin m) (l : List (Fin m)) :
    orderedGenWord gen (i :: l) = gen i * orderedGenWord gen l := by rfl

@[simp, grind =]
lemma orderedGenWord_append (gen : Fin m → π) (l₁ l₂ : List (Fin m)) :
    orderedGenWord gen (l₁ ++ l₂) = orderedGenWord gen l₁ * orderedGenWord gen l₂ := by
  simp [orderedGenWord_def]

variable (A) in
/-- The finite generating set
$\{\mathrm{tr}_{a_{i_1} \cdots a_{i_k}} : 1 \le i_1 < \dots < i_k \le m,\, 1 \le k \le 3\}$
of $R_A(\pi)$. -/
def orderedTripleGenerators (gen : Fin m → π) : Set (TraceRing π A) :=
  {x | ∃ l : List (Fin m), IsOrderedWordIdx l ∧ x = trGen (orderedGenWord gen l)}

variable (A) in
lemma orderedTripleGenerators_def (gen : Fin m → π) :
    orderedTripleGenerators A gen =
      {x | ∃ l : List (Fin m), IsOrderedWordIdx l ∧ x = trGen (orderedGenWord gen l)} := by rfl

variable (A) in
@[grind =]
lemma mem_orderedTripleGenerators_iff (gen : Fin m → π) (x : TraceRing π A) :
    x ∈ orderedTripleGenerators A gen ↔
      ∃ l : List (Fin m), IsOrderedWordIdx l ∧ x = trGen (orderedGenWord gen l) := by rfl

variable (A) in
/-- The set `orderedTripleGenerators A gen` of ordered trace generators of length at most $3$ is
finite. -/
theorem orderedTripleGenerators_finite (gen : Fin m → π) :
    (orderedTripleGenerators A gen).Finite := by
  let f : (Σ k : Fin 4, Fin k.val → Fin m) → TraceRing π A :=
    fun s ↦ trGen (orderedGenWord gen (List.ofFn s.2))
  refine (Set.finite_range f).subset ?_
  rintro x ⟨l, ⟨_, _, hlen⟩, rfl⟩
  exact ⟨⟨⟨l.length, Nat.lt_succ_of_le hlen⟩, l.get⟩, by simp [f]⟩

variable (A) in
/-- The finite set of traces $\mathrm{tr}_{a_{i_1}\cdots a_{i_k}}$ of all nonempty strictly
increasing generator words $1 \le i_1 < \dots < i_k \le m$ in $R_A(\pi)$ (valid over any
commutative ring $A$, including $\mathbb{Z}$, without assuming $2$ is invertible). -/
def strictOrderedGenerators (gen : Fin m → π) : Set (TraceRing π A) :=
  {x | ∃ l : List (Fin m), l.Pairwise (· < ·) ∧ l ≠ [] ∧ x = trGen (orderedGenWord gen l)}

variable (A) in
lemma strictOrderedGenerators_def (gen : Fin m → π) :
    strictOrderedGenerators A gen =
      {x | ∃ l : List (Fin m), l.Pairwise (· < ·) ∧ l ≠ [] ∧
        x = trGen (orderedGenWord gen l)} := by rfl

variable (A) in
@[grind =]
lemma mem_strictOrderedGenerators_iff (gen : Fin m → π) (x : TraceRing π A) :
    x ∈ strictOrderedGenerators A gen ↔
      ∃ l : List (Fin m), l.Pairwise (· < ·) ∧ l ≠ [] ∧
        x = trGen (orderedGenWord gen l) := by rfl

variable (A) in
/-- Every element of `orderedTripleGenerators A gen` lies in `strictOrderedGenerators A gen`. -/
theorem orderedTripleGenerators_subset_strictOrderedGenerators (gen : Fin m → π) :
    orderedTripleGenerators A gen ⊆ strictOrderedGenerators A gen := by
  rintro x ⟨l, ⟨hpw, hmin, _⟩, rfl⟩
  exact ⟨l, hpw, List.ne_nil_of_length_pos hmin, rfl⟩

variable (A) in
/-- The set `strictOrderedGenerators A gen` is finite (bounded by the power set of `Fin m`). -/
theorem strictOrderedGenerators_finite (gen : Fin m → π) :
    (strictOrderedGenerators A gen).Finite := by
  let f : (Σ k : Fin (m + 1), Fin k.val → Fin m) → TraceRing π A :=
    fun s ↦ trGen (orderedGenWord gen (List.ofFn s.2))
  refine (Set.finite_range f).subset ?_
  rintro x ⟨l, hpw, _, rfl⟩
  have hnd : l.Nodup := hpw.imp ne_of_lt
  have hlen : l.length ≤ m := by simpa [Fintype.card_fin] using hnd.length_le_card
  exact ⟨⟨⟨l.length, Nat.lt_succ_of_le hlen⟩, l.get⟩, by simp [f]⟩

private def signedGenWord (gen : Fin m → π) (l : List (Fin m × Bool)) : π :=
  (l.map fun p ↦ if p.2 then gen p.1 else (gen p.1)⁻¹).prod

private lemma trGen_signedGenWord_mem_of_orderedGenWord_mem {S : Subalgebra A (TraceRing π A)}
    (gen : Fin m → π) (hord : ∀ l : List (Fin m), trGen (orderedGenWord gen l) ∈ S) :
    ∀ l : List (Fin m × Bool), (trGen (signedGenWord gen l) : TraceRing π A) ∈ S := by
  intro l
  induction hk : l.countP (fun p ↦ !p.2) using Nat.strong_induction_on generalizing l with
  | ind k ih =>
    subst hk
    by_cases hneg : ∃ p ∈ l, (!p.2) = true
    · rcases hneg with ⟨⟨i, b⟩, hmem, hb⟩
      have hbf : b = false := by simpa using hb
      subst hbf
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem
      have hcyc : (trGen (signedGenWord gen (l₁ ++ (i, false) :: l₂)) : TraceRing π A) =
          trGen (signedGenWord gen (l₂ ++ l₁) * (gen i)⁻¹) := by
        have hp : signedGenWord gen (l₁ ++ (i, false) :: l₂) =
            signedGenWord gen l₁ * ((gen i)⁻¹ * signedGenWord gen l₂) := by simp [signedGenWord]
        rw [hp, ← mul_assoc, trGen_mul_comm _ (signedGenWord gen l₂), ← mul_assoc]
        simp [signedGenWord]
      have hmul := trGen_mul (A := A) (signedGenWord gen (l₂ ++ l₁)) (gen i)
      have hpos : signedGenWord gen (l₂ ++ l₁) * gen i =
          signedGenWord gen (l₂ ++ l₁ ++ [(i, true)]) := by simp [signedGenWord, mul_assoc]
      rw [hcyc, show (trGen (signedGenWord gen (l₂ ++ l₁) * (gen i)⁻¹) : TraceRing π A) =
          trGen (signedGenWord gen (l₂ ++ l₁)) * trGen (gen i) -
            trGen (signedGenWord gen (l₂ ++ l₁ ++ [(i, true)])) by
        rw [← hpos]; linear_combination -hmul]
      have hlt1 : (l₂ ++ l₁).countP (fun p ↦ !p.2) <
          (l₁ ++ (i, false) :: l₂).countP (fun p ↦ !p.2) := by
        simp only [List.countP_append, List.countP_cons, Bool.not_false, ↓reduceIte]; omega
      have hlt2 : (l₂ ++ l₁ ++ [(i, true)]).countP (fun p ↦ !p.2) <
          (l₁ ++ (i, false) :: l₂).countP (fun p ↦ !p.2) := by
        simp only [List.countP_append, List.countP_cons, List.countP_nil, Bool.not_true,
          Bool.not_false, Bool.false_eq_true, ↓reduceIte]; omega
      exact sub_mem (mul_mem (ih _ hlt1 _ rfl) (by simpa [orderedGenWord] using hord [i]))
        (ih _ hlt2 _ rfl)
    · have hall : ∀ p ∈ l, p.2 = true := fun p hp ↦ by
        by_contra hfalse; exact hneg ⟨p, hp, by simpa using hfalse⟩
      have hpos : signedGenWord gen l = orderedGenWord gen (l.map Prod.fst) := by
        clear ih hneg; induction l with
        | nil => rfl
        | cons p tl iht =>
          have hp := hall p List.mem_cons_self
          have hstep := iht fun q hq ↦ hall q (List.mem_cons_of_mem p hq)
          change (if p.2 = true then gen p.1 else (gen p.1)⁻¹) * signedGenWord gen tl =
            gen p.1 * orderedGenWord gen (tl.map Prod.fst)
          simp [hp, hstep]
      rw [hpos]; exact hord (l.map Prod.fst)

private lemma exists_signedGenWord_of_mem_closure (gen : Fin m → π) {w : π}
    (hw : w ∈ Subgroup.closure (Set.range gen)) :
    ∃ l : List (Fin m × Bool), w = signedGenWord gen l := by
  have hinv (l : List (Fin m × Bool)) :
      ∃ l' : List (Fin m × Bool), (signedGenWord gen l)⁻¹ = signedGenWord gen l' := by
    induction l with
    | nil => exact ⟨[], by simp [signedGenWord]⟩
    | cons p tl ih =>
      rcases ih with ⟨l', hl'⟩
      refine ⟨l' ++ [(p.1, !p.2)], ?_⟩
      change ((if p.2 then gen p.1 else (gen p.1)⁻¹) * signedGenWord gen tl)⁻¹ = _
      rw [_root_.mul_inv_rev, hl']; rcases p with ⟨i, _ | _⟩ <;> simp [signedGenWord]
  refine Subgroup.closure_induction (fun x hx ↦ ?_) ⟨[], rfl⟩
    (fun _ _ _ _ ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ ↦ ⟨l₁ ++ l₂, by simp [hl₁, hl₂, signedGenWord]⟩)
    (fun _ _ ⟨l, hl⟩ ↦ hl ▸ hinv l) hw
  rcases hx with ⟨i, rfl⟩; exact ⟨[(i, true)], by simp [signedGenWord]⟩

private lemma subalgebra_eq_top_of_orderedGenWord_mem {S : Subalgebra A (TraceRing π A)}
    (gen : Fin m → π) (hgen : Subgroup.closure (Set.range gen) = ⊤)
    (hord : ∀ l : List (Fin m), trGen (orderedGenWord gen l) ∈ S) : S = ⊤ := by
  rw [eq_top_iff]; rintro x -
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C r => exact Subalgebra.algebraMap_mem _ r
  | add _ _ hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X _ w hp =>
    rw [map_mul]; refine mul_mem hp ?_; change trGen w ∈ S
    rcases exists_signedGenWord_of_mem_closure gen (hgen ▸ Subgroup.mem_top w) with ⟨l, rfl⟩
    exact trGen_signedGenWord_mem_of_orderedGenWord_mem gen hord l

private lemma trGen_gen_mem_adjoin (gen : Fin m → π) (i : Fin m) :
    (trGen (gen i) : TraceRing π A) ∈ Algebra.adjoin A (orderedTripleGenerators A gen) :=
  Algebra.subset_adjoin ⟨[i], by simp [isOrderedWordIdx_iff], by simp⟩

private lemma trGen_mul_gen_mem_adjoin (gen : Fin m → π) (i j : Fin m) :
    (trGen (gen i * gen j) : TraceRing π A) ∈ Algebra.adjoin A (orderedTripleGenerators A gen) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact Algebra.subset_adjoin ⟨[i, j], by simp [isOrderedWordIdx_iff, hij], by simp⟩
  · rw [← sq, trGen_sq]
    exact sub_mem (pow_mem (trGen_gen_mem_adjoin gen i) 2)
      (by rw [← one_add_one_eq_two]; exact add_mem (one_mem _) (one_mem _))
  · rw [trGen_mul_comm]
    exact Algebra.subset_adjoin ⟨[j, i], by simp [isOrderedWordIdx_iff, hji], by simp⟩

private lemma trGen_triple_lt_mem_adjoin (gen : Fin m → π) {i j k : Fin m}
    (hij : i < j) (hjk : j < k) :
    (trGen (gen i * gen j * gen k) : TraceRing π A) ∈
      Algebra.adjoin A (orderedTripleGenerators A gen) :=
  Algebra.subset_adjoin
    ⟨[i, j, k], ⟨by simp [hij, hjk, lt_trans hij hjk], by simp, by simp⟩, by simp [mul_assoc]⟩

private lemma trGen_triple_swap_mem_adjoin (gen : Fin m → π) {i j k : Fin m}
    (hik : i < k) (hkj : k < j) :
    (trGen (gen i * gen j * gen k) : TraceRing π A) ∈
      Algebra.adjoin A (orderedTripleGenerators A gen) := by
  have hsum : (trGen (gen i * gen j * gen k) : TraceRing π A) + trGen (gen i * gen k * gen j) ∈
      Algebra.adjoin A (orderedTripleGenerators A gen) := by
    rw [trGen_three_sum]
    exact sub_mem
      (add_mem (add_mem (mul_mem (trGen_mul_gen_mem_adjoin gen i j) (trGen_gen_mem_adjoin gen k))
        (mul_mem (trGen_mul_gen_mem_adjoin gen i k) (trGen_gen_mem_adjoin gen j)))
        (mul_mem (trGen_mul_gen_mem_adjoin gen j k) (trGen_gen_mem_adjoin gen i)))
      (mul_mem (mul_mem (trGen_gen_mem_adjoin gen i) (trGen_gen_mem_adjoin gen j))
        (trGen_gen_mem_adjoin gen k))
  simpa only [add_sub_cancel_right] using sub_mem hsum (trGen_triple_lt_mem_adjoin gen hik hkj)

private lemma trGen_mul_three_gen_mem_adjoin (gen : Fin m → π) (i j k : Fin m) :
    (trGen (gen i * gen j * gen k) : TraceRing π A) ∈
      Algebra.adjoin A (orderedTripleGenerators A gen) := by
  have hcyc1 (a b c : Fin m) : (trGen (gen a * gen b * gen c) : TraceRing π A) =
      trGen (gen b * gen c * gen a) := by
    simpa [mul_assoc] using trGen_mul_comm (A := A) (gen a) (gen b * gen c)
  have hcyc2 (a b c : Fin m) : (trGen (gen a * gen b * gen c) : TraceRing π A) =
      trGen (gen c * gen a * gen b) := by
    simpa [mul_assoc] using trGen_mul_comm (A := A) (gen a * gen b) (gen c)
  have hdup (a b : Fin m) : (trGen (gen a * gen a * gen b) : TraceRing π A) ∈
      Algebra.adjoin A (orderedTripleGenerators A gen) := by
    have h1 : (trGen (gen a * gen a * gen b) : TraceRing π A) = trGen (gen a * gen b * gen a) := by
      simpa [mul_assoc] using trGen_mul_comm (A := A) (gen a) (gen a * gen b)
    have h2 := trGen_mul (A := A) (gen a * gen b) (gen a)
    rw [trGen_conj] at h2
    rw [show (trGen (gen a * gen a * gen b) : TraceRing π A) =
        trGen (gen a * gen b) * trGen (gen a) - trGen (gen b) by linear_combination h1 - h2]
    exact sub_mem (mul_mem (trGen_mul_gen_mem_adjoin gen a b) (trGen_gen_mem_adjoin gen a))
      (trGen_gen_mem_adjoin gen b)
  rcases lt_trichotomy i j with hij | rfl | hji
  · rcases lt_trichotomy j k with hjk | rfl | hkj
    · exact trGen_triple_lt_mem_adjoin gen hij hjk
    · rw [hcyc1]; exact hdup j i
    · rcases lt_trichotomy i k with hik | rfl | hki
      · exact trGen_triple_swap_mem_adjoin gen hik hkj
      · rw [hcyc2]; exact hdup i j
      · rw [hcyc2]; exact trGen_triple_lt_mem_adjoin gen hki hij
  · exact hdup i k
  · rcases lt_trichotomy i k with hik | rfl | hki
    · rw [hcyc1]; exact trGen_triple_swap_mem_adjoin gen hji hik
    · rw [hcyc2]; exact hdup i j
    · rcases lt_trichotomy j k with hjk | rfl | hkj
      · rw [hcyc1]; exact trGen_triple_lt_mem_adjoin gen hjk hki
      · rw [hcyc1]; exact hdup j i
      · rw [hcyc2]; exact trGen_triple_swap_mem_adjoin gen hkj hji

/-- Finite generation of $\mathrm{SL}_2$ trace rings (when $2$ is invertible): if `gen : Fin m → π`
generates $\pi$ and $2$ is invertible in $A$, then $R_A(\pi)$ is generated as an $A$-algebra by the
finite set `orderedTripleGenerators A gen` of traces $\mathrm{tr}_{a_{i_1}\cdots a_{i_k}}$ with
$1 \le i_1 < \dots < i_k \le m$ and $1 \le k \le 3$. -/
theorem adjoin_orderedTripleGenerators_eq_top [Invertible (2 : A)] (gen : Fin m → π)
    (hgen : Subgroup.closure (Set.range gen) = ⊤) :
    Algebra.adjoin A (orderedTripleGenerators A gen) = ⊤ := by
  refine subalgebra_eq_top_of_orderedGenWord_mem gen hgen fun l ↦ ?_
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    subst hn
    rcases l with _ | ⟨i, _ | ⟨j, _ | ⟨k, _ | ⟨d, rest⟩⟩⟩⟩
    · simp only [orderedGenWord_nil, trGen_one, ← one_add_one_eq_two]
      exact add_mem (one_mem _) (one_mem _)
    · simpa [orderedGenWord] using trGen_gen_mem_adjoin gen i
    · simpa [orderedGenWord] using trGen_mul_gen_mem_adjoin gen i j
    · simpa [orderedGenWord, mul_assoc] using trGen_mul_three_gen_mem_adjoin gen i j k
    · let S := Algebra.adjoin A (orderedTripleGenerators A gen)
      let D : π := orderedGenWord gen (d :: rest)
      have hhalf : (trGen (gen i * gen j * gen k * D) : TraceRing π A) =
          algebraMap A (TraceRing π A) (⅟(2 : A)) *
            (2 * trGen (gen i * gen j * gen k * D)) := by
        rw [← mul_assoc, ← map_ofNat (algebraMap A (TraceRing π A)) 2, ← map_mul,
          invOf_mul_self, map_one, one_mul]
      have h1 (a : Fin m) : (trGen (gen a * D) : TraceRing π A) ∈ S := by
        simpa [D] using ih (a :: d :: rest).length (by simp) (a :: d :: rest) rfl
      have h2 (a b : Fin m) : (trGen (gen a * gen b * D) : TraceRing π A) ∈ S := by
        simpa [D, mul_assoc] using
          ih (a :: b :: d :: rest).length (by simp) (a :: b :: d :: rest) rfl
      have hd : (trGen D : TraceRing π A) ∈ S := ih (d :: rest).length (by simp) (d :: rest) rfl
      rw [show orderedGenWord gen (i :: j :: k :: d :: rest) =
          gen i * gen j * gen k * D by simp [D, mul_assoc], hhalf, trGen_four_twice]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) (sub_mem (add_mem
        (sub_mem (add_mem (add_mem (mul_mem (trGen_mul_three_gen_mem_adjoin gen i j k) hd)
          (mul_mem (h2 i j) (trGen_gen_mem_adjoin gen k)))
          (mul_mem (h1 k) (trGen_mul_gen_mem_adjoin gen i j)))
          (mul_mem (mul_mem (trGen_mul_gen_mem_adjoin gen i j) (trGen_gen_mem_adjoin gen k)) hd))
        (sub_mem (add_mem (add_mem (mul_mem (h2 i j) (trGen_gen_mem_adjoin gen k))
          (mul_mem (h2 i k) (trGen_gen_mem_adjoin gen j)))
          (mul_mem (trGen_mul_gen_mem_adjoin gen j k) (h1 i)))
          (mul_mem (mul_mem (h1 i) (trGen_gen_mem_adjoin gen j)) (trGen_gen_mem_adjoin gen k))))
        (sub_mem (add_mem (add_mem (mul_mem (h2 i j) (trGen_gen_mem_adjoin gen k))
          (mul_mem (h2 k j) (trGen_gen_mem_adjoin gen i)))
          (mul_mem (trGen_mul_gen_mem_adjoin gen i k) (h1 j)))
          (mul_mem (mul_mem (h1 j) (trGen_gen_mem_adjoin gen i)) (trGen_gen_mem_adjoin gen k))))

/-- Specialization of `adjoin_orderedTripleGenerators_eq_top` to any characteristic-zero field $K$
(in particular $\mathbb{Q}$ or $\mathbb{C}$). -/
theorem adjoin_orderedTripleGenerators_field_eq_top {K : Type*} [Field K] [CharZero K]
    (gen : Fin m → π) (hgen : Subgroup.closure (Set.range gen) = ⊤) :
    Algebra.adjoin K (orderedTripleGenerators K gen) = ⊤ :=
  @adjoin_orderedTripleGenerators_eq_top _ _ K _ _ (invertibleOfNonzero two_ne_zero) gen hgen

private lemma trGen_orderedGenWord_append_cons_cons (gen : Fin m → π) (u v : List (Fin m))
    (i j : Fin m) :
    (trGen (orderedGenWord gen (u ++ i :: j :: v)) : TraceRing π A) =
      trGen (orderedGenWord gen (v ++ u) * gen i * gen j) := by
  have h1 : orderedGenWord gen (u ++ i :: j :: v) =
      (orderedGenWord gen u * gen i * gen j) * orderedGenWord gen v := by simp [mul_assoc]
  have h2 : orderedGenWord gen (v ++ u) * gen i * gen j =
      orderedGenWord gen v * (orderedGenWord gen u * gen i * gen j) := by simp [mul_assoc]
  rw [h1, h2, trGen_mul_comm]

private lemma trGen_orderedGenWord_adj_swap_add_mem (gen : Fin m → π) (u v : List (Fin m))
    (i j : Fin m)
    (ih : ∀ l' : List (Fin m), l'.length < (u ++ i :: j :: v).length →
      (trGen (orderedGenWord gen l') : TraceRing π A) ∈
        Algebra.adjoin A (strictOrderedGenerators A gen)) :
    (trGen (orderedGenWord gen (u ++ i :: j :: v)) : TraceRing π A) +
      trGen (orderedGenWord gen (u ++ j :: i :: v)) ∈
        Algebra.adjoin A (strictOrderedGenerators A gen) := by
  let S := Algebra.adjoin A (strictOrderedGenerators A gen)
  let w : π := orderedGenWord gen (v ++ u)
  rw [trGen_orderedGenWord_append_cons_cons, trGen_orderedGenWord_append_cons_cons, trGen_three_sum]
  have hsub :=
    Algebra.adjoin_mono (R := A) (orderedTripleGenerators_subset_strictOrderedGenerators A gen)
  have hi : (trGen (gen i) : TraceRing π A) ∈ S := hsub (trGen_gen_mem_adjoin gen i)
  have hj : (trGen (gen j) : TraceRing π A) ∈ S := hsub (trGen_gen_mem_adjoin gen j)
  have hw := ih (v ++ u) (by simp only [List.length_append, List.length_cons]; omega)
  have hwi : (trGen (w * gen i) : TraceRing π A) ∈ S := by
    rw [show w * gen i = orderedGenWord gen (v ++ u ++ [i]) by simp [w, mul_assoc]]
    exact ih _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  have hwj : (trGen (w * gen j) : TraceRing π A) ∈ S := by
    rw [show w * gen j = orderedGenWord gen (v ++ u ++ [j]) by simp [w, mul_assoc]]
    exact ih _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  exact sub_mem (add_mem (add_mem (mul_mem hwi hj) (mul_mem hwj hi))
    (mul_mem (hsub (trGen_mul_gen_mem_adjoin gen i j)) hw)) (mul_mem (mul_mem hw hi) hj)

private lemma trGen_orderedGenWord_orderedInsert_iff (gen : Fin m → π) (a : Fin m) :
    ∀ (v u : List (Fin m)),
      (∀ l' : List (Fin m), l'.length < (u ++ a :: v).length →
        (trGen (orderedGenWord gen l') : TraceRing π A) ∈
          Algebra.adjoin A (strictOrderedGenerators A gen)) →
      ((trGen (orderedGenWord gen (u ++ a :: v)) : TraceRing π A) ∈
          Algebra.adjoin A (strictOrderedGenerators A gen) ↔
        (trGen (orderedGenWord gen (u ++ List.orderedInsert (· ≤ ·) a v)) : TraceRing π A) ∈
          Algebra.adjoin A (strictOrderedGenerators A gen))
  | [], _, _ => by simp
  | b :: v, u, ih => by
    rw [show List.orderedInsert (· ≤ ·) a (b :: v) =
        if a ≤ b then a :: b :: v else b :: List.orderedInsert (· ≤ ·) a v by simp]
    split_ifs
    · rfl
    · have hsum := trGen_orderedGenWord_adj_swap_add_mem (A := A) gen u v a b ih
      have hswap :
          (trGen (orderedGenWord gen (u ++ a :: b :: v)) : TraceRing π A) ∈
              Algebra.adjoin A (strictOrderedGenerators A gen) ↔
            (trGen (orderedGenWord gen (u ++ b :: a :: v)) : TraceRing π A) ∈
              Algebra.adjoin A (strictOrderedGenerators A gen) :=
        ⟨fun h ↦ by simpa only [add_sub_cancel_left] using sub_mem hsum h,
         fun h ↦ by simpa only [add_sub_cancel_right] using sub_mem hsum h⟩
      rw [hswap, show u ++ b :: a :: v = (u ++ [b]) ++ a :: v by simp,
        show u ++ b :: List.orderedInsert (· ≤ ·) a v =
          (u ++ [b]) ++ List.orderedInsert (· ≤ ·) a v by simp]
      exact trGen_orderedGenWord_orderedInsert_iff gen a v (u ++ [b]) (by simpa using ih)

private lemma trGen_orderedGenWord_insertionSort_iff (gen : Fin m → π) :
    ∀ (v u : List (Fin m)),
      (∀ l' : List (Fin m), l'.length < (u ++ v).length →
        (trGen (orderedGenWord gen l') : TraceRing π A) ∈
          Algebra.adjoin A (strictOrderedGenerators A gen)) →
      ((trGen (orderedGenWord gen (u ++ v)) : TraceRing π A) ∈
          Algebra.adjoin A (strictOrderedGenerators A gen) ↔
        (trGen (orderedGenWord gen (u ++ v.insertionSort (· ≤ ·))) : TraceRing π A) ∈
          Algebra.adjoin A (strictOrderedGenerators A gen))
  | [], _, _ => by rw [List.insertionSort_nil]
  | a :: v, u, ih => by
    rw [List.insertionSort_cons]
    have h1 := trGen_orderedGenWord_insertionSort_iff gen v (u ++ [a]) (by simpa using ih)
    simp only [List.append_assoc, List.singleton_append] at h1
    exact h1.trans (trGen_orderedGenWord_orderedInsert_iff gen a (v.insertionSort (· ≤ ·)) u
      fun l' hl' ↦ ih l' (hl'.trans_eq (by simp [List.length_insertionSort])))

private lemma pairwise_lt_or_exists_adj_dup :
    ∀ {s : List (Fin m)}, s.Pairwise (· ≤ ·) →
      s.Pairwise (· < ·) ∨ ∃ (u : List (Fin m)) (i : Fin m) (v : List (Fin m)),
        s = u ++ i :: i :: v
  | [], _ => Or.inl List.Pairwise.nil
  | [_], _ => Or.inl (List.pairwise_singleton _ _)
  | x :: y :: xs, hpw => by
    have hxy : x ≤ y := (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
    have htail : (y :: xs).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).2
    rcases lt_or_eq_of_le hxy with hlt | rfl
    · rcases pairwise_lt_or_exists_adj_dup htail with hlt_tail | ⟨u, i, v, heq⟩
      · refine Or.inl (List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, hlt_tail⟩)
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact hlt
        · exact lt_trans hlt ((List.pairwise_cons.mp hlt_tail).1 z hzs)
      · exact Or.inr ⟨x :: u, i, v, by simp [heq]⟩
    · exact Or.inr ⟨[], x, xs, rfl⟩

/-- Unconditional finite generation of $\mathrm{SL}_2$ trace rings over any commutative ring $A$
(including $\mathbb{Z}$, without assuming $2$ is invertible): if `gen : Fin m → π` generates $\pi$,
then $R_A(\pi)$ is generated as an $A$-algebra by `strictOrderedGenerators A gen`. -/
theorem adjoin_strictOrderedGenerators_eq_top (gen : Fin m → π)
    (hgen : Subgroup.closure (Set.range gen) = ⊤) :
    Algebra.adjoin A (strictOrderedGenerators A gen) = ⊤ := by
  refine subalgebra_eq_top_of_orderedGenWord_mem gen hgen fun l ↦ ?_
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    subst hn
    have hsort := trGen_orderedGenWord_insertionSort_iff (A := A) gen l []
      fun l' hl' ↦ ih l'.length (by simpa using hl') l' rfl
    simp only [List.nil_append] at hsort; rw [hsort]
    set s := l.insertionSort (· ≤ ·)
    have hlen : s.length = l.length := List.length_insertionSort _ _
    rcases pairwise_lt_or_exists_adj_dup
      (List.pairwise_insertionSort (fun a b ↦ a ≤ b) l) with hlt | ⟨u, i, v, heq⟩
    · rcases eq_or_ne s [] with hnil | hne
      · rw [hnil, orderedGenWord_nil, trGen_one, ← one_add_one_eq_two]
        exact add_mem (one_mem _) (one_mem _)
      · exact Algebra.subset_adjoin ⟨s, hlt, hne, rfl⟩
    · change s = u ++ i :: i :: v at heq
      rw [heq, trGen_orderedGenWord_append_cons_cons]
      let S := Algebra.adjoin A (strictOrderedGenerators A gen)
      let w : π := orderedGenWord gen (v ++ u)
      have hmul := trGen_mul (A := A) (w * gen i) (gen i)
      rw [show w * gen i * (gen i)⁻¹ = w by group] at hmul
      rw [show (trGen (w * gen i * gen i) : TraceRing π A) =
          trGen (w * gen i) * trGen (gen i) - trGen w by linear_combination -hmul]
      have hlen' : (u ++ i :: i :: v).length = l.length := heq.symm ▸ hlen
      have hw := ih (v ++ u).length
        (by simp only [List.length_append, List.length_cons] at hlen' ⊢; omega) (v ++ u) rfl
      have hwi : (trGen (w * gen i) : TraceRing π A) ∈ S := by
        rw [show w * gen i = orderedGenWord gen (v ++ u ++ [i]) by simp [w, mul_assoc]]
        exact ih (v ++ u ++ [i]).length
          (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen' ⊢; omega)
          (v ++ u ++ [i]) rfl
      exact sub_mem (mul_mem hwi (Algebra.adjoin_mono (R := A)
        (orderedTripleGenerators_subset_strictOrderedGenerators A gen)
        (trGen_gen_mem_adjoin gen i))) hw

end FiniteGeneration

section Witnesses

private def sl2ShearUpperInt : SpecialLinearGroup (Fin 2) ℤ :=
  ⟨Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else if i = j then 1 else 0, by
    rw [Matrix.det_fin_two]; decide⟩

private def sl2ShearLowerInt : SpecialLinearGroup (Fin 2) ℤ :=
  ⟨Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 1 else if i = j then 1 else 0, by
    rw [Matrix.det_fin_two]; decide⟩

private lemma sl2Trace_shearProd_int : sl2Trace (sl2ShearUpperInt * sl2ShearLowerInt) = 3 := by
  rw [sl2Trace_def, SpecialLinearGroup.coe_mul, matrix_two_trace_eq]
  simp only [sl2ShearUpperInt, sl2ShearLowerInt, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply]
  decide

/-- Explicit $\mathrm{SL}_2(\mathbb{Z})$ non-vacuity witness showing that `sl2Trace` distinguishes
elements of $\mathrm{SL}_2(\mathbb{Z})$: the shear product has trace $3 \neq 2$. -/
theorem exists_sl2Trace_ne_two_int :
    ∃ M : SpecialLinearGroup (Fin 2) ℤ, sl2Trace M = 3 ∧ sl2Trace M ≠ 2 :=
  ⟨sl2ShearUpperInt * sl2ShearLowerInt, sl2Trace_shearProd_int, by decide⟩

/-- Non-vacuity witness for `TraceRing`: over $\mathbb{Z}$ and the nontrivial free group $F_2$,
`TraceRing (FreeGroup (Fin 2)) ℤ` is nontrivial because `evalRepAlg` separates `trGen (g₀ g₁)`
from `trGen 1 = 2`. -/
theorem nontrivial_traceRing_freeGroup_two_int :
    Nontrivial (TraceRing (FreeGroup (Fin 2)) ℤ) := by
  let ρ : FreeGroup (Fin 2) →* SpecialLinearGroup (Fin 2) ℤ :=
    FreeGroup.lift ![sl2ShearUpperInt, sl2ShearLowerInt]
  refine ⟨⟨trGen (FreeGroup.of 0 * FreeGroup.of 1), trGen (1 : FreeGroup (Fin 2)), fun h ↦ ?_⟩⟩
  have hev := congrArg (evalRepAlg (A := ℤ) ρ) h
  have h0 : ρ (FreeGroup.of 0) = sl2ShearUpperInt := by simp [ρ]
  have h1 : ρ (FreeGroup.of 1) = sl2ShearLowerInt := by simp [ρ]
  rw [evalRepAlg_trGen, evalRepAlg_trGen, map_mul, map_one, h0, h1, sl2Trace_shearProd_int,
    sl2Trace_one] at hev
  omega

end Witnesses

end PaperLib.CharacterVariety
