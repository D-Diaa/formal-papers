module

public import PaperLib.Algebra.ClusterScattering.SignCoherence

import PaperLib.Algebra.ClusterScattering.ReadingProof

/-!
# Reading–Speyer Acyclic Real-Root and Admissible Companion Theorem

This module proves the Reading–Speyer acyclic real-root and admissible quasi-Cartan companion
theorem for skew-symmetrizable cluster exchange matrices under standard Lean axioms (via
finite-dimensional
representations of modulated graphs / acyclic species and support-tilting brick mutation in
`ReadingProof`), derives its standard consequences (real-root $c$-vectors, sign coherence,
principal framed alignment, unimodularity, positive Cartan norms, admissible companion existence
for mutation-acyclic matrices, and mutation-acyclicity obstruction for Seven's rank-$4$ tournament
matrix), and establishes base-case witnesses and hypothesis-sharpness counterexamples.

## Main declarations

- `TauCeti.readingSpeyer_acyclicRealRoot`: theorem asserting that every acyclic
  `d`-skew-symmetrizable integer matrix `B₀` on a finite index set `I` has a real-root `Y`-seed
  pattern and admits `canonicalYSeedCompanion B₀ w` as an admissible quasi-Cartan companion of
  `(matrixAtWord B₀ w, d)` at every mutation word `w`.
- `TauCeti.hasReadingSpeyerAcyclicRealRoot`, `TauCeti.readingSpeyerAcyclicRealRoot`,
  `TauCeti.hasRealRootYSeedPattern_of_isAcyclicDiagram`,
  `TauCeti.isAdmissibleQuasiCartanCompanion_canonicalYSeedCompanion_of_isAcyclic`,
  `TauCeti.ExchangeMatrix.hasRealRootYSeedPattern_of_isAcyclicDiagram`,
  `TauCeti.isCartanRealRootOf_cMatrix_of_isAcyclicDiagram`,
  `TauCeti.isCartanRealRoot_cMatrix_of_isAcyclicDiagram`,
  `TauCeti.hasSignCoherentYSeedPattern_of_isAcyclicDiagram`,
  `TauCeti.isSignCoherentExtended_of_isAcyclicDiagram`,
  `TauCeti.framedCMatrix_principalExtendedAtWord_eq_cMatrix_of_isAcyclicDiagram`,
  `TauCeti.det_framedCMatrix_of_isAcyclicDiagram`,
  `TauCeti.linearIndependent_framedCMatrix_of_isAcyclicDiagram`,
  `TauCeti.span_framedCMatrix_eq_top_of_isAcyclicDiagram`,
  `TauCeti.pos_or_neg_cMatrix_of_isAcyclicDiagram`,
  `TauCeti.cartanBilinForm_self_cMatrix_of_isAcyclicDiagram`,
  `TauCeti.cartanBilinForm_self_cMatrix_pos_of_isAcyclicDiagram`,
  `TauCeti.isSignCompatibleCompanion_canonicalYSeedCompanion_of_isAcyclic`,
  `TauCeti.exists_isAdmissibleQuasiCartanCompanion_matrixAtWord_of_isAcyclic`,
  `TauCeti.exists_isAdmissibleQuasiCartanCompanion_of_mutationAcyclic`,
  `TauCeti.matrixAtWord_ne_sevenTournamentMatrix_of_isAcyclicDiagram`,
  `TauCeti.not_isAcyclicDiagram_matrixAtWord_sevenTournamentMatrix`,
  `TauCeti.not_exists_acyclic_mutation_equiv_sevenTournamentMatrix`:
  standard consequences of `readingSpeyer_acyclicRealRoot`.
- `TauCeti.readingSpeyer_typeB2_pureZFC`, `TauCeti.readingSpeyer_typeG2_pureZFC`,
  `TauCeti.readingSpeyer_zero_pureZFC`: elementary (under standard Lean axioms) base-case witnesses
  in rank $2$
  (types $B_2$ and $G_2$) and arbitrary finite rank (zero exchange matrix).
- `TauCeti.sharpness_nonAcyclic_sevenTournamentMatrix_pureZFC`,
  `TauCeti.sharpness_acyclic_nonSkewSymmetrizable_pureZFC`: elementary (under standard Lean axioms)
  hypothesis-sharpness counterexamples refuting the conclusions when either acyclicity or
  skew-symmetrizability is dropped.
-/

@[expose] public section

open Matrix

namespace TauCeti

/-! ### 1. Reading–Speyer Acyclic Real-Root Theorem -/

/-- **Reading–Speyer acyclic real-root and admissible companion theorem**: for every finite index
type `I`, every `d`-skew-symmetrizable integer matrix `B₀ : Matrix I I ℤ` whose directed exchange
diagram is acyclic has a real-root `Y`-seed pattern with respect to `d`, and at every mutation
word `w : List I`, `canonicalYSeedCompanion B₀ w` is an admissible quasi-Cartan companion of
`(matrixAtWord B₀ w, d)`. -/
theorem readingSpeyer_acyclicRealRoot.{u}
    {I : Type u} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) :
    HasRealRootYSeedPattern B₀ d ∧
      ∀ w : List I, IsAdmissibleQuasiCartanCompanion (matrixAtWord B₀ w)
        (canonicalYSeedCompanion B₀ w) d :=
  readingSpeyer_acyclicRealRoot_proof hB₀ hacyc

/-! ### 2. Standard Corollaries of the Reading–Speyer Theorem -/

section ReadingSpeyerCorollaries

/-- The Reading–Speyer acyclic real-root and admissible companion property holds for every finite
index type `I`. -/
theorem hasReadingSpeyerAcyclicRealRoot.{u} (I : Type u) [Fintype I] [DecidableEq I] :
    HasReadingSpeyerAcyclicRealRoot I :=
  fun _ _ hB₀ hacyc ↦ readingSpeyer_acyclicRealRoot hB₀ hacyc

/-- The universal Reading–Speyer acyclic real-root and admissible companion property holds across
all finite index types `Fin n`. -/
theorem readingSpeyerAcyclicRealRoot : ReadingSpeyerAcyclicRealRoot :=
  fun n ↦ hasReadingSpeyerAcyclicRealRoot (Fin n)

section GeneralIndex

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Every acyclic `d`-skew-symmetrizable matrix `B₀` on a finite index type `I` has a real-root
`Y`-seed pattern with respect to `d`. -/
theorem hasRealRootYSeedPattern_of_isAcyclicDiagram {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) :
    HasRealRootYSeedPattern B₀ d :=
  (hasReadingSpeyerAcyclicRealRoot I).hasRealRootYSeedPattern hB₀ hacyc

/-- For every acyclic `d`-skew-symmetrizable matrix `B₀` and every mutation word `w`,
`canonicalYSeedCompanion B₀ w` is an admissible quasi-Cartan companion of
`(matrixAtWord B₀ w, d)`. -/
theorem isAdmissibleQuasiCartanCompanion_canonicalYSeedCompanion_of_isAcyclic
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) (w : List I) :
    IsAdmissibleQuasiCartanCompanion (matrixAtWord B₀ w) (canonicalYSeedCompanion B₀ w) d :=
  (hasReadingSpeyerAcyclicRealRoot I).isAdmissibleQuasiCartanCompanion hB₀ hacyc w

/-- Every square `ExchangeMatrix` with acyclic directed diagram has a real-root `Y`-seed pattern
with respect to its chosen symmetrizer. -/
theorem ExchangeMatrix.hasRealRootYSeedPattern_of_isAcyclicDiagram
    (B : ExchangeMatrix (Function.Embedding.refl I)) (hacyc : IsAcyclicDiagram B.matrix) :
    HasRealRootYSeedPattern B.matrix B.symmetrizer :=
  TauCeti.hasRealRootYSeedPattern_of_isAcyclicDiagram B.isSkewSymmetrizer hacyc

/-- Every `i`-th $c$-vector of an acyclic `d`-skew-symmetrizable matrix `B₀` along any word `w`
lies in the Cartan Weyl-group orbit of the `i`-th simple root for `cartanCounterpart B₀`. -/
theorem isCartanRealRootOf_cMatrix_of_isAcyclicDiagram {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) (i : I) :
    IsCartanRealRootOf (cartanCounterpart B₀) (cartanCounterpart_apply_self B₀) i
      ((ySeedAtWord B₀ w).cMatrix i) :=
  (hasRealRootYSeedPattern_of_isAcyclicDiagram hB₀ hacyc w).isCartanRealRootOf i

/-- Every $c$-vector of an acyclic `d`-skew-symmetrizable matrix `B₀` along any word `w` is a real
root of `cartanCounterpart B₀`. -/
theorem isCartanRealRoot_cMatrix_of_isAcyclicDiagram {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) (i : I) :
    IsCartanRealRoot (cartanCounterpart B₀) (cartanCounterpart_apply_self B₀)
      ((ySeedAtWord B₀ w).cMatrix i) :=
  ⟨i, isCartanRealRootOf_cMatrix_of_isAcyclicDiagram hB₀ hacyc w i⟩

/-- Every acyclic `d`-skew-symmetrizable matrix `B₀` on a finite index type `I` has a
sign-coherent tropical `Y`-seed pattern. -/
theorem hasSignCoherentYSeedPattern_of_isAcyclicDiagram {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) :
    HasSignCoherentYSeedPattern B₀ :=
  (hasReadingSpeyerAcyclicRealRoot I).hasSignCoherentYSeedPattern hB₀ hacyc

/-- For every acyclic `d`-skew-symmetrizable matrix `B₀` and every word `w`, the principal framed
$C$-matrix `framedCMatrix (principalExtendedAtWord B₀ w)` equals `(ySeedAtWord B₀ w).cMatrix`. -/
theorem framedCMatrix_principalExtendedAtWord_eq_cMatrix_of_isAcyclicDiagram
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) (w : List I) :
    framedCMatrix (principalExtendedAtWord B₀ w) = (ySeedAtWord B₀ w).cMatrix :=
  (hasReadingSpeyerAcyclicRealRoot I).framedCMatrix_eq_cMatrix hB₀ hacyc w

/-- For every acyclic `d`-skew-symmetrizable matrix `B₀` and every word `w`, the principal framed
$C$-matrix `framedCMatrix (principalExtendedAtWord B₀ w)` has determinant `(-1) ^ w.length`. -/
theorem det_framedCMatrix_of_isAcyclicDiagram {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) :
    (framedCMatrix (principalExtendedAtWord B₀ w)).det = (-1 : ℤ) ^ w.length :=
  (hasReadingSpeyerAcyclicRealRoot I).det_framedCMatrix hB₀ hacyc w

/-- Every $c$-vector of an acyclic `d`-skew-symmetrizable matrix `B₀` along any word `w` is either
strictly positive or strictly negative in the product order on `I → ℤ`. -/
theorem pos_or_neg_cMatrix_of_isAcyclicDiagram {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) (i : I) :
    0 < (ySeedAtWord B₀ w).cMatrix i ∨ (ySeedAtWord B₀ w).cMatrix i < 0 :=
  (hasReadingSpeyerAcyclicRealRoot I).pos_or_neg_cMatrix hB₀ hacyc w i

/-- Every `i`-th $c$-vector of an acyclic `d`-skew-symmetrizable matrix `B₀` along any word `w`
has squared Cartan norm `2 * d i`. -/
theorem cartanBilinForm_self_cMatrix_of_isAcyclicDiagram {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) (i : I) :
    cartanBilinForm (cartanCounterpart B₀) d ((ySeedAtWord B₀ w).cMatrix i)
      ((ySeedAtWord B₀ w).cMatrix i) = 2 * d i :=
  (hasReadingSpeyerAcyclicRealRoot I).cartanBilinForm_self_eq_two_mul hB₀ hacyc w i

/-- Every $c$-vector of an acyclic `d`-skew-symmetrizable matrix `B₀` along any word `w` has
strictly positive squared Cartan norm. -/
theorem cartanBilinForm_self_cMatrix_pos_of_isAcyclicDiagram {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) (i : I) :
    0 < cartanBilinForm (cartanCounterpart B₀) d ((ySeedAtWord B₀ w).cMatrix i)
      ((ySeedAtWord B₀ w).cMatrix i) :=
  (hasReadingSpeyerAcyclicRealRoot I).cartanBilinForm_self_pos hB₀ hacyc w i

/-- For every acyclic `d`-skew-symmetrizable matrix `B₀` and every word `w`, the triple
`(canonicalYSeedCompanion B₀ w, matrixAtWord B₀ w, (ySeedAtWord B₀ w).cMatrix)` is
sign-compatible. -/
theorem isSignCompatibleCompanion_canonicalYSeedCompanion_of_isAcyclic
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) (w : List I) :
    IsSignCompatibleCompanion (canonicalYSeedCompanion B₀ w) (matrixAtWord B₀ w)
      (ySeedAtWord B₀ w).cMatrix :=
  (hasRealRootYSeedPattern_of_isAcyclicDiagram hB₀ hacyc w).isSignCompatibleCompanion

end GeneralIndex

section FiniteIndex

variable {I : Type*} [Finite I] [DecidableEq I]

/-- Every principal extended matrix reached from an acyclic `d`-skew-symmetrizable matrix `B₀`
along any mutation word `w` is sign-coherent. -/
theorem isSignCoherentExtended_of_isAcyclicDiagram {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) :
    IsSignCoherentExtended (principalExtendedAtWord B₀ w) := by
  let _ : Fintype I := Fintype.ofFinite I
  exact (hasReadingSpeyerAcyclicRealRoot I).isSignCoherentExtended hB₀ hacyc w

/-- For every acyclic `d`-skew-symmetrizable matrix `B₀` and every word `w`, the rows of
`framedCMatrix (principalExtendedAtWord B₀ w)` are `ℤ`-linearly independent. -/
theorem linearIndependent_framedCMatrix_of_isAcyclicDiagram {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) :
    LinearIndependent ℤ (fun i : I ↦ framedCMatrix (principalExtendedAtWord B₀ w) i) := by
  let _ : Fintype I := Fintype.ofFinite I
  exact (hasReadingSpeyerAcyclicRealRoot I).linearIndependent_framedCMatrix hB₀ hacyc w

/-- For every acyclic `d`-skew-symmetrizable matrix `B₀` and every word `w`, the rows of
`framedCMatrix (principalExtendedAtWord B₀ w)` span `I → ℤ` over `ℤ`. -/
theorem span_framedCMatrix_eq_top_of_isAcyclicDiagram {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) :
    Submodule.span ℤ
      (Set.range fun i : I ↦ framedCMatrix (principalExtendedAtWord B₀ w) i) = ⊤ := by
  let _ : Fintype I := Fintype.ofFinite I
  exact (hasReadingSpeyerAcyclicRealRoot I).span_framedCMatrix_eq_top hB₀ hacyc w

/-- Every matrix `matrixAtWord B₀ w` in the mutation class of an acyclic `d`-skew-symmetrizable
matrix `B₀` admits an admissible quasi-Cartan companion with respect to `d`. -/
theorem exists_isAdmissibleQuasiCartanCompanion_matrixAtWord_of_isAcyclic
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) (w : List I) :
    ∃ A : Matrix I I ℤ, IsAdmissibleQuasiCartanCompanion (matrixAtWord B₀ w) A d := by
  let _ : Fintype I := Fintype.ofFinite I
  exact (hasReadingSpeyerAcyclicRealRoot I).exists_isAdmissibleQuasiCartanCompanion hB₀ hacyc w

/-- Every mutation-acyclic `d`-skew-symmetrizable matrix `B` admits an admissible quasi-Cartan
companion with respect to `d`. -/
theorem exists_isAdmissibleQuasiCartanCompanion_of_mutationAcyclic
    {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d)
    (hmut : ∃ w : List I, IsAcyclicDiagram (matrixAtWord B w)) :
    ∃ A : Matrix I I ℤ, IsAdmissibleQuasiCartanCompanion B A d := by
  obtain ⟨w, hacyc⟩ := hmut
  rw [← matrixAtWord_reverse_matrixAtWord B w]
  exact exists_isAdmissibleQuasiCartanCompanion_matrixAtWord_of_isAcyclic
    (hB.matrixAtWord w) hacyc w.reverse

end FiniteIndex

/-- No acyclic `d`-skew-symmetrizable matrix `B₀` on `Fin 4` can reach Seven's tournament matrix
`sevenTournamentMatrix` along any mutation word `v : List (Fin 4)`. -/
theorem matrixAtWord_ne_sevenTournamentMatrix_of_isAcyclicDiagram
    {B₀ : Matrix (Fin 4) (Fin 4) ℤ} {d : Fin 4 → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) (v : List (Fin 4)) :
    matrixAtWord B₀ v ≠ sevenTournamentMatrix :=
  matrixAtWord_ne_sevenTournamentMatrix_of_hasReadingSpeyer
    (hasReadingSpeyerAcyclicRealRoot (Fin 4)) hB₀ hacyc v

/-- Every matrix in the mutation class of Seven's rank-$4$ tournament matrix
`sevenTournamentMatrix` is non-acyclic. -/
theorem not_isAcyclicDiagram_matrixAtWord_sevenTournamentMatrix (w : List (Fin 4)) :
    ¬ IsAcyclicDiagram (matrixAtWord sevenTournamentMatrix w) :=
  not_isAcyclicDiagram_matrixAtWord_sevenTournamentMatrix_of_hasReadingSpeyer
    (hasReadingSpeyerAcyclicRealRoot (Fin 4)) w

/-- Seven's rank-$4$ tournament matrix `sevenTournamentMatrix` is not mutation-equivalent to any
acyclic integer matrix. -/
theorem not_exists_acyclic_mutation_equiv_sevenTournamentMatrix :
    ¬ ∃ w : List (Fin 4), IsAcyclicDiagram (matrixAtWord sevenTournamentMatrix w) :=
  fun ⟨w, hacyc⟩ ↦ not_isAcyclicDiagram_matrixAtWord_sevenTournamentMatrix w hacyc

end ReadingSpeyerCorollaries

/-! ### 3. Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples
-/

section BaseCasesAndSharpness

private theorem isAcyclicDiagram_of_arrow_lt {I : Type*} [Preorder I] {B : Matrix I I ℤ}
    (hstep : ∀ u v : I, HasDiagramArrow B u v → u < v) : IsAcyclicDiagram B := by
  have hlt : ∀ u v : I, Relation.TransGen (HasDiagramArrow B) u v → u < v := by
    intro u v hp
    induction hp with
    | single h => exact hstep _ _ h
    | tail _ h ih => exact lt_trans ih (hstep _ _ h)
  exact fun i hp ↦ lt_irrefl i (hlt i i hp)

private theorem isAcyclicDiagram_of_no_arrow {I : Type*} {B : Matrix I I ℤ}
    (hno : ∀ u v : I, ¬ HasDiagramArrow B u v) : IsAcyclicDiagram B := fun i hp ↦ by
  cases hp with
  | single h => exact hno _ _ h
  | tail _ h => exact hno _ _ h

private def typeB2Matrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 else if i = 1 ∧ j = 0 then -1 else 0

private def typeG2Matrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 3 else if i = 1 ∧ j = 0 then -1 else 0

private theorem squareMatrixMutation_zero_eq {I : Type*} [DecidableEq I] (k : I) :
    squareMatrixMutation (0 : Matrix I I ℤ) k = 0 := by
  ext i j
  by_cases hi : i = k
  · subst hi; simp
  · by_cases hj : j = k
    · subst hj; simp
    · rw [squareMatrixMutation_apply_of_ne hi hj]; simp

private theorem matrixAtWord_zero_eq {I : Type*} [DecidableEq I] (w : List I) :
    matrixAtWord (0 : Matrix I I ℤ) w = 0 := by
  induction w using List.reverseRecOn with
  | nil => exact matrixAtWord_nil 0
  | append_singleton u k ih =>
    rw [matrixAtWord_append, matrixAtWord_singleton, ih, squareMatrixMutation_zero_eq]

private theorem isSourceAdaptedWord_zero {I : Type*} [Fintype I] [DecidableEq I] (w : List I) :
    IsSourceAdaptedWord (0 : Matrix I I ℤ) w := by
  induction w using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton u k ih =>
    refine ih.append_singleton ?_
    rw [matrixAtWord_zero_eq u]
    rcases cVectorSign_eq_one_or_neg_one ((ySeedAtWord (0 : Matrix I I ℤ) u).cMatrix k) with
      h | h
    · exact Or.inl ⟨h, (isDiagramSource_iff 0 k).mpr ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩⟩
    · exact Or.inr ⟨h, (isDiagramSink_iff 0 k).mpr ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩⟩

/-- Under standard Lean axioms, rank-$2$ base-case witness (witnessed by Cartan type $B_2$): there
exist a nonzero
non-skew-symmetric integer matrix `B₀` on `Fin 2` with `|B₀ 0 1 * B₀ 1 0| = 2` and a positive
weight family `d` such that `B₀` is `d`-skew-symmetrizable and acyclic and satisfies both
conclusions of the Reading–Speyer theorem unconditionally under standard Lean axioms. -/
theorem readingSpeyer_typeB2_pureZFC :
    ∃ (B₀ : Matrix (Fin 2) (Fin 2) ℤ) (d : Fin 2 → ℤ),
      B₀ ≠ 0 ∧ |B₀ 0 1 * B₀ 1 0| = 2 ∧ (¬ B₀.IsSkewSymmetrizer fun _ ↦ 1) ∧
        B₀.IsSkewSymmetrizer d ∧ IsAcyclicDiagram B₀ ∧ HasRealRootYSeedPattern B₀ d ∧
        ∀ w : List (Fin 2), IsAdmissibleQuasiCartanCompanion (matrixAtWord B₀ w)
          (canonicalYSeedCompanion B₀ w) d := by
  have hB₀ : typeB2Matrix.IsSkewSymmetrizer ![1, 2] := ⟨by decide, by decide⟩
  have hne : typeB2Matrix ≠ 0 := fun h ↦ by
    have h01 : typeB2Matrix 0 1 = 0 := by rw [h]; rfl
    simp [typeB2Matrix] at h01
  have hnskew : ¬ typeB2Matrix.IsSkewSymmetrizer (fun _ ↦ 1) := fun h ↦ by
    have h01 := h.mul_apply 0 1
    simp [typeB2Matrix] at h01
  have hacyc : IsAcyclicDiagram typeB2Matrix := isAcyclicDiagram_of_arrow_lt (by decide)
  exact ⟨typeB2Matrix, ![1, 2], hne, by decide, hnskew, hB₀, hacyc,
    hasRealRootYSeedPattern_of_card_le_two (by decide) hB₀,
    isAdmissibleQuasiCartanCompanion_canonicalYSeedCompanion_of_card_le_two (by decide) hB₀⟩

/-- Under standard Lean axioms, rank-$2$ base-case witness (witnessed by Cartan type $G_2$): there
exist a nonzero
non-skew-symmetric integer matrix `B₀` on `Fin 2` with `|B₀ 0 1 * B₀ 1 0| = 3` and a positive
weight family `d` such that `B₀` is `d`-skew-symmetrizable and acyclic and satisfies both
conclusions of the Reading–Speyer theorem unconditionally under standard Lean axioms. -/
theorem readingSpeyer_typeG2_pureZFC :
    ∃ (B₀ : Matrix (Fin 2) (Fin 2) ℤ) (d : Fin 2 → ℤ),
      B₀ ≠ 0 ∧ |B₀ 0 1 * B₀ 1 0| = 3 ∧ (¬ B₀.IsSkewSymmetrizer fun _ ↦ 1) ∧
        B₀.IsSkewSymmetrizer d ∧ IsAcyclicDiagram B₀ ∧ HasRealRootYSeedPattern B₀ d ∧
        ∀ w : List (Fin 2), IsAdmissibleQuasiCartanCompanion (matrixAtWord B₀ w)
          (canonicalYSeedCompanion B₀ w) d := by
  have hB₀ : typeG2Matrix.IsSkewSymmetrizer ![1, 3] := ⟨by decide, by decide⟩
  have hne : typeG2Matrix ≠ 0 := fun h ↦ by
    have h01 : typeG2Matrix 0 1 = 0 := by rw [h]; rfl
    simp [typeG2Matrix] at h01
  have hnskew : ¬ typeG2Matrix.IsSkewSymmetrizer (fun _ ↦ 1) := fun h ↦ by
    have h01 := h.mul_apply 0 1
    simp [typeG2Matrix] at h01
  have hacyc : IsAcyclicDiagram typeG2Matrix := isAcyclicDiagram_of_arrow_lt (by decide)
  exact ⟨typeG2Matrix, ![1, 3], hne, by decide, hnskew, hB₀, hacyc,
    hasRealRootYSeedPattern_of_card_le_two (by decide) hB₀,
    isAdmissibleQuasiCartanCompanion_canonicalYSeedCompanion_of_card_le_two (by decide) hB₀⟩

/-- Under standard Lean axioms, arbitrary-rank base-case witness: for any finite index type `I`
and any positive
integer weight family `d : I → ℤ`, the zero exchange matrix `0 : Matrix I I ℤ` is
`d`-skew-symmetrizable and acyclic, every mutation word `w : List I` is source-adapted for `0`,
`(0, d)` has a real-root `Y`-seed pattern, and `canonicalYSeedCompanion 0 w = 2 • 1` is an
admissible quasi-Cartan companion of `(matrixAtWord 0 w, d)` for every `w : List I`. -/
theorem readingSpeyer_zero_pureZFC {I : Type*} [Fintype I] [DecidableEq I]
    {d : I → ℤ} (hd : ∀ i : I, 0 < d i) :
    (0 : Matrix I I ℤ).IsSkewSymmetrizer d ∧ IsAcyclicDiagram (0 : Matrix I I ℤ) ∧
      (∀ w : List I, IsSourceAdaptedWord (0 : Matrix I I ℤ) w) ∧
      HasRealRootYSeedPattern (0 : Matrix I I ℤ) d ∧
      (∀ w : List I, canonicalYSeedCompanion (0 : Matrix I I ℤ) w = 2 • (1 : Matrix I I ℤ)) ∧
      ∀ w : List I, IsAdmissibleQuasiCartanCompanion (matrixAtWord (0 : Matrix I I ℤ) w)
        (canonicalYSeedCompanion (0 : Matrix I I ℤ) w) d := by
  have h0 : (0 : Matrix I I ℤ).IsSkewSymmetrizer d := ⟨hd, fun _ _ ↦ by simp⟩
  have hacyc : IsAcyclicDiagram (0 : Matrix I I ℤ) :=
    isAcyclicDiagram_of_no_arrow fun u v h ↦ by simp [hasDiagramArrow_iff] at h
  have hcart0 : cartanCounterpart (0 : Matrix I I ℤ) = 2 • (1 : Matrix I I ℤ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [cartanCounterpart_apply_of_ne (0 : Matrix I I ℤ) hij]; simp [hij]
  have hcomp : ∀ w : List I,
      canonicalYSeedCompanion (0 : Matrix I I ℤ) w = 2 • (1 : Matrix I I ℤ) := fun w ↦ by
    rw [(isSourceAdaptedWord_zero w).canonicalYSeedCompanion_eq h0, hcart0]
  have hadm : ∀ w : List I,
      IsAdmissibleQuasiCartanCompanion (matrixAtWord (0 : Matrix I I ℤ) w)
        (canonicalYSeedCompanion (0 : Matrix I I ℤ) w) d := fun w ↦
    (isSourceAdaptedWord_zero w).isAdmissibleQuasiCartanCompanion h0 hacyc
  refine ⟨h0, hacyc, isSourceAdaptedWord_zero, fun w ↦ ?_, hcomp, hadm⟩
  have hw := isSourceAdaptedWord_zero w
  exact
    { isCartanRealRootOf := hw.isCartanRealRootOf
      isSignCoherent := hw.isSignCoherent h0
      isQuasiCartanCompanion := (hadm w).isQuasiCartanCompanion
      isSignCompatibleCompanion := isSignCompatibleCompanion_iff.mpr fun i j hij ↦ by
        rw [hw.canonicalYSeedCompanion_eq h0, matrixAtWord_zero_eq,
          cartanCounterpart_apply_of_ne (0 : Matrix I I ℤ) hij]
        simp }

/-- Under standard Lean axioms, hypothesis-sharpness counterexample (dropping acyclicity): Seven's
rank-$4$
skew-symmetric tournament matrix `sevenTournamentMatrix` is skew-symmetrized by `fun _ ↦ 1`, fails
`IsAcyclicDiagram`, fails `HasRealRootYSeedPattern`, and admits no admissible quasi-Cartan
companion with respect to `fun _ ↦ 1`. -/
theorem sharpness_nonAcyclic_sevenTournamentMatrix_pureZFC :
    sevenTournamentMatrix.IsSkewSymmetrizer (fun _ ↦ 1) ∧
      ¬ IsAcyclicDiagram sevenTournamentMatrix ∧
      ¬ HasRealRootYSeedPattern sevenTournamentMatrix (fun _ ↦ 1) ∧
      ∀ A : Matrix (Fin 4) (Fin 4) ℤ,
        ¬ IsAdmissibleQuasiCartanCompanion sevenTournamentMatrix A (fun _ ↦ 1) :=
  ⟨isSkewSymmetrizer_sevenTournamentMatrix, not_isAcyclicDiagram_sevenTournamentMatrix,
    not_hasRealRootYSeedPattern_sevenTournamentMatrix (fun _ ↦ 1),
    fun A ↦ not_isAdmissibleQuasiCartanCompanion_sevenTournamentMatrix A (fun _ ↦ 1)⟩

/-- Under standard Lean axioms, hypothesis-sharpness counterexample (dropping
skew-symmetrizability): the
zero-diagonal matrix `nonSkewSymmetrizablePairMatrix (0 : Fin 2) 1` on `Fin 2` has acyclic
directed diagram yet admits no positive skew-symmetrizer `d` and fails `HasRealRootYSeedPattern`
for every `d : Fin 2 → ℤ`. -/
theorem sharpness_acyclic_nonSkewSymmetrizable_pureZFC :
    (∀ i : Fin 2, nonSkewSymmetrizablePairMatrix (0 : Fin 2) 1 i i = 0) ∧
      IsAcyclicDiagram (nonSkewSymmetrizablePairMatrix (0 : Fin 2) 1) ∧
      (∀ d : Fin 2 → ℤ, ¬ (nonSkewSymmetrizablePairMatrix (0 : Fin 2) 1).IsSkewSymmetrizer d) ∧
      ∀ d : Fin 2 → ℤ,
        ¬ HasRealRootYSeedPattern (nonSkewSymmetrizablePairMatrix (0 : Fin 2) 1) d :=
  ⟨nonSkewSymmetrizablePairMatrix_apply_self (by decide),
    isAcyclicDiagram_of_no_arrow (by decide),
    not_isSkewSymmetrizer_nonSkewSymmetrizablePairMatrix (by decide),
    fun d hd ↦ not_isSkewSymmetrizer_nonSkewSymmetrizablePairMatrix (by decide) d
      hd.isSkewSymmetrizer⟩

end BaseCasesAndSharpness

end TauCeti
