/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.AutomorphicCarriers
public import PaperLib.NumberTheory.GaloisRepresentation.TateTwist
public import TauCeti.NumberTheory.Padics.AlgebraicClosure

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Archimedean Borel Weights, Hodge–Tate Shifts, and Central Intertwiner Rigidity

Building on `PaperLib.NumberTheory.Automorphic.UnitaryBaseChange` and
`PaperLib.NumberTheory.GaloisRepresentation.TateTwist`, this module develops under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) the archimedean Borel weight formulas,
$C$-algebraic Hodge–Tate shift combinatorics, conjugate-self-dual Weyl reflection identities, and
dense-subspace central and rank-one intertwiner rigidity for regular $C$-algebraic automorphic
representations over CM number fields:

1. **$C$-algebraic Hodge–Tate shift combinatorics and Weyl reflection duality**:
   `ConjSelfDualWeight`, `shiftedHodgeTateWeight`, strict antitonicity equivalence
   `strictAnti_shiftedHodgeTateWeight_iff_antitone`, pairwise injectivity
   `injective_shiftedHodgeTateWeight`, conjugate-reversal reflection
   `shiftedHodgeTateWeight_conj_rev_add` ($h_{\bar{\tau}}(n - 1 - k) + h_\tau(k) = n - 1$),
   and cyclotomic character duality `hodgeTateCyclotomicPower_conj_rev_mul`.
2. **Archimedean Borel weight character on diagonal, central scalar, and $\mathrm{GL}_1$ elements**:
   `diagonalBorel`, `scalarBorel`, `glOneToBorel`, exact product evaluation
   `borelWeightChar_diagonalBorel`, central scalar cancellation `borelWeightChar_scalarBorel`
   and `borelWeightChar_diagonalBorel_const` ($\chi_{a, \tau}^{\mathrm{norm}}(z I_n) =
   (z^{-1}\bar{z})^{\sum_k a_\tau(k)}$), unit-circle norm `norm_borelWeightChar_scalarBorel`,
   real-scalar triviality `borelWeightChar_real_scalarBorel`, and rank-one evaluation
   `borelWeightChar_glOneToBorel`.
3. **Dense-subspace central and rank-one archimedean intertwiner rigidity**:
   for any continuous Hilbert representation $\pi$ satisfying
   `AutomorphicForm.IsRegularAlgebraicArchimedeanOfWeight a π`, every Borel element commuting with
   $\mathrm{GL}_n(\mathbb{C})$ (`archimedean_borel_act_eq_smul_of_commutes`)—hence every central
   scalar matrix $z I_n \in \mathrm{GL}_n(\mathbb{C})$ across all ranks $n$
   (`archimedean_scalar_act_eq_borelWeightChar_smul`,
   `archimedean_diagonal_const_act_eq_borelWeightChar_smul`) and every element
   $g \in \mathrm{GL}_1(\mathbb{C})$ when $n = 1$
   (`archimedean_glOne_act_eq_borelWeightChar_smul`)—acts on the entire Hilbert space $H$ by scalar
   multiplication `borelWeightChar a w.embedding _ • ContinuousLinearMap.id ℂ H`, together with
   non-antitone collision sharpness `exists_not_injective_shiftedHodgeTateWeight_of_not_antitone`.

## Source correspondence

Companion TeX: `ArchimedeanWeightIntertwiner.tex` (`\label{sec:pra-awi-overview}`):

- `\label{def:pra-awi-weights-borel}`:
  `PaperLib.ArchimedeanWeightIntertwiner.ConjSelfDualWeight`,
  `PaperLib.ArchimedeanWeightIntertwiner.conjSelfDualWeight_iff`,
  `PaperLib.ArchimedeanWeightIntertwiner.shiftedHodgeTateWeight`,
  `PaperLib.ArchimedeanWeightIntertwiner.shiftedHodgeTateWeight_apply`,
  `PaperLib.ArchimedeanWeightIntertwiner.hodgeTateCyclotomicPower`,
  `PaperLib.ArchimedeanWeightIntertwiner.hodgeTateCyclotomicPower_apply`,
  `PaperLib.ArchimedeanWeightIntertwiner.diagonalBorel`,
  `PaperLib.ArchimedeanWeightIntertwiner.coe_diagonalBorel`,
  `PaperLib.ArchimedeanWeightIntertwiner.scalarBorel`,
  `PaperLib.ArchimedeanWeightIntertwiner.coe_scalarBorel`,
  `PaperLib.ArchimedeanWeightIntertwiner.glOneToBorel`,
  `PaperLib.ArchimedeanWeightIntertwiner.coe_glOneToBorel`,
  `PaperLib.ArchimedeanWeightIntertwiner.archimedeanComplexEquiv`,
  `PaperLib.ArchimedeanWeightIntertwiner.archimedeanGLHom`.
- `\label{thm:pra-awi-hodge-tate-combinatorics}`:
  `isRegularCAlgebraicWeight_iff_antitone_and_conjSelfDualWeight`,
  `PaperLib.ArchimedeanWeightIntertwiner.strictAnti_shiftedHodgeTateWeight_of_antitone`,
  `PaperLib.ArchimedeanWeightIntertwiner.strictAnti_shiftedHodgeTateWeight_iff_antitone`,
  `PaperLib.ArchimedeanWeightIntertwiner.strictAnti_shiftedHodgeTateWeight`,
  `PaperLib.ArchimedeanWeightIntertwiner.strictMono_shiftedHodgeTateWeight_rev`,
  `PaperLib.ArchimedeanWeightIntertwiner.injective_shiftedHodgeTateWeight`,
  `PaperLib.ArchimedeanWeightIntertwiner.shiftedHodgeTateWeight_sub_ge_of_lt`,
  `shiftedHodgeTateWeight_conj_rev_add_of_conjSelfDualWeight`,
  `PaperLib.ArchimedeanWeightIntertwiner.shiftedHodgeTateWeight_conj_rev_add`,
  `PaperLib.ArchimedeanWeightIntertwiner.conjSelfDualWeight_iff_shiftedHodgeTateWeight_add`,
  `PaperLib.ArchimedeanWeightIntertwiner.two_mul_sum_shiftedHodgeTateWeight`,
  `PaperLib.ArchimedeanWeightIntertwiner.hodgeTateCyclotomicPower_conj_rev_mul`,
  `exists_not_injective_shiftedHodgeTateWeight_of_not_antitone`.
- `\label{thm:pra-awi-borel-scalar}`:
  `PaperLib.ArchimedeanWeightIntertwiner.diagonalBorel_const`,
  `PaperLib.ArchimedeanWeightIntertwiner.borelWeightChar_diagonalBorel`,
  `PaperLib.ArchimedeanWeightIntertwiner.borelWeightChar_scalarBorel`,
  `PaperLib.ArchimedeanWeightIntertwiner.borelWeightChar_diagonalBorel_const`,
  `PaperLib.ArchimedeanWeightIntertwiner.norm_borelWeightChar_scalarBorel`,
  `PaperLib.ArchimedeanWeightIntertwiner.borelWeightChar_real_scalarBorel`,
  `PaperLib.ArchimedeanWeightIntertwiner.borelWeightChar_glOneToBorel`.
- `\label{thm:pra-awi-intertwiner-rigidity}`:
  `PaperLib.ArchimedeanWeightIntertwiner.archimedean_borel_act_eq_smul_of_commutes`,
  `PaperLib.ArchimedeanWeightIntertwiner.archimedean_scalar_act_eq_borelWeightChar_smul`,
  `PaperLib.ArchimedeanWeightIntertwiner.archimedean_scalar_act_apply`,
  `PaperLib.ArchimedeanWeightIntertwiner.archimedean_diagonal_const_act_eq_borelWeightChar_smul`,
  `PaperLib.ArchimedeanWeightIntertwiner.archimedean_glOne_act_eq_borelWeightChar_smul`,
  `PaperLib.ArchimedeanWeightIntertwiner.archimedean_glOne_act_apply`.
-/

public noncomputable section

open AutomorphicForm Complex Matrix NumberField PaperLib.AutomorphicForm
open TauCeti
open scoped BigOperators ComplexConjugate MatrixGroups NumberField Topology

namespace PaperLib.ArchimedeanWeightIntertwiner

/-! ### 1. $C$-Algebraic Shifted Hodge–Tate Weights and Conjugate-Self-Dual Weyl Duality -/

section HodgeTateCombinatorics

/-- Conjugate-self-dual Weyl weight symmetry
$a_{\bar{\tau}}(n - 1 - k) + a_\tau(k) = 0$ across all complex embeddings $\tau : E \to+*
\mathbb{C}$ and indices $k \in \mathrm{Fin}\,n$. -/
@[expose] def ConjSelfDualWeight {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) : Prop :=
  ∀ (τ : E →+* ℂ) (k : Fin n),
    a ((starRingEnd ℂ).comp τ) (Fin.rev k) + a τ k = 0

/-- Explicit unfolding of `ConjSelfDualWeight`. -/
theorem conjSelfDualWeight_iff {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) :
    ConjSelfDualWeight a ↔
      ∀ (τ : E →+* ℂ) (k : Fin n),
        a ((starRingEnd ℂ).comp τ) (Fin.rev k) + a τ k = 0 :=
  Iff.rfl

/-- Characterization of `AutomorphicForm.IsRegularCAlgebraicWeight` as coordinatewise antitonicity
paired with `ConjSelfDualWeight`. -/
theorem isRegularCAlgebraicWeight_iff_antitone_and_conjSelfDualWeight
    {E : Type*} [Field E] {n : ℕ} (a : (E →+* ℂ) → Fin n → ℤ) :
    IsRegularCAlgebraicWeight a ↔ (∀ τ : E →+* ℂ, Antitone (a τ)) ∧ ConjSelfDualWeight a :=
  Iff.rfl

/-- Labeled $C$-algebraic shifted Hodge–Tate weight
$h_\tau(k) = a_\tau(k) + (n - 1 - k)$ attached to an automorphic weight tuple
$a : (E \to+* \mathbb{C}) \to \mathrm{Fin}\,n \to \mathbb{Z}$ (Clozel 1990, §3.5). -/
@[expose] def shiftedHodgeTateWeight {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) (k : Fin n) : ℤ :=
  a τ k + ((n : ℤ) - 1 - (k.1 : ℤ))

/-- Definitional evaluation of `shiftedHodgeTateWeight`. -/
@[simp, grind =]
theorem shiftedHodgeTateWeight_apply {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) (k : Fin n) :
    shiftedHodgeTateWeight a τ k = a τ k + ((n : ℤ) - 1 - (k.1 : ℤ)) :=
  rfl

/-- Quantitative gap lower bound: when `a τ` is antitone, $i < j$ in `Fin n` implies
$h_\tau(i) - h_\tau(j) \ge j - i \ge 1$. -/
theorem shiftedHodgeTateWeight_sub_ge_of_lt {E : Type*} [Field E] {n : ℕ}
    {a : (E →+* ℂ) → Fin n → ℤ} {τ : E →+* ℂ} (hant : Antitone (a τ))
    {i j : Fin n} (hij : i < j) :
    ((j.1 : ℤ) - (i.1 : ℤ)) ≤ shiftedHodgeTateWeight a τ i - shiftedHodgeTateWeight a τ j := by
  have hle : a τ j ≤ a τ i := hant hij.le
  dsimp only [shiftedHodgeTateWeight]
  omega

/-- Antitonicity of `a τ` implies strict antitonicity (`StrictAnti`) of
`shiftedHodgeTateWeight a τ`. -/
theorem strictAnti_shiftedHodgeTateWeight_of_antitone {E : Type*} [Field E] {n : ℕ}
    {a : (E →+* ℂ) → Fin n → ℤ} {τ : E →+* ℂ} (hant : Antitone (a τ)) :
    StrictAnti (shiftedHodgeTateWeight a τ) := by
  intro i j hij
  have hgap := shiftedHodgeTateWeight_sub_ge_of_lt hant hij
  have : (i.1 : ℤ) < (j.1 : ℤ) := Nat.cast_lt.mpr hij
  omega

/-- Over $\mathbb{Z}$, strict antitonicity of `shiftedHodgeTateWeight a τ` is equivalent to
antitonicity of `a τ`. -/
theorem strictAnti_shiftedHodgeTateWeight_iff_antitone {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) :
    StrictAnti (shiftedHodgeTateWeight a τ) ↔ Antitone (a τ) := by
  refine ⟨fun hstrict ↦ ?_, strictAnti_shiftedHodgeTateWeight_of_antitone⟩
  rcases n with _ | m
  · exact fun i ↦ i.elim0
  · refine Fin.antitone_iff_succ_le.mpr fun i ↦ ?_
    have hsh := hstrict (Fin.castSucc_lt_succ (i := i))
    dsimp only [shiftedHodgeTateWeight, Fin.val_castSucc, Fin.val_succ] at hsh
    omega

/-- **Strict Antitonicity of Shifted Hodge–Tate Weights**: under `IsRegularCAlgebraicWeight a`,
`k ↦ a τ k + ((n : ℤ) - 1 - (k.1 : ℤ))` is strictly decreasing on `Fin n` at every $\tau$. -/
theorem strictAnti_shiftedHodgeTateWeight {E : Type*} [Field E] {n : ℕ}
    {a : (E →+* ℂ) → Fin n → ℤ} (ha : IsRegularCAlgebraicWeight a) (τ : E →+* ℂ) :
    StrictAnti (shiftedHodgeTateWeight a τ) :=
  strictAnti_shiftedHodgeTateWeight_of_antitone (((isRegularCAlgebraicWeight_iff a).mp ha).1 τ)

/-- **Strict Monotonicity of Reversed Shifted Hodge–Tate Weights**: under
`IsRegularCAlgebraicWeight a`, `k ↦ shiftedHodgeTateWeight a τ (Fin.rev k)` is strictly increasing
(`StrictMono`) on `Fin n`. -/
theorem strictMono_shiftedHodgeTateWeight_rev {E : Type*} [Field E] {n : ℕ}
    {a : (E →+* ℂ) → Fin n → ℤ} (ha : IsRegularCAlgebraicWeight a) (τ : E →+* ℂ) :
    StrictMono (fun k : Fin n ↦ shiftedHodgeTateWeight a τ (Fin.rev k)) := by
  intro i j hij
  exact strictAnti_shiftedHodgeTateWeight ha τ (Fin.rev_lt_rev.mpr hij)

/-- **Pairwise Injectivity of Shifted Hodge–Tate Weights**: under `IsRegularCAlgebraicWeight a`,
the shifted Hodge–Tate weights at each $\tau : E \to+* \mathbb{C}$ are pairwise distinct. -/
theorem injective_shiftedHodgeTateWeight {E : Type*} [Field E] {n : ℕ}
    {a : (E →+* ℂ) → Fin n → ℤ} (ha : IsRegularCAlgebraicWeight a) (τ : E →+* ℂ) :
    Function.Injective (shiftedHodgeTateWeight a τ) :=
  (strictAnti_shiftedHodgeTateWeight ha τ).injective

/-- **Conjugate-Self-Dual Weyl Weight Duality**: under `ConjSelfDualWeight a`, the shifted
Hodge–Tate weights satisfy $h_{\bar{\tau}}(\mathrm{rev}\,k) + h_\tau(k) = n - 1$, matching the
polarized Tate-twist exponent of $\rho^c \cong \rho^\vee \otimes \varepsilon_\ell^{n - 1}$. -/
theorem shiftedHodgeTateWeight_conj_rev_add_of_conjSelfDualWeight
    {E : Type*} [Field E] {n : ℕ} {a : (E →+* ℂ) → Fin n → ℤ}
    (hcsd : ConjSelfDualWeight a) (τ : E →+* ℂ) (k : Fin n) :
    shiftedHodgeTateWeight a ((starRingEnd ℂ).comp τ) (Fin.rev k) +
      shiftedHodgeTateWeight a τ k = (n : ℤ) - 1 := by
  have hk := hcsd τ k
  dsimp only [shiftedHodgeTateWeight]
  rw [Fin.val_rev]
  have : k.1 < n := k.2
  omega

/-- Specialization of `shiftedHodgeTateWeight_conj_rev_add_of_conjSelfDualWeight` to
`IsRegularCAlgebraicWeight a`. -/
theorem shiftedHodgeTateWeight_conj_rev_add {E : Type*} [Field E] {n : ℕ}
    {a : (E →+* ℂ) → Fin n → ℤ} (ha : IsRegularCAlgebraicWeight a)
    (τ : E →+* ℂ) (k : Fin n) :
    shiftedHodgeTateWeight a ((starRingEnd ℂ).comp τ) (Fin.rev k) +
      shiftedHodgeTateWeight a τ k = (n : ℤ) - 1 :=
  shiftedHodgeTateWeight_conj_rev_add_of_conjSelfDualWeight
    ((isRegularCAlgebraicWeight_iff a).mp ha).2 τ k

/-- Exact bidirectional equivalence between `ConjSelfDualWeight a` and the shifted Hodge–Tate
reflection law $h_{\bar{\tau}}(\mathrm{rev}\,k) + h_\tau(k) = n - 1$. -/
theorem conjSelfDualWeight_iff_shiftedHodgeTateWeight_add {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) :
    ConjSelfDualWeight a ↔
      ∀ (τ : E →+* ℂ) (k : Fin n),
        shiftedHodgeTateWeight a ((starRingEnd ℂ).comp τ) (Fin.rev k) +
          shiftedHodgeTateWeight a τ k = (n : ℤ) - 1 := by
  refine ⟨shiftedHodgeTateWeight_conj_rev_add_of_conjSelfDualWeight, fun h τ k ↦ ?_⟩
  have hk := h τ k
  dsimp only [shiftedHodgeTateWeight] at hk
  rw [Fin.val_rev] at hk
  have : k.1 < n := k.2
  omega

/-- Twice the sum of `shiftedHodgeTateWeight a τ` across `Fin n` equals
$2 \sum_k a_\tau(k) + n(n - 1)$. -/
theorem two_mul_sum_shiftedHodgeTateWeight {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) :
    2 * (∑ k : Fin n, shiftedHodgeTateWeight a τ k) =
      2 * (∑ k : Fin n, a τ k) + (n : ℤ) * ((n : ℤ) - 1) := by
  have hsplit : (∑ k : Fin n, shiftedHodgeTateWeight a τ k) =
      (∑ k : Fin n, a τ k) + ∑ k : Fin n, ((n : ℤ) - 1 - (k.1 : ℤ)) :=
    Finset.sum_add_distrib
  have hrev : (∑ k : Fin n, ((n : ℤ) - 1 - (k.1 : ℤ))) =
      ∑ k : Fin n, ((n : ℤ) - 1 - ((Fin.rev k).1 : ℤ)) :=
    (Equiv.sum_comp Fin.revPerm (fun k : Fin n ↦ ((n : ℤ) - 1 - (k.1 : ℤ)))).symm
  have hsum2 : 2 * (∑ k : Fin n, ((n : ℤ) - 1 - (k.1 : ℤ))) =
      (n : ℤ) * ((n : ℤ) - 1) := by
    calc
      2 * (∑ k : Fin n, ((n : ℤ) - 1 - (k.1 : ℤ)))
          = (∑ k : Fin n, ((n : ℤ) - 1 - (k.1 : ℤ))) +
              ∑ k : Fin n, ((n : ℤ) - 1 - ((Fin.rev k).1 : ℤ)) := by
            rw [← hrev, two_mul]
      _ = ∑ k : Fin n, (((n : ℤ) - 1 - (k.1 : ℤ)) +
            ((n : ℤ) - 1 - ((Fin.rev k).1 : ℤ))) := Finset.sum_add_distrib.symm
      _ = ∑ _k : Fin n, ((n : ℤ) - 1) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Fin.val_rev]
            have hk_lt : k.1 < n := k.2
            omega
      _ = (n : ℤ) * ((n : ℤ) - 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- Labeled $\ell$-adic cyclotomic character power
$\varepsilon_\ell(g)^{a_\tau(k) + (n - 1 - k)} \in \mathbb{Q}_\ell^\times$ appearing in the local
Hodge–Tate diagonalization clause of `IsPolarizedAutomorphicGaloisRep`. -/
@[expose] def hodgeTateCyclotomicPower {E : Type*} [Field E] (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) (k : Fin n) :
    Field.absoluteGaloisGroup ℚ_[ℓ] →* ℚ_[ℓ]ˣ :=
  TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] (shiftedHodgeTateWeight a τ k)

/-- Pointwise evaluation of `hodgeTateCyclotomicPower`. -/
@[simp, grind =]
theorem hodgeTateCyclotomicPower_apply {E : Type*} [Field E] (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) (k : Fin n)
    (g : Field.absoluteGaloisGroup ℚ_[ℓ]) :
    hodgeTateCyclotomicPower ℓ a τ k g =
      TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ]
        (a τ k + ((n : ℤ) - 1 - (k.1 : ℤ))) g :=
  rfl

/-- **Cyclotomic Duality of Conjugate Shifted Hodge–Tate Characters**: under `ConjSelfDualWeight a`,
the product of conjugate-reversed local Hodge–Tate cyclotomic characters equals
$\varepsilon_\ell^{n - 1}$. -/
theorem hodgeTateCyclotomicPower_conj_rev_mul {E : Type*} [Field E] (ℓ : ℕ) [Fact ℓ.Prime]
    {n : ℕ} {a : (E →+* ℂ) → Fin n → ℤ} (hcsd : ConjSelfDualWeight a)
    (τ : E →+* ℂ) (k : Fin n) (g : Field.absoluteGaloisGroup ℚ_[ℓ]) :
    hodgeTateCyclotomicPower ℓ a ((starRingEnd ℂ).comp τ) (Fin.rev k) g *
      hodgeTateCyclotomicPower ℓ a τ k g =
      TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] ((n : ℤ) - 1) g := by
  change (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] _ *
      TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] _) g = _
  rw [← TauCeti.cyclotomicCharacterPow_add,
    shiftedHodgeTateWeight_conj_rev_add_of_conjSelfDualWeight hcsd τ k]

/-- **Sharpness of Antitonicity for Hodge–Tate Distinctness**: at rank $n = 3$, there exists a
conjugate-self-dual weight tuple `a` violating `Antitone (a τ)` for which
`shiftedHodgeTateWeight a τ` fails to be injective. -/
theorem exists_not_injective_shiftedHodgeTateWeight_of_not_antitone :
    ∃ a : (ℂ →+* ℂ) → Fin 3 → ℤ,
      ConjSelfDualWeight a ∧
      ¬Antitone (a (RingHom.id ℂ)) ∧
      ¬Function.Injective (shiftedHodgeTateWeight a (RingHom.id ℂ)) := by
  let a : (ℂ →+* ℂ) → Fin 3 → ℤ := fun _ k ↦ (k.1 : ℤ) - 1
  refine ⟨a, ?_, ?_, ?_⟩
  · intro _ k
    fin_cases k <;> decide
  · intro hant
    have hle : a (RingHom.id ℂ) 1 ≤ a (RingHom.id ℂ) 0 := hant (by decide : (0 : Fin 3) ≤ 1)
    norm_num [a] at hle
  · intro hinj
    have heq : shiftedHodgeTateWeight a (RingHom.id ℂ) 0 =
        shiftedHodgeTateWeight a (RingHom.id ℂ) 1 := by decide
    exact absurd (hinj heq) (by decide)

end HodgeTateCombinatorics

/-! ### 2. Archimedean Borel Weight Character on Diagonal, Scalar, and $\mathrm{GL}_1$ Matrices -/

section BorelWeightEvaluation

private lemma diagonalGL_inv {n : ℕ} {R : Type*} [CommRing R] (d : Fin n → Rˣ) :
    (AutomorphicForm.diagonalGL d)⁻¹ = AutomorphicForm.diagonalGL (fun i ↦ (d i)⁻¹) := by
  refine mul_eq_one_iff_inv_eq.mp ?_
  apply Units.ext
  rw [Units.val_mul, AutomorphicForm.coe_diagonalGL, AutomorphicForm.coe_diagonalGL,
    Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Canonical diagonal torus embedding
$(\mathrm{Fin}\,n \to R^\times) \to* B_n(R)$ into the upper-triangular Borel subgroup
`blockParabolicSubgroup ⟨n, id⟩ R`. -/
@[expose] def diagonalBorel {n : ℕ} {R : Type*} [CommRing R] :
    (Fin n → Rˣ) →* blockParabolicSubgroup ⟨n, id⟩ R where
  toFun d :=
    ⟨AutomorphicForm.diagonalGL d,
      ⟨fun i j hij ↦ by
         rw [AutomorphicForm.coe_diagonalGL]
         exact Matrix.diagonal_apply_ne _ hij.ne',
       fun i j hij ↦ by
         rw [diagonalGL_inv, AutomorphicForm.coe_diagonalGL]
         exact Matrix.diagonal_apply_ne _ hij.ne'⟩⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    rw [AutomorphicForm.coe_diagonalGL]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  map_mul' d₁ d₂ := by
    apply Subtype.ext
    apply Units.ext
    rw [Subgroup.coe_mul, Units.val_mul, AutomorphicForm.coe_diagonalGL,
      AutomorphicForm.coe_diagonalGL, AutomorphicForm.coe_diagonalGL, Matrix.diagonal_mul_diagonal]
    rfl

/-- Underlying `GL (Fin n) R` element of `diagonalBorel d`. -/
@[simp, grind =]
theorem coe_diagonalBorel {n : ℕ} {R : Type*} [CommRing R] (d : Fin n → Rˣ) :
    (diagonalBorel d : GL (Fin n) R) = AutomorphicForm.diagonalGL d :=
  rfl

/-- Canonical central scalar embedding $R^\times \to* B_n(R)$ sending $z \in R^\times$ to the
scalar matrix $z I_n = \mathrm{diag}(z, \dots, z) \in B_n(R)$. -/
@[expose] def scalarBorel (n : ℕ) {R : Type*} [CommRing R] :
    Rˣ →* blockParabolicSubgroup ⟨n, id⟩ R where
  toFun z :=
    ⟨Matrix.GeneralLinearGroup.scalar (Fin n) z,
      ⟨fun _ _ hij ↦ Matrix.diagonal_apply_ne _ hij.ne',
       fun _ _ hij ↦ by
         rw [← map_inv]
         exact Matrix.diagonal_apply_ne _ hij.ne'⟩⟩
  map_one' := Subtype.ext (map_one (Matrix.GeneralLinearGroup.scalar (Fin n)))
  map_mul' z₁ z₂ := Subtype.ext (map_mul (Matrix.GeneralLinearGroup.scalar (Fin n)) z₁ z₂)

/-- Underlying `GL (Fin n) R` element of `scalarBorel n z`. -/
@[simp, grind =]
theorem coe_scalarBorel (n : ℕ) {R : Type*} [CommRing R] (z : Rˣ) :
    (scalarBorel n z : GL (Fin n) R) = Matrix.GeneralLinearGroup.scalar (Fin n) z :=
  rfl

/-- Constant diagonal matrices coincide with central scalar matrices in $B_n(R)$. -/
theorem diagonalBorel_const (n : ℕ) {R : Type*} [CommRing R] (z : Rˣ) :
    diagonalBorel (fun _ : Fin n ↦ z) = scalarBorel n z := by
  apply Subtype.ext
  apply Units.ext
  rw [coe_diagonalBorel, AutomorphicForm.coe_diagonalGL]
  rfl

/-- Canonical group isomorphism $\mathrm{GL}_1(R) \simeq* B_1(R)$ reflecting $\mathrm{GL}_1 = B_1$.
-/
@[expose] def glOneToBorel {R : Type*} [CommRing R] :
    GL (Fin 1) R ≃* blockParabolicSubgroup ⟨1, id⟩ R where
  toFun g :=
    ⟨g,
      ⟨fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne',
       fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne'⟩⟩
  invFun b := b.1
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- Underlying `GL (Fin 1) R` element of `glOneToBorel g`. -/
@[simp, grind =]
theorem coe_glOneToBorel {R : Type*} [CommRing R] (g : GL (Fin 1) R) :
    (glOneToBorel g : GL (Fin 1) R) = g :=
  rfl

private lemma finset_prod_zpow_const {G ι : Type*} [CommGroup G] (u : G)
    (s : Finset ι) (f : ι → ℤ) :
    (∏ k ∈ s, u ^ f k) = u ^ (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hxt ih =>
    rw [Finset.prod_insert hxt, Finset.sum_insert hxt, ih, ← _root_.zpow_add]

private lemma sum_rho_shift_eq_zero (n : ℕ) :
    (∑ k : Fin n, ((n : ℤ) - 1 - 2 * (k.1 : ℤ))) = 0 := by
  have hrev : (∑ k : Fin n, ((n : ℤ) - 1 - 2 * (k.1 : ℤ))) =
      ∑ k : Fin n, ((n : ℤ) - 1 - 2 * ((Fin.rev k).1 : ℤ)) :=
    (Equiv.sum_comp Fin.revPerm (fun k : Fin n ↦ ((n : ℤ) - 1 - 2 * (k.1 : ℤ)))).symm
  have h2 : 2 * (∑ k : Fin n, ((n : ℤ) - 1 - 2 * (k.1 : ℤ))) = 0 := by
    calc
      2 * (∑ k : Fin n, ((n : ℤ) - 1 - 2 * (k.1 : ℤ)))
          = (∑ k : Fin n, ((n : ℤ) - 1 - 2 * (k.1 : ℤ))) +
              ∑ k : Fin n, ((n : ℤ) - 1 - 2 * ((Fin.rev k).1 : ℤ)) := by
            rw [← hrev, two_mul]
      _ = ∑ k : Fin n, (((n : ℤ) - 1 - 2 * (k.1 : ℤ)) +
            ((n : ℤ) - 1 - 2 * ((Fin.rev k).1 : ℤ))) := Finset.sum_add_distrib.symm
      _ = 0 := Finset.sum_eq_zero fun k _ ↦ by
            rw [Fin.val_rev]
            have hk_lt : k.1 < n := k.2
            omega
  omega

/-- **Exact Evaluation of `borelWeightChar` on Diagonal Matrices**: for any diagonal tuple
$d : \mathrm{Fin}\,n \to \mathbb{C}^\times$, `borelWeightChar a τ (diagonalBorel d)` evaluates to
$\prod_k d_k^{-a_\tau(k)} \overline{d_k}^{a_\tau(k) + n - 1 - 2k}$. -/
theorem borelWeightChar_diagonalBorel {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) (d : Fin n → ℂˣ) :
    borelWeightChar a τ (diagonalBorel d) =
      ∏ k : Fin n,
        (d k) ^ (-a τ k) *
          (Units.map (starRingEnd ℂ).toMonoidHom (d k)) ^
            (a τ k + ((n : ℤ) - 1 - 2 * (k.1 : ℤ))) := by
  change (∏ k : Fin n, _) = _
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : borelDiagUnit k (diagonalBorel d) = d k := by
    apply Units.ext
    change (AutomorphicForm.diagonalGL d : Matrix (Fin n) (Fin n) ℂ) k k = (d k : ℂ)
    rw [AutomorphicForm.coe_diagonalGL, Matrix.diagonal_apply_eq]
  rw [hk]

/-- **Exact Evaluation of `borelWeightChar` on Central Scalar Matrices**: on
$\mathrm{diag}(z, \dots, z) \in B_n(\mathbb{C})$ ($z \in \mathbb{C}^\times$), the half-modulus sum
$\sum_{k=0}^{n-1} (n - 1 - 2k) = 0$ cancels identically, leaving
$(z^{-1} \bar{z})^{\sum_{k=0}^{n-1} a_\tau(k)}$. -/
theorem borelWeightChar_scalarBorel {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) (z : ℂˣ) :
    borelWeightChar a τ (scalarBorel n z) =
      (z⁻¹ * Units.map (starRingEnd ℂ).toMonoidHom z) ^ (∑ k : Fin n, a τ k) := by
  rw [← diagonalBorel_const n z, borelWeightChar_diagonalBorel, Finset.prod_mul_distrib,
    finset_prod_zpow_const, finset_prod_zpow_const, Finset.sum_neg_distrib,
    Finset.sum_add_distrib, sum_rho_shift_eq_zero n, add_zero, _root_.zpow_neg, ← _root_.inv_zpow,
    mul_zpow]

/-- Exact evaluation of `borelWeightChar a τ` on `diagonalBorel (fun _ ↦ z)`. -/
theorem borelWeightChar_diagonalBorel_const {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) (z : ℂˣ) :
    borelWeightChar a τ (diagonalBorel (fun _ : Fin n ↦ z)) =
      (z⁻¹ * Units.map (starRingEnd ℂ).toMonoidHom z) ^ (∑ k : Fin n, a τ k) := by
  rw [diagonalBorel_const, borelWeightChar_scalarBorel]

/-- Every central scalar matrix $z I_n$ ($z \in \mathbb{C}^\times$) has unit-circle Borel weight
value `‖(borelWeightChar a τ (scalarBorel n z) : ℂ)‖ = 1`. -/
theorem norm_borelWeightChar_scalarBorel {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) (z : ℂˣ) :
    ‖(borelWeightChar a τ (scalarBorel n z) : ℂ)‖ = 1 := by
  rw [borelWeightChar_scalarBorel, Units.val_zpow_eq_zpow_val, norm_zpow]
  have hbase : ‖((z⁻¹ * Units.map (starRingEnd ℂ).toMonoidHom z : ℂˣ) : ℂ)‖ = 1 := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map]
    change ‖((z : ℂ))⁻¹ * starRingEnd ℂ (z : ℂ)‖ = 1
    rw [norm_mul, norm_inv, RCLike.norm_conj, inv_mul_cancel₀ (norm_ne_zero_iff.mpr z.ne_zero)]
  rw [hbase, _root_.one_zpow]

/-- Every nonzero real scalar matrix $r I_n$ ($r \in \mathbb{R}$, $r \neq 0$) lies in the kernel of
`borelWeightChar a τ` across all ranks $n$. -/
theorem borelWeightChar_real_scalarBorel {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) {r : ℝ} (hr : r ≠ 0) :
    borelWeightChar a τ
        (scalarBorel n (Units.mk0 (r : ℂ) (Complex.ofReal_ne_zero.mpr hr))) = 1 := by
  set z : ℂˣ := Units.mk0 (r : ℂ) (Complex.ofReal_ne_zero.mpr hr)
  rw [borelWeightChar_scalarBorel]
  have hstar : Units.map (starRingEnd ℂ).toMonoidHom z = z := by
    apply Units.ext
    exact Complex.conj_ofReal r
  rw [hstar, inv_mul_cancel, _root_.one_zpow]

/-- Exact evaluation of `borelWeightChar a τ` on an arbitrary element
$g \in \mathrm{GL}_1(\mathbb{C})$ via `glOneToBorel`. -/
theorem borelWeightChar_glOneToBorel {E : Type*} [Field E]
    (a : (E →+* ℂ) → Fin 1 → ℤ) (τ : E →+* ℂ) (g : GL (Fin 1) ℂ) :
    borelWeightChar a τ (glOneToBorel g) =
      ((Matrix.GeneralLinearGroup.det g)⁻¹ *
        Units.map (starRingEnd ℂ).toMonoidHom (Matrix.GeneralLinearGroup.det g)) ^ (a τ 0) := by
  have hg : glOneToBorel g = scalarBorel 1 (Matrix.GeneralLinearGroup.det g) := by
    apply Subtype.ext
    apply Units.ext
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i
    fin_cases j
    change g.val 0 0 =
      (Matrix.diagonal fun _ : Fin 1 ↦ (Matrix.GeneralLinearGroup.det g : ℂ)) 0 0
    rw [Matrix.diagonal_apply_eq]
    exact (Matrix.det_fin_one g.val).symm
  rw [hg, borelWeightChar_scalarBorel, Fin.sum_univ_one]

end BorelWeightEvaluation

/-! ### 3. Dense-Subspace Central and Rank-One Archimedean Intertwiner Rigidity -/

section ArchimedeanIntertwinerRigidity

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- Canonical complex identification $E_w \simeq+* \mathbb{C}$ at an archimedean place $w$ of a CM
field $E$. -/
@[expose] def archimedeanComplexEquiv (w : InfinitePlace E) : w.Completion ≃+* ℂ :=
  InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)

/-- Single-place archimedean group embedding $\mathrm{GL}_n(\mathbb{C}) \to*
\mathrm{GL}_n(\mathbb{A}_E)$ at $w : \mathrm{InfinitePlace}\,E$ via `archimedeanComplexEquiv w`. -/
@[expose] def archimedeanGLHom (n : ℕ) (w : InfinitePlace E) :
    GL (Fin n) ℂ →* GL (Fin n) (AdeleRing (𝓞 E) E) :=
  (AutomorphicForm.glOfCompletion E n w).comp
    (Matrix.GeneralLinearGroup.map (archimedeanComplexEquiv w).symm.toRingHom)

/-- **Master Archimedean Borel-Commutant Intertwiner Rigidity**: for any continuous Hilbert
representation $\pi$ satisfying `IsRegularAlgebraicArchimedeanOfWeight a π`, any infinite place
$w$ of $E$, and any Borel element $b \in B_n(\mathbb{C})$ that commutes with all of
$\mathrm{GL}_n(\mathbb{C})$, the operator $\pi(\iota_w(b))$ acts on the entire Hilbert space $H$
(not merely the dense subspace $W_w$) by scalar multiplication by
`borelWeightChar a w.embedding b`. -/
theorem archimedean_borel_act_eq_smul_of_commutes {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a : (E →+* ℂ) → Fin n → ℤ}
    {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 E) E)) H}
    (hreg : IsRegularAlgebraicArchimedeanOfWeight a π)
    (w : InfinitePlace E)
    (b : blockParabolicSubgroup ⟨n, id⟩ ℂ)
    (hcomm : ∀ g : GL (Fin n) ℂ, g * b.1 = b.1 * g) :
    π (archimedeanGLHom n w b.1) =
      (borelWeightChar a w.embedding b : ℂ) • ContinuousLinearMap.id ℂ H := by
  obtain ⟨_, _, harch⟩ := (isRegularAlgebraicArchimedeanOfWeight_iff a π).mp hreg
  obtain ⟨μK, S, _, _, _, hdense, hS⟩ := harch w
  set c : ℂ := (borelWeightChar a w.embedding b : ℂ)
  let T₁ : H →L[ℂ] H := π (archimedeanGLHom n w b.1)
  let T₂ : H →L[ℂ] H := c • ContinuousLinearMap.id ℂ H
  have hle : sSup S ≤ LinearMap.ker (T₁.toLinearMap - T₂.toLinearMap) :=
    sSup_le fun W hWS v hv ↦ by
      obtain ⟨hinv, jw, hright, hprop⟩ := hS W hWS
      have hinj : Function.Injective jw :=
        PaperLib.AutomorphicForm.injective_of_l2UnitaryIsometry μK jw fun x ↦ (hprop x).2.2
      let x : W := ⟨v, hv⟩
      have hfun : jw ⟨π (archimedeanGLHom n w b.1) x.1, hinv b.1 x⟩ = jw (c • x) := by
        funext g
        have hr := hright x b.1 g (hinv b.1 x)
        change jw ⟨π (archimedeanGLHom n w b.1) x.1, hinv b.1 x⟩ g = jw x (g * b.1) at hr
        rw [hr, hcomm g, (hprop x).2.1 b g, map_smul, Pi.smul_apply, smul_eq_mul]
      have hveq : T₁ v = T₂ v := congrArg Subtype.val (hinj hfun)
      rw [LinearMap.mem_ker, LinearMap.sub_apply]
      exact sub_eq_zero.mpr hveq
  have heq_on : Set.EqOn T₁ T₂ ((sSup S : Submodule ℂ H) : Set H) := fun v hv ↦
    sub_eq_zero.mp (LinearMap.mem_ker.mp (hle hv))
  have hfun_eq : (T₁ : H → H) = (T₂ : H → H) :=
    Continuous.ext_on hdense T₁.continuous T₂.continuous heq_on
  exact ContinuousLinearMap.ext (congrFun hfun_eq)

private lemma scalar_commutes_gl {n : ℕ} {R : Type*} [CommRing R]
    (z : Rˣ) (g : GL (Fin n) R) :
    g * Matrix.GeneralLinearGroup.scalar (Fin n) z =
      Matrix.GeneralLinearGroup.scalar (Fin n) z * g := by
  apply Units.ext
  change g.val * Matrix.diagonal (fun _ : Fin n ↦ (z : R)) =
    Matrix.diagonal (fun _ : Fin n ↦ (z : R)) * g.val
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

/-- **All-Rank Archimedean Central Scalar Intertwiner Rigidity**: for any continuous Hilbert
representation $\pi$ satisfying `IsRegularAlgebraicArchimedeanOfWeight a π`, every infinite place
$w$ of $E$, and every $z \in \mathbb{C}^\times$, the central element $z I_n \in
\mathrm{GL}_n(\mathbb{C})$ acts on all of $H$ by
`(borelWeightChar a w.embedding (scalarBorel n z) : ℂ) • id_H`. -/
theorem archimedean_scalar_act_eq_borelWeightChar_smul {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a : (E →+* ℂ) → Fin n → ℤ}
    {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 E) E)) H}
    (hreg : IsRegularAlgebraicArchimedeanOfWeight a π)
    (w : InfinitePlace E) (z : ℂˣ) :
    π (glOfCompletion E n w (Matrix.GeneralLinearGroup.map
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (IsTotallyComplex.isComplex w)).symm.toRingHom
        (Matrix.GeneralLinearGroup.scalar (Fin n) z))) =
      (borelWeightChar a w.embedding (scalarBorel n z) : ℂ) • ContinuousLinearMap.id ℂ H :=
  archimedean_borel_act_eq_smul_of_commutes hreg w (scalarBorel n z) (scalar_commutes_gl z)

/-- Explicit $(z^{-1} \bar{z})^{\sum_k a_w(k)}$ vector formula on all $v \in H$ for central scalar
elements $z I_n \in \mathrm{GL}_n(\mathbb{C})$. -/
theorem archimedean_scalar_act_apply {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a : (E →+* ℂ) → Fin n → ℤ}
    {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 E) E)) H}
    (hreg : IsRegularAlgebraicArchimedeanOfWeight a π)
    (w : InfinitePlace E) (z : ℂˣ) (v : H) :
    π (archimedeanGLHom n w (Matrix.GeneralLinearGroup.scalar (Fin n) z)) v =
      (((z⁻¹ * Units.map (starRingEnd ℂ).toMonoidHom z) ^
        (∑ k : Fin n, a w.embedding k) : ℂˣ) : ℂ) • v := by
  have hop := congrArg (fun T : H →L[ℂ] H ↦ T v)
    (archimedean_scalar_act_eq_borelWeightChar_smul hreg w z)
  dsimp only [archimedeanGLHom, archimedeanComplexEquiv, MonoidHom.comp_apply]
  rw [hop, borelWeightChar_scalarBorel, smul_apply,
    ContinuousLinearMap.id_apply]

/-- Central intertwiner rigidity stated directly for `AutomorphicForm.diagonalGL (fun _ ↦ z)`. -/
theorem archimedean_diagonal_const_act_eq_borelWeightChar_smul {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a : (E →+* ℂ) → Fin n → ℤ}
    {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 E) E)) H}
    (hreg : IsRegularAlgebraicArchimedeanOfWeight a π)
    (w : InfinitePlace E) (z : ℂˣ) :
    π (archimedeanGLHom n w (AutomorphicForm.diagonalGL (fun _ : Fin n ↦ z))) =
      (borelWeightChar a w.embedding (diagonalBorel (fun _ : Fin n ↦ z)) : ℂ) •
        ContinuousLinearMap.id ℂ H := by
  have hdiag : AutomorphicForm.diagonalGL (fun _ : Fin n ↦ z) =
      Matrix.GeneralLinearGroup.scalar (Fin n) z := by
    apply Units.ext
    rw [AutomorphicForm.coe_diagonalGL]
    rfl
  rw [hdiag, diagonalBorel_const]
  exact archimedean_scalar_act_eq_borelWeightChar_smul hreg w z

private lemma gl_one_mul_comm {R : Type*} [CommRing R] (g h : GL (Fin 1) R) :
    g * h = h * g := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i
  fin_cases j
  change (g.val * h.val) 0 0 = (h.val * g.val) 0 0
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_one, mul_comm]

/-- **Rank-One Full $\mathrm{GL}_1(\mathbb{C})$ Archimedean Intertwiner Rigidity**: because
$\mathrm{GL}_1(\mathbb{C}) = B_1(\mathbb{C})$ is abelian, for any continuous Hilbert representation
$\pi$ of $\mathrm{GL}_1(\mathbb{A}_E)$ satisfying `IsRegularAlgebraicArchimedeanOfWeight a π`,
*every* element $g \in \mathrm{GL}_1(\mathbb{C})$ at every infinite place $w$ acts on all of $H$ by
scalar multiplication by `borelWeightChar a w.embedding (glOneToBorel g)`. -/
theorem archimedean_glOne_act_eq_borelWeightChar_smul {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a : (E →+* ℂ) → Fin 1 → ℤ}
    {π : ContRepresentation ℂ (GL (Fin 1) (AdeleRing (𝓞 E) E)) H}
    (hreg : IsRegularAlgebraicArchimedeanOfWeight a π)
    (w : InfinitePlace E) (g : GL (Fin 1) ℂ) :
    π (glOfCompletion E 1 w (Matrix.GeneralLinearGroup.map
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (IsTotallyComplex.isComplex w)).symm.toRingHom g)) =
      (borelWeightChar a w.embedding (glOneToBorel g) : ℂ) • ContinuousLinearMap.id ℂ H :=
  archimedean_borel_act_eq_smul_of_commutes hreg w (glOneToBorel g) (fun h ↦ gl_one_mul_comm h g)

/-- Pointwise vector formula on all $v \in H$ for every $g \in \mathrm{GL}_1(\mathbb{C})$ under
`IsRegularAlgebraicArchimedeanOfWeight a π`. -/
theorem archimedean_glOne_act_apply {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a : (E →+* ℂ) → Fin 1 → ℤ}
    {π : ContRepresentation ℂ (GL (Fin 1) (AdeleRing (𝓞 E) E)) H}
    (hreg : IsRegularAlgebraicArchimedeanOfWeight a π)
    (w : InfinitePlace E) (g : GL (Fin 1) ℂ) (v : H) :
    π (archimedeanGLHom 1 w g) v =
      ((((Matrix.GeneralLinearGroup.det g)⁻¹ *
        Units.map (starRingEnd ℂ).toMonoidHom (Matrix.GeneralLinearGroup.det g)) ^
          (a w.embedding 0) : ℂˣ) : ℂ) • v := by
  have hop := congrArg (fun T : H →L[ℂ] H ↦ T v)
    (archimedean_glOne_act_eq_borelWeightChar_smul hreg w g)
  dsimp only [archimedeanGLHom, archimedeanComplexEquiv, MonoidHom.comp_apply]
  rw [hop, borelWeightChar_glOneToBorel, smul_apply,
    ContinuousLinearMap.id_apply]

end ArchimedeanIntertwinerRigidity

end PaperLib.ArchimedeanWeightIntertwiner
