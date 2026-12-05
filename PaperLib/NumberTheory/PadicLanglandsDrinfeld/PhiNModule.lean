/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight

/-!
# Hodge–Tate Weight Pairs and Rank-Two `(φ, N, Γ)`-Modules

Algebraic and combinatorial foundations for ordered integer Hodge–Tate weight pairs and rank-two
`(φ, N, Γ)`-modules over coefficient fields at a nonzero Frobenius-monodromy scale:
* **Hodge–Tate weight pairs (`\label{def:pld-hodge-tate-weights}`,
  `\label{prop:pld-weight-pair-properties}`)**:
  `PadicLanglands.HodgeTateWeight`, invariants `gap`, `symPowerDeg`, and `totalWeight`, diagonal
  twist `shift`, coordinate `swap`, two-step tuple `toAlgTuple` and inverse `algTupleToHT`, bridge
  `toDominantWeight` into `TauCeti.DominantWeight 2`, descending/ascending regularity predicates,
  and strict regime separations across `ℤ²`;
* **Rank-two `(φ, N, Γ)`-modules (`\label{def:pld-rank-two-phin-module}`,
  `\label{thm:pld-rank-two-phin-classification}`)**: `PadicLanglands.PhiNGaloisModule` over a
  field `L` and monoid `Γ`, scale predicate `IsRankTwoAtScale`, Frobenius `twist`, stable
  subspaces, irreducibility, special non-exceptionality, `q`-exceptionality, inertial type kinds
  `PadicLanglands.InertialTypeKind`, monodromy filtration `im N ⊆ ker N` and rank-one coincidence
  `im N = ker N` when `N ≠ 0`, pairwise mutual exclusion, explicit models in all three regimes, and
  the irreducible quarter-turn representation `PadicLanglands.ratQuarterTurnRep`.

## Main declarations

* `PadicLanglands.HodgeTateWeight`, `gap`, `symPowerDeg`, `totalWeight`, `shift`, `swap`,
  `toAlgTuple`, `PadicLanglands.algTupleToHT`, `toDominantWeight`
* `HodgeTateWeight.IsRegularDominant`, `IsVeryRegularDominant`, `IsEffectiveDominant`,
  `IsRegularAscending`, `IsVeryRegularAscending`, `IsEffectiveAscending`
* `PadicLanglands.PhiNGaloisModule`, `IsRankTwoAtScale`, `twist`, `IsStableSubspace`,
  `IsIrreducible`, `IsSpecialNonExceptional`, `IsExceptional`, `PadicLanglands.InertialTypeKind`,
  `InertialTypeKind.IsSpecial`
* `IsRankTwoAtScale.monodromy_eq_zero_of_isIrreducible`, `finrank_ker_monodromy_eq_one`,
  `finrank_range_monodromy_eq_one`, `range_monodromy_eq_ker_monodromy`
* `PadicLanglands.specialPhiNGaloisModule`, `exceptionalPhiNGaloisModule`,
  `ratQuarterTurnEquiv`, `irreducibleRotPhiNGaloisModule`, `ratQuarterTurnRep`,
  `isIrreducible_ratQuarterTurnRep`
-/

@[expose] public section

namespace PadicLanglands

section HodgeTateWeights

/-- Ordered pair `$\lambda = (\lambda_1, \lambda_2) \in \mathbb{Z}^2$` of integer Hodge–Tate
weights. -/
@[ext]
structure HodgeTateWeight where
  /-- First Hodge–Tate weight coordinate `$\lambda_1 \in \mathbb{Z}$`. -/
  wt1 : ℤ
  /-- Second Hodge–Tate weight coordinate `$\lambda_2 \in \mathbb{Z}$`. -/
  wt2 : ℤ
  deriving DecidableEq, Repr

/-- First coordinate projection from a constructed `HodgeTateWeight`. -/
@[simp] lemma HodgeTateWeight.mk_wt1 (a b : ℤ) : (⟨a, b⟩ : HodgeTateWeight).wt1 = a := rfl

/-- Second coordinate projection from a constructed `HodgeTateWeight`. -/
@[simp] lemma HodgeTateWeight.mk_wt2 (a b : ℤ) : (⟨a, b⟩ : HodgeTateWeight).wt2 = b := rfl

/-- Default regular dominant Hodge–Tate weight pair `$(1, 0)$`. -/
instance instInhabitedHodgeTateWeight : Inhabited HodgeTateWeight := ⟨⟨1, 0⟩⟩

/-- Distinct weight pairs `$(1, 0)$` and `$(0, 1)$` witness `Nontrivial HodgeTateWeight`. -/
instance instNontrivialHodgeTateWeight : Nontrivial HodgeTateWeight :=
  ⟨⟨1, 0⟩, ⟨0, 1⟩, fun h ↦ by simpa using congrArg HodgeTateWeight.wt1 h⟩

/-- Weight gap `$\delta(\lambda) = \lambda_1 - \lambda_2 \in \mathbb{Z}$` of `$\lambda$`. -/
def HodgeTateWeight.gap (lam : HodgeTateWeight) : ℤ := lam.wt1 - lam.wt2

/-- Definitional unfolding of `HodgeTateWeight.gap`. -/
lemma HodgeTateWeight.gap_def (lam : HodgeTateWeight) : lam.gap = lam.wt1 - lam.wt2 := rfl

/-- Weight gap of a constructed `HodgeTateWeight` `$(a, b)$`. -/
@[simp, grind =] lemma HodgeTateWeight.gap_mk (a b : ℤ) :
    (⟨a, b⟩ : HodgeTateWeight).gap = a - b := rfl

/-- Algebraic symmetric-power degree `$w(\lambda) = \lambda_1 - \lambda_2 - 1 \in \mathbb{Z}$`. -/
def HodgeTateWeight.symPowerDeg (lam : HodgeTateWeight) : ℤ := lam.wt1 - lam.wt2 - 1

/-- Definitional unfolding of `HodgeTateWeight.symPowerDeg`. -/
lemma HodgeTateWeight.symPowerDeg_def (lam : HodgeTateWeight) :
    lam.symPowerDeg = lam.wt1 - lam.wt2 - 1 := rfl

/-- Algebraic symmetric-power degree of a constructed `HodgeTateWeight` `$(a, b)$`. -/
@[simp, grind =] lemma HodgeTateWeight.symPowerDeg_mk (a b : ℤ) :
    (⟨a, b⟩ : HodgeTateWeight).symPowerDeg = a - b - 1 := rfl

/-- Total weight `$|\lambda| = \lambda_1 + \lambda_2 \in \mathbb{Z}$` of `$\lambda$`. -/
def HodgeTateWeight.totalWeight (lam : HodgeTateWeight) : ℤ := lam.wt1 + lam.wt2

/-- Definitional unfolding of `HodgeTateWeight.totalWeight`. -/
lemma HodgeTateWeight.totalWeight_def (lam : HodgeTateWeight) :
    lam.totalWeight = lam.wt1 + lam.wt2 := rfl

/-- Total weight of a constructed `HodgeTateWeight` `$(a, b)$`. -/
@[simp, grind =] lemma HodgeTateWeight.totalWeight_mk (a b : ℤ) :
    (⟨a, b⟩ : HodgeTateWeight).totalWeight = a + b := rfl

/-- Diagonal twist shift `$\lambda + c = (\lambda_1 + c, \lambda_2 + c)$` (`$c \in \mathbb{Z}$`). -/
@[simps] def HodgeTateWeight.shift (lam : HodgeTateWeight) (c : ℤ) : HodgeTateWeight :=
  ⟨lam.wt1 + c, lam.wt2 + c⟩

/-- Definitional unfolding of `HodgeTateWeight.shift`. -/
lemma HodgeTateWeight.shift_def (lam : HodgeTateWeight) (c : ℤ) :
    lam.shift c = ⟨lam.wt1 + c, lam.wt2 + c⟩ := rfl

/-- Coordinate swap `$\lambda^{\mathrm{sw}} = (\lambda_2, \lambda_1)$` of a weight pair. -/
@[simps] def HodgeTateWeight.swap (lam : HodgeTateWeight) : HodgeTateWeight := ⟨lam.wt2, lam.wt1⟩

/-- Definitional unfolding of `HodgeTateWeight.swap`. -/
lemma HodgeTateWeight.swap_def (lam : HodgeTateWeight) : lam.swap = ⟨lam.wt2, lam.wt1⟩ := rfl

/-- Two-step algebraic weight tuple `$t_\lambda : \mathrm{Fin}\,2 \to \mathbb{Z}$` given by
`$t_\lambda(0) = \lambda_1 - 1$` and `$t_\lambda(1) = \lambda_2$`. -/
def HodgeTateWeight.toAlgTuple (lam : HodgeTateWeight) : Fin 2 → ℤ
  | 0 => lam.wt1 - 1
  | 1 => lam.wt2

/-- Definitional unfolding of `HodgeTateWeight.toAlgTuple`. -/
lemma HodgeTateWeight.toAlgTuple_def (lam : HodgeTateWeight) :
    lam.toAlgTuple = fun | 0 => lam.wt1 - 1 | 1 => lam.wt2 := rfl

/-- Evaluation of `HodgeTateWeight.toAlgTuple` at index `$0$`. -/
@[simp, grind =] lemma HodgeTateWeight.toAlgTuple_zero (lam : HodgeTateWeight) :
    lam.toAlgTuple 0 = lam.wt1 - 1 := rfl

/-- Evaluation of `HodgeTateWeight.toAlgTuple` at index `$1$`. -/
@[simp, grind =] lemma HodgeTateWeight.toAlgTuple_one (lam : HodgeTateWeight) :
    lam.toAlgTuple 1 = lam.wt2 := rfl

/-- Descending Hodge–Tate weight coordinate `$i \mapsto t(i) + (1 - i)$` associated to a two-step
integer tuple `$t : \mathrm{Fin}\,2 \to \mathbb{Z}$`. -/
def algTupleToHT (t : Fin 2 → ℤ) (i : Fin 2) : ℤ := t i + (1 - (i : ℤ))

/-- Definitional unfolding of `PadicLanglands.algTupleToHT`. -/
lemma algTupleToHT_def (t : Fin 2 → ℤ) (i : Fin 2) : algTupleToHT t i = t i + (1 - (i : ℤ)) := rfl

/-- Evaluation of `PadicLanglands.algTupleToHT` at index `$0$`. -/
@[simp, grind =] lemma algTupleToHT_zero (t : Fin 2 → ℤ) : algTupleToHT t 0 = t 0 + 1 := by
  simp [algTupleToHT_def]

/-- Evaluation of `PadicLanglands.algTupleToHT` at index `$1$`. -/
@[simp, grind =] lemma algTupleToHT_one (t : Fin 2 → ℤ) : algTupleToHT t 1 = t 1 := by
  simp [algTupleToHT_def]

/-- A Hodge–Tate weight pair `$\lambda = (\lambda_1, \lambda_2)$` is regular dominant if
`$\lambda_2 < \lambda_1$`. -/
def HodgeTateWeight.IsRegularDominant (lam : HodgeTateWeight) : Prop := lam.wt2 < lam.wt1

/-- Definitional unfolding of `HodgeTateWeight.IsRegularDominant`. -/
lemma HodgeTateWeight.isRegularDominant_def (lam : HodgeTateWeight) :
    lam.IsRegularDominant = (lam.wt2 < lam.wt1) := rfl

/-- Characterization of `HodgeTateWeight.IsRegularDominant`. -/
@[simp, grind =] lemma HodgeTateWeight.isRegularDominant_iff (lam : HodgeTateWeight) :
    lam.IsRegularDominant ↔ lam.wt2 < lam.wt1 := Iff.rfl

/-- A Hodge–Tate weight pair `$\lambda = (\lambda_1, \lambda_2)$` is very regular dominant if
`$1 < \lambda_1 - \lambda_2$`. -/
def HodgeTateWeight.IsVeryRegularDominant (lam : HodgeTateWeight) : Prop := 1 < lam.wt1 - lam.wt2

/-- Definitional unfolding of `HodgeTateWeight.IsVeryRegularDominant`. -/
lemma HodgeTateWeight.isVeryRegularDominant_def (lam : HodgeTateWeight) :
    lam.IsVeryRegularDominant = (1 < lam.wt1 - lam.wt2) := rfl

/-- Characterization of `HodgeTateWeight.IsVeryRegularDominant`. -/
@[simp, grind =] lemma HodgeTateWeight.isVeryRegularDominant_iff (lam : HodgeTateWeight) :
    lam.IsVeryRegularDominant ↔ 1 < lam.wt1 - lam.wt2 := Iff.rfl

/-- A Hodge–Tate weight pair `$\lambda = (\lambda_1, \lambda_2)$` is effective dominant if
`$0 \le \lambda_2$` and `$\lambda_2 < \lambda_1$`. -/
def HodgeTateWeight.IsEffectiveDominant (lam : HodgeTateWeight) : Prop :=
  0 ≤ lam.wt2 ∧ lam.wt2 < lam.wt1

/-- Definitional unfolding of `HodgeTateWeight.IsEffectiveDominant`. -/
lemma HodgeTateWeight.isEffectiveDominant_def (lam : HodgeTateWeight) :
    lam.IsEffectiveDominant = (0 ≤ lam.wt2 ∧ lam.wt2 < lam.wt1) := rfl

/-- Characterization of `HodgeTateWeight.IsEffectiveDominant`. -/
@[simp, grind =] lemma HodgeTateWeight.isEffectiveDominant_iff (lam : HodgeTateWeight) :
    lam.IsEffectiveDominant ↔ 0 ≤ lam.wt2 ∧ lam.wt2 < lam.wt1 := Iff.rfl

/-- A weight pair `$\mu$` is regular ascending if `$\mu^{\mathrm{sw}}$` is regular dominant. -/
def HodgeTateWeight.IsRegularAscending (mu : HodgeTateWeight) : Prop := mu.swap.IsRegularDominant

/-- Definitional unfolding of `HodgeTateWeight.IsRegularAscending`. -/
lemma HodgeTateWeight.isRegularAscending_def (mu : HodgeTateWeight) :
    mu.IsRegularAscending = mu.swap.IsRegularDominant := rfl

/-- Characterization of `HodgeTateWeight.IsRegularAscending`. -/
@[simp, grind =] lemma HodgeTateWeight.isRegularAscending_iff (mu : HodgeTateWeight) :
    mu.IsRegularAscending ↔ mu.wt1 < mu.wt2 := Iff.rfl

/-- A weight pair `$\mu$` is very regular ascending if `$\mu^{\mathrm{sw}}$` is very regular
dominant. -/
def HodgeTateWeight.IsVeryRegularAscending (mu : HodgeTateWeight) : Prop :=
  mu.swap.IsVeryRegularDominant

/-- Definitional unfolding of `HodgeTateWeight.IsVeryRegularAscending`. -/
lemma HodgeTateWeight.isVeryRegularAscending_def (mu : HodgeTateWeight) :
    mu.IsVeryRegularAscending = mu.swap.IsVeryRegularDominant := rfl

/-- Characterization of `HodgeTateWeight.IsVeryRegularAscending`. -/
@[simp, grind =] lemma HodgeTateWeight.isVeryRegularAscending_iff (mu : HodgeTateWeight) :
    mu.IsVeryRegularAscending ↔ 1 < mu.wt2 - mu.wt1 := Iff.rfl

/-- A weight pair `$\mu$` is effective ascending if `$\mu^{\mathrm{sw}}$` is effective dominant. -/
def HodgeTateWeight.IsEffectiveAscending (mu : HodgeTateWeight) : Prop :=
  mu.swap.IsEffectiveDominant

/-- Definitional unfolding of `HodgeTateWeight.IsEffectiveAscending`. -/
lemma HodgeTateWeight.isEffectiveAscending_def (mu : HodgeTateWeight) :
    mu.IsEffectiveAscending = mu.swap.IsEffectiveDominant := rfl

/-- Characterization of `HodgeTateWeight.IsEffectiveAscending`. -/
@[simp, grind =] lemma HodgeTateWeight.isEffectiveAscending_iff (mu : HodgeTateWeight) :
    mu.IsEffectiveAscending ↔ 0 ≤ mu.wt1 ∧ mu.wt1 < mu.wt2 := Iff.rfl

/-- Shifting a Hodge–Tate weight pair diagonally by `$0$` is the identity. -/
@[simp, grind =] theorem HodgeTateWeight.shift_zero (lam : HodgeTateWeight) :
    lam.shift 0 = lam := by ext <;> simp

/-- Iterated diagonal shifts of a Hodge–Tate weight pair add their shift parameters. -/
@[simp, grind =] theorem HodgeTateWeight.shift_shift (lam : HodgeTateWeight) (c d : ℤ) :
    (lam.shift c).shift d = lam.shift (c + d) := by ext <;> simp [add_assoc]

/-- Coordinate swap on `PadicLanglands.HodgeTateWeight` is involutive. -/
@[simp, grind =] theorem HodgeTateWeight.swap_swap (lam : HodgeTateWeight) :
    lam.swap.swap = lam := by ext <;> rfl

/-- Coordinate swap commutes with diagonal shift on `PadicLanglands.HodgeTateWeight`. -/
@[simp, grind =] theorem HodgeTateWeight.swap_shift (lam : HodgeTateWeight) (c : ℤ) :
    (lam.shift c).swap = lam.swap.shift c := by ext <;> simp

/-- Total weight is invariant under coordinate swap. -/
@[simp, grind =] theorem HodgeTateWeight.totalWeight_swap (lam : HodgeTateWeight) :
    lam.swap.totalWeight = lam.totalWeight := by simp [totalWeight_def, add_comm]

/-- Weight gap negates under coordinate swap. -/
@[simp, grind =] theorem HodgeTateWeight.gap_swap (lam : HodgeTateWeight) :
    lam.swap.gap = -lam.gap := by simp [gap_def]

/-- Adding `$1$` to `$w(\lambda)$` recovers the weight gap `$\delta(\lambda)$`. -/
@[simp, grind =] theorem HodgeTateWeight.symPowerDeg_add_one (lam : HodgeTateWeight) :
    lam.symPowerDeg + 1 = lam.gap := by simp [symPowerDeg_def, gap_def]

/-- Weight gap is invariant under diagonal shift. -/
@[simp, grind =] theorem HodgeTateWeight.gap_shift (lam : HodgeTateWeight) (c : ℤ) :
    (lam.shift c).gap = lam.gap := by simp [gap_def]

/-- Algebraic symmetric-power degree is invariant under diagonal shift. -/
@[simp, grind =] theorem HodgeTateWeight.symPowerDeg_shift (lam : HodgeTateWeight) (c : ℤ) :
    (lam.shift c).symPowerDeg = lam.symPowerDeg := by simp [symPowerDeg_def]

/-- Total weight increases by `$2c$` under diagonal shift by `$c \in \mathbb{Z}$`. -/
@[simp, grind =] theorem HodgeTateWeight.totalWeight_shift (lam : HodgeTateWeight) (c : ℤ) :
    (lam.shift c).totalWeight = lam.totalWeight + 2 * c := by
  rw [totalWeight_def, shift_wt1, shift_wt2, totalWeight_def]; omega

/-- Diagonal shift preserves and reflects regular dominance. -/
theorem HodgeTateWeight.isRegularDominant_shift_iff (lam : HodgeTateWeight) (c : ℤ) :
    (lam.shift c).IsRegularDominant ↔ lam.IsRegularDominant := by simp

/-- Diagonal shift preserves and reflects very regular dominance. -/
theorem HodgeTateWeight.isVeryRegularDominant_shift_iff (lam : HodgeTateWeight) (c : ℤ) :
    (lam.shift c).IsVeryRegularDominant ↔ lam.IsVeryRegularDominant := by simp

/-- A weight pair `$\lambda$` is regular dominant iff `$0 \le w(\lambda)$`. -/
theorem HodgeTateWeight.isRegularDominant_iff_symPowerDeg_nonneg (lam : HodgeTateWeight) :
    lam.IsRegularDominant ↔ 0 ≤ lam.symPowerDeg := by
  rw [isRegularDominant_iff, symPowerDeg_def]; omega

/-- A weight pair `$\lambda$` is very regular dominant iff `$0 < w(\lambda)$`. -/
theorem HodgeTateWeight.isVeryRegularDominant_iff_symPowerDeg_pos (lam : HodgeTateWeight) :
    lam.IsVeryRegularDominant ↔ 0 < lam.symPowerDeg := by
  rw [isVeryRegularDominant_iff, symPowerDeg_def]; omega

/-- The two-step tuple `$t_\lambda$` is antitone on `$\mathrm{Fin}\,2$` iff `$\lambda$` is regular
dominant. -/
theorem HodgeTateWeight.antitone_toAlgTuple_iff_isRegularDominant (lam : HodgeTateWeight) :
    Antitone lam.toAlgTuple ↔ lam.IsRegularDominant := by
  refine ⟨fun h ↦ ?_, fun h i j hij ↦ ?_⟩
  · have h01 : lam.toAlgTuple 1 ≤ lam.toAlgTuple 0 := h (by decide : (0 : Fin 2) ≤ 1)
    rw [toAlgTuple_zero, toAlgTuple_one] at h01
    rw [isRegularDominant_iff]; omega
  · rw [isRegularDominant_iff] at h
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · change lam.toAlgTuple 1 ≤ lam.toAlgTuple 0
      rw [toAlgTuple_zero, toAlgTuple_one]; omega
    · exact absurd hij (by decide)
    · exact le_rfl

/-- Applying `PadicLanglands.algTupleToHT` to `$t_\lambda$` at `$0$` recovers `$\lambda_1$`. -/
@[grind =] theorem algTupleToHT_toAlgTuple_zero (lam : HodgeTateWeight) :
    algTupleToHT lam.toAlgTuple 0 = lam.wt1 := by simp

/-- Applying `PadicLanglands.algTupleToHT` to `$t_\lambda$` at `$1$` recovers `$\lambda_2$`. -/
@[grind =] theorem algTupleToHT_toAlgTuple_one (lam : HodgeTateWeight) :
    algTupleToHT lam.toAlgTuple 1 = lam.wt2 := by simp

/-- Canonical dominant weight in `TauCeti.DominantWeight 2` attached to a regular dominant
Hodge–Tate weight pair `$\lambda$`. -/
def HodgeTateWeight.toDominantWeight {lam : HodgeTateWeight}
    (hlam : lam.IsRegularDominant) : TauCeti.DominantWeight 2 :=
  ⟨lam.toAlgTuple, lam.antitone_toAlgTuple_iff_isRegularDominant.mpr hlam⟩

/-- Definitional unfolding of `HodgeTateWeight.toDominantWeight`. -/
lemma HodgeTateWeight.toDominantWeight_def {lam : HodgeTateWeight} (hlam : lam.IsRegularDominant) :
    lam.toDominantWeight hlam =
      ⟨lam.toAlgTuple, lam.antitone_toAlgTuple_iff_isRegularDominant.mpr hlam⟩ := rfl

/-- Underlying tuple projection of `PadicLanglands.HodgeTateWeight.toDominantWeight`. -/
@[simp, grind =] theorem HodgeTateWeight.coe_toDominantWeight {lam : HodgeTateWeight}
    (hlam : lam.IsRegularDominant) :
    (lam.toDominantWeight hlam : Fin 2 → ℤ) = lam.toAlgTuple := rfl

/-- Value of `HodgeTateWeight.toDominantWeight` at index `$0$`. -/
@[simp, grind =] lemma HodgeTateWeight.toDominantWeight_zero {lam : HodgeTateWeight}
    (hlam : lam.IsRegularDominant) : (lam.toDominantWeight hlam).1 0 = lam.wt1 - 1 := rfl

/-- Value of `HodgeTateWeight.toDominantWeight` at index `$1$`. -/
@[simp, grind =] lemma HodgeTateWeight.toDominantWeight_one {lam : HodgeTateWeight}
    (hlam : lam.IsRegularDominant) : (lam.toDominantWeight hlam).1 1 = lam.wt2 := rfl

/-- Every very regular dominant Hodge–Tate weight pair is regular dominant. -/
theorem HodgeTateWeight.IsVeryRegularDominant.isRegularDominant {lam : HodgeTateWeight}
    (h : lam.IsVeryRegularDominant) : lam.IsRegularDominant := by
  rw [isVeryRegularDominant_iff] at h; rw [isRegularDominant_iff]; omega

/-- Every effective dominant Hodge–Tate weight pair is regular dominant. -/
theorem HodgeTateWeight.IsEffectiveDominant.isRegularDominant {lam : HodgeTateWeight}
    (h : lam.IsEffectiveDominant) : lam.IsRegularDominant := h.2

/-- Every very regular ascending Hodge–Tate weight pair is regular ascending. -/
theorem HodgeTateWeight.IsVeryRegularAscending.isRegularAscending {mu : HodgeTateWeight}
    (h : mu.IsVeryRegularAscending) : mu.IsRegularAscending :=
  IsVeryRegularDominant.isRegularDominant h

/-- Every effective ascending Hodge–Tate weight pair is regular ascending. -/
theorem HodgeTateWeight.IsEffectiveAscending.isRegularAscending {mu : HodgeTateWeight}
    (h : mu.IsEffectiveAscending) : mu.IsRegularAscending :=
  IsEffectiveDominant.isRegularDominant h

/-- The weight pair `$(2, 0)$` is very regular dominant. -/
theorem isVeryRegularDominant_two_zero :
    (⟨2, 0⟩ : HodgeTateWeight).IsVeryRegularDominant := by simp

/-- The weight pair `$(2, 0)$` is effective dominant. -/
theorem isEffectiveDominant_two_zero : (⟨2, 0⟩ : HodgeTateWeight).IsEffectiveDominant := by simp

/-- The swapped weight pair `$(0, 2)$` is very regular ascending. -/
theorem isVeryRegularAscending_zero_two :
    (⟨0, 2⟩ : HodgeTateWeight).IsVeryRegularAscending := by simp

/-- The swapped weight pair `$(0, 2)$` is effective ascending. -/
theorem isEffectiveAscending_zero_two : (⟨0, 2⟩ : HodgeTateWeight).IsEffectiveAscending := by simp

/-- The weight pair `$(1, 0)$` is effective dominant. -/
theorem isEffectiveDominant_one_zero : (⟨1, 0⟩ : HodgeTateWeight).IsEffectiveDominant := by simp

/-- The weight pair `$(1, 0)$` is regular dominant. -/
theorem isRegularDominant_one_zero : (⟨1, 0⟩ : HodgeTateWeight).IsRegularDominant := by simp

/-- The weight pair `$(1, 0)$` is not very regular dominant (`$w(1, 0) = 0$`). -/
theorem not_isVeryRegularDominant_one_zero :
    ¬ (⟨1, 0⟩ : HodgeTateWeight).IsVeryRegularDominant := by simp

/-- The weight pair `$(1, 0)$` is not regular ascending. -/
theorem not_isRegularAscending_one_zero :
    ¬ (⟨1, 0⟩ : HodgeTateWeight).IsRegularAscending := by simp

/-- The swapped weight pair `$(0, 1)$` is regular ascending. -/
theorem isRegularAscending_zero_one : (⟨0, 1⟩ : HodgeTateWeight).IsRegularAscending := by simp

/-- The swapped weight pair `$(0, 1)$` is not very regular ascending. -/
theorem not_isVeryRegularAscending_zero_one :
    ¬ (⟨0, 1⟩ : HodgeTateWeight).IsVeryRegularAscending := by simp

/-- The swapped weight pair `$(0, 1)$` is not regular dominant. -/
theorem not_isRegularDominant_zero_one : ¬ (⟨0, 1⟩ : HodgeTateWeight).IsRegularDominant := by simp

/-- The weight pair `$(2, -1)$` is very regular dominant (`$w(2, -1) = 2 > 0$`). -/
theorem isVeryRegularDominant_two_neg_one :
    (⟨2, -1⟩ : HodgeTateWeight).IsVeryRegularDominant := by simp

/-- The weight pair `$(2, -1)$` is not effective dominant. -/
theorem not_isEffectiveDominant_two_neg_one :
    ¬ (⟨2, -1⟩ : HodgeTateWeight).IsEffectiveDominant := by simp

/-- The swapped weight pair `$(-1, 2)$` is very regular ascending. -/
theorem isVeryRegularAscending_neg_one_two :
    (⟨-1, 2⟩ : HodgeTateWeight).IsVeryRegularAscending := by simp

/-- The swapped weight pair `$(-1, 2)$` is not effective ascending. -/
theorem not_isEffectiveAscending_neg_one_two :
    ¬ (⟨-1, 2⟩ : HodgeTateWeight).IsEffectiveAscending := by simp

end HodgeTateWeights

section PhiNModules
/-- A `$(\varphi, N, \Gamma)$`-triple `$D = (\varphi, N, \rho_\Gamma)$` on an `$L$`-vector space
`$M$` over a field `$L$` and a monoid `$\Gamma$`, consisting of an `$L$`-linear Frobenius
automorphism `$\varphi$`, an `$L$`-linear monodromy endomorphism `$N$`, and an `$L$`-linear
representation `$\rho_\Gamma : \Gamma \to \mathrm{End}_L(M)$`. -/
@[ext]
structure PhiNGaloisModule (L Γ M : Type*) [Field L] [Monoid Γ]
    [AddCommGroup M] [Module L M] where
  /-- `$L$`-linear Frobenius automorphism `$\varphi \in \mathrm{GL}_L(M)$`. -/
  phi : M ≃ₗ[L] M
  /-- `$L$`-linear monodromy endomorphism `$N \in \mathrm{End}_L(M)$`. -/
  monodromy : M →ₗ[L] M
  /-- `$L$`-linear monoid representation `$\rho_\Gamma : \Gamma \to \mathrm{End}_L(M)$`. -/
  galoisRep : Representation L Γ M

section BasicAPI

variable {L Γ M : Type*} [Field L] [Monoid Γ] [AddCommGroup M] [Module L M]

/-- Projection of `phi` from a constructed `PhiNGaloisModule`. -/
@[simp] lemma PhiNGaloisModule.mk_phi (φ : M ≃ₗ[L] M) (N : M →ₗ[L] M) (ρ : Representation L Γ M) :
    (⟨φ, N, ρ⟩ : PhiNGaloisModule L Γ M).phi = φ := rfl

/-- Projection of `monodromy` from a constructed `PhiNGaloisModule`. -/
@[simp] lemma PhiNGaloisModule.mk_monodromy (φ : M ≃ₗ[L] M) (N : M →ₗ[L] M)
    (ρ : Representation L Γ M) : (⟨φ, N, ρ⟩ : PhiNGaloisModule L Γ M).monodromy = N := rfl

/-- Projection of `galoisRep` from a constructed `PhiNGaloisModule`. -/
@[simp] lemma PhiNGaloisModule.mk_galoisRep (φ : M ≃ₗ[L] M) (N : M →ₗ[L] M)
    (ρ : Representation L Γ M) : (⟨φ, N, ρ⟩ : PhiNGaloisModule L Γ M).galoisRep = ρ := rfl

/-- Default trivial `$(\varphi, N, \Gamma)$`-triple `$(\mathrm{id}_M, 0, 1)$`. -/
instance instInhabitedPhiNGaloisModule : Inhabited (PhiNGaloisModule L Γ M) :=
  ⟨⟨LinearEquiv.refl L M, 0, 1⟩⟩

/-- On any nontrivial `$L$`-vector space `$M$`, vanishing versus identity monodromy witnesses
nontriviality of `PadicLanglands.PhiNGaloisModule L Γ M`. -/
instance instNontrivialPhiNGaloisModule [Nontrivial M] :
    Nontrivial (PhiNGaloisModule L Γ M) := by
  refine ⟨⟨LinearEquiv.refl L M, 0, 1⟩, ⟨LinearEquiv.refl L M, LinearMap.id, 1⟩, fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  exact hx (congrArg (fun D ↦ D.monodromy x) h).symm

/-- A `$(\varphi, N, \Gamma)$`-triple `$D$` is a rank-two `$(\varphi, N, \Gamma)$`-module at
scale `$q \in L$` if `$M$` is finite-dimensional over `$L$` of dimension `$2$`, `$q \ne 0$`,
`$N(\varphi(x)) = q\,\varphi(N(x))$`, `$N(N(x)) = 0$`, and `$\rho_\Gamma(\gamma)$` commutes with
both `$\varphi$` and `$N$` for every `$\gamma \in \Gamma$`. -/
def PhiNGaloisModule.IsRankTwoAtScale (D : PhiNGaloisModule L Γ M) (q : L) : Prop :=
  Module.Finite L M ∧ Module.finrank L M = 2 ∧ q ≠ 0 ∧
    (∀ x : M, D.monodromy (D.phi x) = q • D.phi (D.monodromy x)) ∧
    (∀ x : M, D.monodromy (D.monodromy x) = 0) ∧
    (∀ (γ : Γ) (x : M), D.galoisRep γ (D.phi x) = D.phi (D.galoisRep γ x)) ∧
    (∀ (γ : Γ) (x : M), D.galoisRep γ (D.monodromy x) = D.monodromy (D.galoisRep γ x))

/-- Definitional unfolding of `PhiNGaloisModule.IsRankTwoAtScale`. -/
lemma PhiNGaloisModule.isRankTwoAtScale_def (D : PhiNGaloisModule L Γ M) (q : L) :
    D.IsRankTwoAtScale q =
      (Module.Finite L M ∧ Module.finrank L M = 2 ∧ q ≠ 0 ∧
        (∀ x : M, D.monodromy (D.phi x) = q • D.phi (D.monodromy x)) ∧
        (∀ x : M, D.monodromy (D.monodromy x) = 0) ∧
        (∀ (γ : Γ) (x : M), D.galoisRep γ (D.phi x) = D.phi (D.galoisRep γ x)) ∧
        (∀ (γ : Γ) (x : M), D.galoisRep γ (D.monodromy x) =
          D.monodromy (D.galoisRep γ x))) := rfl

/-- Characterization of `PhiNGaloisModule.IsRankTwoAtScale`. -/
@[simp, grind =] lemma PhiNGaloisModule.isRankTwoAtScale_iff (D : PhiNGaloisModule L Γ M) (q : L) :
    D.IsRankTwoAtScale q ↔
      Module.Finite L M ∧ Module.finrank L M = 2 ∧ q ≠ 0 ∧
        (∀ x : M, D.monodromy (D.phi x) = q • D.phi (D.monodromy x)) ∧
        (∀ x : M, D.monodromy (D.monodromy x) = 0) ∧
        (∀ (γ : Γ) (x : M), D.galoisRep γ (D.phi x) = D.phi (D.galoisRep γ x)) ∧
        (∀ (γ : Γ) (x : M), D.galoisRep γ (D.monodromy x) =
          D.monodromy (D.galoisRep γ x)) := Iff.rfl

/-- Frobenius scalar twist `$D[c] = (c\varphi, N, \rho_\Gamma)$` scaling `$\varphi$` by a unit
`$c \in L^\times$` (with inverse `$x \mapsto \varphi^{-1}(c^{-1}x)$`) while leaving `$N$` and
`$\rho_\Gamma$` unchanged. -/
def PhiNGaloisModule.twist (D : PhiNGaloisModule L Γ M) (c : Lˣ) :
    PhiNGaloisModule L Γ M where
  phi :=
    { toFun := fun x ↦ c • D.phi x
      map_add' := fun x y ↦ by rw [D.phi.map_add, smul_add]
      map_smul' := fun r x ↦ by
        change c • D.phi (r • x) = r • (c • D.phi x); rw [map_smul, smul_comm]
      invFun := fun x ↦ D.phi.symm (c⁻¹ • x)
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp }
  monodromy := D.monodromy
  galoisRep := D.galoisRep

/-- Definitional unfolding of `PhiNGaloisModule.twist`. -/
lemma PhiNGaloisModule.twist_def (D : PhiNGaloisModule L Γ M) (c : Lˣ) :
    D.twist c =
      { phi :=
          { toFun := fun x ↦ c • D.phi x
            map_add' := fun x y ↦ by rw [D.phi.map_add, smul_add]
            map_smul' := fun r x ↦ by
              change c • D.phi (r • x) = r • (c • D.phi x); rw [map_smul, smul_comm]
            invFun := fun x ↦ D.phi.symm (c⁻¹ • x)
            left_inv := fun x ↦ by simp
            right_inv := fun x ↦ by simp }
        monodromy := D.monodromy, galoisRep := D.galoisRep } := rfl

/-- Action of Frobenius on a twisted `PhiNGaloisModule`. -/
@[simp, grind =] lemma PhiNGaloisModule.twist_phi_apply (D : PhiNGaloisModule L Γ M) (c : Lˣ)
    (x : M) : (D.twist c).phi x = c • D.phi x := rfl

/-- Action of inverse Frobenius on a twisted `PhiNGaloisModule`. -/
@[simp, grind =] lemma PhiNGaloisModule.twist_phi_symm_apply (D : PhiNGaloisModule L Γ M) (c : Lˣ)
    (x : M) : (D.twist c).phi.symm x = D.phi.symm (c⁻¹ • x) := rfl

/-- Monodromy operator of a twisted `PhiNGaloisModule`. -/
@[simp, grind =] lemma PhiNGaloisModule.twist_monodromy (D : PhiNGaloisModule L Γ M) (c : Lˣ) :
    (D.twist c).monodromy = D.monodromy := rfl

/-- Galois representation of a twisted `PhiNGaloisModule`. -/
@[simp, grind =] lemma PhiNGaloisModule.twist_galoisRep (D : PhiNGaloisModule L Γ M) (c : Lˣ) :
    (D.twist c).galoisRep = D.galoisRep := rfl

/-- Twisting a `$(\varphi, N, \Gamma)$`-triple by `$1 \in L^\times$` is the identity. -/
@[simp, grind =] theorem PhiNGaloisModule.twist_one (D : PhiNGaloisModule L Γ M) :
    D.twist 1 = D := by ext <;> simp

/-- Iterated Frobenius scalar twists multiply their scalar units. -/
@[simp, grind =] theorem PhiNGaloisModule.twist_twist (D : PhiNGaloisModule L Γ M) (c d : Lˣ) :
    (D.twist c).twist d = D.twist (d * c) := by
  ext x; · simp [mul_smul]
  · rfl
  · rfl

/-- No `$(\varphi, N, \Gamma)$`-triple is a rank-two module at scale `$q = 0$`. -/
theorem PhiNGaloisModule.not_isRankTwoAtScale_zero (D : PhiNGaloisModule L Γ M) :
    ¬ D.IsRankTwoAtScale 0 := fun h ↦ h.2.2.1 rfl

/-- Frobenius scalar twisting by `$c \in L^\times$` preserves `IsRankTwoAtScale q`. -/
theorem PhiNGaloisModule.IsRankTwoAtScale.twist {D : PhiNGaloisModule L Γ M} {q : L}
    (hD : D.IsRankTwoAtScale q) (c : Lˣ) : (D.twist c).IsRankTwoAtScale q := by
  rcases hD with ⟨hfin, hrk, hq, hcomm, hsq, hgphi, hgN⟩
  refine ⟨hfin, hrk, hq, fun x ↦ ?_, hsq, fun γ x ↦ ?_, hgN⟩
  · simp only [twist_monodromy, twist_phi_apply, Units.smul_def, map_smul, hcomm]
    exact smul_comm _ _ _
  · simp [Units.smul_def, hgphi]

/-- An `$L$`-subspace `$W \subseteq M$` is `$(\varphi, N, \Gamma)$`-stable for `$D$` if it is
mapped into itself by `$\varphi$`, `$N$`, and `$\rho_\Gamma(\gamma)$` for all
`$\gamma \in \Gamma$`. -/
def PhiNGaloisModule.IsStableSubspace (D : PhiNGaloisModule L Γ M) (W : Submodule L M) : Prop :=
  (∀ x ∈ W, D.phi x ∈ W) ∧ (∀ x ∈ W, D.monodromy x ∈ W) ∧
    ∀ γ : Γ, ∀ x ∈ W, D.galoisRep γ x ∈ W

/-- Definitional unfolding of `PhiNGaloisModule.IsStableSubspace`. -/
lemma PhiNGaloisModule.isStableSubspace_def (D : PhiNGaloisModule L Γ M) (W : Submodule L M) :
    D.IsStableSubspace W =
      ((∀ x ∈ W, D.phi x ∈ W) ∧ (∀ x ∈ W, D.monodromy x ∈ W) ∧
        ∀ γ : Γ, ∀ x ∈ W, D.galoisRep γ x ∈ W) := rfl

/-- Characterization of `PhiNGaloisModule.IsStableSubspace`. -/
@[simp, grind =] lemma PhiNGaloisModule.isStableSubspace_iff (D : PhiNGaloisModule L Γ M)
    (W : Submodule L M) :
    D.IsStableSubspace W ↔
      (∀ x ∈ W, D.phi x ∈ W) ∧ (∀ x ∈ W, D.monodromy x ∈ W) ∧
        ∀ γ : Γ, ∀ x ∈ W, D.galoisRep γ x ∈ W := Iff.rfl

/-- The zero subspace `$\bot$` is always `$(\varphi, N, \Gamma)$`-stable. -/
theorem PhiNGaloisModule.isStableSubspace_bot (D : PhiNGaloisModule L Γ M) :
    D.IsStableSubspace ⊥ := by simp

/-- The whole space `$\top$` is always `$(\varphi, N, \Gamma)$`-stable. -/
theorem PhiNGaloisModule.isStableSubspace_top (D : PhiNGaloisModule L Γ M) :
    D.IsStableSubspace ⊤ := by simp

/-- A `$(\varphi, N, \Gamma)$`-triple `$D$` is irreducible (the supercuspidal regime) if `$M$` is
nontrivial and the only `$(\varphi, N, \Gamma)$`-stable `$L$`-subspaces of `$M$` are `$\bot$` and
`$\top$`. -/
def PhiNGaloisModule.IsIrreducible (D : PhiNGaloisModule L Γ M) : Prop :=
  Nontrivial M ∧ ∀ W : Submodule L M, D.IsStableSubspace W → W = ⊥ ∨ W = ⊤

/-- Definitional unfolding of `PhiNGaloisModule.IsIrreducible`. -/
lemma PhiNGaloisModule.isIrreducible_def (D : PhiNGaloisModule L Γ M) :
    D.IsIrreducible =
      (Nontrivial M ∧ ∀ W : Submodule L M, D.IsStableSubspace W → W = ⊥ ∨ W = ⊤) := rfl

/-- Characterization of `PhiNGaloisModule.IsIrreducible`. -/
@[simp, grind =] lemma PhiNGaloisModule.isIrreducible_iff (D : PhiNGaloisModule L Γ M) :
    D.IsIrreducible ↔
      Nontrivial M ∧ ∀ W : Submodule L M, D.IsStableSubspace W → W = ⊥ ∨ W = ⊤ := Iff.rfl

/-- A `$(\varphi, N, \Gamma)$`-triple `$D$` is special non-exceptional if `$N \ne 0$`. -/
def PhiNGaloisModule.IsSpecialNonExceptional (D : PhiNGaloisModule L Γ M) : Prop :=
  D.monodromy ≠ 0

/-- Definitional unfolding of `PhiNGaloisModule.IsSpecialNonExceptional`. -/
lemma PhiNGaloisModule.isSpecialNonExceptional_def (D : PhiNGaloisModule L Γ M) :
    D.IsSpecialNonExceptional = (D.monodromy ≠ 0) := rfl

/-- Characterization of `PhiNGaloisModule.IsSpecialNonExceptional`. -/
@[simp, grind =] lemma PhiNGaloisModule.isSpecialNonExceptional_iff (D : PhiNGaloisModule L Γ M) :
    D.IsSpecialNonExceptional ↔ D.monodromy ≠ 0 := Iff.rfl

/-- A `$(\varphi, N, \Gamma)$`-triple `$D$` is `$q$`-exceptional if `$N = 0$` and `$M$` admits an
`$L$`-basis `$(e_0, e_1)$` of simultaneous `$(\varphi, \Gamma)$`-eigenvectors whose Frobenius
eigenvalues satisfy `$\alpha_1 = q\alpha_0$` or `$\alpha_0 = q\alpha_1$`. -/
def PhiNGaloisModule.IsExceptional (D : PhiNGaloisModule L Γ M) (q : L) : Prop :=
  D.monodromy = 0 ∧
    ∃ (b : Module.Basis (Fin 2) L M) (α₀ α₁ : L) (χ₀ χ₁ : Γ →* Lˣ),
      D.phi (b 0) = α₀ • b 0 ∧ D.phi (b 1) = α₁ • b 1 ∧ (α₁ = q * α₀ ∨ α₀ = q * α₁) ∧
      (∀ γ : Γ, D.galoisRep γ (b 0) = (χ₀ γ : L) • b 0) ∧
      (∀ γ : Γ, D.galoisRep γ (b 1) = (χ₁ γ : L) • b 1)

/-- Definitional unfolding of `PhiNGaloisModule.IsExceptional`. -/
lemma PhiNGaloisModule.isExceptional_def (D : PhiNGaloisModule L Γ M) (q : L) :
    D.IsExceptional q =
      (D.monodromy = 0 ∧
        ∃ (b : Module.Basis (Fin 2) L M) (α₀ α₁ : L) (χ₀ χ₁ : Γ →* Lˣ),
          D.phi (b 0) = α₀ • b 0 ∧ D.phi (b 1) = α₁ • b 1 ∧ (α₁ = q * α₀ ∨ α₀ = q * α₁) ∧
          (∀ γ : Γ, D.galoisRep γ (b 0) = (χ₀ γ : L) • b 0) ∧
          (∀ γ : Γ, D.galoisRep γ (b 1) = (χ₁ γ : L) • b 1)) := rfl

/-- Characterization of `PhiNGaloisModule.IsExceptional`. -/
@[simp, grind =] lemma PhiNGaloisModule.isExceptional_iff (D : PhiNGaloisModule L Γ M) (q : L) :
    D.IsExceptional q ↔
      D.monodromy = 0 ∧
        ∃ (b : Module.Basis (Fin 2) L M) (α₀ α₁ : L) (χ₀ χ₁ : Γ →* Lˣ),
          D.phi (b 0) = α₀ • b 0 ∧ D.phi (b 1) = α₁ • b 1 ∧ (α₁ = q * α₀ ∨ α₀ = q * α₁) ∧
          (∀ γ : Γ, D.galoisRep γ (b 0) = (χ₀ γ : L) • b 0) ∧
          (∀ γ : Γ, D.galoisRep γ (b 1) = (χ₁ γ : L) • b 1) := Iff.rfl

end BasicAPI

/-- Three-element classification tag `$\mathcal{K}_{\mathrm{type}}$` for rank-two inertial types:
supercuspidal, special non-exceptional, and exceptional. -/
inductive InertialTypeKind : Type
  /-- Supercuspidal (irreducible) inertial type kind. -/
  | supercuspidal
  /-- Special non-exceptional (`$N \ne 0$`) inertial type kind. -/
  | specialNonExceptional
  /-- Exceptional (`$N = 0$` with Frobenius eigenvalue ratio `$q^{\pm 1}$`) inertial type kind. -/
  | exceptional
  deriving DecidableEq, Repr, Inhabited

/-- Enumeration of the three inertial type kinds as a `Fintype`. -/
instance instFintypeInertialTypeKind : Fintype InertialTypeKind where
  elems := {.supercuspidal, .specialNonExceptional, .exceptional}
  complete κ := by cases κ <;> simp

/-- The inertial type kind set `$\mathcal{K}_{\mathrm{type}}$` has cardinality `$3$`. -/
@[simp] theorem card_inertialTypeKind : Fintype.card InertialTypeKind = 3 := by decide

/-- Distinctness of `supercuspidal` and `specialNonExceptional` witnesses nontriviality. -/
instance instNontrivialInertialTypeKind : Nontrivial InertialTypeKind :=
  ⟨.supercuspidal, .specialNonExceptional, by decide⟩

/-- An inertial type kind `$\kappa \in \mathcal{K}_{\mathrm{type}}$` is special if it is either
`specialNonExceptional` or `exceptional`. -/
def InertialTypeKind.IsSpecial : InertialTypeKind → Prop
  | .supercuspidal => False
  | .specialNonExceptional => True
  | .exceptional => True

/-- Definitional unfolding of `InertialTypeKind.IsSpecial`. -/
lemma InertialTypeKind.isSpecial_def :
    InertialTypeKind.IsSpecial =
      fun | .supercuspidal => False | .specialNonExceptional => True | .exceptional => True := rfl

/-- The `.supercuspidal` inertial type kind is not special. -/
@[simp, grind =] lemma InertialTypeKind.isSpecial_supercuspidal :
    InertialTypeKind.supercuspidal.IsSpecial = False := rfl

/-- The `.specialNonExceptional` inertial type kind is special. -/
@[simp, grind =] lemma InertialTypeKind.isSpecial_specialNonExceptional :
    InertialTypeKind.specialNonExceptional.IsSpecial = True := rfl

/-- The `.exceptional` inertial type kind is special. -/
@[simp, grind =] lemma InertialTypeKind.isSpecial_exceptional :
    InertialTypeKind.exceptional.IsSpecial = True := rfl

/-- An inertial type kind is special if and only if it is not `supercuspidal`. -/
@[simp, grind =] theorem InertialTypeKind.isSpecial_iff_ne_supercuspidal (κ : InertialTypeKind) :
    κ.IsSpecial ↔ κ ≠ .supercuspidal := by cases κ <;> simp

section Classification

variable {L Γ M : Type*} [Field L] [Monoid Γ] [AddCommGroup M] [Module L M]

/-- For any rank-two `$(\varphi, N, \Gamma)$`-module `$D$` at scale `$q$`, `$\ker N$` is a
`$(\varphi, N, \Gamma)$`-stable subspace of `$M$`. -/
theorem PhiNGaloisModule.IsRankTwoAtScale.isStableSubspace_ker_monodromy
    {D : PhiNGaloisModule L Γ M} {q : L} (hD : D.IsRankTwoAtScale q) :
    D.IsStableSubspace (LinearMap.ker D.monodromy) := by
  rcases hD with ⟨_, _, _, hcomm, _, _, hgN⟩
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun γ x hx ↦ ?_⟩ <;> rw [LinearMap.mem_ker] at hx ⊢
  · rw [hcomm x, hx, map_zero, smul_zero]
  · rw [hx, map_zero]
  · rw [← hgN γ x, hx, map_zero]

/-- For any rank-two `$(\varphi, N, \Gamma)$`-module `$D$` at scale `$q$`, `$\mathrm{im}\,N$` is a
`$(\varphi, N, \Gamma)$`-stable subspace of `$M$`. -/
theorem PhiNGaloisModule.IsRankTwoAtScale.isStableSubspace_range_monodromy
    {D : PhiNGaloisModule L Γ M} {q : L} (hD : D.IsRankTwoAtScale q) :
    D.IsStableSubspace (LinearMap.range D.monodromy) := by
  rcases hD with ⟨_, _, hq, hcomm, hsq, _, hgN⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨q⁻¹ • D.phi x, ?_⟩
    rw [map_smul, hcomm x, smul_smul, inv_mul_cancel₀ hq, one_smul]
  · rintro _ ⟨x, rfl⟩; rw [hsq x]; exact Submodule.zero_mem _
  · rintro γ _ ⟨x, rfl⟩; exact ⟨D.galoisRep γ x, (hgN γ x).symm⟩

/-- For any rank-two `$(\varphi, N, \Gamma)$`-module `$D$` at scale `$q$`, `$\mathrm{im}\,N$` is
contained in `$\ker N$`. -/
theorem PhiNGaloisModule.IsRankTwoAtScale.range_monodromy_le_ker_monodromy
    {D : PhiNGaloisModule L Γ M} {q : L} (hD : D.IsRankTwoAtScale q) :
    LinearMap.range D.monodromy ≤ LinearMap.ker D.monodromy := by
  rintro _ ⟨x, rfl⟩; exact hD.2.2.2.2.1 x

/-- Every irreducible rank-two `$(\varphi, N, \Gamma)$`-module at scale `$q$` has `$N = 0$`. -/
theorem PhiNGaloisModule.IsRankTwoAtScale.monodromy_eq_zero_of_isIrreducible
    {D : PhiNGaloisModule L Γ M} {q : L} (hD : D.IsRankTwoAtScale q) (hirr : D.IsIrreducible) :
    D.monodromy = 0 := by
  rcases hirr.2 (LinearMap.ker D.monodromy) hD.isStableSubspace_ker_monodromy with hbot | htop
  · have hzero : D.monodromy = 0 :=
      LinearMap.range_eq_bot.mp (le_bot_iff.mp (hbot ▸ hD.range_monodromy_le_ker_monodromy))
    obtain ⟨x, hx⟩ := @exists_ne M hirr.1 0
    have hxtop : x ∈ LinearMap.ker D.monodromy := by simp [hzero]
    rw [hbot] at hxtop
    exact False.elim (hx ((Submodule.mem_bot L).mp hxtop))
  · exact LinearMap.ker_eq_top.mp htop

/-- For a special non-exceptional rank-two `$(\varphi, N, \Gamma)$`-module at scale `$q$`,
`$\dim_L(\ker N) = 1$`. -/
theorem PhiNGaloisModule.IsRankTwoAtScale.finrank_ker_monodromy_eq_one
    {D : PhiNGaloisModule L Γ M} {q : L} (hD : D.IsRankTwoAtScale q)
    (hN : D.IsSpecialNonExceptional) :
    Module.finrank L (LinearMap.ker D.monodromy) = 1 := by
  have : Module.Finite L M := hD.1
  have hrk : Module.finrank L (LinearMap.range D.monodromy) +
      Module.finrank L (LinearMap.ker D.monodromy) = 2 := by
    rw [LinearMap.finrank_range_add_finrank_ker, hD.2.1]
  have hle : Module.finrank L (LinearMap.range D.monodromy) ≤
      Module.finrank L (LinearMap.ker D.monodromy) :=
    Submodule.finrank_mono hD.range_monodromy_le_ker_monodromy
  have hlt : Module.finrank L (LinearMap.ker D.monodromy) < 2 := by
    by_contra hge
    have heq2 : Module.finrank L (LinearMap.ker D.monodromy) = 2 := by omega
    exact hN (LinearMap.ker_eq_top.mp (Submodule.eq_top_of_finrank_eq (heq2.trans hD.2.1.symm)))
  omega

/-- For a special non-exceptional rank-two `$(\varphi, N, \Gamma)$`-module at scale `$q$`,
`$\dim_L(\mathrm{im}\,N) = 1$`. -/
theorem PhiNGaloisModule.IsRankTwoAtScale.finrank_range_monodromy_eq_one
    {D : PhiNGaloisModule L Γ M} {q : L} (hD : D.IsRankTwoAtScale q)
    (hN : D.IsSpecialNonExceptional) :
    Module.finrank L (LinearMap.range D.monodromy) = 1 := by
  have : Module.Finite L M := hD.1
  have hrk : Module.finrank L (LinearMap.range D.monodromy) +
      Module.finrank L (LinearMap.ker D.monodromy) = 2 := by
    rw [LinearMap.finrank_range_add_finrank_ker, hD.2.1]
  have hker := hD.finrank_ker_monodromy_eq_one hN
  omega

/-- For a special non-exceptional rank-two `$(\varphi, N, \Gamma)$`-module at scale `$q$`, the
monodromy image and kernel coincide (`$\mathrm{im}\,N = \ker N$`). -/
theorem PhiNGaloisModule.IsRankTwoAtScale.range_monodromy_eq_ker_monodromy
    {D : PhiNGaloisModule L Γ M} {q : L} (hD : D.IsRankTwoAtScale q)
    (hN : D.IsSpecialNonExceptional) :
    LinearMap.range D.monodromy = LinearMap.ker D.monodromy := by
  have : Module.Finite L M := hD.1
  exact Submodule.eq_of_le_of_finrank_eq hD.range_monodromy_le_ker_monodromy
    ((hD.finrank_range_monodromy_eq_one hN).trans (hD.finrank_ker_monodromy_eq_one hN).symm)

/-- For a special non-exceptional rank-two `$(\varphi, N, \Gamma)$`-module at scale `$q$`,
`$\ker N$` is nonzero (`$\ker N \ne \bot$`). -/
theorem PhiNGaloisModule.IsRankTwoAtScale.ker_monodromy_ne_bot
    {D : PhiNGaloisModule L Γ M} {q : L} (hD : D.IsRankTwoAtScale q)
    (hN : D.IsSpecialNonExceptional) : LinearMap.ker D.monodromy ≠ ⊥ := by
  intro hbot
  have hker := hD.finrank_ker_monodromy_eq_one hN
  rw [hbot, finrank_bot] at hker
  exact zero_ne_one hker

/-- For a special non-exceptional rank-two `$(\varphi, N, \Gamma)$`-module at scale `$q$`,
`$\ker N$` is a proper subspace (`$\ker N \ne \top$`). -/
theorem PhiNGaloisModule.IsRankTwoAtScale.ker_monodromy_ne_top
    {D : PhiNGaloisModule L Γ M} {q : L} (hD : D.IsRankTwoAtScale q)
    (hN : D.IsSpecialNonExceptional) : LinearMap.ker D.monodromy ≠ ⊤ := by
  intro htop
  have hker := hD.finrank_ker_monodromy_eq_one hN
  rw [htop, finrank_top, hD.2.1] at hker
  omega

/-- Mutual exclusion between irreducibility and special non-exceptionality at scale `$q$`. -/
theorem PhiNGaloisModule.not_isIrreducible_and_isSpecialNonExceptional
    {D : PhiNGaloisModule L Γ M} {q : L} (hD : D.IsRankTwoAtScale q) :
    ¬ (D.IsIrreducible ∧ D.IsSpecialNonExceptional) :=
  fun ⟨hirr, hsp⟩ ↦ hsp (hD.monodromy_eq_zero_of_isIrreducible hirr)

/-- Mutual exclusion between special non-exceptionality and `$q$`-exceptionality. -/
theorem PhiNGaloisModule.not_isSpecialNonExceptional_and_isExceptional
    (D : PhiNGaloisModule L Γ M) (q : L) :
    ¬ (D.IsSpecialNonExceptional ∧ D.IsExceptional q) :=
  fun ⟨hsp, hex⟩ ↦ hsp hex.1

/-- Mutual exclusion between irreducibility and `$q$`-exceptionality. -/
theorem PhiNGaloisModule.not_isIrreducible_and_isExceptional
    (D : PhiNGaloisModule L Γ M) (q : L) :
    ¬ (D.IsIrreducible ∧ D.IsExceptional q) := by
  rintro ⟨hirr, hN0, b, α₀, _, χ₀, _, hphi0, _, _, hg0, _⟩
  let W : Submodule L M := Submodule.span L {b 0}
  have hstab : D.IsStableSubspace W := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      rw [map_smul, hphi0, smul_smul]
      exact Submodule.mem_span_singleton.mpr ⟨c * α₀, rfl⟩
    · intro x _; rw [hN0, LinearMap.zero_apply]; exact W.zero_mem
    · intro γ x hx
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      rw [map_smul, hg0 γ, smul_smul]
      exact Submodule.mem_span_singleton.mpr ⟨c * (χ₀ γ : L), rfl⟩
  rcases hirr.2 W hstab with hbot | htop
  · have hb0 : b 0 = 0 :=
      (Submodule.mem_bot L).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton _))
    exact b.ne_zero 0 hb0
  · rcases Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top : b 1 ∈ W) with ⟨c, hc⟩
    have h0 := DFunLike.congr_fun (b.repr.congr_arg hc) 1
    simp at h0

end Classification

section ExplicitModels

/-- Explicit special non-exceptional rank-two `$(\varphi, N, \Gamma)$`-module `$D_{\mathrm{sp}}$`
on `$L^2 = (\mathrm{Fin}\,2 \to L)$` at scale `$q \in L^\times$`, with
`$\varphi(v_0, v_1) = (\alpha_0 v_0, q\alpha_0 v_1)$`, `$N_{\mathrm{sp}}(v_0, v_1) = (v_1, 0)$`,
and trivial `$\Gamma$`-representation. -/
@[simps]
def specialPhiNGaloisModule (L Γ : Type*) [Field L] [Monoid Γ] (q α₀ : Lˣ) :
    PhiNGaloisModule L Γ (Fin 2 → L) where
  phi :=
    { toFun := fun v i ↦ if i = 0 then α₀ • v 0 else (q * α₀) • v 1
      map_add' := fun v w ↦ by ext i; fin_cases i <;> simp [smul_add]
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp [Units.smul_def, mul_left_comm]
      invFun := fun v i ↦ if i = 0 then α₀⁻¹ • v 0 else (q * α₀)⁻¹ • v 1
      left_inv := fun v ↦ by ext i; fin_cases i; (· simp); exact inv_smul_smul (q * α₀) (v 1)
      right_inv := fun v ↦ by ext i; fin_cases i; (· simp); exact smul_inv_smul (q * α₀) (v 1) }
  monodromy :=
    { toFun := fun v i ↦ if i = 0 then v 1 else 0
      map_add' := fun v w ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp }
  galoisRep := 1

/-- Definitional unfolding of `PadicLanglands.specialPhiNGaloisModule`. -/
lemma specialPhiNGaloisModule_def (L Γ : Type*) [Field L] [Monoid Γ] (q α₀ : Lˣ) :
    specialPhiNGaloisModule L Γ q α₀ =
      { phi :=
          { toFun := fun v i ↦ if i = 0 then α₀ • v 0 else (q * α₀) • v 1
            map_add' := fun v w ↦ by ext i; fin_cases i <;> simp [smul_add]
            map_smul' := fun r v ↦ by
              ext i; fin_cases i <;> simp [Units.smul_def, mul_left_comm]
            invFun := fun v i ↦ if i = 0 then α₀⁻¹ • v 0 else (q * α₀)⁻¹ • v 1
            left_inv := fun v ↦ by
              ext i; fin_cases i; (· simp); exact inv_smul_smul (q * α₀) (v 1)
            right_inv := fun v ↦ by
              ext i; fin_cases i; (· simp); exact smul_inv_smul (q * α₀) (v 1) }
        monodromy :=
          { toFun := fun v i ↦ if i = 0 then v 1 else 0
            map_add' := fun v w ↦ by ext i; fin_cases i <;> simp
            map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp }
        galoisRep := 1 } := rfl

/-- `PadicLanglands.specialPhiNGaloisModule` is a rank-two `$(\varphi, N, \Gamma)$`-module at
scale `$(q : L)$`. -/
theorem isRankTwoAtScale_specialPhiNGaloisModule (L Γ : Type*) [Field L] [Monoid Γ] (q α₀ : Lˣ) :
    (specialPhiNGaloisModule L Γ q α₀).IsRankTwoAtScale (q : L) := by
  refine ⟨inferInstance, by simp, q.ne_zero, fun x ↦ ?_, fun x ↦ ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · ext i; fin_cases i <;> simp [Units.smul_def, mul_assoc]
  · ext i; fin_cases i <;> simp

/-- `PadicLanglands.specialPhiNGaloisModule` is special non-exceptional (`$N_{\mathrm{sp}} \ne 0$`).
-/
theorem isSpecialNonExceptional_specialPhiNGaloisModule (L Γ : Type*) [Field L] [Monoid Γ]
    (q α₀ : Lˣ) : (specialPhiNGaloisModule L Γ q α₀).IsSpecialNonExceptional := by
  intro h0
  have h1 := congrFun (DFunLike.congr_fun h0 (Pi.single 1 (1 : L))) 0
  simp at h1

/-- In `PadicLanglands.specialPhiNGaloisModule`, `$\ker N_{\mathrm{sp}}$` equals the coordinate
line `$L e_0 = \mathrm{span}_L\{e_0\}$`. -/
theorem ker_monodromy_specialPhiNGaloisModule_eq_span (L Γ : Type*) [Field L] [Monoid Γ]
    (q α₀ : Lˣ) :
    LinearMap.ker (specialPhiNGaloisModule L Γ q α₀).monodromy =
      Submodule.span L {Pi.single 0 (1 : L)} := by
  ext v
  simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
  refine ⟨fun hv ↦ ⟨v 0, ?_⟩, ?_⟩
  · have hv1 : v 1 = 0 := by simpa using congrFun hv 0
    ext i; fin_cases i <;> simp [hv1]
  · rintro ⟨c, rfl⟩; ext i; fin_cases i <;> simp

/-- In `PadicLanglands.specialPhiNGaloisModule`, the second coordinate line `$L e_1$` is not
`$(\varphi, N_{\mathrm{sp}}, \Gamma)$`-stable since `$N_{\mathrm{sp}}(e_1) = e_0 \notin L e_1$`. -/
theorem not_isStableSubspace_sndLine_specialPhiNGaloisModule (L Γ : Type*) [Field L] [Monoid Γ]
    (q α₀ : Lˣ) :
    ¬ (specialPhiNGaloisModule L Γ q α₀).IsStableSubspace
      (Submodule.span L {Pi.single 1 (1 : L)}) := by
  let e₁ : Fin 2 → L := Pi.single 1 1
  intro h
  rcases Submodule.mem_span_singleton.mp
    (h.2.1 e₁ (Submodule.subset_span (Set.mem_singleton e₁))) with ⟨c, hc⟩
  have h0 := congrFun hc 0
  simp [e₁] at h0

/-- Explicit `$q$`-exceptional rank-two `$(\varphi, N, \Gamma)$`-module `$D_{\mathrm{ex}}$` on
`$L^2 = (\mathrm{Fin}\,2 \to L)$` at scale `$q \in L^\times$`, obtained from
`PadicLanglands.specialPhiNGaloisModule` by setting `$N = 0$`. -/
@[simps]
def exceptionalPhiNGaloisModule (L Γ : Type*) [Field L] [Monoid Γ] (q α₀ : Lˣ) :
    PhiNGaloisModule L Γ (Fin 2 → L) where
  phi := (specialPhiNGaloisModule L Γ q α₀).phi
  monodromy := 0
  galoisRep := 1

/-- Definitional unfolding of `PadicLanglands.exceptionalPhiNGaloisModule`. -/
lemma exceptionalPhiNGaloisModule_def (L Γ : Type*) [Field L] [Monoid Γ] (q α₀ : Lˣ) :
    exceptionalPhiNGaloisModule L Γ q α₀ =
      { phi := (specialPhiNGaloisModule L Γ q α₀).phi, monodromy := 0, galoisRep := 1 } := rfl

/-- `PadicLanglands.exceptionalPhiNGaloisModule` is a rank-two `$(\varphi, N, \Gamma)$`-module at
scale `$(q : L)$`. -/
theorem isRankTwoAtScale_exceptionalPhiNGaloisModule (L Γ : Type*) [Field L] [Monoid Γ]
    (q α₀ : Lˣ) : (exceptionalPhiNGaloisModule L Γ q α₀).IsRankTwoAtScale (q : L) :=
  ⟨inferInstance, by simp, q.ne_zero, fun _ ↦ by simp, fun _ ↦ by simp,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- `PadicLanglands.exceptionalPhiNGaloisModule` is `$(q : L)$`-exceptional. -/
theorem isExceptional_exceptionalPhiNGaloisModule (L Γ : Type*) [Field L] [Monoid Γ] (q α₀ : Lˣ) :
    (exceptionalPhiNGaloisModule L Γ q α₀).IsExceptional (q : L) := by
  refine ⟨rfl, Pi.basisFun L (Fin 2), (α₀ : L), (q : L) * (α₀ : L), 1, 1, ?_, ?_, Or.inl rfl,
    fun _ ↦ ?_, fun _ ↦ ?_⟩
  · ext i; fin_cases i <;> simp [Units.smul_def]
  · ext i; fin_cases i <;> simp [Units.smul_def]
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp

/-- Quarter-turn `ℚ`-linear rotation `$(v_0, v_1) \mapsto (-v_1, v_0)$` on `$\mathbb{Q}^2 =
(\mathrm{Fin}\,2 \to \mathbb{Q})$`. -/
def ratQuarterTurnEquiv : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) where
  toFun v i := if i = 0 then -v 1 else v 0
  map_add' v w := by ext i; fin_cases i; (· simp; ring); · simp
  map_smul' r v := by ext i; fin_cases i <;> simp
  invFun v i := if i = 0 then v 1 else -v 0
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp

/-- Definitional unfolding of `PadicLanglands.ratQuarterTurnEquiv`. -/
lemma ratQuarterTurnEquiv_def :
    ratQuarterTurnEquiv =
      { toFun := fun v i ↦ if i = 0 then -v 1 else v 0
        map_add' := fun v w ↦ by ext i; fin_cases i; (· simp; ring); · simp
        map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp
        invFun := fun v i ↦ if i = 0 then v 1 else -v 0
        left_inv := fun v ↦ by ext i; fin_cases i <;> simp
        right_inv := fun v ↦ by ext i; fin_cases i <;> simp } := rfl

/-- First coordinate of `PadicLanglands.ratQuarterTurnEquiv`. -/
@[simp, grind =] lemma ratQuarterTurnEquiv_apply_zero (v : Fin 2 → ℚ) :
    ratQuarterTurnEquiv v 0 = -v 1 := rfl

/-- Second coordinate of `PadicLanglands.ratQuarterTurnEquiv`. -/
@[simp, grind =] lemma ratQuarterTurnEquiv_apply_one (v : Fin 2 → ℚ) :
    ratQuarterTurnEquiv v 1 = v 0 := rfl

/-- First coordinate of the inverse of `PadicLanglands.ratQuarterTurnEquiv`. -/
@[simp, grind =] lemma ratQuarterTurnEquiv_symm_apply_zero (v : Fin 2 → ℚ) :
    ratQuarterTurnEquiv.symm v 0 = v 1 := rfl

/-- Second coordinate of the inverse of `PadicLanglands.ratQuarterTurnEquiv`. -/
@[simp, grind =] lemma ratQuarterTurnEquiv_symm_apply_one (v : Fin 2 → ℚ) :
    ratQuarterTurnEquiv.symm v 1 = -v 0 := rfl

/-- Every `ℚ`-subspace of `$\mathbb{Q}^2$` stable under `PadicLanglands.ratQuarterTurnEquiv` is
either `$\bot$` or `$\top$`. -/
theorem eq_bot_or_eq_top_of_ratQuarterTurn_stable {W : Submodule ℚ (Fin 2 → ℚ)}
    (hW : ∀ v ∈ W, ratQuarterTurnEquiv v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hwW : ratQuarterTurnEquiv v ∈ W := hW v hvW
    have hdet : v 0 * v 0 + v 1 * v 1 ≠ 0 := fun hsum ↦ hv0 <| by
      have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      ext i; fin_cases i <;> simp [h0, h1]
    refine eq_top_iff.mpr fun u _ ↦ ?_
    let d := v 0 * v 0 + v 1 * v 1
    let a := (u 0 * v 0 + u 1 * v 1) / d
    let b := (u 1 * v 0 - u 0 * v 1) / d
    have hu : u = a • v + b • ratQuarterTurnEquiv v := by
      ext i; fin_cases i
      · change u 0 = a * v 0 + b * (-v 1)
        rw [← mul_div_cancel_right₀ (u 0) hdet]; dsimp only [a, b, d]; ring
      · change u 1 = a * v 1 + b * v 0
        rw [← mul_div_cancel_right₀ (u 1) hdet]; dsimp only [a, b, d]; ring
    rw [hu]
    exact W.add_mem (W.smul_mem a hvW) (W.smul_mem b hwW)

/-- Explicit irreducible (supercuspidal) rank-two `$(\varphi, N, \Gamma)$`-module on
`$\mathbb{Q}^2$` with Frobenius given by `PadicLanglands.ratQuarterTurnEquiv`, `$N = 0$`, and
trivial `$\Gamma$`-representation. -/
@[simps]
def irreducibleRotPhiNGaloisModule (Γ : Type*) [Monoid Γ] :
    PhiNGaloisModule ℚ Γ (Fin 2 → ℚ) where
  phi := ratQuarterTurnEquiv
  monodromy := 0
  galoisRep := 1

/-- Definitional unfolding of `PadicLanglands.irreducibleRotPhiNGaloisModule`. -/
lemma irreducibleRotPhiNGaloisModule_def (Γ : Type*) [Monoid Γ] :
    irreducibleRotPhiNGaloisModule Γ =
      { phi := ratQuarterTurnEquiv, monodromy := 0, galoisRep := 1 } := rfl

/-- `PadicLanglands.irreducibleRotPhiNGaloisModule` is a rank-two `$(\varphi, N, \Gamma)$`-module
over `ℚ` at scale `$q = 2$`. -/
theorem isRankTwoAtScale_irreducibleRotPhiNGaloisModule (Γ : Type*) [Monoid Γ] :
    (irreducibleRotPhiNGaloisModule Γ).IsRankTwoAtScale (2 : ℚ) :=
  ⟨inferInstance, by simp, by norm_num, fun _ ↦ by simp, fun _ ↦ by simp,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- `PadicLanglands.irreducibleRotPhiNGaloisModule` is irreducible. -/
theorem isIrreducible_irreducibleRotPhiNGaloisModule (Γ : Type*) [Monoid Γ] :
    (irreducibleRotPhiNGaloisModule Γ).IsIrreducible :=
  ⟨inferInstance, fun _ hW ↦ eq_bot_or_eq_top_of_ratQuarterTurn_stable hW.1⟩

/-- Group representation `$g \mapsto \varphi_{\mathrm{rot}}^{\mathrm{toAdd}(g)}$` of
`Multiplicative ℤ` on `$\mathbb{Q}^2$` generated by `PadicLanglands.ratQuarterTurnEquiv`. -/
def ratQuarterTurnRep : Representation ℚ (Multiplicative ℤ) (Fin 2 → ℚ) where
  toFun g := (ratQuarterTurnEquiv ^ g.toAdd).toLinearMap
  map_one' := by ext v i; rfl
  map_mul' g h := by
    apply LinearMap.ext; intro v
    change (ratQuarterTurnEquiv ^ (g.toAdd + h.toAdd)) v =
      (ratQuarterTurnEquiv ^ g.toAdd) ((ratQuarterTurnEquiv ^ h.toAdd) v)
    rw [zpow_add]
    rfl

/-- Definitional unfolding of `PadicLanglands.ratQuarterTurnRep`. -/
lemma ratQuarterTurnRep_def :
    ratQuarterTurnRep =
      { toFun := fun g ↦ (ratQuarterTurnEquiv ^ g.toAdd).toLinearMap
        map_one' := by ext v i; rfl
        map_mul' := fun g h ↦ by
          apply LinearMap.ext; intro v
          change (ratQuarterTurnEquiv ^ (g.toAdd + h.toAdd)) v =
            (ratQuarterTurnEquiv ^ g.toAdd) ((ratQuarterTurnEquiv ^ h.toAdd) v)
          rw [zpow_add]
          rfl } := rfl

/-- Action of `PadicLanglands.ratQuarterTurnRep` on a vector `v`. -/
@[simp, grind =] lemma ratQuarterTurnRep_apply (g : Multiplicative ℤ) (v : Fin 2 → ℚ) :
    ratQuarterTurnRep g v = (ratQuarterTurnEquiv ^ g.toAdd) v := rfl

/-- The two-dimensional `ℚ`-linear representation `PadicLanglands.ratQuarterTurnRep` of
`Multiplicative ℤ` is irreducible (`Representation.IsIrreducible`). -/
theorem isIrreducible_ratQuarterTurnRep : ratQuarterTurnRep.IsIrreducible :=
  { toNontrivial := ⟨⊥, ⊤, fun h ↦ bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩
    eq_bot_or_eq_top := fun W ↦ by
      have hstab : ∀ v ∈ W.toSubmodule, ratQuarterTurnEquiv v ∈ W.toSubmodule := fun v hv ↦ by
        simpa using W.apply_mem_toSubmodule (Multiplicative.ofAdd (1 : ℤ)) hv
      rcases eq_bot_or_eq_top_of_ratQuarterTurn_stable hstab with hbot | htop
      · exact Or.inl (Subrepresentation.toSubmodule_injective hbot)
      · exact Or.inr (Subrepresentation.toSubmodule_injective htop) }

end ExplicitModels

end PhiNModules


end PadicLanglands
