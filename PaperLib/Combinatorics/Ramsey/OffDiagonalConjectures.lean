module

public import PaperLib.Combinatorics.Ramsey.BooleanEmbedding
public import PaperLib.Combinatorics.Ramsey.PosetGluing
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Open Conjectures on Off-Diagonal Poset Ramsey Numbers

This module formulates the open asymptotic conjectures of Axenovich–Winter and Lu–Thompson on
off-diagonal Boolean-lattice poset Ramsey numbers `Order.posetRamsey₂ P (Finset (Fin n))` under
standard Lean axioms:

1. **Sublinear excess conjecture (`Order.PosetRamseySublinearConjecture`)**: for every fixed
   finite partial order `P` and every `ε > 0`, `R(P, B_n) ≤ (1 + ε) n` eventually as `n → ∞`,
   together with its universe-polymorphic formulation `Order.PosetRamseySublinearConjectureUniv.{u}`
   and universe-invariance equivalence `Order.posetRamseySublinearConjecture_iff_univ.{u}`.
2. **Super-modest poset conjecture (`Order.PosetRamseySuperModestConjecture`)**: there exists a
   fixed finite partial order `P` whose off-diagonal Ramsey excess beats every constant multiple of
   `n / log₂ n` eventually as `n → ∞`, together with its universe-polymorphic formulation
   `Order.PosetRamseySuperModestConjectureUniv.{u}` and universe-invariance equivalence
   `Order.posetRamseySuperModestConjecture_iff_univ.{u}`.
3. **Boolean-cube formulation (`Order.PosetRamseyBoolCubeConjecture`)**: the specialization of both
   assertions to Boolean cubes `Finset (Fin m)`, its positive-dimension equivalence
   `Order.posetRamseyBoolCubeConjecture_iff_pos` (`1 ≤ m`), the unconditional base-case
   verification `Order.posetRamseySublinearConjecture_finset_fin_one` (`m = 1`), and the full
   equivalence
   `Order.posetRamseySublinearConjecture_and_superModestConjecture_iff_boolCubeConjecture` via
   Boolean 2-dimension embeddings (`Order.hasPosetPattern_booleanDim`).

## Main declarations

- `Order.PosetRamseySublinearConjecture`, `Order.posetRamseySublinearConjecture_def`,
  `Order.posetRamseySublinearConjecture_iff`, `Order.PosetRamseySublinearConjectureUniv`,
  `Order.posetRamseySublinearConjectureUniv_def`, `Order.posetRamseySublinearConjectureUniv_iff`,
  `Order.posetRamseySublinearConjecture_iff_univ`.
- `Order.PosetRamseySuperModestConjecture`, `Order.posetRamseySuperModestConjecture_def`,
  `Order.posetRamseySuperModestConjecture_iff`, `Order.PosetRamseySuperModestConjectureUniv`,
  `Order.posetRamseySuperModestConjectureUniv_def`,
  `Order.posetRamseySuperModestConjectureUniv_iff`,
  `Order.posetRamseySuperModestConjecture_iff_univ`.
- `Order.PosetRamseyBoolCubeConjecture`, `Order.posetRamseyBoolCubeConjecture_def`,
  `Order.posetRamseyBoolCubeConjecture_iff`, `Order.posetRamseyBoolCubeConjecture_iff_pos`.
- `Order.posetRamseySublinearConjecture_finset_fin_one`,
  `Order.posetRamseySublinearConjecture_iff_boolCube`,
  `Order.posetRamseySuperModestConjecture_iff_boolCube`,
  `Order.posetRamseySublinearConjecture_and_superModestConjecture_iff_boolCubeConjecture`.
-/

public section

namespace Order

section ConjectureDefs

/-- **Sublinear excess conjecture** (Axenovich–Winter): for every fixed finite partial order `P`
and every `ε > 0`, `posetRamsey₂ P (Finset (Fin n)) ≤ (1 + ε) * n` eventually as `n → ∞`. -/
@[expose] def PosetRamseySublinearConjecture : Prop :=
  ∀ (P : Type) [PartialOrder P] [Finite P] (ε : ℝ), 0 < ε →
    ∀ᶠ n : ℕ in Filter.atTop,
      (posetRamsey₂ P (Finset (Fin n)) : ℝ) ≤ (1 + ε) * (n : ℝ)

/-- Definitional equality for `Order.PosetRamseySublinearConjecture`. -/
lemma posetRamseySublinearConjecture_def :
    PosetRamseySublinearConjecture =
      (∀ (P : Type) [PartialOrder P] [Finite P] (ε : ℝ), 0 < ε →
        ∀ᶠ n : ℕ in Filter.atTop,
          (posetRamsey₂ P (Finset (Fin n)) : ℝ) ≤ (1 + ε) * (n : ℝ)) := rfl

/-- Characterization of `Order.PosetRamseySublinearConjecture`. -/
lemma posetRamseySublinearConjecture_iff :
    PosetRamseySublinearConjecture ↔
      ∀ (P : Type) [PartialOrder P] [Finite P] (ε : ℝ), 0 < ε →
        ∀ᶠ n : ℕ in Filter.atTop,
          (posetRamsey₂ P (Finset (Fin n)) : ℝ) ≤ (1 + ε) * (n : ℝ) := Iff.rfl

/-- Universe-polymorphic formulation of `Order.PosetRamseySublinearConjecture` quantifying over all
finite partial orders `P : Type u`. -/
@[expose] def PosetRamseySublinearConjectureUniv.{u} : Prop :=
  ∀ (P : Type u) [PartialOrder P] [Finite P] (ε : ℝ), 0 < ε →
    ∀ᶠ n : ℕ in Filter.atTop,
      (posetRamsey₂ P (Finset (Fin n)) : ℝ) ≤ (1 + ε) * (n : ℝ)

/-- Definitional equality for `Order.PosetRamseySublinearConjectureUniv`. -/
lemma posetRamseySublinearConjectureUniv_def.{u} :
    PosetRamseySublinearConjectureUniv.{u} =
      (∀ (P : Type u) [PartialOrder P] [Finite P] (ε : ℝ), 0 < ε →
        ∀ᶠ n : ℕ in Filter.atTop,
          (posetRamsey₂ P (Finset (Fin n)) : ℝ) ≤ (1 + ε) * (n : ℝ)) := rfl

/-- Characterization of `Order.PosetRamseySublinearConjectureUniv`. -/
lemma posetRamseySublinearConjectureUniv_iff.{u} :
    PosetRamseySublinearConjectureUniv.{u} ↔
      ∀ (P : Type u) [PartialOrder P] [Finite P] (ε : ℝ), 0 < ε →
        ∀ᶠ n : ℕ in Filter.atTop,
          (posetRamsey₂ P (Finset (Fin n)) : ℝ) ≤ (1 + ε) * (n : ℝ) := Iff.rfl

/-- **Super-modest poset conjecture** (Axenovich–Winter): there exists a fixed finite partial order
`P` such that for every `C : ℝ`,
`n + C * (n / Real.logb 2 n) ≤ posetRamsey₂ P (Finset (Fin n))` eventually as `n → ∞`. -/
@[expose] def PosetRamseySuperModestConjecture : Prop :=
  ∃ (P : Type) (_ : PartialOrder P) (_ : Finite P), ∀ C : ℝ,
    ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) + C * ((n : ℝ) / Real.logb 2 n) ≤ (posetRamsey₂ P (Finset (Fin n)) : ℝ)

/-- Definitional equality for `Order.PosetRamseySuperModestConjecture`. -/
lemma posetRamseySuperModestConjecture_def :
    PosetRamseySuperModestConjecture =
      (∃ (P : Type) (_ : PartialOrder P) (_ : Finite P), ∀ C : ℝ,
        ∀ᶠ n : ℕ in Filter.atTop,
          (n : ℝ) + C * ((n : ℝ) / Real.logb 2 n) ≤
            (posetRamsey₂ P (Finset (Fin n)) : ℝ)) := rfl

/-- Characterization of `Order.PosetRamseySuperModestConjecture`. -/
lemma posetRamseySuperModestConjecture_iff :
    PosetRamseySuperModestConjecture ↔
      ∃ (P : Type) (_ : PartialOrder P) (_ : Finite P), ∀ C : ℝ,
        ∀ᶠ n : ℕ in Filter.atTop,
          (n : ℝ) + C * ((n : ℝ) / Real.logb 2 n) ≤
            (posetRamsey₂ P (Finset (Fin n)) : ℝ) := Iff.rfl

/-- Universe-polymorphic formulation of `Order.PosetRamseySuperModestConjecture` over `Type u`. -/
@[expose] def PosetRamseySuperModestConjectureUniv.{u} : Prop :=
  ∃ (P : Type u) (_ : PartialOrder P) (_ : Finite P), ∀ C : ℝ,
    ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) + C * ((n : ℝ) / Real.logb 2 n) ≤ (posetRamsey₂ P (Finset (Fin n)) : ℝ)

/-- Definitional equality for `Order.PosetRamseySuperModestConjectureUniv`. -/
lemma posetRamseySuperModestConjectureUniv_def.{u} :
    PosetRamseySuperModestConjectureUniv.{u} =
      (∃ (P : Type u) (_ : PartialOrder P) (_ : Finite P), ∀ C : ℝ,
        ∀ᶠ n : ℕ in Filter.atTop,
          (n : ℝ) + C * ((n : ℝ) / Real.logb 2 n) ≤
            (posetRamsey₂ P (Finset (Fin n)) : ℝ)) := rfl

/-- Characterization of `Order.PosetRamseySuperModestConjectureUniv`. -/
lemma posetRamseySuperModestConjectureUniv_iff.{u} :
    PosetRamseySuperModestConjectureUniv.{u} ↔
      ∃ (P : Type u) (_ : PartialOrder P) (_ : Finite P), ∀ C : ℝ,
        ∀ᶠ n : ℕ in Filter.atTop,
          (n : ℝ) + C * ((n : ℝ) / Real.logb 2 n) ≤
            (posetRamsey₂ P (Finset (Fin n)) : ℝ) := Iff.rfl

/-- **Boolean-cube off-diagonal Ramsey conjecture** (Axenovich–Winter / Lu–Thompson): for every
`m : ℕ` and `ε > 0`, `posetRamsey₂ (Finset (Fin m)) (Finset (Fin n)) ≤ (1 + ε) * n` eventually,
and there exists `m : ℕ` such that for every `C : ℝ`,
`n + C * (n / Real.logb 2 n) ≤ posetRamsey₂ (Finset (Fin m)) (Finset (Fin n))` eventually. -/
@[expose] def PosetRamseyBoolCubeConjecture : Prop :=
  (∀ (m : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ n : ℕ in Filter.atTop,
      (posetRamsey₂ (Finset (Fin m)) (Finset (Fin n)) : ℝ) ≤ (1 + ε) * (n : ℝ)) ∧
  (∃ m : ℕ, ∀ C : ℝ,
    ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) + C * ((n : ℝ) / Real.logb 2 n) ≤
        (posetRamsey₂ (Finset (Fin m)) (Finset (Fin n)) : ℝ))

/-- Definitional equality for `Order.PosetRamseyBoolCubeConjecture`. -/
lemma posetRamseyBoolCubeConjecture_def :
    PosetRamseyBoolCubeConjecture =
      ((∀ (m : ℕ) (ε : ℝ), 0 < ε →
        ∀ᶠ n : ℕ in Filter.atTop,
          (posetRamsey₂ (Finset (Fin m)) (Finset (Fin n)) : ℝ) ≤ (1 + ε) * (n : ℝ)) ∧
      (∃ m : ℕ, ∀ C : ℝ,
        ∀ᶠ n : ℕ in Filter.atTop,
          (n : ℝ) + C * ((n : ℝ) / Real.logb 2 n) ≤
            (posetRamsey₂ (Finset (Fin m)) (Finset (Fin n)) : ℝ))) := rfl

/-- Characterization of `Order.PosetRamseyBoolCubeConjecture`. -/
lemma posetRamseyBoolCubeConjecture_iff :
    PosetRamseyBoolCubeConjecture ↔
      (∀ (m : ℕ) (ε : ℝ), 0 < ε →
        ∀ᶠ n : ℕ in Filter.atTop,
          (posetRamsey₂ (Finset (Fin m)) (Finset (Fin n)) : ℝ) ≤ (1 + ε) * (n : ℝ)) ∧
      (∃ m : ℕ, ∀ C : ℝ,
        ∀ᶠ n : ℕ in Filter.atTop,
          (n : ℝ) + C * ((n : ℝ) / Real.logb 2 n) ≤
            (posetRamsey₂ (Finset (Fin m)) (Finset (Fin n)) : ℝ)) := Iff.rfl

end ConjectureDefs

section UniverseInvarianceAndEquivalence

private lemma exists_typeZero_orderIso.{u} (P : Type u) [PartialOrder P] [Finite P] :
    ∃ (P₀ : Type) (_ : PartialOrder P₀) (_ : Finite P₀), Nonempty (P ≃o P₀) := by
  have := Fintype.ofFinite P
  let e : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  let instPO : PartialOrder (Fin (Fintype.card P)) := PartialOrder.lift e.symm e.symm.injective
  refine ⟨Fin (Fintype.card P), instPO, inferInstance, ⟨{
    toEquiv := e
    map_rel_iff' := @fun x y ↦ by
      change @LE.le (Fin (Fintype.card P)) instPO.toLE (e x) (e y) ↔ x ≤ y
      change e.symm (e x) ≤ e.symm (e y) ↔ x ≤ y
      simp }⟩⟩

private lemma exists_typeUniv_orderIso.{u} (P₀ : Type) [PartialOrder P₀] [Finite P₀] :
    ∃ (P : Type u) (_ : PartialOrder P) (_ : Finite P), Nonempty (P₀ ≃o P) := by
  let instPO : PartialOrder (ULift.{u} P₀) := PartialOrder.lift ULift.down ULift.down_injective
  have instFin : Finite (ULift.{u} P₀) := Finite.of_equiv P₀ Equiv.ulift.symm
  refine ⟨ULift.{u} P₀, instPO, instFin, ⟨{
    toEquiv := Equiv.ulift.symm
    map_rel_iff' := @fun x y ↦ by
      change @LE.le (ULift.{u} P₀) instPO.toLE (Equiv.ulift.symm x) (Equiv.ulift.symm y) ↔ x ≤ y
      rfl }⟩⟩

/-- Universe invariance of `Order.PosetRamseySublinearConjecture` across arbitrary universes
`Type u`. -/
theorem posetRamseySublinearConjecture_iff_univ.{u} :
    PosetRamseySublinearConjecture ↔ PosetRamseySublinearConjectureUniv.{u} := by
  constructor
  · intro h P _ _ ε hε
    obtain ⟨P₀, instPO₀, instFin₀, ⟨e⟩⟩ := exists_typeZero_orderIso.{u} P
    refine (@h P₀ instPO₀ instFin₀ ε hε).mono fun n hn ↦ ?_
    rwa [posetRamsey₂_congr e (OrderIso.refl _)]
  · intro h P₀ _ _ ε hε
    obtain ⟨P, instPO, instFin, ⟨e⟩⟩ := exists_typeUniv_orderIso.{u} P₀
    refine (@h P instPO instFin ε hε).mono fun n hn ↦ ?_
    rwa [posetRamsey₂_congr e (OrderIso.refl _)]

/-- Universe invariance of `Order.PosetRamseySuperModestConjecture` across arbitrary universes
`Type u`. -/
theorem posetRamseySuperModestConjecture_iff_univ.{u} :
    PosetRamseySuperModestConjecture ↔ PosetRamseySuperModestConjectureUniv.{u} := by
  constructor
  · rintro ⟨P₀, instPO₀, instFin₀, hP₀⟩
    obtain ⟨P, instPO, instFin, ⟨e⟩⟩ := exists_typeUniv_orderIso.{u} P₀
    refine ⟨P, instPO, instFin, fun C ↦ (hP₀ C).mono fun n hn ↦ ?_⟩
    rwa [posetRamsey₂_congr e.symm (OrderIso.refl _)]
  · rintro ⟨P, instPO, instFin, hP⟩
    obtain ⟨P₀, instPO₀, instFin₀, ⟨e⟩⟩ := exists_typeZero_orderIso.{u} P
    refine ⟨P₀, instPO₀, instFin₀, fun C ↦ (hP C).mono fun n hn ↦ ?_⟩
    rwa [posetRamsey₂_congr e.symm (OrderIso.refl _)]

/-- Positive-dimension equivalence for `Order.PosetRamseyBoolCubeConjecture`: restricting the
parameter `m` in both clauses to `1 ≤ m` yields an equivalent statement. -/
theorem posetRamseyBoolCubeConjecture_iff_pos :
    PosetRamseyBoolCubeConjecture ↔
      (∀ (m : ℕ), 1 ≤ m → ∀ (ε : ℝ), 0 < ε →
        ∀ᶠ n : ℕ in Filter.atTop,
          (posetRamsey₂ (Finset (Fin m)) (Finset (Fin n)) : ℝ) ≤ (1 + ε) * (n : ℝ)) ∧
      (∃ m : ℕ, 1 ≤ m ∧ ∀ C : ℝ,
        ∀ᶠ n : ℕ in Filter.atTop,
          (n : ℝ) + C * ((n : ℝ) / Real.logb 2 n) ≤
            (posetRamsey₂ (Finset (Fin m)) (Finset (Fin n)) : ℝ)) := by
  have hmono01 : ∀ n : ℕ,
      (posetRamsey₂ (Finset (Fin 0)) (Finset (Fin n)) : ℝ) ≤
        (posetRamsey₂ (Finset (Fin 1)) (Finset (Fin n)) : ℝ) := fun n ↦
    Nat.cast_le.mpr (posetRamsey₂_le_of_orderEmbedding
      (finsetFinCastLE (Nat.zero_le 1)) (OrderIso.refl _).toOrderEmbedding)
  constructor
  · rintro ⟨hsub, m, hsup⟩
    refine ⟨fun m _ ε hε ↦ hsub m ε hε, ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨1, le_rfl, fun C ↦ (hsup C).mono fun n hn ↦ hn.trans (hmono01 n)⟩
    · exact ⟨m, hm, hsup⟩
  · rintro ⟨hsub, m, -, hsup⟩
    refine ⟨fun m ε hε ↦ ?_, m, hsup⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact (hsub 1 le_rfl ε hε).mono fun n hn ↦ (hmono01 n).trans hn
    · exact hsub m hm ε hε

/-- Unconditional verification of the sublinear excess bound for the $1$-dimensional Boolean cube
`Finset (Fin 1)`: for every `ε > 0`, eventually `posetRamsey₂ (Finset (Fin 1)) B_n ≤ (1 + ε) n`. -/
theorem posetRamseySublinearConjecture_finset_fin_one {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (posetRamsey₂ (Finset (Fin 1)) (Finset (Fin n)) : ℝ) ≤ (1 + ε) * (n : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  filter_upwards [Filter.eventually_ge_atTop (N + 1)] with n hn
  rw [posetRamsey₂_finset_fin_one_finset_fin n]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hinv : (1 : ℝ) / (n : ℝ) ≤ ε := by
    calc (1 : ℝ) / (n : ℝ) ≤ (1 : ℝ) / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le hN_pos (by exact_mod_cast hn)
      _ ≤ ε := hN.le
  have hmul : (1 : ℝ) ≤ ε * (n : ℝ) := (div_le_iff₀ hn_pos).mp hinv
  push_cast
  linarith

/-- Boolean-cube reduction for `Order.PosetRamseySublinearConjecture`: the sublinear excess bound
holds for all finite partial orders if and only if it holds for all Boolean cubes
`Finset (Fin m)`. -/
theorem posetRamseySublinearConjecture_iff_boolCube :
    PosetRamseySublinearConjecture ↔
      ∀ (m : ℕ) (ε : ℝ), 0 < ε →
        ∀ᶠ n : ℕ in Filter.atTop,
          (posetRamsey₂ (Finset (Fin m)) (Finset (Fin n)) : ℝ) ≤ (1 + ε) * (n : ℝ) := by
  constructor
  · intro hsub m ε hε
    exact hsub (Finset (Fin m)) ε hε
  · intro hsub P instPO instFin ε hε
    obtain ⟨f⟩ := hasPosetPattern_iff_nonempty_orderEmbedding.mp (hasPosetPattern_booleanDim P)
    exact (hsub (booleanDim P) ε hε).mono fun n hn ↦
      (Nat.cast_le.mpr
        (posetRamsey₂_le_of_orderEmbedding f (OrderIso.refl _).toOrderEmbedding)).trans hn

/-- Boolean-cube reduction for `Order.PosetRamseySuperModestConjecture`: a super-modest finite
partial order exists if and only if some Boolean cube `Finset (Fin m)` is super-modest. -/
theorem posetRamseySuperModestConjecture_iff_boolCube :
    PosetRamseySuperModestConjecture ↔
      ∃ m : ℕ, ∀ C : ℝ,
        ∀ᶠ n : ℕ in Filter.atTop,
          (n : ℝ) + C * ((n : ℝ) / Real.logb 2 n) ≤
            (posetRamsey₂ (Finset (Fin m)) (Finset (Fin n)) : ℝ) := by
  constructor
  · rintro ⟨P, instPO, instFin, hsup⟩
    obtain ⟨f⟩ := hasPosetPattern_iff_nonempty_orderEmbedding.mp (hasPosetPattern_booleanDim P)
    refine ⟨booleanDim P, fun C ↦ (hsup C).mono fun n hn ↦ ?_⟩
    have hmono :
        (posetRamsey₂ P (Finset (Fin n)) : ℝ) ≤
          (posetRamsey₂ (Finset (Fin (booleanDim P))) (Finset (Fin n)) : ℝ) :=
      Nat.cast_le.mpr
        (posetRamsey₂_le_of_orderEmbedding f (OrderIso.refl _).toOrderEmbedding)
    exact hn.trans hmono
  · rintro ⟨m, hsup⟩
    exact ⟨Finset (Fin m), inferInstance, inferInstance, hsup⟩

/-- Equivalence of the general-poset conjectures (`Order.PosetRamseySublinearConjecture` and
`Order.PosetRamseySuperModestConjecture`) with their Boolean-cube specialization
(`Order.PosetRamseyBoolCubeConjecture`), proved by embedding every finite partial order into
`Finset (Fin (booleanDim P))` via `Order.hasPosetPattern_booleanDim`. -/
theorem posetRamseySublinearConjecture_and_superModestConjecture_iff_boolCubeConjecture :
    (PosetRamseySublinearConjecture ∧ PosetRamseySuperModestConjecture) ↔
      PosetRamseyBoolCubeConjecture :=
  and_congr posetRamseySublinearConjecture_iff_boolCube
    posetRamseySuperModestConjecture_iff_boolCube

end UniverseInvarianceAndEquivalence

end Order
