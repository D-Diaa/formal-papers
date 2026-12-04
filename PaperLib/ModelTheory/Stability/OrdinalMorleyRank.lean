module

public import PaperLib.ModelTheory.Classification.Forking
public import PaperLib.ModelTheory.Saturation.KappaSaturatedExtension
public import PaperLib.ModelTheory.Stability.MorleyRank
public import Mathlib.ModelTheory.Definability
public import Mathlib.SetTheory.Ordinal.Arithmetic

import Mathlib.Data.Set.Finite.Range

/-!
# Transfinite Ordinal Morley Rank and Degree on Boolean Algebras and Saturated Models

This module develops transfinite ordinal-valued Morley rank and degree on arbitrary Boolean
algebras, transfers ordinal Morley rank to definable sets and complete types in first-order
structures, and proves invariance across elementary embeddings and type equality in
$\kappa$-saturated models without language-cardinality assumptions.

## Main declarations

- `BooleanAlgebra.OrdMorleyRankGe`, `BooleanAlgebra.HasOrdMorleyRank`,
  `BooleanAlgebra.HasOrdMorleyDegree`: transfinite ordinal Morley rank lower bounds, exact ordinal
  Morley rank, and finite Morley degree on arbitrary Boolean algebras, bridged to finite ranks via
  `BooleanAlgebra.ordMorleyRankGe_natCast_iff`, `BooleanAlgebra.hasOrdMorleyRank_natCast_iff`, and
  `BooleanAlgebra.hasOrdMorleyDegree_natCast_iff`.
- `OrderIso.ordMorleyRankGe_iff`, `OrderIso.hasOrdMorleyRank_iff`,
  `OrderIso.hasOrdMorleyDegree_iff`: order-isomorphism invariance of ordinal Morley rank and degree.
- `BooleanAlgebra.ordMorleyRankGe_sup_iff`, `BooleanAlgebra.ordMorleyRankGe_finset_sup_iff`,
  `BooleanAlgebra.HasOrdMorleyRank.unique`,
  `BooleanAlgebra.hasOrdMorleyRank_iff_existsUnique_hasOrdMorleyDegree`,
  `BooleanAlgebra.HasOrdMorleyRank.exists_le_hasOrdMorleyRank`: ultrametric join law, uniqueness of
  rank and degree, and downward rank witness extraction.
- `FirstOrder.Language.Formula.toDefinableSet`,
  `FirstOrder.Language.Formula.OrdMorleyRankGeIn`,
  `FirstOrder.Language.Formula.HasOrdMorleyRankIn`,
  `FirstOrder.Language.Formula.HasOrdMorleyDegreeIn`,
  `FirstOrder.Language.Theory.CompleteType.OrdMorleyRankGeIn`: model-theoretic ordinal Morley rank
  on `L[[M]]`-formulas and complete types over parameter subsets `A ⊆ M`.
- `FirstOrder.Language.IsTypeSaturated.of_isLambdaSaturated`,
  `FirstOrder.Language.isLambdaSaturated_iff_isTypeSaturated`,
  `FirstOrder.Language.IsTypeSaturated.exists_elemEquiv_extend_finite`,
  `FirstOrder.Language.IsTypeSaturated.realize_finite_over`,
  `FirstOrder.Language.Formula.OrdMorleyRankGeIn.mono_elementary_saturated`,
  `FirstOrder.Language.Formula.ordMorleyRankGeIn_congr_elementary_saturated`,
  `FirstOrder.Language.Formula.ordMorleyRankGeIn_instParam_iff_of_sameTupleTypeOver`: equivalence
  of $\lambda$-saturation and type saturation, finite tuple realization over parameter sets, and
  invariance of ordinal Morley rank across $\kappa$-saturated elementary embeddings and type
  equality without language-cardinality bounds.
-/

@[expose] public section

universe uB uO u v u₁ u₂ u₃ w w'

open Function

/-! ### 1. Ordinal Morley Rank and Degree on Boolean Algebras -/

namespace BooleanAlgebra

section Definitions

variable {B : Type uB} [BooleanAlgebra B]

/-- Recursive ordinal Morley rank lower bound `OrdMorleyRankGe γ x`: `γ = 0` means `x ≠ ⊥`,
`γ + 1` means arbitrarily many pairwise disjoint elements `≤ x` have rank `≥ γ`, and at a limit
ordinal `l`, `OrdMorleyRankGe β x` holds for every `β < l`. -/
def OrdMorleyRankGe (γ : Ordinal.{uO}) (x : B) : Prop :=
  Ordinal.limitRecOn (motive := fun _ ↦ B → Prop) γ
    (fun y ↦ y ≠ ⊥)
    (fun _ P y ↦ ∀ m : ℕ, ∃ z : Fin m → B,
      Pairwise (Disjoint on z) ∧ ∀ i : Fin m, z i ≤ y ∧ P (z i))
    (fun l _ F y ↦ ∀ β (hβ : β < l), F β hβ y)
    x

/-- Definitional unfolding of `BooleanAlgebra.OrdMorleyRankGe` at `0`. -/
lemma ordMorleyRankGe_zero_def (x : B) :
    OrdMorleyRankGe (0 : Ordinal.{uO}) x = (x ≠ ⊥) := by
  rw [OrdMorleyRankGe, Ordinal.limitRecOn_zero]

/-- Characterization of `BooleanAlgebra.OrdMorleyRankGe` at `0`. -/
@[simp, grind =]
theorem ordMorleyRankGe_zero_iff {x : B} :
    OrdMorleyRankGe (0 : Ordinal.{uO}) x ↔ x ≠ ⊥ := by
  rw [ordMorleyRankGe_zero_def]

/-- Characterization of `BooleanAlgebra.OrdMorleyRankGe` at successor ordinals `γ + 1`. -/
theorem ordMorleyRankGe_succ_iff {γ : Ordinal.{uO}} {x : B} :
    OrdMorleyRankGe (γ + 1) x ↔
      ∀ m : ℕ, ∃ y : Fin m → B,
        Pairwise (Disjoint on y) ∧ ∀ i : Fin m, y i ≤ x ∧ OrdMorleyRankGe γ (y i) := by
  rw [OrdMorleyRankGe, Ordinal.limitRecOn_add_one]
  rfl

/-- Characterization of `BooleanAlgebra.OrdMorleyRankGe` at limit ordinals. -/
theorem ordMorleyRankGe_limit_iff {γ : Ordinal.{uO}} (hγ : Order.IsSuccLimit γ) {x : B} :
    OrdMorleyRankGe γ x ↔ ∀ β < γ, OrdMorleyRankGe β x := by
  rw [OrdMorleyRankGe, Ordinal.limitRecOn_limit _ _ _ _ hγ]
  rfl

/-- Compatibility of `BooleanAlgebra.OrdMorleyRankGe` with natural-number casts and finite
`BooleanAlgebra.MorleyRankGe`. -/
theorem ordMorleyRankGe_natCast_iff {n : ℕ} {x : B} :
    OrdMorleyRankGe (n : Ordinal.{uO}) x ↔ MorleyRankGe n x := by
  induction n generalizing x with
  | zero => simp [ordMorleyRankGe_zero_iff, morleyRankGe_zero_iff]
  | succ n ih =>
    rw [Nat.cast_add_one, ordMorleyRankGe_succ_iff, morleyRankGe_succ_iff]
    simp only [ih]

/-- Exact ordinal Morley rank: `HasOrdMorleyRank x γ` means `OrdMorleyRankGe γ x` and
`¬ OrdMorleyRankGe (γ + 1) x`. -/
def HasOrdMorleyRank (x : B) (γ : Ordinal.{uO}) : Prop :=
  OrdMorleyRankGe γ x ∧ ¬ OrdMorleyRankGe (γ + 1) x

/-- Definitional unfolding of `BooleanAlgebra.HasOrdMorleyRank`. -/
lemma hasOrdMorleyRank_def (x : B) (γ : Ordinal.{uO}) :
    HasOrdMorleyRank x γ = (OrdMorleyRankGe γ x ∧ ¬ OrdMorleyRankGe (γ + 1) x) := rfl

/-- Characterization of `BooleanAlgebra.HasOrdMorleyRank`. -/
@[grind =]
theorem hasOrdMorleyRank_iff {x : B} {γ : Ordinal.{uO}} :
    HasOrdMorleyRank x γ ↔ OrdMorleyRankGe γ x ∧ ¬ OrdMorleyRankGe (γ + 1) x := Iff.rfl

/-- Extracting the lower bound from `BooleanAlgebra.HasOrdMorleyRank`. -/
theorem HasOrdMorleyRank.ordMorleyRankGe {x : B} {γ : Ordinal.{uO}} (hx : HasOrdMorleyRank x γ) :
    OrdMorleyRankGe γ x := hx.1

/-- Extracting the negated successor bound from `BooleanAlgebra.HasOrdMorleyRank`. -/
theorem HasOrdMorleyRank.not_ordMorleyRankGe_succ {x : B} {γ : Ordinal.{uO}}
    (hx : HasOrdMorleyRank x γ) : ¬ OrdMorleyRankGe (γ + 1) x := hx.2

/-- Compatibility of `BooleanAlgebra.HasOrdMorleyRank` with finite `HasMorleyRank`. -/
theorem hasOrdMorleyRank_natCast_iff {x : B} {n : ℕ} :
    HasOrdMorleyRank x (n : Ordinal.{uO}) ↔ HasMorleyRank x n := by
  rw [hasOrdMorleyRank_iff, hasMorleyRank_iff, ordMorleyRankGe_natCast_iff,
    ← Nat.cast_add_one, ordMorleyRankGe_natCast_iff]

/-- Exact ordinal Morley rank and finite degree: `HasOrdMorleyDegree x γ d` means `1 ≤ d`, `x`
bounds `d` pairwise disjoint elements of rank `≥ γ`, and `x` bounds no `d + 1` such elements. -/
def HasOrdMorleyDegree (x : B) (γ : Ordinal.{uO}) (d : ℕ) : Prop :=
  1 ≤ d ∧
    (∃ y : Fin d → B, Pairwise (Disjoint on y) ∧ ∀ i : Fin d, y i ≤ x ∧ OrdMorleyRankGe γ (y i)) ∧
    ¬ ∃ z : Fin (d + 1) → B,
      Pairwise (Disjoint on z) ∧ ∀ i : Fin (d + 1), z i ≤ x ∧ OrdMorleyRankGe γ (z i)

/-- Definitional unfolding of `BooleanAlgebra.HasOrdMorleyDegree`. -/
lemma hasOrdMorleyDegree_def (x : B) (γ : Ordinal.{uO}) (d : ℕ) :
    HasOrdMorleyDegree x γ d =
      (1 ≤ d ∧
        (∃ y : Fin d → B, Pairwise (Disjoint on y) ∧
          ∀ i : Fin d, y i ≤ x ∧ OrdMorleyRankGe γ (y i)) ∧
        ¬ ∃ z : Fin (d + 1) → B,
          Pairwise (Disjoint on z) ∧ ∀ i : Fin (d + 1), z i ≤ x ∧ OrdMorleyRankGe γ (z i)) := rfl

/-- Characterization of `BooleanAlgebra.HasOrdMorleyDegree`. -/
theorem hasOrdMorleyDegree_iff {x : B} {γ : Ordinal.{uO}} {d : ℕ} :
    HasOrdMorleyDegree x γ d ↔
      1 ≤ d ∧
        (∃ y : Fin d → B, Pairwise (Disjoint on y) ∧
          ∀ i : Fin d, y i ≤ x ∧ OrdMorleyRankGe γ (y i)) ∧
        ¬ ∃ z : Fin (d + 1) → B,
          Pairwise (Disjoint on z) ∧ ∀ i : Fin (d + 1), z i ≤ x ∧ OrdMorleyRankGe γ (z i) :=
  Iff.rfl

/-- Positive degree from `BooleanAlgebra.HasOrdMorleyDegree`. -/
theorem HasOrdMorleyDegree.one_le {x : B} {γ : Ordinal.{uO}} {d : ℕ}
    (hx : HasOrdMorleyDegree x γ d) : 1 ≤ d := hx.1

/-- Disjoint tuple witness from `BooleanAlgebra.HasOrdMorleyDegree`. -/
theorem HasOrdMorleyDegree.exists_disjoint_tuple {x : B} {γ : Ordinal.{uO}} {d : ℕ}
    (hx : HasOrdMorleyDegree x γ d) :
    ∃ y : Fin d → B, Pairwise (Disjoint on y) ∧ ∀ i : Fin d, y i ≤ x ∧ OrdMorleyRankGe γ (y i) :=
  hx.2.1

/-- Maximality from `BooleanAlgebra.HasOrdMorleyDegree`. -/
theorem HasOrdMorleyDegree.not_exists_disjoint_tuple_succ {x : B} {γ : Ordinal.{uO}} {d : ℕ}
    (hx : HasOrdMorleyDegree x γ d) :
    ¬ ∃ z : Fin (d + 1) → B,
      Pairwise (Disjoint on z) ∧ ∀ i : Fin (d + 1), z i ≤ x ∧ OrdMorleyRankGe γ (z i) :=
  hx.2.2

/-- No element has ordinal Morley degree `0`. -/
@[simp]
theorem not_hasOrdMorleyDegree_zero (x : B) (γ : Ordinal.{uO}) : ¬ HasOrdMorleyDegree x γ 0 :=
  fun h ↦ by have := h.one_le; omega

/-- Compatibility of `BooleanAlgebra.HasOrdMorleyDegree` with `BooleanAlgebra.HasMorleyDegree`. -/
theorem hasOrdMorleyDegree_natCast_iff {x : B} {n d : ℕ} :
    HasOrdMorleyDegree x (n : Ordinal.{uO}) d ↔ HasMorleyDegree x n d := by
  rw [hasOrdMorleyDegree_iff, hasMorleyDegree_iff]
  simp only [ordMorleyRankGe_natCast_iff]

end Definitions

section StructuralLaws

variable {B : Type uB} [BooleanAlgebra B]

/-- Monotonicity of `BooleanAlgebra.OrdMorleyRankGe` in the Boolean element. -/
@[gcongr]
theorem OrdMorleyRankGe.mono {γ : Ordinal.{uO}} {x y : B} (hxy : x ≤ y)
    (hx : OrdMorleyRankGe γ x) : OrdMorleyRankGe γ y := by
  induction γ using Ordinal.limitRecOn generalizing x y with
  | zero =>
    exact ordMorleyRankGe_zero_iff.mpr
      (ne_bot_of_le_ne_bot (ordMorleyRankGe_zero_iff.mp hx) hxy)
  | add_one γ _ =>
    rw [ordMorleyRankGe_succ_iff] at hx ⊢
    intro m
    obtain ⟨z, hdisj, hz⟩ := hx m
    exact ⟨z, hdisj, fun i ↦ ⟨(hz i).1.trans hxy, (hz i).2⟩⟩
  | limit γ hγ ih =>
    rw [ordMorleyRankGe_limit_iff hγ] at hx ⊢
    intro β hβ
    exact ih β hβ hxy (hx β hβ)

/-- Step-down from `γ + 1` to `γ` for `BooleanAlgebra.OrdMorleyRankGe`. -/
theorem OrdMorleyRankGe.of_succ {γ : Ordinal.{uO}} {x : B}
    (hx : OrdMorleyRankGe (γ + 1) x) : OrdMorleyRankGe γ x := by
  obtain ⟨y, _, hy⟩ := ordMorleyRankGe_succ_iff.mp hx 1
  exact (hy 0).2.mono (hy 0).1

/-- Anti-monotonicity of `BooleanAlgebra.OrdMorleyRankGe` in the ordinal parameter. -/
@[gcongr]
theorem OrdMorleyRankGe.anti_left {α β : Ordinal.{uO}} {x : B} (hαβ : α ≤ β)
    (hx : OrdMorleyRankGe β x) : OrdMorleyRankGe α x := by
  induction β using Ordinal.limitRecOn generalizing α x with
  | zero =>
    rw [nonpos_iff_eq_zero.mp hαβ]
    exact hx
  | add_one β ih =>
    rcases lt_or_eq_of_le hαβ with hlt | rfl
    · exact ih (Order.lt_add_one_iff.mp hlt) hx.of_succ
    · exact hx
  | limit β hβ _ =>
    rcases lt_or_eq_of_le hαβ with hlt | rfl
    · exact (ordMorleyRankGe_limit_iff hβ).mp hx α hlt
    · exact hx

/-- Any element with `OrdMorleyRankGe γ x` is non-bottom. -/
theorem OrdMorleyRankGe.ne_bot {γ : Ordinal.{uO}} {x : B} (hx : OrdMorleyRankGe γ x) :
    x ≠ ⊥ :=
  ordMorleyRankGe_zero_iff.mp (hx.anti_left zero_le)

/-- Bottom never satisfies `OrdMorleyRankGe γ ⊥`. -/
@[simp]
theorem not_ordMorleyRankGe_bot (γ : Ordinal.{uO}) : ¬ OrdMorleyRankGe γ (⊥ : B) :=
  fun h ↦ h.ne_bot rfl

/-- Bottom never has an exact ordinal Morley rank. -/
@[simp]
theorem not_hasOrdMorleyRank_bot (γ : Ordinal.{uO}) : ¬ HasOrdMorleyRank (⊥ : B) γ :=
  fun h ↦ not_ordMorleyRankGe_bot γ h.ordMorleyRankGe

/-- Bottom never has an exact ordinal Morley degree. -/
@[simp]
theorem not_hasOrdMorleyDegree_bot (γ : Ordinal.{uO}) (d : ℕ) :
    ¬ HasOrdMorleyDegree (⊥ : B) γ d := by
  intro h
  obtain ⟨y, _, hy⟩ := h.exists_disjoint_tuple
  have hi := hy ⟨0, h.one_le⟩
  exact not_ordMorleyRankGe_bot γ ((hi.2).mono hi.1)

/-- Any element with an exact ordinal Morley rank is non-bottom. -/
theorem HasOrdMorleyRank.ne_bot {x : B} {γ : Ordinal.{uO}} (hx : HasOrdMorleyRank x γ) :
    x ≠ ⊥ :=
  hx.ordMorleyRankGe.ne_bot

private theorem ordMorleyRankGe_succ_sup_left {γ : Ordinal.{uO}} {x y : B}
    (ih : ∀ {a b : B}, OrdMorleyRankGe γ (a ⊔ b) → OrdMorleyRankGe γ a ∨ OrdMorleyRankGe γ b)
    (hxy : OrdMorleyRankGe (γ + 1) (x ⊔ y)) :
    OrdMorleyRankGe (γ + 1) x ∨ OrdMorleyRankGe (γ + 1) y := by
  by_contra hnot
  rw [not_or, ordMorleyRankGe_succ_iff, ordMorleyRankGe_succ_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨⟨mx, hmx⟩, ⟨my, hmy⟩⟩
  obtain ⟨z, hdisj, hz⟩ := ordMorleyRankGe_succ_iff.mp hxy (mx + my)
  have hsplit : ∀ i : Fin (mx + my),
      OrdMorleyRankGe γ (z i ⊓ x) ∨ OrdMorleyRankGe γ (z i ⊓ y) := fun i ↦ by
    have hzi_eq : z i = (z i ⊓ x) ⊔ (z i ⊓ y) := by
      rw [← inf_sup_left, inf_eq_left.mpr (hz i).1]
    exact ih (hzi_eq ▸ (hz i).2)
  classical
  let sx : Finset (Fin (mx + my)) := Finset.univ.filter fun i ↦ OrdMorleyRankGe γ (z i ⊓ x)
  let sy : Finset (Fin (mx + my)) := Finset.univ.filter fun i ↦ OrdMorleyRankGe γ (z i ⊓ y)
  have huniv : Finset.univ ⊆ sx ∪ sy := fun i _ ↦ by
    rcases hsplit i with hx' | hy'
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx'⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hy'⟩)
  have hsum : mx + my ≤ sx.card + sy.card := by
    calc
      mx + my = (Finset.univ : Finset (Fin (mx + my))).card := (Fintype.card_fin _).symm
      _ ≤ (sx ∪ sy).card := Finset.card_le_card huniv
      _ ≤ sx.card + sy.card := Finset.card_union_le sx sy
  have hbranch : mx ≤ sx.card ∨ my ≤ sy.card := by omega
  rcases hbranch with hle | hle
  · let ex : Fin mx → sx := fun j ↦ sx.equivFin.symm (Fin.castLE hle j)
    have hex : Function.Injective ex :=
      sx.equivFin.symm.injective.comp (Fin.castLE_injective hle)
    obtain ⟨i, hi⟩ := hmx (fun j ↦ z (ex j).1 ⊓ x) fun j₁ j₂ hj ↦ by
      have hne : (ex j₁).1 ≠ (ex j₂).1 := fun h ↦ hj (hex (Subtype.ext h))
      exact ((hdisj hne).mono_left inf_le_left).mono_right inf_le_left
    exact hi inf_le_right (Finset.mem_filter.mp (ex i).2).2
  · let ey : Fin my → sy := fun j ↦ sy.equivFin.symm (Fin.castLE hle j)
    have hey : Function.Injective ey :=
      sy.equivFin.symm.injective.comp (Fin.castLE_injective hle)
    obtain ⟨i, hi⟩ := hmy (fun j ↦ z (ey j).1 ⊓ y) fun j₁ j₂ hj ↦ by
      have hne : (ey j₁).1 ≠ (ey j₂).1 := fun h ↦ hj (hey (Subtype.ext h))
      exact ((hdisj hne).mono_left inf_le_left).mono_right inf_le_left
    exact hi inf_le_right (Finset.mem_filter.mp (ey i).2).2

/-- **Ultrametric Join Law**: `OrdMorleyRankGe γ (x ⊔ y)` holds if and only if
`OrdMorleyRankGe γ x ∨ OrdMorleyRankGe γ y`. -/
@[simp, grind =]
theorem ordMorleyRankGe_sup_iff {γ : Ordinal.{uO}} {x y : B} :
    OrdMorleyRankGe γ (x ⊔ y) ↔ OrdMorleyRankGe γ x ∨ OrdMorleyRankGe γ y := by
  refine ⟨fun hxy ↦ ?_, fun h ↦ h.elim (fun hx ↦ hx.mono le_sup_left)
    (fun hy ↦ hy.mono le_sup_right)⟩
  induction γ using Ordinal.limitRecOn generalizing x y with
  | zero =>
    simp only [ordMorleyRankGe_zero_iff] at hxy ⊢
    by_contra hnot
    push Not at hnot
    exact hxy (by simp [hnot.1, hnot.2])
  | add_one γ ih => exact ordMorleyRankGe_succ_sup_left (fun h ↦ ih h) hxy
  | limit γ hγ ih =>
    simp only [ordMorleyRankGe_limit_iff hγ] at hxy ⊢
    by_contra hnot
    rw [not_or] at hnot
    push Not at hnot
    rcases hnot with ⟨⟨β₁, hβ₁, hx₁⟩, ⟨β₂, hβ₂, hy₂⟩⟩
    rcases ih (max β₁ β₂) (max_lt hβ₁ hβ₂) (hxy (max β₁ β₂) (max_lt hβ₁ hβ₂)) with hx | hy
    · exact hx₁ (hx.anti_left (le_max_left β₁ β₂))
    · exact hy₂ (hy.anti_left (le_max_right β₁ β₂))

/-- Finite-supremum ultrametric join law for `BooleanAlgebra.OrdMorleyRankGe`. -/
theorem ordMorleyRankGe_finset_sup_iff {ι : Type*} {s : Finset ι} {f : ι → B}
    {γ : Ordinal.{uO}} :
    OrdMorleyRankGe γ (s.sup f) ↔ ∃ i ∈ s, OrdMorleyRankGe γ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih => simp [Finset.sup_insert, ordMorleyRankGe_sup_iff, ih]

/-- Uniqueness of exact ordinal Morley rank. -/
theorem HasOrdMorleyRank.unique {x : B} {γ₁ γ₂ : Ordinal.{uO}}
    (h₁ : HasOrdMorleyRank x γ₁) (h₂ : HasOrdMorleyRank x γ₂) : γ₁ = γ₂ := by
  rcases lt_trichotomy γ₁ γ₂ with hlt | rfl | hgt
  · exact absurd (h₂.ordMorleyRankGe.anti_left (Order.succ_le_of_lt hlt))
      h₁.not_ordMorleyRankGe_succ
  · rfl
  · exact absurd (h₁.ordMorleyRankGe.anti_left (Order.succ_le_of_lt hgt))
      h₂.not_ordMorleyRankGe_succ

/-- Join rank law when one summand has rank `γ` and the other has rank `< γ + 1`. -/
theorem HasOrdMorleyRank.sup_of_not_ordMorleyRankGe_succ {x y : B} {γ : Ordinal.{uO}}
    (hx : HasOrdMorleyRank x γ) (hy : ¬ OrdMorleyRankGe (γ + 1) y) :
    HasOrdMorleyRank (x ⊔ y) γ :=
  ⟨hx.ordMorleyRankGe.mono le_sup_left,
    fun h ↦ (ordMorleyRankGe_sup_iff.mp h).elim hx.not_ordMorleyRankGe_succ hy⟩

/-- Ultrametric join law for exact ordinal Morley rank: `RM(x ⊔ y) = max(RM(x), RM(y))`. -/
theorem HasOrdMorleyRank.sup_max {x y : B} {γ₁ γ₂ : Ordinal.{uO}}
    (hx : HasOrdMorleyRank x γ₁) (hy : HasOrdMorleyRank y γ₂) :
    HasOrdMorleyRank (x ⊔ y) (max γ₁ γ₂) := by
  rcases le_total γ₁ γ₂ with hle | hle
  · rw [max_eq_right hle]
    have hnot : ¬ OrdMorleyRankGe (γ₂ + 1) x := fun h ↦
      hx.not_ordMorleyRankGe_succ (h.anti_left (Order.succ_le_succ hle))
    exact ⟨hy.ordMorleyRankGe.mono le_sup_right,
      fun h ↦ (ordMorleyRankGe_sup_iff.mp h).elim hnot hy.not_ordMorleyRankGe_succ⟩
  · rw [max_eq_left hle]
    have hnot : ¬ OrdMorleyRankGe (γ₁ + 1) y := fun h ↦
      hy.not_ordMorleyRankGe_succ (h.anti_left (Order.succ_le_succ hle))
    exact hx.sup_of_not_ordMorleyRankGe_succ hnot

/-- Self-join preserves exact ordinal Morley rank. -/
theorem HasOrdMorleyRank.sup_self {x : B} {γ : Ordinal.{uO}} (hx : HasOrdMorleyRank x γ) :
    HasOrdMorleyRank (x ⊔ x) γ := by
  simpa using hx.sup_max hx

/-- Every element with ordinal Morley degree `(γ, d)` has exact ordinal Morley rank `γ`. -/
theorem HasOrdMorleyDegree.hasOrdMorleyRank {x : B} {γ : Ordinal.{uO}} {d : ℕ}
    (hx : HasOrdMorleyDegree x γ d) : HasOrdMorleyRank x γ := by
  refine ⟨?_, fun hsucc ↦ hx.not_exists_disjoint_tuple_succ (ordMorleyRankGe_succ_iff.mp hsucc _)⟩
  obtain ⟨y, _, hy⟩ := hx.exists_disjoint_tuple
  exact (hy ⟨0, hx.one_le⟩).2.mono (hy ⟨0, hx.one_le⟩).1

/-- Uniqueness of finite ordinal Morley degree at a given ordinal rank `γ`. -/
theorem HasOrdMorleyDegree.unique {x : B} {γ : Ordinal.{uO}} {d₁ d₂ : ℕ}
    (h₁ : HasOrdMorleyDegree x γ d₁) (h₂ : HasOrdMorleyDegree x γ d₂) : d₁ = d₂ := by
  rcases Nat.lt_trichotomy d₁ d₂ with hlt | rfl | hgt
  · obtain ⟨y, hdisj, hy⟩ := h₂.exists_disjoint_tuple
    let z : Fin (d₁ + 1) → B := fun i ↦ y (Fin.castLE hlt i)
    have hz_disj : Pairwise (Disjoint on z) := fun i j hij ↦
      hdisj (fun heq ↦ hij (Fin.castLE_injective hlt heq))
    exact absurd ⟨z, hz_disj, fun i ↦ hy _⟩ h₁.not_exists_disjoint_tuple_succ
  · rfl
  · obtain ⟨y, hdisj, hy⟩ := h₁.exists_disjoint_tuple
    let z : Fin (d₂ + 1) → B := fun i ↦ y (Fin.castLE hgt i)
    have hz_disj : Pairwise (Disjoint on z) := fun i j hij ↦
      hdisj (fun heq ↦ hij (Fin.castLE_injective hgt heq))
    exact absurd ⟨z, hz_disj, fun i ↦ hy _⟩ h₂.not_exists_disjoint_tuple_succ

/-- Simultaneous uniqueness of ordinal Morley rank and finite degree. -/
theorem HasOrdMorleyDegree.unique_pair {x : B} {γ₁ γ₂ : Ordinal.{uO}} {d₁ d₂ : ℕ}
    (h₁ : HasOrdMorleyDegree x γ₁ d₁) (h₂ : HasOrdMorleyDegree x γ₂ d₂) :
    γ₁ = γ₂ ∧ d₁ = d₂ := by
  have hγ : γ₁ = γ₂ := h₁.hasOrdMorleyRank.unique h₂.hasOrdMorleyRank
  subst hγ
  exact ⟨rfl, h₁.unique h₂⟩

/-- Every element with exact ordinal Morley rank `γ` has a finite ordinal Morley degree `d ≥ 1`. -/
theorem HasOrdMorleyRank.exists_hasOrdMorleyDegree {x : B} {γ : Ordinal.{uO}}
    (hx : HasOrdMorleyRank x γ) : ∃ d : ℕ, HasOrdMorleyDegree x γ d := by
  classical
  have hfail : ∃ m : ℕ, ¬ ∃ y : Fin m → B,
      Pairwise (Disjoint on y) ∧ ∀ i : Fin m, y i ≤ x ∧ OrdMorleyRankGe γ (y i) := by
    by_contra hall
    push Not at hall
    exact hx.not_ordMorleyRankGe_succ (ordMorleyRankGe_succ_iff.mpr hall)
  let m₀ := Nat.find hfail
  have hm₀_spec : ¬ ∃ y : Fin m₀ → B,
      Pairwise (Disjoint on y) ∧ ∀ i : Fin m₀, y i ≤ x ∧ OrdMorleyRankGe γ (y i) :=
    Nat.find_spec hfail
  have hm₀_ge2 : 2 ≤ m₀ := by
    by_contra hlt
    refine hm₀_spec ⟨fun _ ↦ x, fun i j hij ↦ ?_, fun _ ↦ ⟨le_rfl, hx.ordMorleyRankGe⟩⟩
    exact absurd (Fin.ext (by omega)) hij
  refine ⟨m₀ - 1, by omega, ?_, ?_⟩
  · have hlt : m₀ - 1 < m₀ := by omega
    by_contra hno
    exact Nat.find_min hfail hlt hno
  · rwa [Nat.sub_add_cancel (by omega)]

/-- An element has exact ordinal Morley rank `γ` if and only if it has a unique finite ordinal
Morley degree at rank `γ`. -/
theorem hasOrdMorleyRank_iff_existsUnique_hasOrdMorleyDegree {x : B} {γ : Ordinal.{uO}} :
    HasOrdMorleyRank x γ ↔ ∃! d : ℕ, HasOrdMorleyDegree x γ d :=
  ⟨fun hx ↦ let ⟨d, hd⟩ := hx.exists_hasOrdMorleyDegree; ⟨d, hd, fun _ hd' ↦ hd'.unique hd⟩,
   fun ⟨_, hd, _⟩ ↦ hd.hasOrdMorleyRank⟩

/-- **Downward Rank Witness Extraction**: if `α < γ` and `x` has exact ordinal Morley rank `γ`,
then there exists `z ≤ x` with exact ordinal Morley rank `α`. -/
theorem HasOrdMorleyRank.exists_le_hasOrdMorleyRank {x : B} {α γ : Ordinal.{uO}}
    (hα : α < γ) (hx : HasOrdMorleyRank x γ) : ∃ z ≤ x, HasOrdMorleyRank z α := by
  by_contra hno
  push Not at hno
  have hstep : ∀ z ≤ x, OrdMorleyRankGe α z → OrdMorleyRankGe (α + 1) z := by
    intro z hzx hz
    by_contra hnot
    exact hno z hzx ⟨hz, hnot⟩
  have hclimb : ∀ δ : Ordinal.{uO}, ∀ z ≤ x,
      OrdMorleyRankGe α z → OrdMorleyRankGe (α + δ) z := by
    intro δ
    induction δ using Ordinal.limitRecOn with
    | zero =>
      intro z _ hz
      simpa using hz
    | add_one δ ih =>
      intro z hzx hz
      rw [← add_assoc, ordMorleyRankGe_succ_iff]
      intro m
      obtain ⟨w, hdisj, hw⟩ := ordMorleyRankGe_succ_iff.mp (hstep z hzx hz) m
      exact ⟨w, hdisj, fun i ↦ ⟨(hw i).1, ih (w i) ((hw i).1.trans hzx) (hw i).2⟩⟩
    | limit δ hδ ih =>
      intro z hzx hz
      rw [ordMorleyRankGe_limit_iff (Ordinal.isSuccLimit_add α hδ)]
      intro β hβ
      obtain ⟨ε, hε, hβε⟩ := (Ordinal.lt_add_iff_of_isSuccLimit hδ).mp hβ
      exact (ih ε hε z hzx hz).anti_left hβε.le
  have hxα : OrdMorleyRankGe α x := hx.ordMorleyRankGe.anti_left hα.le
  exact hx.not_ordMorleyRankGe_succ
    ((hclimb (γ + 1) x le_rfl hxα).anti_left (le_add_self))

end StructuralLaws

end BooleanAlgebra

namespace OrderIso

variable {B₁ : Type uB} {B₂ : Type u₁} [BooleanAlgebra B₁] [BooleanAlgebra B₂]

private lemma map_disjoint_tuple (e : B₁ ≃o B₂) {m : ℕ} {y : Fin m → B₁}
    (hdisj : Pairwise (Disjoint on y)) : Pairwise (Disjoint on (e ∘ y)) :=
  fun _ _ hij _ hb₁ hb₂ ↦
    e.symm.map_rel_iff.mp ((hdisj hij (e.symm_apply_le.mpr hb₁)
      (e.symm_apply_le.mpr hb₂)).trans e.symm.map_bot.symm.le)

private lemma ordMorleyRankGe_map (e : B₁ ≃o B₂) {γ : Ordinal.{uO}} {x : B₁}
    (hx : BooleanAlgebra.OrdMorleyRankGe γ x) : BooleanAlgebra.OrdMorleyRankGe γ (e x) := by
  induction γ using Ordinal.limitRecOn generalizing x with
  | zero =>
    rw [BooleanAlgebra.ordMorleyRankGe_zero_iff] at hx ⊢
    intro h
    apply hx
    exact e.injective (h.trans e.map_bot.symm)
  | add_one γ ih =>
    rw [BooleanAlgebra.ordMorleyRankGe_succ_iff] at hx ⊢
    intro m
    obtain ⟨y, hdisj, hy⟩ := hx m
    exact ⟨e ∘ y, map_disjoint_tuple e hdisj,
      fun i ↦ ⟨e.map_rel_iff.mpr (hy i).1, ih (hy i).2⟩⟩
  | limit γ hγ ih =>
    rw [BooleanAlgebra.ordMorleyRankGe_limit_iff hγ] at hx ⊢
    exact fun β hβ ↦ ih β hβ (hx β hβ)

/-- Order-isomorphism invariance of `BooleanAlgebra.OrdMorleyRankGe`. -/
@[simp]
theorem ordMorleyRankGe_iff (e : B₁ ≃o B₂) {γ : Ordinal.{uO}} {x : B₁} :
    BooleanAlgebra.OrdMorleyRankGe γ (e x) ↔ BooleanAlgebra.OrdMorleyRankGe γ x :=
  ⟨fun h ↦ e.symm_apply_apply x ▸ ordMorleyRankGe_map e.symm h, ordMorleyRankGe_map e⟩

/-- Order-isomorphism invariance of `BooleanAlgebra.HasOrdMorleyRank`. -/
@[simp]
theorem hasOrdMorleyRank_iff (e : B₁ ≃o B₂) {x : B₁} {γ : Ordinal.{uO}} :
    BooleanAlgebra.HasOrdMorleyRank (e x) γ ↔ BooleanAlgebra.HasOrdMorleyRank x γ := by
  simp [BooleanAlgebra.hasOrdMorleyRank_iff]

private lemma map_tuple_ordMorleyRankGe {A₁ : Type*} {A₂ : Type*}
    [BooleanAlgebra A₁] [BooleanAlgebra A₂] (f : A₁ ≃o A₂) (a : A₁) {γ : Ordinal.{uO}}
    (k : ℕ) :
    (∃ y : Fin k → A₁, Pairwise (Disjoint on y) ∧
      ∀ i, y i ≤ a ∧ BooleanAlgebra.OrdMorleyRankGe γ (y i)) →
    (∃ z : Fin k → A₂, Pairwise (Disjoint on z) ∧
      ∀ i, z i ≤ f a ∧ BooleanAlgebra.OrdMorleyRankGe γ (z i)) := by
  rintro ⟨y, hdisj, hy⟩
  exact ⟨f ∘ y, map_disjoint_tuple f hdisj,
    fun i ↦ ⟨f.monotone (hy i).1, (ordMorleyRankGe_iff f).mpr (hy i).2⟩⟩

/-- Order-isomorphism invariance of `BooleanAlgebra.HasOrdMorleyDegree`. -/
@[simp]
theorem hasOrdMorleyDegree_iff (e : B₁ ≃o B₂) {x : B₁} {γ : Ordinal.{uO}} {d : ℕ} :
    BooleanAlgebra.HasOrdMorleyDegree (e x) γ d ↔ BooleanAlgebra.HasOrdMorleyDegree x γ d := by
  rw [BooleanAlgebra.hasOrdMorleyDegree_iff, BooleanAlgebra.hasOrdMorleyDegree_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ (not_congr ?_)
  · refine ⟨fun h ↦ ?_, map_tuple_ordMorleyRankGe e x d⟩
    simpa [e.symm_apply_apply] using map_tuple_ordMorleyRankGe e.symm (e x) d h
  · refine ⟨fun h ↦ ?_, map_tuple_ordMorleyRankGe e x (d + 1)⟩
    simpa [e.symm_apply_apply] using map_tuple_ordMorleyRankGe e.symm (e x) (d + 1) h

end OrderIso

/-! ### 2. Model-Theoretic Ordinal Morley Rank on Formulas and Complete Types -/

namespace FirstOrder.Language

open Cardinal FirstOrder

private lemma realize_lhomWithConstantsMap_formula {L : Language.{u, v}} {N : Type w'}
    [L.Structure N] {I : Type*} (g : I → N) {α : Type u₁}
    (φ : L[[I]].Formula α) (a : α → N) :
    ((L.lhomWithConstantsMap g).onFormula φ).Realize a ↔
      Formula.Realize (BoundedFormula.constantsVarsEquiv φ) (Sum.elim g a) := by
  let _ : (constantsOn I).Structure N := constantsOn.structure g
  let _ : (LHom.constantsOnMap g).IsExpansionOn N := constantsOnMap_isExpansionOn rfl
  let _ : (L.lhomWithConstantsMap g).IsExpansionOn N := LHom.sumMap_isExpansionOn _ _ N
  rw [LHom.realize_onFormula, Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
  rfl

private lemma nonempty_of_completeType {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {A : Set M} {α : Type u₁} (p : (L[[A]].completeTheory M).CompleteType α) : Nonempty M := by
  by_contra hempty
  have : IsEmpty M := not_nonempty_iff.mp hempty
  let σ₀ : L[[A]].Sentence := (⊥ : L[[A]].BoundedFormula Empty 1).all
  have hM : M ⊨ σ₀ := by
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all]
    intro x
    exact isEmptyElim x
  have hmem : (L[[A]].lhomWithConstants α).onSentence σ₀ ∈ p :=
    p.subset (Set.mem_image_of_mem _ (mem_completeTheory.mpr hM))
  obtain ⟨N⟩ := p.isMaximal.1
  let _ := (L[[A]].lhomWithConstants α).reduct N
  have hN : N ⊨ (L[[A]].lhomWithConstants α).onSentence σ₀ := N.is_model.realize_of_mem _ hmem
  rw [LHom.realize_onSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all] at hN
  exact hN (Classical.arbitrary N)

private lemma completeType_exists_realize_of_mem' {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {A : Set M} {α : Type u₁} (p : (L[[A]].completeTheory M).CompleteType α)
    {χ : L[[A]].Formula α} (hχ : Formula.equivSentence χ ∈ p) :
    ∃ a : α → M, χ.Realize a := by
  classical
  have : Nonempty M := nonempty_of_completeType p
  obtain ⟨N, aN, haN⟩ := (L[[A]].completeTheory M).exists_modelType_is_realized_in p
  have hN : χ.Realize aN := by
    rwa [← Theory.CompleteType.formula_mem_typeOf (T := L[[A]].completeTheory M), haN]
  have hexN : χ.exClosure.Realize N := (Formula.realize_exClosure χ).mpr
    ⟨fun x ↦ aN x.1, (BoundedFormula.realize_restrictFreeVar (f := id) aN fun _ ↦ rfl).mpr hN⟩
  obtain ⟨v, hv⟩ := (Formula.realize_exClosure χ).mp
    ((realize_iff_of_model_completeTheory M N χ.exClosure).mp hexN)
  let a : α → M := fun u ↦ if hu : u ∈ χ.freeVarFinset then v ⟨u, hu⟩ else Classical.arbitrary M
  exact ⟨a, (BoundedFormula.realize_restrictFreeVar (f := id) a
    fun ⟨u, hu⟩ ↦ by simp [a, hu]).mp hv⟩

namespace Formula

section DefinableSets

variable {L : Language.{u, v}} {α : Type u₁}

/-- The `M`-definable subset `L.DefinableSet (Set.univ : Set M) α` defined by `φ`. -/
def toDefinableSet (M : Type w) [L.Structure M] (φ : L[[M]].Formula α) :
    L.DefinableSet (Set.univ : Set M) α :=
  let g : M → (Set.univ : Set M) := fun m ↦ ⟨m, Set.mem_univ m⟩
  let _ : (LHom.constantsOnMap g).IsExpansionOn M := constantsOnMap_isExpansionOn rfl
  let _ : (L.lhomWithConstantsMap g).IsExpansionOn M := LHom.sumMap_isExpansionOn _ _ M
  ⟨Set.ofPred φ.Realize,
    ⟨(L.lhomWithConstantsMap g).onFormula φ, by ext a; simp⟩⟩

/-- Definitional unfolding of `Formula.toDefinableSet`. -/
lemma toDefinableSet_def (M : Type w) [L.Structure M] (φ : L[[M]].Formula α) :
    (φ.toDefinableSet M : Set (α → M)) = Set.ofPred φ.Realize := rfl

variable {M : Type w} [L.Structure M]

/-- Underlying set of `Formula.toDefinableSet`. -/
@[simp, grind =]
theorem coe_toDefinableSet (φ : L[[M]].Formula α) :
    (φ.toDefinableSet M : Set (α → M)) = Set.ofPred φ.Realize := rfl

/-- Membership characterization for `Formula.toDefinableSet`. -/
@[simp, grind =]
theorem mem_toDefinableSet_iff (φ : L[[M]].Formula α) (a : α → M) :
    a ∈ φ.toDefinableSet M ↔ φ.Realize a := Iff.rfl

/-- Order relation characterization on `Formula.toDefinableSet`. -/
theorem toDefinableSet_le_iff {φ ψ : L[[M]].Formula α} :
    φ.toDefinableSet M ≤ ψ.toDefinableSet M ↔ ∀ a : α → M, φ.Realize a → ψ.Realize a :=
  Iff.rfl

/-- `Formula.toDefinableSet` maps `⊤` to `⊤`. -/
@[simp]
theorem toDefinableSet_top : (⊤ : L[[M]].Formula α).toDefinableSet M = ⊤ :=
  SetLike.ext fun _ ↦ by simp

/-- `Formula.toDefinableSet` maps `⊥` to `⊥`. -/
@[simp]
theorem toDefinableSet_bot : (⊥ : L[[M]].Formula α).toDefinableSet M = ⊥ :=
  SetLike.ext fun _ ↦ by simp

/-- `Formula.toDefinableSet` commutes with negation. -/
@[simp]
theorem toDefinableSet_not (φ : L[[M]].Formula α) :
    Formula.toDefinableSet M (∼φ) = (φ.toDefinableSet M)ᶜ :=
  SetLike.ext fun _ ↦ by simp

/-- `Formula.toDefinableSet` commutes with conjunction. -/
@[simp]
theorem toDefinableSet_inf (φ ψ : L[[M]].Formula α) :
    (φ ⊓ ψ).toDefinableSet M = φ.toDefinableSet M ⊓ ψ.toDefinableSet M :=
  SetLike.ext fun _ ↦ by simp

/-- `Formula.toDefinableSet` commutes with disjunction. -/
@[simp]
theorem toDefinableSet_sup (φ ψ : L[[M]].Formula α) :
    (φ ⊔ ψ).toDefinableSet M = φ.toDefinableSet M ⊔ ψ.toDefinableSet M :=
  SetLike.ext fun _ ↦ by simp

/-- `Formula.toDefinableSet` maps finite indexed disjunctions to `Finset.sup`. -/
theorem toDefinableSet_iSup {ι : Type*} [Finite ι] (f : ι → L[[M]].Formula α) :
    (Formula.iSup f).toDefinableSet M =
      let _ := Fintype.ofFinite ι
      Finset.univ.sup fun i ↦ (f i).toDefinableSet M := by
  let _ := Fintype.ofFinite ι
  refine SetLike.ext fun a ↦ ?_
  simp only [mem_toDefinableSet_iff, Formula.realize_iSup]
  have hmem : ∀ s : Finset ι,
      a ∈ s.sup (fun i ↦ (f i).toDefinableSet M) ↔ ∃ i ∈ s, (f i).Realize a := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s _ ih => simp [Finset.sup_insert, DefinableSet.mem_sup, ih]
  simpa using (hmem Finset.univ).symm

end DefinableSets

section FormulaMorleyRank

variable {L : Language.{u, v}} {α : Type u₁}

/-- Ordinal Morley rank lower bound `OrdMorleyRankGeIn M γ φ` of an `L[[M]]`-formula `φ` inside
`L.DefinableSet Set.univ α`. -/
def OrdMorleyRankGeIn (M : Type w) [L.Structure M] (γ : Ordinal.{uO})
    (φ : L[[M]].Formula α) : Prop :=
  BooleanAlgebra.OrdMorleyRankGe γ (φ.toDefinableSet M)

/-- Definitional unfolding of `Formula.OrdMorleyRankGeIn`. -/
lemma ordMorleyRankGeIn_def (M : Type w) [L.Structure M] (γ : Ordinal.{uO})
    (φ : L[[M]].Formula α) :
    φ.OrdMorleyRankGeIn M γ = BooleanAlgebra.OrdMorleyRankGe γ (φ.toDefinableSet M) := rfl

/-- Exact ordinal Morley rank of an `L[[M]]`-formula `φ` in `M`. -/
def HasOrdMorleyRankIn (M : Type w) [L.Structure M] (φ : L[[M]].Formula α)
    (γ : Ordinal.{uO}) : Prop :=
  BooleanAlgebra.HasOrdMorleyRank (φ.toDefinableSet M) γ

/-- Definitional unfolding of `Formula.HasOrdMorleyRankIn`. -/
lemma hasOrdMorleyRankIn_def (M : Type w) [L.Structure M] (φ : L[[M]].Formula α)
    (γ : Ordinal.{uO}) :
    φ.HasOrdMorleyRankIn M γ = BooleanAlgebra.HasOrdMorleyRank (φ.toDefinableSet M) γ := rfl

/-- Exact ordinal Morley rank and finite degree of an `L[[M]]`-formula `φ` in `M`. -/
def HasOrdMorleyDegreeIn (M : Type w) [L.Structure M] (φ : L[[M]].Formula α)
    (γ : Ordinal.{uO}) (d : ℕ) : Prop :=
  BooleanAlgebra.HasOrdMorleyDegree (φ.toDefinableSet M) γ d

/-- Definitional unfolding of `Formula.HasOrdMorleyDegreeIn`. -/
lemma hasOrdMorleyDegreeIn_def (M : Type w) [L.Structure M] (φ : L[[M]].Formula α)
    (γ : Ordinal.{uO}) (d : ℕ) :
    φ.HasOrdMorleyDegreeIn M γ d =
      BooleanAlgebra.HasOrdMorleyDegree (φ.toDefinableSet M) γ d := rfl

variable {M : Type w} [L.Structure M]

/-- Characterization of `Formula.OrdMorleyRankGeIn`. -/
@[grind =]
theorem ordMorleyRankGeIn_iff {γ : Ordinal.{uO}} {φ : L[[M]].Formula α} :
    φ.OrdMorleyRankGeIn M γ ↔ BooleanAlgebra.OrdMorleyRankGe γ (φ.toDefinableSet M) := Iff.rfl

/-- Characterization of `Formula.HasOrdMorleyRankIn`. -/
@[grind =]
theorem hasOrdMorleyRankIn_iff {φ : L[[M]].Formula α} {γ : Ordinal.{uO}} :
    φ.HasOrdMorleyRankIn M γ ↔ BooleanAlgebra.HasOrdMorleyRank (φ.toDefinableSet M) γ :=
  Iff.rfl

/-- Characterization of `Formula.HasOrdMorleyDegreeIn`. -/
@[grind =]
theorem hasOrdMorleyDegreeIn_iff {φ : L[[M]].Formula α} {γ : Ordinal.{uO}} {d : ℕ} :
    φ.HasOrdMorleyDegreeIn M γ d ↔
      BooleanAlgebra.HasOrdMorleyDegree (φ.toDefinableSet M) γ d := Iff.rfl

/-- Semantic implication preserves `Formula.OrdMorleyRankGeIn`. -/
theorem OrdMorleyRankGeIn.of_imp {γ : Ordinal.{uO}} {φ ψ : L[[M]].Formula α}
    (himp : ∀ a : α → M, φ.Realize a → ψ.Realize a) (hφ : φ.OrdMorleyRankGeIn M γ) :
    ψ.OrdMorleyRankGeIn M γ :=
  BooleanAlgebra.OrdMorleyRankGe.mono (toDefinableSet_le_iff.mpr himp) hφ

/-- Semantic equivalence preserves `Formula.OrdMorleyRankGeIn`. -/
theorem OrdMorleyRankGeIn.congr {γ : Ordinal.{uO}} {φ ψ : L[[M]].Formula α}
    (hiff : ∀ a : α → M, φ.Realize a ↔ ψ.Realize a) :
    φ.OrdMorleyRankGeIn M γ ↔ ψ.OrdMorleyRankGeIn M γ :=
  ⟨fun h ↦ h.of_imp fun a ha ↦ (hiff a).mp ha, fun h ↦ h.of_imp fun a ha ↦ (hiff a).mpr ha⟩

/-- Anti-monotonicity of `Formula.OrdMorleyRankGeIn` in the ordinal bound. -/
theorem OrdMorleyRankGeIn.anti_left {α₀ β₀ : Ordinal.{uO}} {φ : L[[M]].Formula α}
    (hαβ : α₀ ≤ β₀) (hφ : φ.OrdMorleyRankGeIn M β₀) : φ.OrdMorleyRankGeIn M α₀ :=
  BooleanAlgebra.OrdMorleyRankGe.anti_left hαβ hφ

/-- Step-down from `γ + 1` to `γ` for `Formula.OrdMorleyRankGeIn`. -/
theorem OrdMorleyRankGeIn.of_succ {γ : Ordinal.{uO}} {φ : L[[M]].Formula α}
    (hφ : φ.OrdMorleyRankGeIn M (γ + 1)) : φ.OrdMorleyRankGeIn M γ :=
  BooleanAlgebra.OrdMorleyRankGe.of_succ hφ

/-- At ordinal `0`, `Formula.OrdMorleyRankGeIn` holds iff `φ` is realized in `M`. -/
@[simp, grind =]
theorem ordMorleyRankGeIn_zero_iff {φ : L[[M]].Formula α} :
    φ.OrdMorleyRankGeIn M (0 : Ordinal.{uO}) ↔ ∃ a : α → M, φ.Realize a := by
  rw [ordMorleyRankGeIn_iff, BooleanAlgebra.ordMorleyRankGe_zero_iff, ne_eq, SetLike.ext_iff]
  simp

/-- Bottom never satisfies `Formula.OrdMorleyRankGeIn`. -/
@[simp]
theorem not_ordMorleyRankGeIn_bot (γ : Ordinal.{uO}) :
    ¬ (⊥ : L[[M]].Formula α).OrdMorleyRankGeIn M γ := by
  simp [ordMorleyRankGeIn_iff]

/-- Ultrametric join law for `Formula.OrdMorleyRankGeIn`. -/
@[simp, grind =]
theorem ordMorleyRankGeIn_sup_iff {γ : Ordinal.{uO}} {φ ψ : L[[M]].Formula α} :
    (φ ⊔ ψ).OrdMorleyRankGeIn M γ ↔ φ.OrdMorleyRankGeIn M γ ∨ ψ.OrdMorleyRankGeIn M γ := by
  simp [ordMorleyRankGeIn_iff]

/-- Finite indexed disjunction join law for `Formula.OrdMorleyRankGeIn`. -/
theorem ordMorleyRankGeIn_iSup_iff {ι : Type*} [Finite ι] {γ : Ordinal.{uO}}
    {f : ι → L[[M]].Formula α} :
    (Formula.iSup f).OrdMorleyRankGeIn M γ ↔ ∃ i : ι, (f i).OrdMorleyRankGeIn M γ := by
  let _ := Fintype.ofFinite ι
  rw [ordMorleyRankGeIn_iff, toDefinableSet_iSup]
  simp [BooleanAlgebra.ordMorleyRankGe_finset_sup_iff, ordMorleyRankGeIn_iff]

end FormulaMorleyRank

end Formula

namespace Theory.CompleteType

section CompleteTypeMorleyRank

variable {L : Language.{u, v}} {α : Type u₁}

/-- Ordinal Morley rank lower bound `OrdMorleyRankGeIn M A p γ` of a complete type
`p : (L[[A]].completeTheory M).CompleteType α`: every formula in `p` has ambient ordinal Morley
rank `≥ γ` in `M`. -/
def OrdMorleyRankGeIn (M : Type w) [L.Structure M] (A : Set M)
    (p : (L[[A]].completeTheory M).CompleteType α) (γ : Ordinal.{uO}) : Prop :=
  ∀ φ : L[[A]][[α]].Sentence, φ ∈ p →
    Formula.OrdMorleyRankGeIn M γ (Formula.equivSentence.symm φ).toAmbient

/-- Definitional unfolding of `Theory.CompleteType.OrdMorleyRankGeIn`. -/
lemma ordMorleyRankGeIn_def (M : Type w) [L.Structure M] (A : Set M)
    (p : (L[[A]].completeTheory M).CompleteType α) (γ : Ordinal.{uO}) :
    p.OrdMorleyRankGeIn M A γ =
      (∀ φ : L[[A]][[α]].Sentence, φ ∈ p →
        Formula.OrdMorleyRankGeIn M γ (Formula.equivSentence.symm φ).toAmbient) := rfl

variable {M : Type w} [L.Structure M]

/-- Characterization of `Theory.CompleteType.OrdMorleyRankGeIn`. -/
theorem ordMorleyRankGeIn_iff {A : Set M} {p : (L[[A]].completeTheory M).CompleteType α}
    {γ : Ordinal.{uO}} :
    p.OrdMorleyRankGeIn M A γ ↔
      ∀ φ : L[[A]][[α]].Sentence, φ ∈ p →
        Formula.OrdMorleyRankGeIn M γ (Formula.equivSentence.symm φ).toAmbient := Iff.rfl

/-- Formula-quantified characterization of `Theory.CompleteType.OrdMorleyRankGeIn`. -/
theorem ordMorleyRankGeIn_iff_forall_formula {A : Set M}
    {p : (L[[A]].completeTheory M).CompleteType α} {γ : Ordinal.{uO}} :
    p.OrdMorleyRankGeIn M A γ ↔
      ∀ ψ : L[[A]].Formula α, Formula.equivSentence ψ ∈ p →
        Formula.OrdMorleyRankGeIn M γ ψ.toAmbient := by
  refine ⟨fun h ψ hψ ↦ ?_, fun h φ hφ ↦ h _ (by simpa using hφ)⟩
  simpa using h (Formula.equivSentence ψ) hψ

/-- Anti-monotonicity of `Theory.CompleteType.OrdMorleyRankGeIn` in the ordinal bound. -/
theorem OrdMorleyRankGeIn.anti_left {A : Set M} {p : (L[[A]].completeTheory M).CompleteType α}
    {α₀ β₀ : Ordinal.{uO}} (hαβ : α₀ ≤ β₀) (hp : p.OrdMorleyRankGeIn M A β₀) :
    p.OrdMorleyRankGeIn M A α₀ :=
  fun φ hφ ↦ (hp φ hφ).anti_left hαβ

/-- Every complete type over `A ⊆ M` has ordinal Morley rank `≥ 0` in `M`. -/
theorem ordMorleyRankGeIn_zero {A : Set M} (p : (L[[A]].completeTheory M).CompleteType α) :
    p.OrdMorleyRankGeIn M A (0 : Ordinal.{uO}) := by
  rw [ordMorleyRankGeIn_iff_forall_formula]
  intro ψ hψ
  rw [Formula.ordMorleyRankGeIn_zero_iff]
  obtain ⟨a, ha⟩ := completeType_exists_realize_of_mem' p hψ
  exact ⟨a, (Formula.realize_toAmbient ψ).mpr ha⟩

/-- Witness extraction when `Theory.CompleteType.OrdMorleyRankGeIn` fails: some formula in `p`
fails to have ambient ordinal Morley rank `≥ γ` in `M`. -/
theorem exists_mem_completeType_not_ordMorleyRankGeIn {A : Set M}
    {p : (L[[A]].completeTheory M).CompleteType α} {γ : Ordinal.{uO}}
    (h : ¬ p.OrdMorleyRankGeIn M A γ) :
    ∃ ψ : L[[A]].Formula α, Formula.equivSentence ψ ∈ p ∧
      ¬ Formula.OrdMorleyRankGeIn M γ ψ.toAmbient := by
  rw [ordMorleyRankGeIn_iff_forall_formula] at h
  push Not at h
  exact h

end CompleteTypeMorleyRank

end Theory.CompleteType

/-! ### 3. Saturation Invariance and Type-Equality Transfer -/

section SaturationTransfer

variable {L : Language.{u, v}}

/-- Every $\lambda$-saturated structure (`IsLambdaSaturated`) is type-saturated
(`IsTypeSaturated`) at the same cardinal $\lambda$. -/
theorem IsTypeSaturated.of_isLambdaSaturated {M : Type w} [L.Structure M] {κ : Cardinal.{w}}
    (hsat : L.IsLambdaSaturated M κ) : L.IsTypeSaturated M κ := by
  intro A hA Φ hfin
  let p : Set (L.Formula (↥A ⊕ Unit)) := BoundedFormula.constantsVarsEquiv '' Φ
  have hp : L.IsFinitelySatisfiableOver (Subtype.val : ↥A → M) p := by
    intro s hs
    classical
    let Δ : Finset (L[[A]].Formula Unit) := s.image BoundedFormula.constantsVarsEquiv.symm
    have hΔ : (↑Δ : Set (L[[A]].Formula Unit)) ⊆ Φ := by
      intro χ hχ
      rcases Finset.mem_image.mp hχ with ⟨ξ, hξ, rfl⟩
      rcases hs hξ with ⟨χ', hχ', hEq⟩
      rwa [← hEq, _root_.Equiv.symm_apply_apply]
    obtain ⟨d, hd⟩ := hfin Δ hΔ
    refine ⟨fun _ ↦ d, fun ξ hξ ↦ ?_⟩
    have hmem : BoundedFormula.constantsVarsEquiv.symm ξ ∈ Δ :=
      Finset.mem_image_of_mem _ hξ
    have hreal := hd _ hmem
    rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv, ← Formula.Realize] at hreal
    simpa [Sum.elim_comp_inl] using hreal
  obtain ⟨c, hc⟩ := hsat.exists_realize_one_type_over_set hA p hp
  refine ⟨c, fun ψ hψ ↦ ?_⟩
  have hreal := hc (BoundedFormula.constantsVarsEquiv ψ) (Set.mem_image_of_mem _ hψ)
  rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv, ← Formula.Realize]
  exact hreal

/-- Equivalence between `IsLambdaSaturated` and `IsTypeSaturated`. -/
theorem isLambdaSaturated_iff_isTypeSaturated {M : Type w} [L.Structure M] {κ : Cardinal.{w}} :
    L.IsLambdaSaturated M κ ↔ L.IsTypeSaturated M κ := by
  refine ⟨IsTypeSaturated.of_isLambdaSaturated, fun hsat ↦ ?_⟩
  rw [isLambdaSaturated_iff_forall_isFinitelySatisfiableOver]
  intro I hI a p hp
  classical
  let A : Set M := Set.range a
  have hA : #A < κ := Cardinal.mk_range_le.trans_lt hI
  let r : I → ↥A := fun i ↦ ⟨a i, i, rfl⟩
  let Φ : Set (L[[A]].Formula Unit) :=
    (fun φ : L.Formula (I ⊕ Unit) ↦
      BoundedFormula.constantsVarsEquiv.symm (φ.relabel (Sum.map r id))) '' p
  have hfin : ∀ Δ : Finset (L[[A]].Formula Unit), (Δ : Set (L[[A]].Formula Unit)) ⊆ Φ →
      ∃ d : M, ∀ ψ ∈ Δ, ψ.Realize (fun _ ↦ d) := by
    intro Δ hΔ
    let Δ₀ : Finset (L.Formula (I ⊕ Unit)) :=
      Δ.attach.image fun ψ ↦ Classical.choose (hΔ ψ.2)
    have hΔ₀ : (↑Δ₀ : Set (L.Formula (I ⊕ Unit))) ⊆ p := by
      intro φ hφ
      rcases Finset.mem_image.mp hφ with ⟨ψ, -, rfl⟩
      exact (Classical.choose_spec (hΔ ψ.2)).1
    obtain ⟨x, hx⟩ := hp Δ₀ hΔ₀
    refine ⟨x (), fun ψ hψ ↦ ?_⟩
    have hspec := Classical.choose_spec (hΔ hψ)
    have hmem : Classical.choose (hΔ hψ) ∈ Δ₀ :=
      Finset.mem_image.mpr ⟨⟨ψ, hψ⟩, Finset.mem_attach _ _, rfl⟩
    have hreal : (Classical.choose (hΔ hψ)).Realize (Sum.elim a (fun _ : Unit ↦ x ())) := by
      convert hx _ hmem
    rw [← hspec.2, Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv,
      _root_.Equiv.apply_symm_apply, ← Formula.Realize, Formula.realize_relabel]
    refine Eq.to_iff (congrArg (Classical.choose (hΔ hψ)).Realize ?_) |>.mpr hreal
    ext (i | _) <;> rfl
  obtain ⟨c, hc⟩ := hsat A hA Φ hfin
  refine ⟨c, fun φ hφ ↦ ?_⟩
  have hreal := hc _ (Set.mem_image_of_mem _ hφ)
  rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv,
    _root_.Equiv.apply_symm_apply, ← Formula.Realize, Formula.realize_relabel] at hreal
  refine Eq.to_iff (congrArg φ.Realize ?_) |>.mp hreal
  ext (i | _) <;> rfl

/-- Realizing a finite tuple over an arbitrary elementary map `(I → M) → (I → N)` into a
$\kappa$-saturated structure `N` (with `#(Set.range v) < κ` and `ℵ₀ ≤ κ`). -/
theorem IsTypeSaturated.exists_elemEquiv_extend_finite {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {κ : Cardinal.{w'}} (hN : L.IsTypeSaturated N κ)
    (hκ : ℵ₀ ≤ κ) {I : Type u₁} {u : I → M} {v : I → N}
    (huv : L.ElementarilyEquivalentOnTuples u v) (hRange : #(Set.range v) < κ)
    {γ : Type u₂} [Finite γ] (c : γ → M) :
    ∃ c' : γ → N, L.ElementarilyEquivalentOnTuples (Sum.elim u c) (Sum.elim v c') := by
  classical
  let B : Set N := Set.range v
  have hB : #B < κ := hRange
  let r : I → ↥B := fun i ↦ ⟨v i, i, rfl⟩
  let s : ↥B → I := fun y ↦ Classical.choose y.2
  have hs_eq : ∀ y : ↥B, v (s y) = y.1 := fun y ↦ Classical.choose_spec y.2
  have huv_eq : ∀ i j : I, u i = u j ↔ v i = v j := fun i j ↦ by
    simpa using (elementarilyEquivalentOnTuples_iff.mp huv) ((Term.var i).equal (Term.var j))
  have hus_eq : ∀ i : I, u (s (r i)) = u i := fun i ↦ (huv_eq _ _).mpr (hs_eq (r i))
  let Φ : Set (L[[B]].Formula γ) :=
    {ψ | (Formula.relabel (Sum.map s id) (BoundedFormula.constantsVarsEquiv ψ)).Realize
      (Sum.elim u c)}
  have hfin : ∀ Δ : Finset (L[[B]].Formula γ), (Δ : Set (L[[B]].Formula γ)) ⊆ Φ →
      ∃ x : γ → N, ∀ ψ ∈ Δ, ψ.Realize x := by
    intro Δ hΔ
    let θ₀ : L.Formula (I ⊕ γ) := Formula.iInf fun ψ : Δ ↦
      Formula.relabel (Sum.map s id) (BoundedFormula.constantsVarsEquiv ψ.1)
    have hM_ex : (θ₀.iExs γ).Realize u := by
      rw [Formula.realize_iExs]
      refine ⟨c, ?_⟩
      dsimp only [θ₀]
      rw [Formula.realize_iInf]
      intro ψ
      exact hΔ ψ.2
    have hN_ex : (θ₀.iExs γ).Realize v := (elementarilyEquivalentOnTuples_iff.mp huv _).mp hM_ex
    rw [Formula.realize_iExs] at hN_ex
    obtain ⟨x, hx⟩ := hN_ex
    refine ⟨x, fun ψ hψ ↦ ?_⟩
    dsimp only [θ₀] at hx
    rw [Formula.realize_iInf] at hx
    have hψ_real := hx ⟨ψ, hψ⟩
    rw [Formula.realize_relabel] at hψ_real
    rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
    refine Eq.to_iff
      (congrArg (fun w ↦ (BoundedFormula.constantsVarsEquiv ψ).Realize w default) ?_) |>.mp
      hψ_real
    ext (y | j)
    · exact hs_eq y
    · rfl
  obtain ⟨c', hc'⟩ := hN.realize_finite hκ hB hfin
  refine ⟨c', fun χ ↦ ?_⟩
  have htr : ∀ (η : L.Formula (I ⊕ γ)),
      η.Realize (Sum.elim u c) → η.Realize (Sum.elim v c') := by
    intro η hη
    let ψ : L[[B]].Formula γ := BoundedFormula.constantsVarsEquiv.symm (η.relabel (Sum.map r id))
    have hmem : ψ ∈ Φ := by
      simp only [Φ, Set.mem_ofPred_eq, ψ, _root_.Equiv.apply_symm_apply, Formula.realize_relabel]
      refine Eq.to_iff (congrArg η.Realize ?_) |>.mpr hη
      ext (i | j)
      · exact hus_eq i
      · rfl
    have hreal := hc' ψ hmem
    dsimp only [ψ] at hreal
    rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv,
      _root_.Equiv.apply_symm_apply, ← Formula.Realize, Formula.realize_relabel] at hreal
    refine Eq.to_iff (congrArg η.Realize ?_) |>.mp hreal
    ext (i | j) <;> rfl
  refine ⟨htr χ, fun hv ↦ ?_⟩
  by_contra hu
  exact (Formula.realize_not.mp (htr (∼χ) (Formula.realize_not.mpr hu))) hv

/-- Realizing a finite tuple over an existing finite-tuple type equality
`SameTupleTypeOver A b b'` in a $\kappa$-saturated structure `M` (`#A < κ`, `ℵ₀ ≤ κ`). -/
theorem IsTypeSaturated.realize_finite_over {M : Type w} [L.Structure M] {κ : Cardinal.{w}}
    (hM : L.IsTypeSaturated M κ) (hκ : ℵ₀ ≤ κ) {A : Set M} (hA : #A < κ)
    {β : Type u₂} [Finite β] {b b' : β → M} (htp : L.SameTupleTypeOver A b b')
    {γ : Type u₃} [Finite γ] (c : γ → M) :
    ∃ c' : γ → M, L.SameTupleTypeOver A (Sum.elim b c) (Sum.elim b' c') := by
  let u : ↥A ⊕ β → M := Sum.elim Subtype.val b
  let v : ↥A ⊕ β → M := Sum.elim Subtype.val b'
  have huv : L.ElementarilyEquivalentOnTuples u v := by
    intro χ
    let ψ : L[[A]].Formula β := BoundedFormula.constantsVarsEquiv.symm χ
    have hreal0 : ∀ w : β → M, ψ.Realize w ↔ χ.Realize (Sum.elim Subtype.val w) := fun w ↦ by
      rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
      dsimp only [ψ]
      rw [_root_.Equiv.apply_symm_apply]
      rfl
    exact (hreal0 b).symm.trans ((sameTupleTypeOver_iff.mp htp ψ).trans (hreal0 b'))
  have hRange : #(Set.range v) < κ := by
    have hsub : Set.range v ⊆ A ∪ Set.range b' := by
      rintro x ⟨(a | j), rfl⟩
      · exact Or.inl a.2
      · exact Or.inr ⟨j, rfl⟩
    have : Finite (Set.range b') := (Set.finite_range b').to_subtype
    exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt
      ((Cardinal.mk_union_le A (Set.range b')).trans_lt
        (Cardinal.add_lt_of_lt hκ hA ((Cardinal.lt_aleph0_of_finite _).trans_le hκ)))
  obtain ⟨c', hc'⟩ := hM.exists_elemEquiv_extend_finite hκ huv hRange c
  refine ⟨c', sameTupleTypeOver_iff.mpr fun ψ ↦ ?_⟩
  let χ : L.Formula ((↥A ⊕ β) ⊕ γ) :=
    Formula.relabel (Equiv.sumAssoc _ _ _).symm (BoundedFormula.constantsVarsEquiv ψ)
  have hχ := hc' χ
  have hreal : ∀ (x : β → M) (y : γ → M),
      ψ.Realize (Sum.elim x y) ↔ χ.Realize (Sum.elim (Sum.elim Subtype.val x) y) := fun x y ↦ by
    rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv, ← Formula.Realize]
    simp only [χ, Formula.realize_relabel]
    refine Eq.to_iff (congrArg (Formula.Realize (BoundedFormula.constantsVarsEquiv ψ)) ?_)
    ext (a | (j | k)) <;> rfl
  exact (hreal b c).trans (hχ.trans (hreal b' c').symm)

private lemma lhomWithConstantsMap_comp {γ δ ε : Type*} (g : δ → ε) (f : γ → δ) :
    (L.lhomWithConstantsMap g).comp (L.lhomWithConstantsMap f) =
      L.lhomWithConstantsMap (g ∘ f) := by
  ext (_ | _) (_ | c) <;> first | rfl | exact isEmptyElim c

private lemma ordMorleyRankGeIn_mono_elem_aux {γ : Ordinal.{uO}} :
    ∀ {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
      {κ : Cardinal.{w'}} (_hN : L.IsTypeSaturated N κ) (_hκ : ℵ₀ ≤ κ)
      {α : Type u₁} [Finite α] {A : Set M} {g : ↥A → N}
      (_hg : L.ElementarilyEquivalentOnTuples (Subtype.val : ↥A → M) g)
      (_hRange : #(Set.range g) < κ) (φ : L[[A]].Formula α),
      Formula.OrdMorleyRankGeIn M γ φ.toAmbient →
      Formula.OrdMorleyRankGeIn N γ ((L.lhomWithConstantsMap g).onFormula φ) := by
  induction γ using Ordinal.limitRecOn with
  | zero =>
    intro M N _ _ κ _ _ α _ A g hg _ φ hφ
    rw [Formula.ordMorleyRankGeIn_zero_iff] at hφ ⊢
    obtain ⟨a, ha⟩ := hφ
    let σ : L.Formula ↥A := Formula.iExs α (BoundedFormula.constantsVarsEquiv φ)
    have hM_ex : σ.Realize (Subtype.val : ↥A → M) := by
      rw [Formula.realize_iExs]
      refine ⟨a, ?_⟩
      rw [Formula.toAmbient_def, realize_lhomWithConstantsMap_formula] at ha
      exact ha
    have hN_ex : σ.Realize g := (elementarilyEquivalentOnTuples_iff.mp hg σ).mp hM_ex
    rw [Formula.realize_iExs] at hN_ex
    obtain ⟨a', ha'⟩ := hN_ex
    exact ⟨a', (realize_lhomWithConstantsMap_formula g φ a').mpr ha'⟩
  | add_one γ ih =>
    intro M N _ _ κ hN hκ α _ A g hg hRange φ hφ
    rw [Formula.ordMorleyRankGeIn_iff, BooleanAlgebra.ordMorleyRankGe_succ_iff] at hφ ⊢
    intro m
    classical
    obtain ⟨y, hdisj, hy⟩ := hφ m
    have hrep : ∀ i : Fin m, ∃ ψ : L[[M]].Formula α,
        (y i : Set (α → M)) = Set.ofPred ψ.Realize := fun i ↦ by
      obtain ⟨χ, hχ⟩ := (y i).2
      let uval : ↥(Set.univ : Set M) → M := Subtype.val
      let _ : (LHom.constantsOnMap uval).IsExpansionOn M := constantsOnMap_isExpansionOn rfl
      let _ : (L.lhomWithConstantsMap uval).IsExpansionOn M := LHom.sumMap_isExpansionOn _ _ M
      refine ⟨(L.lhomWithConstantsMap uval).onFormula χ, hχ.trans ?_⟩
      ext a
      simp
    let ψ : Fin m → L[[M]].Formula α := fun i ↦ Classical.choose (hrep i)
    have hy_eq : ∀ i : Fin m, y i = (ψ i).toDefinableSet M := fun i ↦
      SetLike.ext' (Classical.choose_spec (hrep i))
    let C : Finset M := Finset.univ.biUnion fun i : Fin m ↦
      (BoundedFormula.constantsVarsEquiv (ψ i)).freeVarFinset.biUnion (Sum.elim ({·}) fun _ ↦ ∅)
    let eC : Fin C.card ≃ ↥C := C.equivFin.symm
    let cM : Fin C.card → M := fun j ↦ (eC j).1
    let idx (i : Fin m) :
        ↥(BoundedFormula.constantsVarsEquiv (ψ i)).freeVarFinset → ↥C ⊕ α := fun z ↦
      match z with
      | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨Sum.inl x, hx, Finset.mem_singleton_self x⟩⟩⟩
      | ⟨Sum.inr u, _⟩ => Sum.inr u
    let θ : Fin m → L[[(C : Set M)]].Formula α := fun i ↦
      BoundedFormula.constantsVarsEquiv.symm
        ((BoundedFormula.constantsVarsEquiv (ψ i)).restrictFreeVar (idx i))
    have hθ_real : ∀ (i : Fin m) (a : α → M), (θ i).toAmbient.Realize a ↔ (ψ i).Realize a := by
      intro i a
      rw [Formula.toAmbient_def, realize_lhomWithConstantsMap_formula]
      dsimp only [θ]
      rw [_root_.Equiv.apply_symm_apply, Formula.Realize]
      have hres := BoundedFormula.realize_restrictFreeVar
        (φ := BoundedFormula.constantsVarsEquiv (ψ i)) (f := idx i)
        (v := Sum.elim Subtype.val a) (xs := (default : Fin 0 → M))
        (Sum.elim (fun x : M ↦ (L.con x : M)) a) fun z ↦ by
          rcases z with ⟨_ | _, _⟩ <;> rfl
      have hψ := BoundedFormula.realize_constantsVarsEquiv
        (φ := ψ i) (v := a) (xs := (default : Fin 0 → M))
      exact hres.trans hψ
    let cM_set : ↥(C : Set M) → M := Subtype.val
    obtain ⟨cN, hcN⟩ := hN.exists_elemEquiv_extend_finite hκ hg hRange cM
    let gC : ↥(C : Set M) → N := fun x ↦ cN (eC.symm ⟨x.1, x.2⟩)
    have hgC : L.ElementarilyEquivalentOnTuples cM_set gC := by
      intro χ
      let χ' : L.Formula (↥A ⊕ Fin C.card) := χ.relabel (Sum.inr ∘ eC.symm)
      have hχ' := hcN χ'
      have hl : χ'.Realize (Sum.elim Subtype.val cM) ↔ χ.Realize cM_set := by
        rw [Formula.realize_relabel]
        refine Eq.to_iff (congrArg χ.Realize ?_)
        ext x
        simp [cM, cM_set]
      have hr : χ'.Realize (Sum.elim g cN) ↔ χ.Realize gC := by
        rw [Formula.realize_relabel]
        refine Eq.to_iff (congrArg χ.Realize ?_)
        ext x
        rfl
      exact hl.symm.trans (hχ'.trans hr)
    have : Finite (Set.range gC) := (Set.finite_range gC).to_subtype
    have hRangeC : #(Set.range gC) < κ := (Cardinal.lt_aleph0_of_finite _).trans_le hκ
    refine ⟨fun i ↦ ((L.lhomWithConstantsMap gC).onFormula (θ i)).toDefinableSet N,
      fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · rw [Function.onFun, disjoint_iff, ← Formula.toDefinableSet_inf,
        ← Formula.toDefinableSet_bot, SetLike.ext_iff]
      intro a
      simp only [Formula.mem_toDefinableSet_iff, Formula.realize_inf, Formula.realize_bot,
        iff_false, not_and]
      have hM_disj : ∀ x : α → M, ¬ ((θ i).toAmbient.Realize x ∧ (θ j).toAmbient.Realize x) := by
        intro x hx
        have hdisj' := disjoint_iff.mp (hdisj hij)
        have hx' : x ∈ y i ⊓ y j :=
          ⟨by rw [hy_eq i]; exact (hθ_real i x).mp hx.1,
           by rw [hy_eq j]; exact (hθ_real j x).mp hx.2⟩
        rw [hdisj'] at hx'
        exact hx'
      let ξ₁ : L.Formula ((↥A ⊕ Fin C.card) ⊕ α) :=
        Formula.relabel (Sum.map (Sum.inr ∘ eC.symm) id)
          (BoundedFormula.constantsVarsEquiv (θ i)) ⊓
        Formula.relabel (Sum.map (Sum.inr ∘ eC.symm) id)
          (BoundedFormula.constantsVarsEquiv (θ j))
      let ξ₂ : L.Formula (↥A ⊕ Fin C.card) := Formula.iAlls α (∼ξ₁)
      have hM_ξ₂ : ξ₂.Realize (Sum.elim Subtype.val cM) := by
        rw [Formula.realize_iAlls]
        intro x
        rw [Formula.realize_not, Formula.realize_inf, Formula.realize_relabel,
          Formula.realize_relabel]
        intro hconj
        apply hM_disj x
        constructor
        · rw [Formula.toAmbient_def, realize_lhomWithConstantsMap_formula]
          refine Eq.to_iff
            (congrArg (Formula.Realize (BoundedFormula.constantsVarsEquiv (θ i))) ?_) |>.mp
            hconj.1
          ext (u | v) <;> simp [cM]
        · rw [Formula.toAmbient_def, realize_lhomWithConstantsMap_formula]
          refine Eq.to_iff
            (congrArg (Formula.Realize (BoundedFormula.constantsVarsEquiv (θ j))) ?_) |>.mp
            hconj.2
          ext (u | v) <;> simp [cM]
      have hN_ξ₂ : ξ₂.Realize (Sum.elim g cN) := (hcN ξ₂).mp hM_ξ₂
      rw [Formula.realize_iAlls] at hN_ξ₂
      have hNa := hN_ξ₂ a
      rw [Formula.realize_not, Formula.realize_inf, Formula.realize_relabel,
        Formula.realize_relabel] at hNa
      intro hi hj'
      apply hNa
      rw [realize_lhomWithConstantsMap_formula] at hi hj'
      constructor
      · refine Eq.to_iff
          (congrArg (Formula.Realize (BoundedFormula.constantsVarsEquiv (θ i))) ?_) |>.mp hi
        ext (u | v) <;> rfl
      · refine Eq.to_iff
          (congrArg (Formula.Realize (BoundedFormula.constantsVarsEquiv (θ j))) ?_) |>.mp hj'
        ext (u | v) <;> rfl
    · refine ⟨Formula.toDefinableSet_le_iff.mpr fun a ha ↦ ?_, ?_⟩
      · have hM_sub : ∀ x : α → M, (θ i).toAmbient.Realize x → φ.toAmbient.Realize x := by
          intro x hx
          have hx' : x ∈ y i := by
            rw [hy_eq i]
            exact (hθ_real i x).mp hx
          have hxφ := (hy i).1 hx'
          simpa using hxφ
        let ξ_imp : L.Formula ((↥A ⊕ Fin C.card) ⊕ α) :=
          (Formula.relabel (Sum.map (Sum.inr ∘ eC.symm) id)
            (BoundedFormula.constantsVarsEquiv (θ i))).imp
            (Formula.relabel (Sum.map Sum.inl id) (BoundedFormula.constantsVarsEquiv φ))
        let ξ_all : L.Formula (↥A ⊕ Fin C.card) := Formula.iAlls α ξ_imp
        have hM_all : ξ_all.Realize (Sum.elim Subtype.val cM) := by
          rw [Formula.realize_iAlls]
          intro x
          dsimp only [ξ_imp]
          rw [Formula.realize_imp, Formula.realize_relabel, Formula.realize_relabel]
          intro hx
          have h1 : (θ i).toAmbient.Realize x := by
            rw [Formula.toAmbient_def, realize_lhomWithConstantsMap_formula]
            refine Eq.to_iff
              (congrArg (Formula.Realize (BoundedFormula.constantsVarsEquiv (θ i))) ?_) |>.mp hx
            ext (u | v) <;> simp [cM]
          have h2 := hM_sub x h1
          rw [Formula.toAmbient_def, realize_lhomWithConstantsMap_formula] at h2
          refine Eq.to_iff
            (congrArg (Formula.Realize (BoundedFormula.constantsVarsEquiv φ)) ?_) |>.mp h2
          ext (u | v) <;> rfl
        have hN_all : ξ_all.Realize (Sum.elim g cN) := (hcN ξ_all).mp hM_all
        rw [Formula.realize_iAlls] at hN_all
        have hNa := hN_all a
        dsimp only [ξ_imp] at hNa
        rw [Formula.realize_imp, Formula.realize_relabel, Formula.realize_relabel] at hNa
        rw [realize_lhomWithConstantsMap_formula] at ha ⊢
        have ha' : Formula.Realize (BoundedFormula.constantsVarsEquiv (θ i))
            (Sum.elim (Sum.elim g cN) a ∘ Sum.map (Sum.inr ∘ eC.symm) id) := by
          refine Eq.to_iff
            (congrArg (Formula.Realize (BoundedFormula.constantsVarsEquiv (θ i))) ?_) |>.mp ha
          ext (u | v) <;> rfl
        refine Eq.to_iff
          (congrArg (Formula.Realize (BoundedFormula.constantsVarsEquiv φ)) ?_) |>.mp (hNa ha')
        ext (u | v) <;> rfl
      · have hγM : (θ i).toAmbient.OrdMorleyRankGeIn M γ := by
          refine (Formula.OrdMorleyRankGeIn.congr (hθ_real i)).mpr ?_
          rw [Formula.ordMorleyRankGeIn_iff, ← hy_eq i]
          exact (hy i).2
        exact ih hN hκ hgC hRangeC (θ i) hγM
  | limit γ hγ ih =>
    intro M N _ _ κ hN hκ α _ A g hg hRange φ hφ
    rw [Formula.ordMorleyRankGeIn_iff, BooleanAlgebra.ordMorleyRankGe_limit_iff hγ] at hφ ⊢
    intro β hβ
    exact ih β hβ hN hκ hg hRange φ (hφ β hβ)

/-- Elementary embeddings into $\kappa$-saturated models preserve `Formula.OrdMorleyRankGeIn`
upward (even across distinct universes `w` and `w'`, with no language-cardinality bound). -/
theorem Formula.OrdMorleyRankGeIn.mono_elementary_saturated {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {κ : Cardinal.{w'}} (hN : L.IsTypeSaturated N κ)
    (hκ : ℵ₀ ≤ κ) {α : Type u₁} [Finite α] {A : Set M} (f : M ↪ₑ[L] N)
    (hfA : #(f '' A) < κ) {γ : Ordinal.{uO}} (φ : L[[A]].Formula α)
    (hφ : φ.toAmbient.OrdMorleyRankGeIn M γ) :
    ((L.lhomWithConstantsMap (fun a : ↥A ↦ f a.1)).onFormula φ).OrdMorleyRankGeIn N γ := by
  have hg : L.ElementarilyEquivalentOnTuples (Subtype.val : ↥A → M) (fun a : ↥A ↦ f a.1) := by
    intro χ
    exact (f.map_formula χ Subtype.val).symm
  have hRange : #(Set.range (fun a : ↥A ↦ f a.1)) < κ := by
    have hEq : Set.range (fun a : ↥A ↦ f a.1) = f '' A := by
      ext y; simp
    rwa [hEq]
  exact ordMorleyRankGeIn_mono_elem_aux hN hκ hg hRange φ hφ

/-- Elementary embeddings between $\kappa_1$- and $\kappa_2$-saturated structures preserve and
reflect `Formula.OrdMorleyRankGeIn` for formulas over small parameter sets (even across distinct
universes `w` and `w'`, without language-cardinality bounds). -/
theorem Formula.ordMorleyRankGeIn_congr_elementary_saturated {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {κ₁ : Cardinal.{w}} {κ₂ : Cardinal.{w'}}
    (hM : L.IsTypeSaturated M κ₁) (hN : L.IsTypeSaturated N κ₂)
    (hκ₁ : ℵ₀ ≤ κ₁) (hκ₂ : ℵ₀ ≤ κ₂) {α : Type u₁} [Finite α]
    {A : Set M} (f : M ↪ₑ[L] N) (hA₁ : #A < κ₁) (hA₂ : #(f '' A) < κ₂)
    {γ : Ordinal.{uO}} (φ : L[[A]].Formula α) :
    φ.toAmbient.OrdMorleyRankGeIn M γ ↔
      ((L.lhomWithConstantsMap (fun a : ↥A ↦ f a.1)).onFormula φ).OrdMorleyRankGeIn N γ := by
  refine ⟨Formula.OrdMorleyRankGeIn.mono_elementary_saturated hN hκ₂ f hA₂ φ, fun hNφ ↦ ?_⟩
  let B : Set N := f '' A
  let g : ↥B → M := fun y ↦ Classical.choose y.2
  have hg_eq : ∀ y : ↥B, f (g y) = y.1 := fun y ↦ (Classical.choose_spec y.2).2
  have hg_mem : ∀ y : ↥B, g y ∈ A := fun y ↦ (Classical.choose_spec y.2).1
  have hg : L.ElementarilyEquivalentOnTuples (Subtype.val : ↥B → N) g := by
    intro χ
    have hcomp : Subtype.val = f ∘ g := funext fun y ↦ (hg_eq y).symm
    rw [hcomp]
    exact f.map_formula χ g
  have hRange : #(Set.range g) < κ₁ :=
    (Cardinal.mk_le_mk_of_subset (Set.range_subset_iff.mpr hg_mem)).trans_lt hA₁
  let eAB : ↥A → ↥B := fun a ↦ ⟨f a.1, a.1, a.2, rfl⟩
  let φB : L[[B]].Formula α := (L.lhomWithConstantsMap eAB).onFormula φ
  have hφB_eq : φB.toAmbient = (L.lhomWithConstantsMap (fun a : ↥A ↦ f a.1)).onFormula φ := by
    rw [Formula.toAmbient_def]
    change ((L.lhomWithConstantsMap Subtype.val).onBoundedFormula ∘
      (L.lhomWithConstantsMap eAB).onBoundedFormula) φ = _
    rw [← LHom.comp_onBoundedFormula, lhomWithConstantsMap_comp]
    rfl
  have hM' := ordMorleyRankGeIn_mono_elem_aux hM hκ₁ hg hRange φB (hφB_eq ▸ hNφ)
  have hg_comp : g ∘ eAB = Subtype.val := funext fun a ↦ f.injective (hg_eq (eAB a))
  have hφ_eq : (L.lhomWithConstantsMap g).onFormula φB = φ.toAmbient := by
    rw [Formula.toAmbient_def]
    change ((L.lhomWithConstantsMap g).onBoundedFormula ∘
      (L.lhomWithConstantsMap eAB).onBoundedFormula) φ = _
    rw [← LHom.comp_onBoundedFormula, lhomWithConstantsMap_comp, hg_comp]
    rfl
  exact hφ_eq ▸ hM'

/-- In a $\kappa$-saturated structure `M` (`ℵ₀ ≤ κ`, `#A < κ`, `[Finite α]`, `[Finite β]`),
`SameTupleTypeOver A b b'` preserves `Formula.OrdMorleyRankGeIn M γ (φ.instParam ·)` with no
language-cardinality assumption. -/
theorem Formula.ordMorleyRankGeIn_instParam_iff_of_sameTupleTypeOver {M : Type w} [L.Structure M]
    {κ : Cardinal.{w}} (hM : L.IsTypeSaturated M κ) (hκ : ℵ₀ ≤ κ) {A : Set M} (hA : #A < κ)
    {α : Type u₁} [Finite α] {β : Type u₂} [Finite β] {b b' : β → M}
    (htp : L.SameTupleTypeOver A b b') (φ : L.Formula (α ⊕ β)) (γ : Ordinal.{uO}) :
    (φ.instParam b).OrdMorleyRankGeIn M γ ↔ (φ.instParam b').OrdMorleyRankGeIn M γ := by
  have imp_dir : ∀ {c₁ c₂ : β → M}, L.SameTupleTypeOver A c₁ c₂ →
      (φ.instParam c₁).OrdMorleyRankGeIn M γ → (φ.instParam c₂).OrdMorleyRankGeIn M γ := by
    intro c₁ c₂ hcc hrank
    let u : ↥A ⊕ β → M := Sum.elim Subtype.val c₁
    let v : ↥A ⊕ β → M := Sum.elim Subtype.val c₂
    have huv : L.ElementarilyEquivalentOnTuples u v := by
      intro χ
      let ψ : L[[A]].Formula β := BoundedFormula.constantsVarsEquiv.symm χ
      have hreal0 : ∀ w : β → M, ψ.Realize w ↔ χ.Realize (Sum.elim Subtype.val w) := fun w ↦ by
        rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
        dsimp only [ψ]
        rw [_root_.Equiv.apply_symm_apply]
        rfl
      exact (hreal0 c₁).symm.trans ((sameTupleTypeOver_iff.mp hcc ψ).trans (hreal0 c₂))
    let S : Set M := Set.range u
    have hS : #S < κ := by
      have hsub : S ⊆ A ∪ Set.range c₁ := by
        rintro x ⟨(a | j), rfl⟩
        · exact Or.inl a.2
        · exact Or.inr ⟨j, rfl⟩
      have : Finite (Set.range c₁) := (Set.finite_range c₁).to_subtype
      exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt
        ((Cardinal.mk_union_le A (Set.range c₁)).trans_lt
          (Cardinal.add_lt_of_lt hκ hA ((Cardinal.lt_aleph0_of_finite _).trans_le hκ)))
    have huv_eq : ∀ i j : ↥A ⊕ β, u i = u j ↔ v i = v j := fun i j ↦ by
      simpa using (elementarilyEquivalentOnTuples_iff.mp huv) ((Term.var i).equal (Term.var j))
    let r : ↥A ⊕ β → ↥S := fun i ↦ ⟨u i, i, rfl⟩
    let s : ↥S → ↥A ⊕ β := fun x ↦ Classical.choose x.2
    have hs_eq : ∀ x : ↥S, u (s x) = x.1 := fun x ↦ Classical.choose_spec x.2
    have hvsr : ∀ i : ↥A ⊕ β, v (s (r i)) = v i := fun i ↦ (huv_eq _ _).mp (hs_eq (r i))
    let g : ↥S → M := fun x ↦ v (s x)
    have hg : L.ElementarilyEquivalentOnTuples (Subtype.val : ↥S → M) g := by
      intro χ
      have hχ := elementarilyEquivalentOnTuples_iff.mp huv (χ.relabel s)
      rw [Formula.realize_relabel, Formula.realize_relabel] at hχ
      have hcomp : u ∘ s = (Subtype.val : ↥S → M) := funext hs_eq
      simpa [g, hcomp, Function.comp_def] using hχ
    have hRange_g : #(Set.range g) < κ := Cardinal.mk_range_le.trans_lt hS
    let φS : L[[S]].Formula α :=
      BoundedFormula.constantsVarsEquiv.symm
        (φ.relabel (Sum.elim Sum.inr fun j ↦ Sum.inl (r (Sum.inr j))))
    have h1 : ∀ a : α → M, (φ.instParam c₁).Realize a ↔ φS.toAmbient.Realize a := by
      intro a
      rw [Formula.realize_instParam, Formula.toAmbient_def, realize_lhomWithConstantsMap_formula]
      dsimp only [φS]
      rw [_root_.Equiv.apply_symm_apply, Formula.realize_relabel]
      refine Eq.to_iff (congrArg φ.Realize ?_)
      ext (_ | _) <;> rfl
    have h2 : ∀ a : α → M,
        ((L.lhomWithConstantsMap g).onFormula φS).Realize a ↔ (φ.instParam c₂).Realize a := by
      intro a
      rw [realize_lhomWithConstantsMap_formula, Formula.realize_instParam]
      dsimp only [φS]
      rw [_root_.Equiv.apply_symm_apply, Formula.realize_relabel]
      refine Eq.to_iff (congrArg φ.Realize ?_)
      ext (u₀ | j)
      · rfl
      · exact hvsr (Sum.inr j)
    exact (Formula.OrdMorleyRankGeIn.congr h2).mp
      (ordMorleyRankGeIn_mono_elem_aux hM hκ hg hRange_g φS
        ((Formula.OrdMorleyRankGeIn.congr h1).mp hrank))
  exact ⟨imp_dir htp, imp_dir htp.symm⟩

end SaturationTransfer

end FirstOrder.Language
