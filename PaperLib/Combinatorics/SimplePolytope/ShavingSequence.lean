module

public import PaperLib.Combinatorics.SimplePolytope.Shaving
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Iterated Face Shavings, List-Driven Shaving, and Geometric Hyperplane Shaving Bridge

General iterated combinatorial face-shaving relations (`CombPolytope.IsRawFaceShaving`,
`CombPolytope.IsObtainedByFaceShavings`), raw codimension-`2` shaving chains
(`CombPolytope.IsRawCodimTwoShaving`) with bridges to `CombPolytope.IsObtainedByCodimTwoShavings`,
`CombPolytope.IsRawCubeShaving`, and `CombPolytope.InCubeShavingClass` from `Shaving.lean`,
explicit list-driven iterated shaving (`CombPolytope.shaveFaceList`,
`CombPolytope.IsAdmissibleShaveList`, `CombPolytope.IsCodimTwoShaveList`), and the geometric
hyperplane shaving bridge (`CombPolytope.geomShaveCarrier`, `CombPolytope.geomShaveFacet`,
`CombPolytope.geomShaveFaceSet`, `CombPolytope.nonempty_geomShaveFaceSet_iff_mem_nerve_shaveFace`).

## Main declarations

- `CombPolytope.IsRawFaceShaving`, `CombPolytope.IsObtainedByFaceShavings`,
  `CombPolytope.isObtainedByFaceShavings_def`, `CombPolytope.isObtainedByFaceShavings_iff`,
  `CombPolytope.IsObtainedByFaceShavings.trans`,
  `CombPolytope.IsObtainedByFaceShavings.isSimpleCombPolytope`: general iterated face-shaving
  relations (codimension `≥ 2`).
- `CombPolytope.IsRawCodimTwoShaving`, `CombPolytope.IsRawCodimTwoShaving.isRawFaceShaving`,
  `CombPolytope.IsRawCodimTwoShaving.isObtainedByCodimTwoShavings`,
  `CombPolytope.IsObtainedByCodimTwoShavings.isObtainedByFaceShavings`,
  `CombPolytope.IsRawCubeShaving.isRawCodimTwoShaving`,
  `CombPolytope.InCubeShavingClass.isObtainedByFaceShavings`: raw codimension-`2` shaving chains
  and bridges to `IsObtainedByCodimTwoShavings` / `InCubeShavingClass`.
- `CombPolytope.ShaveFaceListCarrier`, `CombPolytope.shaveFaceListAux`,
  `CombPolytope.shaveFaceList`, `CombPolytope.IsAdmissibleShaveList`,
  `CombPolytope.IsCodimTwoShaveList`, `CombPolytope.isCombEquiv_shaveFaceListAux`,
  `CombPolytope.IsCodimTwoShaveList.inCubeShavingClass`: explicit list-indexed iterated shaving
  and relabeling invariance.
- `CombPolytope.geomShaveCarrier`, `CombPolytope.geomShaveFacet`, `CombPolytope.geomShaveFaceSet`,
  `CombPolytope.nonempty_geomShaveFaceSet_iff_mem_nerve_shaveFace`: geometric hyperplane shaving
  and its combinatorial facet-intersection equivalence.
-/

public section

namespace CombPolytope

/-! ### 1. General iterated face-shaving and raw codimension-`2` shaving relations -/

section IteratedShavings

universe u v w

/-- Inductive relation `IsRawFaceShaving P₀ P` stating that `P` is obtained directly from `P₀` on
the same universe `Type u` by finitely many `shaveFace` steps along faces of codimension `≥ 2`. -/
inductive IsRawFaceShaving {F₀ : Type u} [DecidableEq F₀] (P₀ : CombPolytope F₀) :
    ∀ {F : Type u} [DecidableEq F], CombPolytope F → Prop
  | base : IsRawFaceShaving P₀ P₀
  | shaveFace {F : Type u} [DecidableEq F] {P : CombPolytope F} {σ : Finset F}
      (hP : IsRawFaceShaving P₀ P) (hσ : σ ∈ P.nerve) (hcard : 2 ≤ σ.card) :
      IsRawFaceShaving P₀ (P.shaveFace σ)

/-- A combinatorial polytope `Q` is obtained from `P` by successive face shavings if `Q` is
combinatorially equivalent to a raw face shaving of `P`. -/
def IsObtainedByFaceShavings {F₁ : Type u} {F₂ : Type v} [DecidableEq F₁]
    (P : CombPolytope F₁) (Q : CombPolytope F₂) : Prop :=
  ∃ (F' : Type u) (_ : DecidableEq F') (P' : CombPolytope F'),
    IsRawFaceShaving P P' ∧ IsCombEquiv P' Q

/-- Definitional unfolding of `CombPolytope.IsObtainedByFaceShavings`. -/
theorem isObtainedByFaceShavings_def {F₁ : Type u} {F₂ : Type v} [DecidableEq F₁]
    (P : CombPolytope F₁) (Q : CombPolytope F₂) :
    IsObtainedByFaceShavings P Q =
      ∃ (F' : Type u) (_ : DecidableEq F') (P' : CombPolytope F'),
        IsRawFaceShaving P P' ∧ IsCombEquiv P' Q := by rfl

/-- Equivalence unfolding `CombPolytope.IsObtainedByFaceShavings`. -/
@[simp, grind =]
theorem isObtainedByFaceShavings_iff {F₁ : Type u} {F₂ : Type v} [DecidableEq F₁]
    {P : CombPolytope F₁} {Q : CombPolytope F₂} :
    IsObtainedByFaceShavings P Q ↔
      ∃ (F' : Type u) (_ : DecidableEq F') (P' : CombPolytope F'),
        IsRawFaceShaving P P' ∧ IsCombEquiv P' Q := Iff.rfl

private theorem shaveFace_step_of_isCombEquiv {F₁ : Type u} {F₂ : Type v}
    [DecidableEq F₁] [DecidableEq F₂] {P : CombPolytope F₁} {Q : CombPolytope F₂}
    (he : IsCombEquiv P Q) {σ : Finset F₂} (hσ : σ ∈ Q.nerve) :
    ∃ σ' : Finset F₁, σ' ∈ P.nerve ∧ σ'.card = σ.card ∧
      IsCombEquiv (P.shaveFace σ') (Q.shaveFace σ) := by
  obtain ⟨e⟩ := isCombEquiv_iff.mp he
  let σ' : Finset F₁ := σ.map e.facetEquiv.symm.toEmbedding
  have hσ' : σ' ∈ P.nerve := by
    have h := hσ; rw [← e.map_nerve, mem_nerve_mapEquiv_iff] at h; exact h
  have hσeq : σ'.map e.facetEquiv.toEmbedding = σ := by ext x; simp [σ']
  exact ⟨σ', hσ', Finset.card_map _, hσeq ▸ IsCombEquiv.shaveFace e σ'⟩

namespace IsRawFaceShaving

variable {F₀ F F₁ F₂ : Type u} [DecidableEq F₀] [DecidableEq F] [DecidableEq F₁] [DecidableEq F₂]

/-- Every raw face shaving of `P₀` is obtained from `P₀` by face shavings. -/
theorem isObtainedByFaceShavings {P₀ : CombPolytope F₀} {P : CombPolytope F}
    (h : IsRawFaceShaving P₀ P) : IsObtainedByFaceShavings P₀ P :=
  ⟨F, inferInstance, P, h, IsCombEquiv.refl P⟩

/-- Transitivity of `IsRawFaceShaving`. -/
theorem trans {P₀ : CombPolytope F₀} {P₁ : CombPolytope F₁} {P₂ : CombPolytope F₂}
    (h₀₁ : IsRawFaceShaving P₀ P₁) (h₁₂ : IsRawFaceShaving P₁ P₂) :
    IsRawFaceShaving P₀ P₂ := by
  induction h₁₂ with
  | base => exact h₀₁
  | shaveFace _ hσ hcard ih => exact ih.shaveFace hσ hcard

/-- Raw face shavings preserve combinatorial dimension. -/
theorem dim_eq {P₀ : CombPolytope F₀} {P : CombPolytope F} (h : IsRawFaceShaving P₀ P) :
    P.dim = P₀.dim := by
  induction h with
  | base => rfl
  | shaveFace _ _ _ ih => rw [dim_shaveFace]; exact ih

/-- Raw face shavings preserve downward closure. -/
theorem isDownwardClosed {P₀ : CombPolytope F₀} {P : CombPolytope F}
    (h : IsRawFaceShaving P₀ P) (hP₀ : P₀.IsDownwardClosed) : P.IsDownwardClosed := by
  induction h with
  | base => exact hP₀
  | shaveFace _ _ _ ih => exact ih.shaveFace _

/-- Raw face shavings preserve simplicity. -/
theorem isSimpleCombPolytope {P₀ : CombPolytope F₀} {P : CombPolytope F}
    (h : IsRawFaceShaving P₀ P) (hP₀ : P₀.IsSimpleCombPolytope) : P.IsSimpleCombPolytope := by
  induction h with
  | base => exact hP₀
  | shaveFace _ hσ hcard ih => exact ih.shaveFace hσ hcard

end IsRawFaceShaving

namespace IsObtainedByFaceShavings

/-- Reflexivity of `IsObtainedByFaceShavings`. -/
theorem refl {F : Type u} [DecidableEq F] (P : CombPolytope F) : IsObtainedByFaceShavings P P :=
  IsRawFaceShaving.base.isObtainedByFaceShavings

/-- Combinatorially equivalent polytopes are related by zero face shavings. -/
theorem of_isCombEquiv {F₁ : Type u} {F₂ : Type v} [DecidableEq F₁]
    {P : CombPolytope F₁} {Q : CombPolytope F₂} (he : IsCombEquiv P Q) :
    IsObtainedByFaceShavings P Q :=
  ⟨F₁, inferInstance, P, IsRawFaceShaving.base, he⟩

/-- Right composition with combinatorial equivalence. -/
theorem trans_isCombEquiv {F₁ : Type u} {F₂ : Type v} {F₃ : Type w} [DecidableEq F₁]
    {P : CombPolytope F₁} {Q : CombPolytope F₂} {R : CombPolytope F₃}
    (hPQ : IsObtainedByFaceShavings P Q) (he : IsCombEquiv Q R) :
    IsObtainedByFaceShavings P R := by
  obtain ⟨F', hdec', P', hraw, he'⟩ := hPQ
  exact ⟨F', hdec', P', hraw, he'.trans he⟩

/-- `IsObtainedByFaceShavings` is closed under shaving any face of codimension `≥ 2`. -/
theorem shaveFace {F₁ : Type u} {F₂ : Type v} [DecidableEq F₁] [DecidableEq F₂]
    {P : CombPolytope F₁} {Q : CombPolytope F₂} (hPQ : IsObtainedByFaceShavings P Q)
    {σ : Finset F₂} (hσ : σ ∈ Q.nerve) (hcard : 2 ≤ σ.card) :
    IsObtainedByFaceShavings P (Q.shaveFace σ) := by
  obtain ⟨F', _, P', hraw, he⟩ := hPQ
  obtain ⟨σ', hσ', hσ'card, he_shave⟩ := shaveFace_step_of_isCombEquiv he hσ
  exact ⟨Option F', inferInstance, P'.shaveFace σ', hraw.shaveFace hσ' (hσ'card ▸ hcard), he_shave⟩

/-- Transitivity of `IsObtainedByFaceShavings`. -/
theorem trans {F₁ : Type u} {F₂ : Type v} {F₃ : Type w} [DecidableEq F₁] [DecidableEq F₂]
    {P : CombPolytope F₁} {Q : CombPolytope F₂} {R : CombPolytope F₃}
    (hPQ : IsObtainedByFaceShavings P Q) (hQR : IsObtainedByFaceShavings Q R) :
    IsObtainedByFaceShavings P R := by
  obtain ⟨F', _, Q', hraw, he⟩ := hQR
  have hPQ' : IsObtainedByFaceShavings P Q' := by
    clear he
    induction hraw with
    | base => exact hPQ
    | shaveFace _ hσ hcard ih => exact ih.shaveFace hσ hcard
  exact hPQ'.trans_isCombEquiv he

/-- Left composition with combinatorial equivalence. -/
theorem equiv_left {F₁ : Type u} {F₂ : Type v} {F₃ : Type w} [DecidableEq F₁] [DecidableEq F₂]
    {P : CombPolytope F₁} {Q : CombPolytope F₂} {R : CombPolytope F₃}
    (he : IsCombEquiv P Q) (hQR : IsObtainedByFaceShavings Q R) :
    IsObtainedByFaceShavings P R :=
  (of_isCombEquiv he).trans hQR

/-- `IsObtainedByFaceShavings` preserves combinatorial dimension. -/
theorem dim_eq {F₁ : Type u} {F₂ : Type v} [DecidableEq F₁]
    {P : CombPolytope F₁} {Q : CombPolytope F₂} (h : IsObtainedByFaceShavings P Q) :
    P.dim = Q.dim := by
  obtain ⟨_, _, _, hraw, he⟩ := h
  exact hraw.dim_eq.symm.trans he.dim_eq

/-- `IsObtainedByFaceShavings` preserves downward closure. -/
theorem isDownwardClosed {F₁ : Type u} {F₂ : Type v} [DecidableEq F₁]
    {P : CombPolytope F₁} {Q : CombPolytope F₂} (h : IsObtainedByFaceShavings P Q)
    (hP : P.IsDownwardClosed) : Q.IsDownwardClosed := by
  obtain ⟨_, _, _, hraw, he⟩ := h
  exact he.isDownwardClosed (hraw.isDownwardClosed hP)

/-- `IsObtainedByFaceShavings` preserves simplicity. -/
theorem isSimpleCombPolytope {F₁ : Type u} {F₂ : Type v} [DecidableEq F₁] [DecidableEq F₂]
    {P : CombPolytope F₁} {Q : CombPolytope F₂} (h : IsObtainedByFaceShavings P Q)
    (hP : P.IsSimpleCombPolytope) : Q.IsSimpleCombPolytope := by
  obtain ⟨_, _, _, hraw, he⟩ := h
  exact he.isSimpleCombPolytope (hraw.isSimpleCombPolytope hP)

end IsObtainedByFaceShavings

/-- Inductive relation `IsRawCodimTwoShaving P₀ P` stating that `P` is obtained directly from `P₀`
on `Type u` by finitely many codimension-`2` `shaveFace` steps (`|σ| = 2`). -/
inductive IsRawCodimTwoShaving {F₀ : Type u} [DecidableEq F₀] (P₀ : CombPolytope F₀) :
    ∀ {F : Type u} [DecidableEq F], CombPolytope F → Prop
  | base : IsRawCodimTwoShaving P₀ P₀
  | shaveFace {F : Type u} [DecidableEq F] {P : CombPolytope F} {σ : Finset F}
      (hP : IsRawCodimTwoShaving P₀ P) (hσ : σ ∈ P.nerve) (hcard : σ.card = 2) :
      IsRawCodimTwoShaving P₀ (P.shaveFace σ)

namespace IsRawCodimTwoShaving

variable {F₀ F F₁ F₂ : Type u} [DecidableEq F₀] [DecidableEq F] [DecidableEq F₁] [DecidableEq F₂]

/-- Every raw codimension-`2` shaving is a raw face shaving. -/
theorem isRawFaceShaving {P₀ : CombPolytope F₀} {P : CombPolytope F}
    (h : IsRawCodimTwoShaving P₀ P) : IsRawFaceShaving P₀ P := by
  induction h with
  | base => exact IsRawFaceShaving.base
  | shaveFace _ hσ hcard ih => exact ih.shaveFace hσ hcard.ge

/-- Transitivity of `IsRawCodimTwoShaving`. -/
theorem trans {P₀ : CombPolytope F₀} {P₁ : CombPolytope F₁} {P₂ : CombPolytope F₂}
    (h₀₁ : IsRawCodimTwoShaving P₀ P₁) (h₁₂ : IsRawCodimTwoShaving P₁ P₂) :
    IsRawCodimTwoShaving P₀ P₂ := by
  induction h₁₂ with
  | base => exact h₀₁
  | shaveFace _ hσ hcard ih => exact ih.shaveFace hσ hcard

/-- Raw codimension-`2` shavings preserve dimension. -/
theorem dim_eq {P₀ : CombPolytope F₀} {P : CombPolytope F} (h : IsRawCodimTwoShaving P₀ P) :
    P.dim = P₀.dim :=
  h.isRawFaceShaving.dim_eq

/-- Raw codimension-`2` shavings preserve simplicity. -/
theorem isSimpleCombPolytope {P₀ : CombPolytope F₀} {P : CombPolytope F}
    (h : IsRawCodimTwoShaving P₀ P) (hP₀ : P₀.IsSimpleCombPolytope) : P.IsSimpleCombPolytope :=
  h.isRawFaceShaving.isSimpleCombPolytope hP₀

/-- Raw codimension-`2` shavings preserve flagness on downward-closed polytopes. -/
theorem isFlagPolytope {P₀ : CombPolytope F₀} {P : CombPolytope F}
    (h : IsRawCodimTwoShaving P₀ P) (hdown : P₀.IsDownwardClosed) (hflag : P₀.IsFlagPolytope) :
    P.IsFlagPolytope := by
  induction h with
  | base => exact hflag
  | shaveFace hprev hσ hcard ih =>
    exact ih.shaveFace (hprev.isRawFaceShaving.isDownwardClosed hdown) hσ hcard

end IsRawCodimTwoShaving

/-- Every `Type`-level raw codimension-`2` shaving yields `IsObtainedByCodimTwoShavings`. -/
theorem IsRawCodimTwoShaving.isObtainedByCodimTwoShavings {F₀ F : Type} [DecidableEq F₀]
    [DecidableEq F] {P₀ : CombPolytope F₀} {P : CombPolytope F} (h : IsRawCodimTwoShaving P₀ P) :
    IsObtainedByCodimTwoShavings P₀ P := by
  induction h with
  | base => exact IsObtainedByCodimTwoShavings.refl P₀
  | shaveFace _ hσ hcard ih => exact ih.shaveFace hσ hcard

/-- Every codimension-`2` shaving sequence is a general face-shaving sequence. -/
theorem IsObtainedByCodimTwoShavings.isObtainedByFaceShavings {F₁ F₂ : Type} [DecidableEq F₁]
    {P : CombPolytope F₁} {Q : CombPolytope F₂} (h : IsObtainedByCodimTwoShavings P Q) :
    IsObtainedByFaceShavings P Q := by
  induction h with
  | of_equiv he => exact IsObtainedByFaceShavings.of_isCombEquiv he
  | shaveFace _ hσ hcard ih => exact ih.shaveFace hσ hcard.ge
  | trans_equiv _ he ih => exact ih.trans_isCombEquiv he

/-- Every raw cube shaving is a raw codimension-`2` shaving of `cubeCombPolytope P.dim`. -/
theorem IsRawCubeShaving.isRawCodimTwoShaving {F : Type} [DecidableEq F]
    {P : CombPolytope F} (h : IsRawCubeShaving P) :
    IsRawCodimTwoShaving (cubeCombPolytope P.dim) P := by
  induction h with
  | cube n => rw [dim_cubeCombPolytope]; exact IsRawCodimTwoShaving.base
  | shaveFace _ hσ hcard ih => rw [dim_shaveFace]; exact ih.shaveFace hσ hcard

/-- Every polytope in `\mathcal{P}^{cube}` is obtained from `cubeCombPolytope P.dim` by general
face shavings. -/
theorem InCubeShavingClass.isObtainedByFaceShavings {F : Type*} {P : CombPolytope F}
    (h : P.InCubeShavingClass) : IsObtainedByFaceShavings (cubeCombPolytope P.dim) P := by
  obtain ⟨F₀, hdec, P₀, hraw, he⟩ := inCubeShavingClass_iff.mp h
  rw [← he.dim_eq]
  exact ⟨F₀, hdec, P₀, hraw.isRawCodimTwoShaving.isRawFaceShaving, he⟩

/-- Non-identity positive witness for `IsObtainedByFaceShavings`: shaving an edge of `I³`. -/
theorem isObtainedByFaceShavings_shaveFace_cubeCombPolytope_three :
    IsObtainedByFaceShavings (cubeCombPolytope 3)
      ((cubeCombPolytope 3).shaveFace ({(0, 0), (1, 0)} : Finset (Fin 3 × Fin 2))) :=
  (IsObtainedByFaceShavings.refl (cubeCombPolytope 3)).shaveFace
    (mem_nerve_cubeCombPolytope_iff.mpr (by decide)) (by decide)

/-- Shaving an edge of `I³` changes the facet count, so the result is not combinatorially
equivalent to `I³`. -/
theorem not_isCombEquiv_cubeCombPolytope_three_shaveFace :
    ¬ IsCombEquiv (cubeCombPolytope 3)
        ((cubeCombPolytope 3).shaveFace ({(0, 0), (1, 0)} : Finset (Fin 3 × Fin 2))) := fun h ↦ by
  obtain ⟨e⟩ := isCombEquiv_iff.mp h
  exact absurd (Fintype.card_congr e.facetEquiv) (by decide)

/-- Non-tautology witness for `IsObtainedByFaceShavings`: `I²` cannot be obtained from `I¹`. -/
theorem not_isObtainedByFaceShavings_cubeCombPolytope_one_two :
    ¬ IsObtainedByFaceShavings (cubeCombPolytope 1) (cubeCombPolytope 2) := fun h ↦ by
  have hdim := h.dim_eq; simp at hdim

/-- Separation witness: shaving a vertex of `I³` lies in `IsObtainedByFaceShavings` from `I³`,
yet is not flag (hence cannot belong to `\mathcal{P}^{cube}`). -/
theorem exists_isObtainedByFaceShavings_not_isFlagPolytope :
    ∃ Q : CombPolytope (Option (Fin 3 × Fin 2)),
      IsObtainedByFaceShavings (cubeCombPolytope 3) Q ∧ ¬ Q.IsFlagPolytope := by
  let σ : Finset (Fin 3 × Fin 2) := {(0, 0), (1, 0), (2, 0)}
  have hσ : σ ∈ (cubeCombPolytope 3).nerve := mem_nerve_cubeCombPolytope_iff.mpr (by decide)
  exact ⟨(cubeCombPolytope 3).shaveFace σ,
    (IsObtainedByFaceShavings.refl (cubeCombPolytope 3)).shaveFace hσ (by decide),
    not_isFlagPolytope_shaveFace_cubeCombPolytope_three_vertex⟩

end IteratedShavings

/-! ### 2. Explicit list-driven iterated face shaving (`shaveFaceList`) -/

section ShaveFaceList

universe u v

/-- Facet carrier type obtained after iterating `L.length` `Option` extensions on `F`. -/
@[expose] def ShaveFaceListCarrier {α : Type*} : Type u → List α → Type u
  | F, [] => F
  | F, _ :: Js => ShaveFaceListCarrier (Option F) Js

/-- Computable decidable equality on `ShaveFaceListCarrier F L`. -/
instance instDecidableEqShaveFaceListCarrier {α : Type*} :
    ∀ (F : Type u) [DecidableEq F] (L : List α), DecidableEq (ShaveFaceListCarrier F L)
  | F, _, [] => inferInstanceAs (DecidableEq F)
  | F, _, _ :: Js => instDecidableEqShaveFaceListCarrier (Option F) Js

/-- Iterated face shaving of `P : CombPolytope F` along a list `L : List (Finset F₀)` embedded
into `F` via `emb : F₀ ↪ F`. -/
@[expose] def shaveFaceListAux {F₀ : Type*} :
    ∀ {F : Type u} [DecidableEq F], CombPolytope F → (F₀ ↪ F) → ∀ (L : List (Finset F₀)),
      CombPolytope (ShaveFaceListCarrier F L)
  | _, _, P, _, [] => P
  | _, _, P, emb, J :: Js =>
    shaveFaceListAux (P.shaveFace (J.map emb)) (emb.trans Function.Embedding.some) Js

/-- Iterated face shaving of `P : CombPolytope F` along a list `L : List (Finset F)` of face
subsets of `P`. -/
def shaveFaceList {F : Type u} [DecidableEq F] (P : CombPolytope F) (L : List (Finset F)) :
    CombPolytope (ShaveFaceListCarrier F L) :=
  shaveFaceListAux P (Function.Embedding.refl F) L

/-- Definitional unfolding of `CombPolytope.shaveFaceList`. -/
theorem shaveFaceList_def {F : Type u} [DecidableEq F] (P : CombPolytope F) (L : List (Finset F)) :
    shaveFaceList P L = shaveFaceListAux P (Function.Embedding.refl F) L := by rfl

/-- Shaving along the empty list leaves `P` unchanged. -/
@[simp]
theorem shaveFaceList_nil {F : Type u} [DecidableEq F] (P : CombPolytope F) :
    shaveFaceList P [] = P := by rfl

/-- Dimension is preserved by `shaveFaceListAux`. -/
@[simp, grind =]
theorem dim_shaveFaceListAux {F₀ : Type*} :
    ∀ {F : Type u} [DecidableEq F] (P : CombPolytope F) (emb : F₀ ↪ F) (L : List (Finset F₀)),
      (shaveFaceListAux P emb L).dim = P.dim
  | _, _, _, _, [] => rfl
  | _, _, P, emb, J :: Js =>
    (dim_shaveFaceListAux (P.shaveFace (J.map emb)) _ Js).trans (dim_shaveFace P _)

/-- Dimension is preserved by `shaveFaceList`. -/
@[simp, grind =]
theorem dim_shaveFaceList {F : Type u} [DecidableEq F] (P : CombPolytope F) (L : List (Finset F)) :
    (shaveFaceList P L).dim = P.dim :=
  dim_shaveFaceListAux P (Function.Embedding.refl F) L

/-- Admissibility of an embedded list `L : List (Finset F₀)` of face shavings (every shaved subset
lies in the current nerve and has cardinality `≥ 2`). -/
def IsAdmissibleShaveListAux {F₀ : Type*} :
    ∀ {F : Type u} [DecidableEq F], CombPolytope F → (F₀ ↪ F) → List (Finset F₀) → Prop
  | _, _, _, _, [] => True
  | _, _, P, emb, J :: Js =>
    J.map emb ∈ P.nerve ∧ 2 ≤ (J.map emb).card ∧
      IsAdmissibleShaveListAux (P.shaveFace (J.map emb)) (emb.trans Function.Embedding.some) Js

/-- Admissibility of a list `L : List (Finset F)` of face shavings on `P`. -/
def IsAdmissibleShaveList {F : Type u} [DecidableEq F] (P : CombPolytope F)
    (L : List (Finset F)) : Prop :=
  IsAdmissibleShaveListAux P (Function.Embedding.refl F) L

/-- Definitional unfolding of `CombPolytope.IsAdmissibleShaveList`. -/
theorem isAdmissibleShaveList_def {F : Type u} [DecidableEq F] (P : CombPolytope F)
    (L : List (Finset F)) :
    IsAdmissibleShaveList P L = IsAdmissibleShaveListAux P (Function.Embedding.refl F) L := by rfl

/-- Equivalence unfolding `CombPolytope.IsAdmissibleShaveList`. -/
@[simp, grind =]
theorem isAdmissibleShaveList_iff {F : Type u} [DecidableEq F] {P : CombPolytope F}
    {L : List (Finset F)} :
    IsAdmissibleShaveList P L ↔ IsAdmissibleShaveListAux P (Function.Embedding.refl F) L := Iff.rfl

/-- Admissibility of an embedded list `L : List (Finset F₀)` of codimension-`2` face shavings
(every shaved subset lies in the current nerve and has cardinality `2`). -/
def IsCodimTwoShaveListAux {F₀ : Type*} :
    ∀ {F : Type u} [DecidableEq F], CombPolytope F → (F₀ ↪ F) → List (Finset F₀) → Prop
  | _, _, _, _, [] => True
  | _, _, P, emb, J :: Js =>
    J.map emb ∈ P.nerve ∧ (J.map emb).card = 2 ∧
      IsCodimTwoShaveListAux (P.shaveFace (J.map emb)) (emb.trans Function.Embedding.some) Js

/-- Admissibility of a list `L : List (Finset F)` of codimension-`2` face shavings on `P`. -/
def IsCodimTwoShaveList {F : Type u} [DecidableEq F] (P : CombPolytope F)
    (L : List (Finset F)) : Prop :=
  IsCodimTwoShaveListAux P (Function.Embedding.refl F) L

/-- Definitional unfolding of `CombPolytope.IsCodimTwoShaveList`. -/
theorem isCodimTwoShaveList_def {F : Type u} [DecidableEq F] (P : CombPolytope F)
    (L : List (Finset F)) :
    IsCodimTwoShaveList P L = IsCodimTwoShaveListAux P (Function.Embedding.refl F) L := by rfl

/-- Equivalence unfolding `CombPolytope.IsCodimTwoShaveList`. -/
@[simp, grind =]
theorem isCodimTwoShaveList_iff {F : Type u} [DecidableEq F] {P : CombPolytope F}
    {L : List (Finset F)} :
    IsCodimTwoShaveList P L ↔ IsCodimTwoShaveListAux P (Function.Embedding.refl F) L := Iff.rfl

/-- Every admissible shave list produces a raw face shaving. -/
theorem IsAdmissibleShaveListAux.isRawFaceShaving {F₀ : Type*} :
    ∀ {F : Type u} [DecidableEq F] {P : CombPolytope F} {emb : F₀ ↪ F} {L : List (Finset F₀)},
      IsAdmissibleShaveListAux P emb L → IsRawFaceShaving P (shaveFaceListAux P emb L)
  | _, _, _, _, [], _ => IsRawFaceShaving.base
  | _, _, _, _, _ :: _, ⟨hJ, hcard, hrest⟩ =>
    (IsRawFaceShaving.base.shaveFace hJ hcard).trans hrest.isRawFaceShaving

/-- Every admissible shave list on `P` produces a raw face shaving of `P`. -/
theorem IsAdmissibleShaveList.isRawFaceShaving {F : Type u} [DecidableEq F] {P : CombPolytope F}
    {L : List (Finset F)} (h : IsAdmissibleShaveList P L) :
    IsRawFaceShaving P (shaveFaceList P L) :=
  IsAdmissibleShaveListAux.isRawFaceShaving h

/-- Every admissible shave list on `P` produces a polytope obtained from `P` by face shavings. -/
theorem IsAdmissibleShaveList.isObtainedByFaceShavings {F : Type u} [DecidableEq F]
    {P : CombPolytope F} {L : List (Finset F)} (h : IsAdmissibleShaveList P L) :
    IsObtainedByFaceShavings P (shaveFaceList P L) :=
  h.isRawFaceShaving.isObtainedByFaceShavings

/-- Every codimension-`2` shave list produces a raw codimension-`2` shaving. -/
theorem IsCodimTwoShaveListAux.isRawCodimTwoShaving {F₀ : Type*} :
    ∀ {F : Type u} [DecidableEq F] {P : CombPolytope F} {emb : F₀ ↪ F} {L : List (Finset F₀)},
      IsCodimTwoShaveListAux P emb L → IsRawCodimTwoShaving P (shaveFaceListAux P emb L)
  | _, _, _, _, [], _ => IsRawCodimTwoShaving.base
  | _, _, _, _, _ :: _, ⟨hJ, hcard, hrest⟩ =>
    (IsRawCodimTwoShaving.base.shaveFace hJ hcard).trans hrest.isRawCodimTwoShaving

/-- Every codimension-`2` shave list on `P` produces a raw codimension-`2` shaving of `P`. -/
theorem IsCodimTwoShaveList.isRawCodimTwoShaving {F : Type u} [DecidableEq F] {P : CombPolytope F}
    {L : List (Finset F)} (h : IsCodimTwoShaveList P L) :
    IsRawCodimTwoShaving P (shaveFaceList P L) :=
  IsCodimTwoShaveListAux.isRawCodimTwoShaving h

/-- Every `Type`-level codimension-`2` shave list yields `IsObtainedByCodimTwoShavings`. -/
theorem IsCodimTwoShaveList.isObtainedByCodimTwoShavings {F : Type} [DecidableEq F]
    {P : CombPolytope F} {L : List (Finset F)} (h : IsCodimTwoShaveList P L) :
    IsObtainedByCodimTwoShavings P (shaveFaceList P L) :=
  h.isRawCodimTwoShaving.isObtainedByCodimTwoShavings

/-- Every codimension-`2` shave list on `cubeCombPolytope n` lies in `\mathcal{P}^{cube}`. -/
theorem IsCodimTwoShaveList.inCubeShavingClass {n : ℕ} {L : List (Finset (Fin n × Fin 2))}
    (h : IsCodimTwoShaveList (cubeCombPolytope n) L) :
    (shaveFaceList (cubeCombPolytope n) L).InCubeShavingClass := by
  rw [inCubeShavingClass_iff_isObtainedByCodimTwoShavings, dim_shaveFaceList, dim_cubeCombPolytope]
  exact h.isObtainedByCodimTwoShavings

private theorem map_optionCongr_trans_some {F₀₁ F₀₂ F₁ F₂ : Type*}
    (e : F₁ ≃ F₂) (emb₁ : F₀₁ ↪ F₁) (emb₂ : F₀₂ ↪ F₂)
    {Js₁ : List (Finset F₀₁)} {Js₂ : List (Finset F₀₂)}
    (hJs : Js₁.map (fun J ↦ (J.map emb₁).map e.toEmbedding) = Js₂.map (fun J ↦ J.map emb₂)) :
    Js₁.map (fun J ↦ (J.map (emb₁.trans Function.Embedding.some)).map
        (Equiv.optionCongr e).toEmbedding) =
      Js₂.map (fun J ↦ J.map (emb₂.trans Function.Embedding.some)) := by
  have h1 : Js₁.map (fun J ↦ (J.map (emb₁.trans Function.Embedding.some)).map
      (Equiv.optionCongr e).toEmbedding) =
      (Js₁.map (fun J ↦ (J.map emb₁).map e.toEmbedding)).map
        (Finset.map Function.Embedding.some) := by
    rw [List.map_map]
    refine List.map_congr_left fun J _ ↦ ?_
    ext (_ | y) <;> simp [Finset.mem_map, Equiv.optionCongr]
  have h2 : Js₂.map (fun J ↦ J.map (emb₂.trans Function.Embedding.some)) =
      (Js₂.map (fun J ↦ J.map emb₂)).map (Finset.map Function.Embedding.some) := by
    rw [List.map_map]
    refine List.map_congr_left fun J _ ↦ (Finset.map_map _ _ _).symm
  rw [h1, h2, hJs]

/-- `CombPolytope.shaveFaceListAux` is compatible with facet relabeling along any bijection
`e : F₁ ≃ F₂`. -/
theorem isCombEquiv_shaveFaceListAux {F₀₁ F₀₂ : Type*} :
    ∀ {F₁ : Type u} {F₂ : Type v} [DecidableEq F₁] [DecidableEq F₂]
      {P₁ : CombPolytope F₁} {P₂ : CombPolytope F₂} (e : F₁ ≃ F₂),
      P₁.mapEquiv e = P₂ →
      ∀ (emb₁ : F₀₁ ↪ F₁) (emb₂ : F₀₂ ↪ F₂)
        (L₁ : List (Finset F₀₁)) (L₂ : List (Finset F₀₂)),
        L₁.map (fun J ↦ (J.map emb₁).map e.toEmbedding) = L₂.map (fun J ↦ J.map emb₂) →
        IsCombEquiv (shaveFaceListAux P₁ emb₁ L₁) (shaveFaceListAux P₂ emb₂ L₂)
  | _, _, _, _, P₁, P₂, e, hP, _, _, [], [], _ =>
    isCombEquiv_iff.mpr ⟨⟨e, by simp [shaveFaceListAux, ← hP, dim_mapEquiv], hP⟩⟩
  | _, _, _, _, _, _, _, _, _, _, _ :: _, [], hL => by cases hL
  | _, _, _, _, _, _, _, _, _, _, [], _ :: _, hL => by cases hL
  | _, _, _, _, P₁, P₂, e, hP, emb₁, emb₂, J₁ :: Js₁, J₂ :: Js₂, hL => by
    simp only [List.map_cons, List.cons.injEq] at hL
    obtain ⟨hJ, hJs⟩ := hL
    have hP_step : (P₁.shaveFace (J₁.map emb₁)).mapEquiv (Equiv.optionCongr e) =
        P₂.shaveFace (J₂.map emb₂) := by
      rw [← shaveFace_mapEquiv P₁ e (J₁.map emb₁), hP, hJ]
    exact isCombEquiv_shaveFaceListAux (Equiv.optionCongr e) hP_step
      (emb₁.trans Function.Embedding.some) (emb₂.trans Function.Embedding.some) Js₁ Js₂
      (map_optionCongr_trans_some e emb₁ emb₂ hJs)

/-- `CombPolytope.IsAdmissibleShaveListAux` is invariant under facet relabeling. -/
theorem isAdmissibleShaveListAux_iff_of_mapEquiv {F₀₁ F₀₂ : Type*} :
    ∀ {F₁ : Type u} {F₂ : Type v} [DecidableEq F₁] [DecidableEq F₂]
      {P₁ : CombPolytope F₁} {P₂ : CombPolytope F₂} (e : F₁ ≃ F₂),
      P₁.mapEquiv e = P₂ →
      ∀ (emb₁ : F₀₁ ↪ F₁) (emb₂ : F₀₂ ↪ F₂)
        (L₁ : List (Finset F₀₁)) (L₂ : List (Finset F₀₂)),
        L₁.map (fun J ↦ (J.map emb₁).map e.toEmbedding) = L₂.map (fun J ↦ J.map emb₂) →
        (IsAdmissibleShaveListAux P₁ emb₁ L₁ ↔ IsAdmissibleShaveListAux P₂ emb₂ L₂)
  | _, _, _, _, _, _, _, _, _, _, [], [], _ => Iff.rfl
  | _, _, _, _, _, _, _, _, _, _, _ :: _, [], hL => by cases hL
  | _, _, _, _, _, _, _, _, _, _, [], _ :: _, hL => by cases hL
  | _, _, _, _, P₁, P₂, e, hP, emb₁, emb₂, J₁ :: Js₁, J₂ :: Js₂, hL => by
    simp only [List.map_cons, List.cons.injEq] at hL
    obtain ⟨hJ, hJs⟩ := hL
    simp only [IsAdmissibleShaveListAux]
    have hJ_nerve : J₁.map emb₁ ∈ P₁.nerve ↔ J₂.map emb₂ ∈ P₂.nerve := by
      rw [← hP, ← hJ, map_mem_nerve_mapEquiv_iff]
    have hJ_card : (J₁.map emb₁).card = (J₂.map emb₂).card := by
      rw [← hJ]; exact (Finset.card_map e.toEmbedding).symm
    have hP_step : (P₁.shaveFace (J₁.map emb₁)).mapEquiv (Equiv.optionCongr e) =
        P₂.shaveFace (J₂.map emb₂) := by
      rw [← shaveFace_mapEquiv P₁ e (J₁.map emb₁), hP, hJ]
    have h_step := isAdmissibleShaveListAux_iff_of_mapEquiv (Equiv.optionCongr e) hP_step
      (emb₁.trans Function.Embedding.some) (emb₂.trans Function.Embedding.some) Js₁ Js₂
      (map_optionCongr_trans_some e emb₁ emb₂ hJs)
    rw [hJ_nerve, hJ_card, h_step]

/-- `CombPolytope.IsCodimTwoShaveListAux` is invariant under facet relabeling. -/
theorem isCodimTwoShaveListAux_iff_of_mapEquiv {F₀₁ F₀₂ : Type*} :
    ∀ {F₁ : Type u} {F₂ : Type v} [DecidableEq F₁] [DecidableEq F₂]
      {P₁ : CombPolytope F₁} {P₂ : CombPolytope F₂} (e : F₁ ≃ F₂),
      P₁.mapEquiv e = P₂ →
      ∀ (emb₁ : F₀₁ ↪ F₁) (emb₂ : F₀₂ ↪ F₂)
        (L₁ : List (Finset F₀₁)) (L₂ : List (Finset F₀₂)),
        L₁.map (fun J ↦ (J.map emb₁).map e.toEmbedding) = L₂.map (fun J ↦ J.map emb₂) →
        (IsCodimTwoShaveListAux P₁ emb₁ L₁ ↔ IsCodimTwoShaveListAux P₂ emb₂ L₂)
  | _, _, _, _, _, _, _, _, _, _, [], [], _ => Iff.rfl
  | _, _, _, _, _, _, _, _, _, _, _ :: _, [], hL => by cases hL
  | _, _, _, _, _, _, _, _, _, _, [], _ :: _, hL => by cases hL
  | _, _, _, _, P₁, P₂, e, hP, emb₁, emb₂, J₁ :: Js₁, J₂ :: Js₂, hL => by
    simp only [List.map_cons, List.cons.injEq] at hL
    obtain ⟨hJ, hJs⟩ := hL
    simp only [IsCodimTwoShaveListAux]
    have hJ_nerve : J₁.map emb₁ ∈ P₁.nerve ↔ J₂.map emb₂ ∈ P₂.nerve := by
      rw [← hP, ← hJ, map_mem_nerve_mapEquiv_iff]
    have hJ_card : (J₁.map emb₁).card = (J₂.map emb₂).card := by
      rw [← hJ]; exact (Finset.card_map e.toEmbedding).symm
    have hP_step : (P₁.shaveFace (J₁.map emb₁)).mapEquiv (Equiv.optionCongr e) =
        P₂.shaveFace (J₂.map emb₂) := by
      rw [← shaveFace_mapEquiv P₁ e (J₁.map emb₁), hP, hJ]
    have h_step := isCodimTwoShaveListAux_iff_of_mapEquiv (Equiv.optionCongr e) hP_step
      (emb₁.trans Function.Embedding.some) (emb₂.trans Function.Embedding.some) Js₁ Js₂
      (map_optionCongr_trans_some e emb₁ emb₂ hJs)
    rw [hJ_nerve, hJ_card, h_step]

/-- Non-vacuity witness for `IsCodimTwoShaveList`: shaving an edge of `I³`. -/
theorem isCodimTwoShaveList_cubeCombPolytope_three_singleton :
    IsCodimTwoShaveList (cubeCombPolytope 3) [{(0, 0), (1, 0)}] := by
  rw [isCodimTwoShaveList_iff]
  refine ⟨by simp [mem_nerve_cubeCombPolytope_iff], by decide, trivial⟩

/-- Non-tautology witness for `IsCodimTwoShaveList`: `[∅]` is not a codimension-`2` shave list. -/
theorem not_isCodimTwoShaveList_cubeCombPolytope_three_empty :
    ¬ IsCodimTwoShaveList (cubeCombPolytope 3) [∅] := by
  rw [isCodimTwoShaveList_iff]
  rintro ⟨_, hcard, _⟩; simp at hcard

/-- Non-vacuity witness for `IsAdmissibleShaveList`: shaving an edge of `I³`. -/
theorem isAdmissibleShaveList_cubeCombPolytope_three_singleton :
    IsAdmissibleShaveList (cubeCombPolytope 3) [{(0, 0), (1, 0)}] := by
  rw [isAdmissibleShaveList_iff]
  refine ⟨by simp [mem_nerve_cubeCombPolytope_iff], by decide, trivial⟩

/-- Non-tautology witness for `IsAdmissibleShaveList`: `[∅]` is not an admissible shave list. -/
theorem not_isAdmissibleShaveList_cubeCombPolytope_three_empty :
    ¬ IsAdmissibleShaveList (cubeCombPolytope 3) [∅] := by
  rw [isAdmissibleShaveList_iff]
  rintro ⟨_, hcard, _⟩; simp at hcard

end ShaveFaceList

/-! ### 3. Geometric hyperplane shaving bridge -/

section GeomShaveFace

variable {V F : Type*} [AddCommMonoid V] [Module ℝ V]

/-- Geometric carrier of a hyperplane shaving `{x ∈ P_set | l_G x ≤ 1 - ε}`. -/
def geomShaveCarrier (P_set : Set V) (l_G : V →ₗ[ℝ] ℝ) (ε : ℝ) : Set V :=
  {x : V | x ∈ P_set ∧ l_G x ≤ 1 - ε}

/-- Definitional unfolding of `CombPolytope.geomShaveCarrier`. -/
theorem geomShaveCarrier_def (P_set : Set V) (l_G : V →ₗ[ℝ] ℝ) (ε : ℝ) :
    geomShaveCarrier P_set l_G ε = {x : V | x ∈ P_set ∧ l_G x ≤ 1 - ε} := by rfl

/-- Membership in `geomShaveCarrier`. -/
@[simp, grind =]
theorem mem_geomShaveCarrier_iff {P_set : Set V} {l_G : V →ₗ[ℝ] ℝ} {ε : ℝ} {x : V} :
    x ∈ geomShaveCarrier P_set l_G ε ↔ x ∈ P_set ∧ l_G x ≤ 1 - ε := Iff.rfl

/-- Facet subsets of the shaved geometric polytope indexed by `Option F`: `none` is the new
hyperplane section `{x ∈ P_set | l_G x = 1 - ε}` and `some i` is the restricted old facet
`F_set i ∩ geomShaveCarrier P_set l_G ε`. -/
def geomShaveFacet (P_set : Set V) (F_set : F → Set V) (l_G : V →ₗ[ℝ] ℝ) (ε : ℝ) :
    Option F → Set V
  | none => {x : V | x ∈ P_set ∧ l_G x = 1 - ε}
  | some i => {x : V | x ∈ geomShaveCarrier P_set l_G ε ∧ x ∈ F_set i}

/-- Definitional unfolding of `CombPolytope.geomShaveFacet`. -/
theorem geomShaveFacet_def (P_set : Set V) (F_set : F → Set V) (l_G : V →ₗ[ℝ] ℝ) (ε : ℝ)
    (w : Option F) :
    geomShaveFacet P_set F_set l_G ε w =
      match w with
      | none => {x : V | x ∈ P_set ∧ l_G x = 1 - ε}
      | some i => {x : V | x ∈ geomShaveCarrier P_set l_G ε ∧ x ∈ F_set i} := by rfl

/-- Membership in the new section facet `geomShaveFacet P_set F_set l_G ε none`. -/
@[simp, grind =]
theorem mem_geomShaveFacet_none_iff {P_set : Set V} {F_set : F → Set V} {l_G : V →ₗ[ℝ] ℝ}
    {ε : ℝ} {x : V} :
    x ∈ geomShaveFacet P_set F_set l_G ε none ↔ x ∈ P_set ∧ l_G x = 1 - ε := Iff.rfl

/-- Membership in a restricted old facet `geomShaveFacet P_set F_set l_G ε (some i)`. -/
@[simp, grind =]
theorem mem_geomShaveFacet_some_iff {P_set : Set V} {F_set : F → Set V} {l_G : V →ₗ[ℝ] ℝ}
    {ε : ℝ} {i : F} {x : V} :
    x ∈ geomShaveFacet P_set F_set l_G ε (some i) ↔
      x ∈ geomShaveCarrier P_set l_G ε ∧ x ∈ F_set i := Iff.rfl

/-- Intersection of the facet collection `K : Finset (Option F)` inside the shaved geometric
polytope `geomShaveCarrier P_set l_G ε`. -/
def geomShaveFaceSet (P_set : Set V) (F_set : F → Set V) (l_G : V →ₗ[ℝ] ℝ) (ε : ℝ)
    (K : Finset (Option F)) : Set V :=
  {x : V | x ∈ geomShaveCarrier P_set l_G ε ∧ ∀ w ∈ K, x ∈ geomShaveFacet P_set F_set l_G ε w}

/-- Definitional unfolding of `CombPolytope.geomShaveFaceSet`. -/
theorem geomShaveFaceSet_def (P_set : Set V) (F_set : F → Set V) (l_G : V →ₗ[ℝ] ℝ) (ε : ℝ)
    (K : Finset (Option F)) :
    geomShaveFaceSet P_set F_set l_G ε K =
      {x : V | x ∈ geomShaveCarrier P_set l_G ε ∧
        ∀ w ∈ K, x ∈ geomShaveFacet P_set F_set l_G ε w} := by rfl

/-- Membership characterization for `geomShaveFaceSet`. -/
@[simp, grind =]
theorem mem_geomShaveFaceSet_iff {P_set : Set V} {F_set : F → Set V} {l_G : V →ₗ[ℝ] ℝ} {ε : ℝ}
    {K : Finset (Option F)} {x : V} :
    x ∈ geomShaveFaceSet P_set F_set l_G ε K ↔
      x ∈ P_set ∧ l_G x ≤ 1 - ε ∧ (none ∈ K → l_G x = 1 - ε) ∧
        ∀ i ∈ K.eraseNone, x ∈ F_set i := by
  simp only [geomShaveFaceSet, geomShaveCarrier, Set.mem_ofPred_eq, Finset.mem_eraseNone]
  refine ⟨fun ⟨⟨hxP, hle⟩, hK⟩ ↦ ⟨hxP, hle, fun hnone ↦ (hK none hnone).2,
    fun i hi ↦ (hK (some i) hi).2⟩, ?_⟩
  rintro ⟨hxP, hle, hnone, hsome⟩
  refine ⟨⟨hxP, hle⟩, fun w hw ↦ ?_⟩
  rcases w with _ | i
  · exact ⟨hxP, hnone hw⟩
  · exact ⟨⟨hxP, hle⟩, hsome i hw⟩

/-- Proposition (geometric-to-combinatorial shaving bridge): given a convex polytope `P_set ⊆ V`
with convex facets `F_set i` whose nonempty intersections match a downward-closed nerve `P.nerve`,
and a linear functional `l_G : V →ₗ[ℝ] ℝ` taking value `1` on the face `G = ⋂_{j ∈ σ} F_set j`,
if `ε > 0` separates `G` from every face not contained in `G` (`l_G ≤ 1 - ε` somewhere) and
strictly separates every face disjoint from `G` (`l_G < 1 - ε` everywhere), then a facet collection
`K : Finset (Option F)` has nonempty intersection in the shaved polytope iff
`K ∈ (P.shaveFace σ).nerve`. -/
theorem nonempty_geomShaveFaceSet_iff_mem_nerve_shaveFace [DecidableEq F]
    {P : CombPolytope F} (hP : P.IsDownwardClosed)
    {σ : Finset F} {P_set : Set V} {F_set : F → Set V} {l_G : V →ₗ[ℝ] ℝ} {ε : ℝ}
    (hε : 0 < ε)
    (hP_conv : Convex ℝ P_set) (hF_conv : ∀ i : F, Convex ℝ (F_set i))
    (hG_eq : ∀ x ∈ P_set, (∀ j ∈ σ, x ∈ F_set j) → l_G x = 1)
    (hnerve : ∀ I : Finset F,
      ({x : V | x ∈ P_set ∧ ∀ i ∈ I, x ∈ F_set i}).Nonempty ↔ I ∈ P.nerve)
    (hsep_not_sub : ∀ I ∈ P.nerve, ¬ σ ⊆ I →
      ∃ x ∈ P_set, (∀ i ∈ I, x ∈ F_set i) ∧ l_G x ≤ 1 - ε)
    (hsep_disj : ∀ I : Finset F, I ∪ σ ∉ P.nerve →
      ∀ x ∈ P_set, (∀ i ∈ I, x ∈ F_set i) → l_G x < 1 - ε)
    (K : Finset (Option F)) :
    (geomShaveFaceSet P_set F_set l_G ε K).Nonempty ↔ K ∈ (P.shaveFace σ).nerve := by
  rw [mem_nerve_shaveFace_iff]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hxP, hle, hnone_eq, hxI⟩ := mem_geomShaveFaceSet_iff.mp hx
    have hσI : ¬ σ ⊆ K.eraseNone := fun hsub ↦ by
      have h1 : l_G x = 1 := hG_eq x hxP fun j hj ↦ hxI j (hsub hj)
      linarith
    by_cases hnone : none ∈ K
    · refine Or.inr ⟨hnone, hσI, ?_⟩
      by_contra hnot
      have hlt := hsep_disj K.eraseNone hnot x hxP hxI
      have heq := hnone_eq hnone
      linarith
    · exact Or.inl ⟨hnone, hσI, (hnerve K.eraseNone).mp ⟨x, hxP, hxI⟩⟩
  · rintro (⟨hnone, hσI, hI⟩ | ⟨hnone, hσI, hIσ⟩)
    · obtain ⟨x, hxP, hxI, hle⟩ := hsep_not_sub K.eraseNone hI hσI
      exact ⟨x, mem_geomShaveFaceSet_iff.mpr ⟨hxP, hle, fun h ↦ (hnone h).elim, hxI⟩⟩
    · have hI : K.eraseNone ∈ P.nerve := isDownwardClosed_iff.mp hP hIσ Finset.subset_union_left
      obtain ⟨x₀, hx₀P, hx₀I, hle₀⟩ := hsep_not_sub K.eraseNone hI hσI
      obtain ⟨y, hyP, hyIσ⟩ := (hnerve (K.eraseNone ∪ σ)).mpr hIσ
      have hyσ : ∀ j ∈ σ, y ∈ F_set j := fun j hj ↦ hyIσ j (Finset.mem_union_right _ hj)
      have hyI : ∀ i ∈ K.eraseNone, y ∈ F_set i := fun i hi ↦ hyIσ i (Finset.mem_union_left _ hi)
      have hy1 : l_G y = 1 := hG_eq y hyP hyσ
      have hpos : 0 < 1 - l_G x₀ := by linarith
      let a : ℝ := ε / (1 - l_G x₀)
      let b : ℝ := (1 - ε - l_G x₀) / (1 - l_G x₀)
      have ha : 0 ≤ a := div_nonneg hε.le hpos.le
      have hb : 0 ≤ b := div_nonneg (by linarith) hpos.le
      have hne : 1 - l_G x₀ ≠ 0 := hpos.ne'
      have hab : a + b = 1 := by dsimp [a, b]; field_simp [hne]; ring
      have hval : l_G (a • x₀ + b • y) = 1 - ε := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hy1]
        dsimp [a, b]; field_simp [hne]; ring
      exact ⟨a • x₀ + b • y, mem_geomShaveFaceSet_iff.mpr
        ⟨hP_conv hx₀P hyP ha hb hab, hval.le, fun _ ↦ hval,
          fun i hi ↦ (hF_conv i) (hx₀I i hi) (hyI i hi) ha hb hab⟩⟩

end GeomShaveFace

end CombPolytope
