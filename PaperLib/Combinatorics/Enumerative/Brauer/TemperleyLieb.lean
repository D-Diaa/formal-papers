module

public import TauCeti.Combinatorics.Brauer.Planar
public import TauCeti.Combinatorics.PlanarMatching.Compose
public import TauCeti.Combinatorics.PlanarMatching.Through

import TauCeti.Combinatorics.Brauer.Associativity
import TauCeti.Combinatorics.Brauer.Labelling
import TauCeti.Combinatorics.Brauer.WeightedAssociativity

/-!
# Temperley–Lieb Endomorphism Diagrams and Planar Brauer Composition

This module connects square Temperley–Lieb diagrams `TauCeti.TLDiagram n n` and their vertical
composition `TauCeti.TLDiagram.comp` with planar Brauer diagrams `TauCeti.BrauerDiagram n`,
vertical Brauer stacking `TauCeti.composeDiagram`, and Brauer middle-loop counts
`TauCeti.middleLoopCount`.

Transporting a square Temperley–Lieb diagram along `TLDiagram.toBrauerDiagram` identifies the
Temperley–Lieb through-strand count `TLDiagram.through` with `BrauerDiagram.propagatingNumber`,
determining the bottom-cap and top-cup counts (alongside `TLDiagram.through_le_bottom` and
`TLDiagram.even_bottom_sub_through`) and characterizing full through-strand count via
`permToBrauer 1`. To analyze vertical composition without path casework, we introduce arc-constant
boundary labellings `PaperLib.PlanarMatching.IsConstantOnArcs` together with pair-inserted
labellings `PaperLib.PlanarMatching.insertPairLabel` and palindromic middle extensions
`PaperLib.PlanarMatching.insertMiddleLabel`, tracking arc-constant state sums across elementary
contractions `TauCeti.PlanarMatching.contract` and iterated middle gluing
`TauCeti.PlanarMatching.glueMiddle`. Specializing to square diagrams—where `TLDiagram.comp f g`
stacks `g` above `f` whereas `composeDiagram D₁ D₂` stacks `D₁` above `D₂`—yields
`(f.comp g).toBrauerDiagram = composeDiagram g.toBrauerDiagram f.toBrauerDiagram`, identifies
`TauCeti.PlanarMatching.glueMiddleCircles` with `middleLoopCount g.toBrauerDiagram
f.toBrauerDiagram`, and gives associativity of `TLDiagram.comp` on square diagrams alongside the
planar-Brauer decomposition `PaperLib.TLDiagram.endEquivPlanarBrauer`.

## Main definitions

- `PaperLib.PlanarMatching.IsConstantOnArcs`, `PaperLib.PlanarMatching.insertPairLabel`,
  `PaperLib.PlanarMatching.insertMiddleLabel`, `PaperLib.TLDiagram.endEquivPlanarBrauer`.

## Main results

- `PaperLib.TLDiagram.isThrough_toBrauerDiagram_inl_iff`,
  `PaperLib.TLDiagram.propagatingNumber_toBrauerDiagram`: agreement of Temperley–Lieb through
  strands and Brauer propagating number.
- `PaperLib.TLDiagram.card_bottomCap_toBrauerDiagram`,
  `PaperLib.TLDiagram.card_topCup_toBrauerDiagram`,
  `PaperLib.TLDiagram.through_eq_self_iff`: cap/cup cardinalities and identity-matching
  characterisation of full through-strand count.
- `PaperLib.PlanarMatching.isConstantOnArcs_insertPairLabel_of_eq`,
  `PaperLib.PlanarMatching.isConstantOnArcs_insertPairLabel_of_partner`,
  `PaperLib.PlanarMatching.isConstantOnArcs_insertPairLabel_of_ne`,
  `PaperLib.PlanarMatching.exists_isConstantOnArcs_insertPairLabel_iff`,
  `PaperLib.PlanarMatching.natCard_isConstantOnArcs_insertPairLabel`,
  `PaperLib.PlanarMatching.exists_isConstantOnArcs_insertMiddleLabel_iff`,
  `PaperLib.PlanarMatching.natCard_isConstantOnArcs_insertMiddleLabel`: arc-constant state sums
  across elementary contractions and iterated middle gluing.
- `PaperLib.TLDiagram.toBrauerDiagram_comp`,
  `PaperLib.PlanarMatching.glueMiddleCircles_append_eq_middleLoopCount`,
  `PaperLib.TLDiagram.circles_comp_eq_add_middleLoopCount`: reversed-order functoriality of
  `toBrauerDiagram` and middle-circle loop rule.
- `PaperLib.BrauerDiagram.IsPlanar.flip`, `PaperLib.BrauerDiagram.isPlanar_flip`: reflection
  invariance of Brauer planarity.
- `PaperLib.TLDiagram.comp_assoc_sq`: associativity of vertical composition on square
  Temperley–Lieb diagrams.
- `PaperLib.TLDiagram.circles_cap_comp_cup`, `PaperLib.TLDiagram.toBrauerDiagram_cap_comp_cup`,
  `PaperLib.TLDiagram.through_cap_comp_cup`,
  `PaperLib.TLDiagram.exists_temperleyLieb_generator_two`: two-strand generator witness on
  `TLDiagram 2 2`.

## References

- L. H. Kauffman, *State models and the Jones polynomial*, Topology **26** (1987), 395–407
  (DOI: 10.1016/0040-9383(87)90009-7).
- L. H. Kauffman and S. Lins, *Temperley–Lieb Recoupling Theory and Invariants of 3-Manifolds*,
  Princeton Univ. Press, 1994 (DOI: 10.1515/9781400882533).
- B. W. Westbury, *The representation theory of the Temperley–Lieb algebras*, Math. Z. **219**
  (1995), 539–565 (DOI: 10.1007/bf02572380).
-/

public section

open Equiv Finset

namespace PaperLib

open TauCeti

/-! ### Propagating Number and Temperley–Lieb Through Strands -/

namespace TLDiagram

open TauCeti.TLDiagram

section Through

private theorem finSumFinRevEquiv_inl_eq_castAdd {n : ℕ} (i : Fin n) :
    finSumFinRevEquiv n n (n + n) rfl (Sum.inl i) = i.castAdd n :=
  Fin.ext (by simp only [finSumFinRevEquiv_inl_val, Fin.val_castAdd])

private theorem le_val_finSumFinRevEquiv_iff {n : ℕ} (y : Fin n ⊕ Fin n) :
    n ≤ (finSumFinRevEquiv n n (n + n) rfl y : ℕ) ↔ y.isLeft = false := by
  rcases y with i | j
  · have hi := i.isLt
    simp only [finSumFinRevEquiv_inl_val, Sum.isLeft_inl, Bool.true_eq_false, iff_false]
    omega
  · simp only [finSumFinRevEquiv_inr_val, Sum.isLeft_inr, iff_true]
    omega

/-- A bottom boundary point of a square Temperley–Lieb diagram lies on a through strand of its
underlying Brauer diagram if and only if its counterclockwise partner lies on the top boundary. -/
theorem isThrough_toBrauerDiagram_inl_iff {n : ℕ} (x : TLDiagram n n) (i : Fin n) :
    x.toBrauerDiagram.IsThrough (Sum.inl i) ↔
      n ≤ (x.matching.1.val (i.castAdd n) : ℕ) := by
  rw [BrauerDiagram.isThrough_def, Sum.isLeft_inl, ne_eq, Bool.not_eq_true,
    ← le_val_finSumFinRevEquiv_iff, finSumFinRevEquiv_toBrauerDiagram_val,
    finSumFinRevEquiv_inl_eq_castAdd]

/-- The Brauer propagating number of the diagram underlying a square Temperley–Lieb diagram agrees
with its Temperley–Lieb through-strand count. -/
@[simp, grind =]
theorem propagatingNumber_toBrauerDiagram {n : ℕ} (x : TLDiagram n n) :
    x.toBrauerDiagram.propagatingNumber = x.through := by
  have hset : x.toBrauerDiagram.bottomThrough =
      ({i : Fin n | n ≤ (x.matching.1.val (i.castAdd n) : ℕ)} : Finset (Fin n)) :=
    Finset.ext_iff.mpr fun i ↦ by
      rw [BrauerDiagram.mem_bottomThrough, mem_filter, isThrough_toBrauerDiagram_inl_iff]
      simp only [mem_univ, true_and]
  rw [BrauerDiagram.propagatingNumber_def, through_def]
  exact congrArg Finset.card hset

/-- The number of capped bottom points in the Brauer diagram underlying `x : TLDiagram n n` equals
`n - x.through` (where `x.through ≤ n` holds unconditionally via `through_le_bottom`). -/
theorem card_bottomCap_toBrauerDiagram {n : ℕ} (x : TLDiagram n n) :
    x.toBrauerDiagram.bottomCap.card = n - x.through := by
  have h := x.toBrauerDiagram.propagatingNumber_add_card_bottomCap
  rw [propagatingNumber_toBrauerDiagram] at h
  omega

/-- The number of cupped top points in the Brauer diagram underlying `x : TLDiagram n n` equals
`n - x.through` (where `x.through ≤ n` holds unconditionally via `through_le_bottom`). -/
theorem card_topCup_toBrauerDiagram {n : ℕ} (x : TLDiagram n n) :
    x.toBrauerDiagram.topCup.card = n - x.through := by
  rw [← BrauerDiagram.card_bottomCap_eq_card_topCup, card_bottomCap_toBrauerDiagram]

/-- A square Temperley–Lieb diagram on `n` strands has through-strand count `n` if and only if its
underlying Brauer diagram is the identity permutation diagram `permToBrauer 1`. -/
theorem through_eq_self_iff {n : ℕ} (x : TLDiagram n n) :
    x.through = n ↔ x.toBrauerDiagram = permToBrauer 1 := by
  rw [← propagatingNumber_toBrauerDiagram x,
    BrauerDiagram.propagatingNumber_eq_iff_exists_eq_permToBrauer]
  refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, fun h ↦ ⟨1, h⟩⟩
  have hplan : (permToBrauer σ).IsPlanar := hσ ▸ x.isPlanar_toBrauerDiagram
  rwa [BrauerDiagram.isPlanar_permToBrauer_iff.mp hplan] at hσ

end Through

end TLDiagram

/-! ### Arc-Constant State Sums Across Contractions and Middle Gluing -/

namespace PlanarMatching

open TauCeti.PlanarMatching

section StateSum

/-- A boundary labelling `ℓ : Fin K → ι` is **constant on arcs** of the planar matching `x` when
the two endpoints of every arc of `x` carry the same label. -/
@[expose] def IsConstantOnArcs {K : ℕ} {ι : Type*} (x : PlanarMatching K) (ℓ : Fin K → ι) : Prop :=
  ∀ z, ℓ (x.1.val z) = ℓ z

/-- Pointwise characterisation of `PaperLib.PlanarMatching.IsConstantOnArcs`. -/
theorem isConstantOnArcs_def {K : ℕ} {ι : Type*} (x : PlanarMatching K) (ℓ : Fin K → ι) :
    IsConstantOnArcs x ℓ ↔ ∀ z, ℓ (x.1.val z) = ℓ z :=
  Iff.rfl

/-- Decidability of `PlanarMatching.IsConstantOnArcs` when equality on `ι` is decidable. -/
instance instDecidableIsConstantOnArcs {K : ℕ} {ι : Type*} [DecidableEq ι]
    (x : PlanarMatching K) (ℓ : Fin K → ι) : Decidable (IsConstantOnArcs x ℓ) :=
  inferInstanceAs (Decidable (∀ z, ℓ (x.1.val z) = ℓ z))

/-- Transporting a planar matching along `K = K'` pulls back arc-constant labellings along
`Fin.cast`. -/
@[simp, grind =]
theorem isConstantOnArcs_cast_iff {K K' : ℕ} {ι : Type*} (h : K = K') (x : PlanarMatching K)
    (ℓ : Fin K' → ι) :
    IsConstantOnArcs (TauCeti.PlanarMatching.cast h x) ℓ ↔
      IsConstantOnArcs x (ℓ ∘ Fin.cast h) := by
  refine ⟨fun hx i ↦ ?_, fun hx j ↦ ?_⟩
  · simpa only [Function.comp_apply, cast_apply_val_apply] using hx (Fin.cast h i)
  · have hj : Fin.cast h (Fin.cast h.symm j) = j := Fin.ext (by simp only [Fin.val_cast])
    rw [← hj, cast_apply_val_apply]
    exact hx (Fin.cast h.symm j)

/-- Non-vacuity witness: on the nested matching of `4` boundary points, `![0, 1, 1, 0]` is constant
on arcs. -/
theorem exists_isConstantOnArcs_nested_two :
    ∃ ℓ : Fin (2 + 2) → Fin 2, IsConstantOnArcs (nested 2) ℓ :=
  ⟨![0, 1, 1, 0], fun z ↦ by rw [nested_val]; fin_cases z <;> decide⟩

/-- Non-tautology witness: on the nested matching of `4` boundary points, `![0, 0, 1, 1]` is not
constant on arcs. -/
theorem exists_not_isConstantOnArcs_nested_two :
    ∃ ℓ : Fin (2 + 2) → Fin 2, ¬ IsConstantOnArcs (nested 2) ℓ :=
  ⟨![0, 0, 1, 1], fun h ↦ by have h0 := h 0; rw [nested_val] at h0; revert h0; decide⟩

/-- Boundary labelling on `Fin (K + 2)` obtained from `ℓ : Fin K → ι` by inserting the common label
`c` at the consecutive points `a.castSucc` and `a.succ` and keeping `ℓ` on the remaining points. -/
@[expose] def insertPairLabel {K : ℕ} {ι : Type*} (a : Fin (K + 1)) (ℓ : Fin K → ι) (c : ι)
    (z : Fin (K + 2)) : ι :=
  if h₁ : (z : ℕ) < a then ℓ ⟨z, by have := a.isLt; omega⟩
  else if h₂ : (z : ℕ) < (a : ℕ) + 2 then c
  else ℓ ⟨(z : ℕ) - 2, by have := z.isLt; omega⟩

/-- Unfolding formula for `PaperLib.PlanarMatching.insertPairLabel`. -/
theorem insertPairLabel_def {K : ℕ} {ι : Type*} (a : Fin (K + 1)) (ℓ : Fin K → ι) (c : ι)
    (z : Fin (K + 2)) :
    insertPairLabel a ℓ c z =
      if h₁ : (z : ℕ) < a then ℓ ⟨z, by have := a.isLt; omega⟩
      else if h₂ : (z : ℕ) < (a : ℕ) + 2 then c
      else ℓ ⟨(z : ℕ) - 2, by have := z.isLt; omega⟩ :=
  rfl

private theorem val_succAbove_succAbove {K : ℕ} (a : Fin (K + 1)) (i : Fin K) :
    (a.castSucc.succAbove (a.succAbove i) : ℕ) =
      if (i : ℕ) < a then (i : ℕ) else (i : ℕ) + 2 := by
  by_cases h : (i : ℕ) < a
  · have h' : i.castSucc < a := by rw [Fin.lt_def, Fin.val_castSucc]; exact h
    rw [Fin.succAbove_of_castSucc_lt a i h', Fin.succAbove_of_castSucc_lt a.castSucc i.castSucc
      (by simpa only [Fin.lt_def, Fin.val_castSucc] using h)]
    simp only [Fin.val_castSucc, h, ↓reduceIte]
  · have h' : a ≤ i.castSucc := by rw [Fin.le_def, Fin.val_castSucc]; omega
    rw [Fin.succAbove_of_le_castSucc a i h', Fin.succAbove_of_le_castSucc a.castSucc i.succ
      (by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega)]
    simp only [Fin.val_succ, h, ↓reduceIte]

/-- `insertPairLabel a ℓ c` assigns label `c` at `a.castSucc`. -/
@[simp, grind =]
theorem insertPairLabel_castSucc {K : ℕ} {ι : Type*} (a : Fin (K + 1)) (ℓ : Fin K → ι)
    (c : ι) : insertPairLabel a ℓ c a.castSucc = c := by
  rw [insertPairLabel_def]
  split_ifs with h₁ h₂
  · simp only [Fin.val_castSucc, lt_irrefl] at h₁
  · rfl
  · simp only [Fin.val_castSucc] at h₂; omega

/-- `insertPairLabel a ℓ c` assigns label `c` at `a.succ`. -/
@[simp, grind =]
theorem insertPairLabel_succ {K : ℕ} {ι : Type*} (a : Fin (K + 1)) (ℓ : Fin K → ι)
    (c : ι) : insertPairLabel a ℓ c a.succ = c := by
  rw [insertPairLabel_def]
  split_ifs with h₁ h₂
  · simp only [Fin.val_succ] at h₁; omega
  · rfl
  · simp only [Fin.val_succ] at h₂; omega

/-- `insertPairLabel a ℓ c` agrees with `ℓ i` on the `i`-th point outside `{a.castSucc, a.succ}`. -/
@[simp, grind =]
theorem insertPairLabel_succAbove_succAbove {K : ℕ} {ι : Type*} (a : Fin (K + 1))
    (ℓ : Fin K → ι) (c : ι) (i : Fin K) :
    insertPairLabel a ℓ c (a.castSucc.succAbove (a.succAbove i)) = ℓ i := by
  have hv := val_succAbove_succAbove a i
  rw [insertPairLabel_def]
  split_ifs with h₁ h₂
  · exact congrArg ℓ (Fin.ext (by dsimp only; split_ifs at hv <;> omega))
  · split_ifs at hv <;> omega
  · exact congrArg ℓ (Fin.ext (by dsimp only; split_ifs at hv <;> omega))

private theorem succAbove_succAbove_ne_succ {K : ℕ} (a : Fin (K + 1)) (i : Fin K) :
    a.castSucc.succAbove (a.succAbove i) ≠ a.succ := fun h ↦ by
  have hv := val_succAbove_succAbove a i
  rw [h, Fin.val_succ] at hv
  split_ifs at hv <;> omega

private theorem eq_or_eq_or_exists_succAbove {K : ℕ} (a : Fin (K + 1)) (z : Fin (K + 2)) :
    z = a.castSucc ∨ z = a.succ ∨
      ∃ i : Fin K, z = a.castSucc.succAbove (a.succAbove i) := by
  by_cases h₁ : (z : ℕ) < a
  · refine Or.inr (Or.inr ⟨⟨z, by have := a.isLt; omega⟩, Fin.ext ?_⟩)
    rw [val_succAbove_succAbove]; simp only [h₁, ↓reduceIte]
  · by_cases h₂ : (z : ℕ) = a
    · exact Or.inl (Fin.ext (by simpa only [Fin.val_castSucc] using h₂))
    · by_cases h₃ : (z : ℕ) = (a : ℕ) + 1
      · exact Or.inr (Or.inl (Fin.ext (by simpa only [Fin.val_succ] using h₃)))
      · refine Or.inr (Or.inr ⟨⟨(z : ℕ) - 2, by have := z.isLt; omega⟩, Fin.ext ?_⟩)
        rw [val_succAbove_succAbove]; dsimp only; split_ifs <;> omega

/-- When `a.castSucc` and `a.succ` are already paired in `x`, `insertPairLabel a ℓ c` is constant
on the arcs of `x` if and only if `ℓ` is constant on the arcs of `x.contract a` (independently of
`c`). -/
theorem isConstantOnArcs_insertPairLabel_of_eq {K : ℕ} {ι : Type*}
    {x : PlanarMatching (K + 2)} {a : Fin (K + 1)} (hloop : x.1.val a.castSucc = a.succ)
    (ℓ : Fin K → ι) (c : ι) :
    IsConstantOnArcs x (insertPairLabel a ℓ c) ↔ IsConstantOnArcs (x.contract a) ℓ := by
  have hloop' : x.1.val a.succ = a.castSucc := x.1.apply_eq_of_apply_eq hloop
  have hskip (i : Fin K) :
      x.1.val (a.castSucc.succAbove (a.succAbove i)) =
        a.castSucc.succAbove (a.succAbove ((x.contract a).1.val i)) := by
    have hne₁ : x.1.val (a.castSucc.succAbove (a.succAbove i)) ≠ a.castSucc := fun h ↦
      succAbove_succAbove_ne_succ a i ((x.1.apply_eq_of_apply_eq h).symm.trans hloop)
    have hne₂ : x.1.val (a.castSucc.succAbove (a.succAbove i)) ≠ a.succ := fun h ↦
      Fin.succAbove_ne a.castSucc (a.succAbove i) ((x.1.apply_eq_of_apply_eq h).symm.trans hloop')
    rw [succAbove_succAbove_contract_val, ite_eq_right hne₁, ite_eq_right hne₂]
  refine ⟨fun hx i ↦ ?_, fun hℓ z ↦ ?_⟩
  · have hi := hx (a.castSucc.succAbove (a.succAbove i))
    rwa [hskip i, insertPairLabel_succAbove_succAbove, insertPairLabel_succAbove_succAbove] at hi
  · rcases eq_or_eq_or_exists_succAbove a z with rfl | rfl | ⟨i, rfl⟩
    · rw [hloop, insertPairLabel_succ, insertPairLabel_castSucc]
    · rw [hloop', insertPairLabel_castSucc, insertPairLabel_succ]
    · rw [hskip i, insertPairLabel_succAbove_succAbove, insertPairLabel_succAbove_succAbove]
      exact hℓ i

private theorem exists_partner_of_ne {K : ℕ} {x : PlanarMatching (K + 2)} {a : Fin (K + 1)}
    (hne : x.1.val a.castSucc ≠ a.succ) :
    (∃ i₀ : Fin K, x.1.val a.castSucc = a.castSucc.succAbove (a.succAbove i₀)) ∧
      ∃ i₁ : Fin K, x.1.val a.succ = a.castSucc.succAbove (a.succAbove i₁) :=
  ⟨(eq_or_eq_or_exists_succAbove a (x.1.val a.castSucc)).elim
      (fun h ↦ absurd h (x.1.apply_ne a.castSucc))
      (fun h ↦ h.elim (fun h ↦ absurd h hne) id),
    (eq_or_eq_or_exists_succAbove a (x.1.val a.succ)).elim
      (fun h ↦ absurd (x.1.apply_eq_of_apply_eq h) hne)
      (fun h ↦ h.elim (fun h ↦ absurd h (x.1.apply_ne a.succ)) id)⟩

/-- When `x.1.val a.castSucc` is the `i₀`-th point outside `{a.castSucc, a.succ}`,
`insertPairLabel a ℓ c` is constant on the arcs of `x` if and only if `ℓ` is constant on the arcs
of `x.contract a` and `c = ℓ i₀`. -/
theorem isConstantOnArcs_insertPairLabel_of_partner {K : ℕ} {ι : Type*}
    {x : PlanarMatching (K + 2)} {a : Fin (K + 1)} {i₀ : Fin K}
    (hi₀ : x.1.val a.castSucc = a.castSucc.succAbove (a.succAbove i₀))
    (ℓ : Fin K → ι) (c : ι) :
    IsConstantOnArcs x (insertPairLabel a ℓ c) ↔
      IsConstantOnArcs (x.contract a) ℓ ∧ c = ℓ i₀ := by
  have hne : x.1.val a.castSucc ≠ a.succ := hi₀ ▸ succAbove_succAbove_ne_succ a i₀
  obtain ⟨_, ⟨i₁, hi₁⟩⟩ := exists_partner_of_ne hne
  have hi₀' : x.1.val (a.castSucc.succAbove (a.succAbove i₀)) = a.castSucc :=
    x.1.apply_eq_of_apply_eq hi₀
  have hi₁' : x.1.val (a.castSucc.succAbove (a.succAbove i₁)) = a.succ :=
    x.1.apply_eq_of_apply_eq hi₁
  have hc₀ : (x.contract a).1.val i₀ = i₁ :=
    Fin.succAbove_right_injective (Fin.succAbove_right_injective (by
      rw [succAbove_succAbove_contract_val, ite_eq_left hi₀', hi₁]))
  have hc₁ : (x.contract a).1.val i₁ = i₀ :=
    Fin.succAbove_right_injective (Fin.succAbove_right_injective (by
      rw [succAbove_succAbove_contract_val, hi₁',
        ite_eq_right Fin.castSucc_lt_succ.ne', ite_eq_left rfl, hi₀]))
  have hother {i : Fin K} (h₀ : i ≠ i₀) (h₁ : i ≠ i₁) :
      x.1.val (a.castSucc.succAbove (a.succAbove i)) =
        a.castSucc.succAbove (a.succAbove ((x.contract a).1.val i)) := by
    have hne₀ : x.1.val (a.castSucc.succAbove (a.succAbove i)) ≠ a.castSucc := fun h ↦
      h₀ (Fin.succAbove_right_injective (Fin.succAbove_right_injective
        ((x.1.apply_eq_of_apply_eq h).symm.trans hi₀)))
    have hne₁ : x.1.val (a.castSucc.succAbove (a.succAbove i)) ≠ a.succ := fun h ↦
      h₁ (Fin.succAbove_right_injective (Fin.succAbove_right_injective
        ((x.1.apply_eq_of_apply_eq h).symm.trans hi₁)))
    rw [succAbove_succAbove_contract_val, ite_eq_right hne₀, ite_eq_right hne₁]
  refine ⟨fun hx ↦ ?_, fun ⟨hℓ, hc⟩ z ↦ ?_⟩
  · have hc : c = ℓ i₀ := by
      have h := hx a.castSucc
      rwa [hi₀, insertPairLabel_succAbove_succAbove, insertPairLabel_castSucc, eq_comm] at h
    have hc' : c = ℓ i₁ := by
      have h := hx a.succ
      rwa [hi₁, insertPairLabel_succAbove_succAbove, insertPairLabel_succ, eq_comm] at h
    refine ⟨fun i ↦ ?_, hc⟩
    by_cases h₀ : i = i₀
    · rw [h₀, hc₀, ← hc, ← hc']
    · by_cases h₁ : i = i₁
      · rw [h₁, hc₁, ← hc, ← hc']
      · have hi := hx (a.castSucc.succAbove (a.succAbove i))
        rwa [hother h₀ h₁, insertPairLabel_succAbove_succAbove,
          insertPairLabel_succAbove_succAbove] at hi
  · have hc' : c = ℓ i₁ := hc.trans (hc₀ ▸ (hℓ i₀).symm)
    rcases eq_or_eq_or_exists_succAbove a z with rfl | rfl | ⟨i, rfl⟩
    · rw [hi₀, insertPairLabel_succAbove_succAbove, insertPairLabel_castSucc, hc]
    · rw [hi₁, insertPairLabel_succAbove_succAbove, insertPairLabel_succ, hc']
    · by_cases h₀ : i = i₀
      · rw [h₀, hi₀', insertPairLabel_castSucc, insertPairLabel_succAbove_succAbove, hc]
      · by_cases h₁ : i = i₁
        · rw [h₁, hi₁', insertPairLabel_succ, insertPairLabel_succAbove_succAbove, hc']
        · rw [hother h₀ h₁, insertPairLabel_succAbove_succAbove,
            insertPairLabel_succAbove_succAbove]
          exact hℓ i

/-- When `a.castSucc` and `a.succ` are not paired in `x`, `insertPairLabel a ℓ c` is constant on
the arcs of `x` if and only if `ℓ` is constant on the arcs of `x.contract a` and `c` matches the
label of the skipped partner of `a.castSucc`. -/
theorem isConstantOnArcs_insertPairLabel_of_ne {K : ℕ} {ι : Type*}
    {x : PlanarMatching (K + 2)} {a : Fin (K + 1)} (hne : x.1.val a.castSucc ≠ a.succ)
    (ℓ : Fin K → ι) (c : ι) :
    IsConstantOnArcs x (insertPairLabel a ℓ c) ↔
      IsConstantOnArcs (x.contract a) ℓ ∧
        ∃ i₀ : Fin K, x.1.val a.castSucc = a.castSucc.succAbove (a.succAbove i₀) ∧ c = ℓ i₀ := by
  obtain ⟨⟨i₀, hi₀⟩, _⟩ := exists_partner_of_ne hne
  rw [isConstantOnArcs_insertPairLabel_of_partner hi₀]
  refine and_congr_right' ⟨fun hc ↦ ⟨i₀, hi₀, hc⟩, fun ⟨i₀', hi₀', hc⟩ ↦ ?_⟩
  exact Fin.succAbove_right_injective (Fin.succAbove_right_injective (hi₀.symm.trans hi₀')) ▸ hc

/-- Over a nonempty label type `ι`, `ℓ : Fin K → ι` extends via some `c : ι` to an arc-constant
labelling `insertPairLabel a ℓ c` of `x` if and only if `ℓ` is constant on the arcs of
`x.contract a`. -/
theorem exists_isConstantOnArcs_insertPairLabel_iff {K : ℕ} {ι : Type*} [Nonempty ι]
    (x : PlanarMatching (K + 2)) (a : Fin (K + 1)) (ℓ : Fin K → ι) :
    (∃ c : ι, IsConstantOnArcs x (insertPairLabel a ℓ c)) ↔
      IsConstantOnArcs (x.contract a) ℓ := by
  by_cases hloop : x.1.val a.castSucc = a.succ
  · simp only [isConstantOnArcs_insertPairLabel_of_eq hloop, exists_const]
  · obtain ⟨⟨i₀, hi₀⟩, _⟩ := exists_partner_of_ne hloop
    simp only [isConstantOnArcs_insertPairLabel_of_partner hi₀]
    exact ⟨fun ⟨_, hℓ, _⟩ ↦ hℓ, fun hℓ ↦ ⟨ℓ i₀, hℓ, rfl⟩⟩

/-- Fiber cardinality across an elementary contraction: whenever `ℓ` is constant on the arcs of
`x.contract a`, the number of labels `c : ι` making `insertPairLabel a ℓ c` constant on the arcs of
`x` is `Nat.card ι ^ (if x.1.val a.castSucc = a.succ then 1 else 0)`. -/
theorem natCard_isConstantOnArcs_insertPairLabel {K : ℕ} {ι : Type*}
    {x : PlanarMatching (K + 2)} {a : Fin (K + 1)} {ℓ : Fin K → ι}
    (hℓ : IsConstantOnArcs (x.contract a) ℓ) :
    Nat.card {c : ι // IsConstantOnArcs x (insertPairLabel a ℓ c)} =
      Nat.card ι ^ (if x.1.val a.castSucc = a.succ then 1 else 0) := by
  by_cases hloop : x.1.val a.castSucc = a.succ
  · rw [ite_eq_left hloop, pow_one]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv fun c ↦
      (isConstantOnArcs_insertPairLabel_of_eq hloop ℓ c).mpr hℓ)
  · rw [ite_eq_right hloop, pow_zero]
    obtain ⟨⟨i₀, hi₀⟩, _⟩ := exists_partner_of_ne hloop
    let e : {c : ι // IsConstantOnArcs x (insertPairLabel a ℓ c)} ≃ {c : ι // c = ℓ i₀} :=
      (Equiv.refl ι).subtypeEquiv fun c ↦
        (isConstantOnArcs_insertPairLabel_of_partner hi₀ ℓ c).trans (and_iff_right hℓ)
    rw [Nat.card_congr e]
    exact @Nat.card_unique {c : ι // c = ℓ i₀} ⟨⟨ℓ i₀, rfl⟩⟩
      ⟨fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ Subtype.ext (h₁.trans h₂.symm)⟩

/-- Palindromic middle extension of an outer boundary labelling `ℓ : Fin (n + p) → ι` by a middle
tuple `w : Fin m → ι` along the `n + m + (m + p)` boundary points prior to middle gluing. -/
@[expose] def insertMiddleLabel {n m p : ℕ} {ι : Type*} (w : Fin m → ι) (ℓ : Fin (n + p) → ι)
    (z : Fin (n + m + (m + p))) : ι :=
  if h₁ : (z : ℕ) < n then ℓ ⟨z, by omega⟩
  else if h₂ : (z : ℕ) < n + m then w ⟨(z : ℕ) - n, by omega⟩
  else if h₃ : (z : ℕ) < n + 2 * m then w ⟨n + 2 * m - 1 - (z : ℕ), by omega⟩
  else ℓ ⟨(z : ℕ) - 2 * m, by have := z.isLt; omega⟩

/-- Unfolding formula for `PaperLib.PlanarMatching.insertMiddleLabel`. -/
theorem insertMiddleLabel_def {n m p : ℕ} {ι : Type*} (w : Fin m → ι) (ℓ : Fin (n + p) → ι)
    (z : Fin (n + m + (m + p))) :
    insertMiddleLabel w ℓ z =
      if h₁ : (z : ℕ) < n then ℓ ⟨z, by omega⟩
      else if h₂ : (z : ℕ) < n + m then w ⟨(z : ℕ) - n, by omega⟩
      else if h₃ : (z : ℕ) < n + 2 * m then w ⟨n + 2 * m - 1 - (z : ℕ), by omega⟩
      else ℓ ⟨(z : ℕ) - 2 * m, by have := z.isLt; omega⟩ :=
  rfl

/-- On the initial outer block `0 ≤ z < n`, `insertMiddleLabel w ℓ z` agrees with `ℓ`. -/
@[simp, grind =]
theorem insertMiddleLabel_of_lt {n m p : ℕ} {ι : Type*} (w : Fin m → ι) (ℓ : Fin (n + p) → ι)
    {z : Fin (n + m + (m + p))} (h : (z : ℕ) < n) :
    insertMiddleLabel w ℓ z = ℓ ⟨z, by omega⟩ := by
  rw [insertMiddleLabel_def, dite_eq_left h]

/-- On the left middle block `n ≤ z < n + m`, `insertMiddleLabel w ℓ z` reads `w` in forward
order `w (z - n)`. -/
@[simp, grind =]
theorem insertMiddleLabel_of_le_of_lt_left {n m p : ℕ} {ι : Type*} (w : Fin m → ι)
    (ℓ : Fin (n + p) → ι) {z : Fin (n + m + (m + p))} (h₁ : n ≤ (z : ℕ))
    (h₂ : (z : ℕ) < n + m) :
    insertMiddleLabel w ℓ z = w ⟨(z : ℕ) - n, by omega⟩ := by
  rw [insertMiddleLabel_def, dite_eq_right (by omega), dite_eq_left h₂]

/-- On the right middle block `n + m ≤ z < n + 2 * m`, `insertMiddleLabel w ℓ z` reads `w` in
reversed order `w (n + 2 * m - 1 - z)`. -/
@[simp, grind =]
theorem insertMiddleLabel_of_le_of_lt_right {n m p : ℕ} {ι : Type*} (w : Fin m → ι)
    (ℓ : Fin (n + p) → ι) {z : Fin (n + m + (m + p))} (h₁ : n + m ≤ (z : ℕ))
    (h₂ : (z : ℕ) < n + 2 * m) :
    insertMiddleLabel w ℓ z = w ⟨n + 2 * m - 1 - (z : ℕ), by omega⟩ := by
  rw [insertMiddleLabel_def, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h₂]

/-- On the final outer block `n + 2 * m ≤ z < n + 2 * m + p`, `insertMiddleLabel w ℓ z` agrees with
`ℓ` shifted down by `2 * m`. -/
@[simp, grind =]
theorem insertMiddleLabel_of_le {n m p : ℕ} {ι : Type*} (w : Fin m → ι)
    (ℓ : Fin (n + p) → ι) {z : Fin (n + m + (m + p))} (h : n + 2 * m ≤ (z : ℕ)) :
    insertMiddleLabel w ℓ z = ℓ ⟨(z : ℕ) - 2 * m, by have := z.isLt; omega⟩ := by
  rw [insertMiddleLabel_def, dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega)]

private theorem insertMiddleLabel_zero {n p : ℕ} {ι : Type*} (w : Fin 0 → ι)
    (ℓ : Fin (n + p) → ι) :
    insertMiddleLabel w ℓ = ℓ ∘ Fin.cast (by omega : n + 0 + (0 + p) = n + p) := by
  ext z; dsimp only [insertMiddleLabel, Function.comp_apply]
  split_ifs with h₁ h₂
  · congr 1
  · omega
  · congr 1

private theorem isConstantOnArcs_insertMiddleLabel_snoc_iff {n m p : ℕ} {ι : Type*}
    (x : PlanarMatching (n + (m + 1) + (m + 1 + p)))
    (hcast : n + (m + 1) + (m + 1 + p) = n + m + (m + p) + 2)
    (w₀ : Fin m → ι) (c : ι) (ℓ : Fin (n + p) → ι) :
    IsConstantOnArcs x (insertMiddleLabel (Fin.snoc w₀ c) ℓ) ↔
      IsConstantOnArcs (TauCeti.PlanarMatching.cast hcast x)
        (insertPairLabel ⟨n + m, by omega⟩ (insertMiddleLabel w₀ ℓ) c) := by
  suffices heq :
      insertPairLabel ⟨n + m, by omega⟩ (insertMiddleLabel w₀ ℓ) c ∘ Fin.cast hcast =
        insertMiddleLabel (Fin.snoc w₀ c) ℓ by
    rw [← heq]; exact (isConstantOnArcs_cast_iff hcast x _).symm
  ext z
  have _hz := z.isLt
  dsimp only [Function.comp_apply, insertPairLabel, insertMiddleLabel, Fin.val_cast]
  split_ifs
  all_goals try omega
  · rfl
  · exact (Fin.snoc_castSucc (α := fun _ ↦ ι) c w₀ ⟨(z : ℕ) - n, by omega⟩).symm.trans
      (congrArg (Fin.snoc w₀ c) (Fin.ext rfl))
  · exact (Fin.snoc_last (α := fun _ ↦ ι) c w₀).symm.trans
      (congrArg (Fin.snoc w₀ c) (Fin.ext (by simp only [Fin.val_last]; omega)))
  · exact (Fin.snoc_last (α := fun _ ↦ ι) c w₀).symm.trans
      (congrArg (Fin.snoc w₀ c) (Fin.ext (by simp only [Fin.val_last]; omega)))
  · exact (Fin.snoc_castSucc (α := fun _ ↦ ι) c w₀
      ⟨n + 2 * m - 1 - ((z : ℕ) - 2), by omega⟩).symm.trans
      (congrArg (Fin.snoc w₀ c) (Fin.ext (by dsimp only [Fin.val_castSucc]; omega)))
  · exact congrArg ℓ (Fin.ext (by dsimp only; omega))

/-- Over a nonempty label type `ι`, an outer labelling `ℓ : Fin (n + p) → ι` extends via some
middle tuple `w : Fin m → ι` to an arc-constant labelling `insertMiddleLabel w ℓ` of `x` if and
only if `ℓ` is constant on the arcs of `glueMiddle m x`. -/
theorem exists_isConstantOnArcs_insertMiddleLabel_iff {n p : ℕ} {ι : Type*} [Nonempty ι] :
    ∀ (m : ℕ) (x : PlanarMatching (n + m + (m + p))) (ℓ : Fin (n + p) → ι),
      (∃ w : Fin m → ι, IsConstantOnArcs x (insertMiddleLabel w ℓ)) ↔
        IsConstantOnArcs (glueMiddle m x) ℓ
  | 0, x, ℓ => by
    rw [glueMiddle_zero, isConstantOnArcs_cast_iff]
    exact ⟨fun ⟨w, hw⟩ ↦ by rwa [insertMiddleLabel_zero] at hw,
      fun hℓ ↦ ⟨Fin.elim0, by rwa [insertMiddleLabel_zero]⟩⟩
  | m + 1, x, ℓ => by
    let hcast : n + (m + 1) + (m + 1 + p) = n + m + (m + p) + 2 := by omega
    let x' : PlanarMatching (n + m + (m + p) + 2) := TauCeti.PlanarMatching.cast hcast x
    let a : Fin (n + m + (m + p) + 1) := ⟨n + m, by omega⟩
    rw [glueMiddle_succ,
      ← exists_isConstantOnArcs_insertMiddleLabel_iff m (x'.contract a) ℓ]
    refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨w₀, hw₀⟩ ↦ ?_⟩
    · rw [← Fin.snoc_init_self w, isConstantOnArcs_insertMiddleLabel_snoc_iff x hcast] at hw
      exact ⟨Fin.init w,
        (exists_isConstantOnArcs_insertPairLabel_iff x' a (insertMiddleLabel (Fin.init w) ℓ)).mp
          ⟨w (Fin.last m), hw⟩⟩
    · obtain ⟨c, hc⟩ :=
        (exists_isConstantOnArcs_insertPairLabel_iff x' a (insertMiddleLabel w₀ ℓ)).mpr hw₀
      exact ⟨Fin.snoc w₀ c, (isConstantOnArcs_insertMiddleLabel_snoc_iff x hcast w₀ c ℓ).mpr hc⟩

/-- State-sum loop rule across `m`-fold middle gluing: whenever `ℓ` is constant on the arcs of
`glueMiddle m x`, the number of middle tuples `w : Fin m → ι` making `insertMiddleLabel w ℓ`
constant on the arcs of `x` is `Nat.card ι ^ glueMiddleCircles m x`. -/
theorem natCard_isConstantOnArcs_insertMiddleLabel {n p : ℕ} {ι : Type*} :
    ∀ (m : ℕ) (x : PlanarMatching (n + m + (m + p))) (ℓ : Fin (n + p) → ι),
      IsConstantOnArcs (glueMiddle m x) ℓ →
        Nat.card {w : Fin m → ι // IsConstantOnArcs x (insertMiddleLabel w ℓ)} =
          Nat.card ι ^ glueMiddleCircles m x
  | 0, x, ℓ, hℓ => by
    rw [glueMiddleCircles_zero, pow_zero]
    rw [glueMiddle_zero, isConstantOnArcs_cast_iff] at hℓ
    exact @Nat.card_unique {w : Fin 0 → ι // IsConstantOnArcs x (insertMiddleLabel w ℓ)}
      ⟨⟨Fin.elim0, by rwa [insertMiddleLabel_zero]⟩⟩
      ⟨fun w₁ w₂ ↦ Subtype.ext (funext fun i ↦ i.elim0)⟩
  | m + 1, x, ℓ, hℓ => by
    let hcast : n + (m + 1) + (m + 1 + p) = n + m + (m + p) + 2 := by omega
    let x' : PlanarMatching (n + m + (m + p) + 2) := TauCeti.PlanarMatching.cast hcast x
    let a : Fin (n + m + (m + p) + 1) := ⟨n + m, by omega⟩
    have hstep := fun w₀ c ↦ isConstantOnArcs_insertMiddleLabel_snoc_iff x hcast w₀ c ℓ
    rw [glueMiddle_succ] at hℓ
    have ih := natCard_isConstantOnArcs_insertMiddleLabel m (x'.contract a) ℓ hℓ
    rw [glueMiddleCircles_succ]
    change Nat.card {w : Fin (m + 1) → ι // IsConstantOnArcs x (insertMiddleLabel w ℓ)} =
      Nat.card ι ^ (glueMiddleCircles m (x'.contract a) +
        if x'.1.val a.castSucc = a.succ then 1 else 0)
    by_cases hloop : x'.1.val a.castSucc = a.succ
    · rw [ite_eq_left hloop, pow_add, pow_one, ← ih, ← Nat.card_prod]
      have hinit (w : {w : Fin (m + 1) → ι // IsConstantOnArcs x (insertMiddleLabel w ℓ)}) :
          IsConstantOnArcs (x'.contract a) (insertMiddleLabel (Fin.init w.1) ℓ) := by
        have hw := w.2
        rwa [← Fin.snoc_init_self w.1, hstep, isConstantOnArcs_insertPairLabel_of_eq hloop] at hw
      exact Nat.card_congr
        { toFun := fun w ↦ (⟨Fin.init w.1, hinit w⟩, w.1 (Fin.last m))
          invFun := fun p ↦ ⟨Fin.snoc p.1.1 p.2, (hstep p.1.1 p.2).mpr
            ((isConstantOnArcs_insertPairLabel_of_eq hloop _ p.2).mpr p.1.2)⟩
          left_inv := fun w ↦ Subtype.ext (Fin.snoc_init_self w.1)
          right_inv := fun p ↦ Prod.ext
            (Subtype.ext (Fin.init_snoc (α := fun _ ↦ ι) p.2 p.1.1))
            (Fin.snoc_last (α := fun _ ↦ ι) p.2 p.1.1) }
    · rw [ite_eq_right hloop, add_zero, ← ih]
      obtain ⟨⟨i₀, hi₀⟩, _⟩ := exists_partner_of_ne hloop
      have hinit (w : {w : Fin (m + 1) → ι // IsConstantOnArcs x (insertMiddleLabel w ℓ)}) :
          IsConstantOnArcs (x'.contract a) (insertMiddleLabel (Fin.init w.1) ℓ) ∧
            w.1 (Fin.last m) = insertMiddleLabel (Fin.init w.1) ℓ i₀ := by
        have hw := w.2
        rwa [← Fin.snoc_init_self w.1, hstep,
          isConstantOnArcs_insertPairLabel_of_partner hi₀] at hw
      exact Nat.card_congr
        { toFun := fun w ↦ ⟨Fin.init w.1, (hinit w).1⟩
          invFun := fun w₀ ↦ ⟨Fin.snoc w₀.1 (insertMiddleLabel w₀.1 ℓ i₀),
            (hstep w₀.1 _).mpr ((isConstantOnArcs_insertPairLabel_of_partner hi₀ _ _).mpr
              ⟨w₀.2, rfl⟩)⟩
          left_inv := fun w ↦ Subtype.ext (by dsimp only; rw [← (hinit w).2, Fin.snoc_init_self])
          right_inv := fun w₀ ↦
            Subtype.ext (Fin.init_snoc (α := fun _ ↦ ι) (insertMiddleLabel w₀.1 ℓ i₀) w₀.1) }

end StateSum

end PlanarMatching

/-! ### Specialising State Sums to Square Temperley–Lieb Composition -/

section OuterStateSum

private def outerLabel {n : ℕ} {ι : Type*} (u v : Fin n → ι) : Fin (n + n) → ι :=
  Sum.elim u v ∘ (finSumFinRevEquiv n n (n + n) rfl).symm

private theorem outerLabel_finSumFinRevEquiv {n : ℕ} {ι : Type*} (u v : Fin n → ι)
    (y : Fin n ⊕ Fin n) :
    outerLabel u v (finSumFinRevEquiv n n (n + n) rfl y) = Sum.elim u v y := by
  simp only [outerLabel, Function.comp_apply, Equiv.symm_apply_apply]

private theorem isConstantOnArcs_matching_outerLabel_iff {n : ℕ} {ι : Type*} (x : TLDiagram n n)
    (u v : Fin n → ι) :
    PlanarMatching.IsConstantOnArcs x.matching (outerLabel u v) ↔
      x.toBrauerDiagram.IsConstantOnArcs (Sum.elim u v) := by
  rw [PlanarMatching.isConstantOnArcs_def, BrauerDiagram.isConstantOnArcs_def]
  refine ⟨fun hx y ↦ ?_, fun hx a ↦ ?_⟩
  · have hy := hx (finSumFinRevEquiv n n (n + n) rfl y)
    rwa [← TauCeti.TLDiagram.finSumFinRevEquiv_toBrauerDiagram_val, outerLabel_finSumFinRevEquiv,
      outerLabel_finSumFinRevEquiv] at hy
  · obtain ⟨y, rfl⟩ : ∃ y, finSumFinRevEquiv n n (n + n) rfl y = a :=
      ⟨(finSumFinRevEquiv n n (n + n) rfl).symm a, Equiv.apply_symm_apply _ a⟩
    rw [← TauCeti.TLDiagram.finSumFinRevEquiv_toBrauerDiagram_val, outerLabel_finSumFinRevEquiv,
      outerLabel_finSumFinRevEquiv]
    exact hx y

private theorem insertMiddleLabel_castAdd_finSumFinRevEquiv {n : ℕ} {ι : Type*}
    (w u v : Fin n → ι) (y : Fin n ⊕ Fin n) :
    PlanarMatching.insertMiddleLabel w (outerLabel u v)
        (Fin.castAdd (n + n) (finSumFinRevEquiv n n (n + n) rfl y)) =
      Sum.elim u (w ∘ Fin.rev) y := by
  rcases y with i | j
  · have hi := i.isLt
    have hlt : (Fin.castAdd (n + n) (finSumFinRevEquiv n n (n + n) rfl (Sum.inl i)) : ℕ) < n := by
      simp only [Fin.val_castAdd, finSumFinRevEquiv_inl_val]; omega
    rw [PlanarMatching.insertMiddleLabel_of_lt _ _ hlt]
    have heq :
        (⟨(Fin.castAdd (n + n) (finSumFinRevEquiv n n (n + n) rfl (Sum.inl i)) : ℕ), by omega⟩ :
          Fin (n + n)) =
        finSumFinRevEquiv n n (n + n) rfl (Sum.inl i) := Fin.ext (by simp only [Fin.val_castAdd])
    rw [heq, outerLabel_finSumFinRevEquiv, Sum.elim_inl, Sum.elim_inl]
  · have hj := j.isLt
    rw [PlanarMatching.insertMiddleLabel_of_le_of_lt_left _ _
      (by simp only [Fin.val_castAdd, finSumFinRevEquiv_inr_val]; omega)
      (by simp only [Fin.val_castAdd, finSumFinRevEquiv_inr_val]; omega),
      Sum.elim_inr, Function.comp_apply]
    exact congrArg w
      (Fin.ext (by simp only [Fin.val_castAdd, finSumFinRevEquiv_inr_val, Fin.val_rev]; omega))

private theorem insertMiddleLabel_natAdd_finSumFinRevEquiv {n : ℕ} {ι : Type*}
    (w u v : Fin n → ι) (y : Fin n ⊕ Fin n) :
    PlanarMatching.insertMiddleLabel w (outerLabel u v)
        (Fin.natAdd (n + n) (finSumFinRevEquiv n n (n + n) rfl y)) =
      Sum.elim (w ∘ Fin.rev) v y := by
  rcases y with j | k
  · have hj := j.isLt
    rw [PlanarMatching.insertMiddleLabel_of_le_of_lt_right _ _
      (by simp only [Fin.val_natAdd, finSumFinRevEquiv_inl_val]; omega)
      (by simp only [Fin.val_natAdd, finSumFinRevEquiv_inl_val]; omega),
      Sum.elim_inl, Function.comp_apply]
    exact congrArg w
      (Fin.ext (by simp only [Fin.val_natAdd, finSumFinRevEquiv_inl_val, Fin.val_rev]; omega))
  · have hk := k.isLt
    rw [PlanarMatching.insertMiddleLabel_of_le _ _
      (by simp only [Fin.val_natAdd, finSumFinRevEquiv_inr_val]; omega)]
    have heq :
        (⟨(Fin.natAdd (n + n) (finSumFinRevEquiv n n (n + n) rfl (Sum.inr k)) : ℕ) - 2 * n,
            by simp only [Fin.val_natAdd, finSumFinRevEquiv_inr_val]; omega⟩ :
          Fin (n + n)) =
        finSumFinRevEquiv n n (n + n) rfl (Sum.inr k) :=
      Fin.ext (by simp only [Fin.val_natAdd, finSumFinRevEquiv_inr_val]; omega)
    rw [heq, outerLabel_finSumFinRevEquiv, Sum.elim_inr, Sum.elim_inr]

private theorem isConstantOnArcs_append_insertMiddleLabel_iff {n : ℕ} {ι : Type*}
    (f g : TLDiagram n n) (w u v : Fin n → ι) :
    PlanarMatching.IsConstantOnArcs (f.matching.append g.matching)
        (PlanarMatching.insertMiddleLabel w (outerLabel u v)) ↔
      g.toBrauerDiagram.IsConstantOnArcs (Sum.elim (w ∘ Fin.rev) v) ∧
        f.toBrauerDiagram.IsConstantOnArcs (Sum.elim u (w ∘ Fin.rev)) := by
  rw [PlanarMatching.isConstantOnArcs_def, BrauerDiagram.isConstantOnArcs_def,
    BrauerDiagram.isConstantOnArcs_def]
  refine ⟨fun h ↦ ⟨fun y ↦ ?_, fun y ↦ ?_⟩, fun ⟨hg, hf⟩ z ↦ ?_⟩
  · have hy := h (Fin.natAdd (n + n) (finSumFinRevEquiv n n (n + n) rfl y))
    rwa [TauCeti.PlanarMatching.append_val_natAdd,
      ← TauCeti.TLDiagram.finSumFinRevEquiv_toBrauerDiagram_val,
      insertMiddleLabel_natAdd_finSumFinRevEquiv, insertMiddleLabel_natAdd_finSumFinRevEquiv] at hy
  · have hy := h (Fin.castAdd (n + n) (finSumFinRevEquiv n n (n + n) rfl y))
    rwa [TauCeti.PlanarMatching.append_val_castAdd,
      ← TauCeti.TLDiagram.finSumFinRevEquiv_toBrauerDiagram_val,
      insertMiddleLabel_castAdd_finSumFinRevEquiv,
      insertMiddleLabel_castAdd_finSumFinRevEquiv] at hy
  · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) z
    · obtain ⟨y, rfl⟩ : ∃ y, finSumFinRevEquiv n n (n + n) rfl y = a :=
        ⟨(finSumFinRevEquiv n n (n + n) rfl).symm a, Equiv.apply_symm_apply _ a⟩
      rw [TauCeti.PlanarMatching.append_val_castAdd,
        ← TauCeti.TLDiagram.finSumFinRevEquiv_toBrauerDiagram_val,
        insertMiddleLabel_castAdd_finSumFinRevEquiv, insertMiddleLabel_castAdd_finSumFinRevEquiv]
      exact hf y
    · obtain ⟨y, rfl⟩ : ∃ y, finSumFinRevEquiv n n (n + n) rfl y = b :=
        ⟨(finSumFinRevEquiv n n (n + n) rfl).symm b, Equiv.apply_symm_apply _ b⟩
      rw [TauCeti.PlanarMatching.append_val_natAdd,
        ← TauCeti.TLDiagram.finSumFinRevEquiv_toBrauerDiagram_val,
        insertMiddleLabel_natAdd_finSumFinRevEquiv, insertMiddleLabel_natAdd_finSumFinRevEquiv]
      exact hg y

end OuterStateSum

/-! ### Functoriality of `toBrauerDiagram` and Middle Loop Counting -/

namespace TLDiagram

open TauCeti.TLDiagram

/-- Vertical composition of square Temperley–Lieb diagrams maps to reversed-order vertical stacking
of their underlying Brauer diagrams: in `f.comp g`, the diagram `g` sits above `f`, whereas
`composeDiagram D₁ D₂` stacks `D₁` above `D₂`. -/
@[simp, grind =]
theorem toBrauerDiagram_comp {n : ℕ} (f g : TLDiagram n n) :
    (f.comp g).toBrauerDiagram = composeDiagram g.toBrauerDiagram f.toBrauerDiagram := by
  obtain ⟨ℓ₀, hℓ₀⟩ := BrauerDiagram.exists_forall_isConstantOnArcs_iff_eq
    (ι := Fin (n + 1)) (by simp only [Fintype.card_fin]; omega) (f.comp g).toBrauerDiagram
  let u : Fin n → Fin (n + 1) := fun i ↦ ℓ₀ (Sum.inl i)
  let v : Fin n → Fin (n + 1) := fun j ↦ ℓ₀ (Sum.inr j)
  have hsum : Sum.elim u v = ℓ₀ := funext fun x ↦ by rcases x with i | j <;> rfl
  have hfg : (f.comp g).toBrauerDiagram.IsConstantOnArcs (Sum.elim u v) :=
    hsum ▸ (hℓ₀ (f.comp g).toBrauerDiagram).mpr rfl
  have hglue : PlanarMatching.IsConstantOnArcs
      (TauCeti.PlanarMatching.glueMiddle n (f.matching.append g.matching)) (outerLabel u v) := by
    rw [← matching_comp]
    exact (isConstantOnArcs_matching_outerLabel_iff (f.comp g) u v).mpr hfg
  obtain ⟨w, hw⟩ :=
    (PlanarMatching.exists_isConstantOnArcs_insertMiddleLabel_iff n
      (f.matching.append g.matching) (outerLabel u v)).mpr hglue
  obtain ⟨hg, hf⟩ := (isConstantOnArcs_append_insertMiddleLabel_iff f g w u v).mp hw
  exact ((hℓ₀ _).mp (hsum ▸ hg.composeDiagram hf)).symm

end TLDiagram

namespace PlanarMatching

open TauCeti.PlanarMatching

/-- The number of circles closed by middle contraction when juxtaposing the matchings of two square
Temperley–Lieb diagrams `f, g : TLDiagram n n` equals the Brauer middle-loop count of stacking
`g.toBrauerDiagram` above `f.toBrauerDiagram`. -/
theorem glueMiddleCircles_append_eq_middleLoopCount {n : ℕ} (f g : TLDiagram n n) :
    glueMiddleCircles n (f.matching.append g.matching) =
      middleLoopCount g.toBrauerDiagram f.toBrauerDiagram := by
  let u : Fin n → Fin 2 := fun _ ↦ 0
  let v : Fin n → Fin 2 := fun _ ↦ 0
  have hglue : IsConstantOnArcs (glueMiddle n (f.matching.append g.matching))
      (outerLabel u v) := by
    rw [← TauCeti.TLDiagram.matching_comp, isConstantOnArcs_matching_outerLabel_iff]
    exact (BrauerDiagram.isConstantOnArcs_def _ _).mpr fun x ↦ by
      rcases x with i | j <;> rcases _h : (f.comp g).toBrauerDiagram.val _ with i' | j' <;> rfl
  have hcomp : (composeDiagram g.toBrauerDiagram f.toBrauerDiagram).IsConstantOnArcs
      (Sum.elim u v) :=
    (BrauerDiagram.isConstantOnArcs_def _ _).mpr fun x ↦ by
      rcases x with i | j <;>
        rcases _h : (composeDiagram g.toBrauerDiagram f.toBrauerDiagram).val _ with i' | j' <;> rfl
  have hcard₁ := natCard_isConstantOnArcs_insertMiddleLabel n (f.matching.append g.matching)
    (outerLabel u v) hglue
  have hcard₂ := BrauerDiagram.natCard_middleLabelling (ι := Fin 2) hcomp
  let revArrow : (Fin n → Fin 2) ≃ (Fin n → Fin 2) :=
    Equiv.arrowCongr Fin.revPerm (Equiv.refl (Fin 2))
  have hrev (w : Fin n → Fin 2) : revArrow w = w ∘ Fin.rev :=
    funext fun i ↦ by
      simp only [revArrow, Equiv.arrowCongr_apply, Equiv.refl_apply, Fin.revPerm_symm,
        Fin.revPerm_apply, Function.comp_apply]
  let eSub :
      {w : Fin n → Fin 2 //
        IsConstantOnArcs (f.matching.append g.matching)
          (insertMiddleLabel w (outerLabel u v))} ≃
      {m : Fin n → Fin 2 //
        g.toBrauerDiagram.IsConstantOnArcs (Sum.elim m v) ∧
          f.toBrauerDiagram.IsConstantOnArcs (Sum.elim u m)} :=
    revArrow.subtypeEquiv fun w ↦ by rw [hrev w, isConstantOnArcs_append_insertMiddleLabel_iff]
  have heq : Nat.card (Fin 2) ^
      glueMiddleCircles n (f.matching.append g.matching) =
      Nat.card (Fin 2) ^ middleLoopCount g.toBrauerDiagram f.toBrauerDiagram := by
    rw [← hcard₁, ← hcard₂]
    exact Nat.card_congr eSub
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at heq
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) heq

end PlanarMatching

namespace TLDiagram

open TauCeti.TLDiagram

/-- The closed-circle count of the vertical composite `f.comp g` of two square Temperley–Lieb
diagrams is the sum of their stored circle counts and the Brauer middle-loop count of stacking
`g.toBrauerDiagram` above `f.toBrauerDiagram`. -/
theorem circles_comp_eq_add_middleLoopCount {n : ℕ} (f g : TLDiagram n n) :
    (f.comp g).circles =
      f.circles + g.circles + middleLoopCount g.toBrauerDiagram f.toBrauerDiagram := by
  rw [circles_comp, PlanarMatching.glueMiddleCircles_append_eq_middleLoopCount]

end TLDiagram

/-! ### Associativity and Planar-Brauer Decomposition of Endomorphism Diagrams -/

namespace BrauerDiagram

/-- Reflecting a planar Brauer diagram upside down preserves planarity. -/
theorem IsPlanar.flip {k : ℕ} {D : BrauerDiagram k} (h : D.IsPlanar) : D.flip.IsPlanar := by
  obtain ⟨x, rfl⟩ := TauCeti.TLDiagram.exists_toBrauerDiagram_eq_iff.mpr h
  rw [← TauCeti.TLDiagram.toBrauerDiagram_verticalReflect]
  exact (TauCeti.TLDiagram.verticalReflect k k x).isPlanar_toBrauerDiagram

/-- A reflected Brauer diagram is planar if and only if the original diagram is planar. -/
@[simp, grind =]
theorem isPlanar_flip {k : ℕ} (D : BrauerDiagram k) : D.flip.IsPlanar ↔ D.IsPlanar :=
  ⟨fun h ↦ D.flip_flip ▸ IsPlanar.flip h, IsPlanar.flip⟩

end BrauerDiagram

namespace TLDiagram

open TauCeti.TLDiagram

/-- Vertical composition of square Temperley–Lieb diagrams `n → n` is associative. -/
theorem comp_assoc_sq {n : ℕ} (f g h : TLDiagram n n) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  ext : 1
  · rw [← toBrauerDiagram_eq_toBrauerDiagram_iff, toBrauerDiagram_comp, toBrauerDiagram_comp,
      toBrauerDiagram_comp, toBrauerDiagram_comp, composeDiagram_assoc]
  · rw [circles_comp_eq_add_middleLoopCount, circles_comp_eq_add_middleLoopCount,
      circles_comp_eq_add_middleLoopCount, circles_comp_eq_add_middleLoopCount,
      toBrauerDiagram_comp, toBrauerDiagram_comp]
    have hassoc := middleLoopCount_add_middleLoopCount_composeDiagram
      h.toBrauerDiagram g.toBrauerDiagram f.toBrauerDiagram
    omega

private theorem toBrauerDiagram_mk_brauerDiagramEquiv_symm {n : ℕ}
    (D : {D : BrauerDiagram n // D.IsPlanar}) (c : ℕ) :
    (⟨(TauCeti.PlanarMatching.brauerDiagramEquiv n).symm D, c⟩ : TLDiagram n n).toBrauerDiagram =
      D.1 := by
  refine Subtype.ext (Equiv.ext fun z ↦ ?_)
  apply (finSumFinRevEquiv n n (n + n) rfl).injective
  rw [finSumFinRevEquiv_toBrauerDiagram_val]
  change ((TauCeti.PlanarMatching.brauerDiagramEquiv n).symm D :
      PerfectMatching (Fin (n + n))).val
      (finSumFinRevEquiv n n (n + n) rfl z) = _
  rw [TauCeti.PlanarMatching.coe_brauerDiagramEquiv_symm_apply,
    PerfectMatching.congr_val_apply_apply]

/-- Canonical decomposition of square Temperley–Lieb diagrams `n → n` into their underlying planar
Brauer diagram and their number of closed circles. -/
@[expose] def endEquivPlanarBrauer (n : ℕ) :
    TLDiagram n n ≃ {D : BrauerDiagram n // D.IsPlanar} × ℕ where
  toFun x := (⟨x.toBrauerDiagram, x.isPlanar_toBrauerDiagram⟩, x.circles)
  invFun p := ⟨(TauCeti.PlanarMatching.brauerDiagramEquiv n).symm p.1, p.2⟩
  left_inv x := by
    ext : 1
    · rw [← toBrauerDiagram_eq_toBrauerDiagram_iff]
      exact toBrauerDiagram_mk_brauerDiagramEquiv_symm
        ⟨x.toBrauerDiagram, x.isPlanar_toBrauerDiagram⟩ x.circles
    · rfl
  right_inv p := by
    rcases p with ⟨D, c⟩
    exact Prod.ext (Subtype.ext (toBrauerDiagram_mk_brauerDiagramEquiv_symm D c)) rfl

/-- Forward evaluation of `endEquivPlanarBrauer`. -/
@[simp, grind =]
theorem endEquivPlanarBrauer_apply {n : ℕ} (x : TLDiagram n n) :
    endEquivPlanarBrauer n x = (⟨x.toBrauerDiagram, x.isPlanar_toBrauerDiagram⟩, x.circles) :=
  rfl

/-- Inverse evaluation of `endEquivPlanarBrauer`. -/
@[simp, grind =]
theorem endEquivPlanarBrauer_symm_apply {n : ℕ}
    (p : {D : BrauerDiagram n // D.IsPlanar} × ℕ) :
    (endEquivPlanarBrauer n).symm p =
      ⟨(TauCeti.PlanarMatching.brauerDiagramEquiv n).symm p.1, p.2⟩ :=
  rfl

/-- Reconstructing a Temperley–Lieb diagram via `(endEquivPlanarBrauer n).symm` recovers the given
planar Brauer diagram. -/
theorem toBrauerDiagram_endEquivPlanarBrauer_symm {n : ℕ}
    (p : {D : BrauerDiagram n // D.IsPlanar} × ℕ) :
    ((endEquivPlanarBrauer n).symm p).toBrauerDiagram = p.1.1 :=
  toBrauerDiagram_mk_brauerDiagramEquiv_symm p.1 p.2

/-- Under `endEquivPlanarBrauer`, the identity Temperley–Lieb diagram corresponds to the identity
permutation Brauer diagram with zero circles. -/
theorem endEquivPlanarBrauer_id (n : ℕ) :
    endEquivPlanarBrauer n (id n) =
      (⟨permToBrauer 1, BrauerDiagram.isPlanar_permToBrauer_iff.mpr rfl⟩, 0) := by
  ext : 1
  · exact Subtype.ext (toBrauerDiagram_id n)
  · exact circles_id n

/-- Under `endEquivPlanarBrauer`, vertical reflection acts by flipping the planar Brauer diagram
and preserving the circle count. -/
theorem endEquivPlanarBrauer_verticalReflect {n : ℕ} (x : TLDiagram n n) :
    endEquivPlanarBrauer n (verticalReflect n n x) =
      (⟨x.toBrauerDiagram.flip, BrauerDiagram.IsPlanar.flip x.isPlanar_toBrauerDiagram⟩,
        x.circles) := by
  ext : 1
  · exact Subtype.ext (toBrauerDiagram_verticalReflect x)
  · exact circles_verticalReflect x

/-- Under `endEquivPlanarBrauer`, vertical composition `f.comp g` acts by reversed-order Brauer
stacking `composeDiagram g.toBrauerDiagram f.toBrauerDiagram` and adds
`middleLoopCount g.toBrauerDiagram f.toBrauerDiagram` to the stored circle counts. -/
theorem endEquivPlanarBrauer_comp {n : ℕ} (f g : TLDiagram n n) :
    endEquivPlanarBrauer n (f.comp g) =
      (⟨composeDiagram g.toBrauerDiagram f.toBrauerDiagram,
          g.isPlanar_toBrauerDiagram.composeDiagram f.isPlanar_toBrauerDiagram⟩,
        f.circles + g.circles + middleLoopCount g.toBrauerDiagram f.toBrauerDiagram) := by
  ext : 1
  · exact Subtype.ext (toBrauerDiagram_comp f g)
  · exact circles_comp_eq_add_middleLoopCount f g

/-! ### Two-Strand Generator Witness -/

/-- Composing the two-strand cap `2 → 0` with the cup `0 → 2` creates zero circles. -/
theorem circles_cap_comp_cup : (cap.comp cup).circles = 0 := by
  rw [circles_comp, circles_cap, circles_cup, TauCeti.PlanarMatching.glueMiddleCircles_zero]

/-- The Temperley–Lieb generator `cap.comp cup : TLDiagram 2 2` has underlying Brauer diagram
`capCup 0 1`. -/
theorem toBrauerDiagram_cap_comp_cup : (cap.comp cup).toBrauerDiagram = capCup 0 1 := by
  have e0 : finSumFinRevEquiv 2 2 (2 + 2) rfl (Sum.inl 0) = 0 :=
    Fin.ext (by simp only [finSumFinRevEquiv_inl_val, Fin.val_zero])
  have e1 : finSumFinRevEquiv 2 2 (2 + 2) rfl (Sum.inl 1) = 1 :=
    Fin.ext (by simp only [finSumFinRevEquiv_inl_val, Fin.val_one])
  have e2 : finSumFinRevEquiv 2 2 (2 + 2) rfl (Sum.inr 1) = 2 :=
    Fin.ext (by simp only [finSumFinRevEquiv_inr_val, Fin.val_one]; decide)
  have e3 : finSumFinRevEquiv 2 2 (2 + 2) rfl (Sum.inr 0) = 3 :=
    Fin.ext (by simp only [finSumFinRevEquiv_inr_val, Fin.val_zero]; decide)
  refine (eq_capCup_iff (by decide)).mpr
    ⟨?_, ?_, fun ⟨i, hi⟩ h0 h1 ↦ by
      rcases i with _ | _ | i
      · exact absurd rfl h0
      · exact absurd rfl h1
      · omega⟩ <;>
  · refine (finSumFinRevEquiv 2 2 (2 + 2) rfl).injective ?_
    rw [finSumFinRevEquiv_toBrauerDiagram_val, cap_comp_cup_matching_val]
    simp only [e0, e1, e2, e3]
    decide

/-- The Temperley–Lieb generator `cap.comp cup : TLDiagram 2 2` has zero through strands. -/
theorem through_cap_comp_cup : (cap.comp cup).through = 0 := by
  rw [← propagatingNumber_toBrauerDiagram, toBrauerDiagram_cap_comp_cup,
    BrauerDiagram.propagatingNumber_capCup (by decide)]

/-- Non-vacuity witness on two strands: `e = cap.comp cup : TLDiagram 2 2` has zero circles and
underlying Brauer diagram `capCup 0 1`, while `e.comp e` retains underlying Brauer diagram
`capCup 0 1` and closes up exactly one circle in the middle. -/
theorem exists_temperleyLieb_generator_two :
    ∃ e : TLDiagram 2 2,
      e.circles = 0 ∧
      e.toBrauerDiagram = capCup 0 1 ∧
      (e.comp e).toBrauerDiagram = capCup 0 1 ∧
      (e.comp e).circles = 1 := by
  refine ⟨cap.comp cup, circles_cap_comp_cup, toBrauerDiagram_cap_comp_cup, ?_, ?_⟩
  · rw [toBrauerDiagram_comp, toBrauerDiagram_cap_comp_cup, composeDiagram_capCup_capCup]
  · rw [circles_comp_eq_add_middleLoopCount, circles_cap_comp_cup, toBrauerDiagram_cap_comp_cup,
      middleLoopCount_capCup_capCup (by decide)]

end TLDiagram

end PaperLib
