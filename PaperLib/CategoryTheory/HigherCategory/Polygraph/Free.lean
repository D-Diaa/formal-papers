/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.HigherCategory.Polygraph.Defs
public import Mathlib.Algebra.Group.Nat.Defs

/-!
# Universal Property of Cellular Extensions and Free Strict $n$-Categories

This module establishes the universal property (freeness) of the single-step cellular extension
`PaperLib.CategoryTheory.AdjoinCells`, constructs iterated Burroni $n$-polygraphs ($n$-computads)
and their free single-sorted strict $n$-categories (`PaperLib.CategoryTheory.Polygraph`), and
identifies the free strict $1$-category on the one-wire $1$-polygraph with $(\mathbb{N}, +, 0)$:
1. **Boundary Projections and Lower-Cell Characterizations (`AdjoinCells`)**:
   Evaluation of `AdjoinCells.srcX`/`tgtX` on base cells and generators, and characterization of
   $k$-cells ($k \le m$) in `AdjoinCells.cat` as promoted $k$-cells of `D`.
2. **Universal Property of `AdjoinCells`**:
   Universal lifting `AdjoinCells.lift`, functoriality (`lift_isOmegaPlusFunctor_of_isNCell`,
   `lift_isOmegaPlusFunctor`), uniqueness (`hom_ext`), and `AdjoinCells.strictNCatHomEquiv`.
3. **Iterated Burroni $n$-Polygraphs and Free Strict $n$-Categories**:
   Inductive $n$-polygraphs `Polygraph n` with `FreeCat`, `freeCatStr`, `freeStrictNCat`,
   `zero`, `extend`, `extendOne`, `extendSucc`, `ofOld`, `ofGen`, `extendLift`, `extend_hom_ext`.
4. **Additive Monoids and the One-Wire $1$-Polygraph (`oneWirePolygraph ≅ ℕ`)**:
   `StreetOneCat.ofAddMonoid`, `natAddOmegaCat`, `oneWireCell`, `oneWireArity`, `oneWireEquivNat`,
   and `oneWireStrictNCatIso`.

## Main definitions

- `PaperLib.CategoryTheory.AdjoinCells.lift`,
  `PaperLib.CategoryTheory.AdjoinCells.strictNCatHomEquiv`: universal lift and hom-set equivalence
  for single-step cellular extensions.
- `PaperLib.CategoryTheory.Polygraph`, `PaperLib.CategoryTheory.Polygraph.FreeCat`,
  `PaperLib.CategoryTheory.Polygraph.freeCatStr`,
  `PaperLib.CategoryTheory.Polygraph.instIsStrictNCatFreeCat`,
  `PaperLib.CategoryTheory.Polygraph.freeStrictNCat`,
  `PaperLib.CategoryTheory.Polygraph.zero`, `PaperLib.CategoryTheory.Polygraph.extend`,
  `PaperLib.CategoryTheory.Polygraph.extendOne`, `PaperLib.CategoryTheory.Polygraph.extendSucc`,
  `PaperLib.CategoryTheory.Polygraph.ofOld`, `PaperLib.CategoryTheory.Polygraph.ofGen`,
  `PaperLib.CategoryTheory.Polygraph.extendLift`: inductive $n$-polygraphs and their free strict
  $n$-categories.
- `PaperLib.CategoryTheory.StreetOneCat.ofAddMonoid`,
  `PaperLib.CategoryTheory.natAddOmegaCat`, `PaperLib.CategoryTheory.oneWirePolygraph`,
  `PaperLib.CategoryTheory.oneWireCell`, `PaperLib.CategoryTheory.oneWireArity`,
  `PaperLib.CategoryTheory.oneWireEquivNat`, `PaperLib.CategoryTheory.oneWireStrictNCatIso`:
  additive monoid $1$-categories and the one-wire $1$-polygraph.

## Main results

- `PaperLib.CategoryTheory.AdjoinCells.srcX_ofOld`,
  `PaperLib.CategoryTheory.AdjoinCells.tgtX_ofOld`,
  `PaperLib.CategoryTheory.AdjoinCells.srcX_ofGen`,
  `PaperLib.CategoryTheory.AdjoinCells.tgtX_ofGen`,
  `PaperLib.CategoryTheory.AdjoinCells.isNCell_ofOld_iff`,
  `PaperLib.CategoryTheory.AdjoinCells.isNCell_self_iff_exists_ofOld`,
  `PaperLib.CategoryTheory.AdjoinCells.isNCell_le_iff`: boundary projections and lower-cell
  characterizations.
- `PaperLib.CategoryTheory.AdjoinCells.lift_ofOld`,
  `PaperLib.CategoryTheory.AdjoinCells.lift_ofGen`,
  `PaperLib.CategoryTheory.AdjoinCells.lift_dcomp`,
  `PaperLib.CategoryTheory.AdjoinCells.lift_isOmegaPlusFunctor_of_isNCell`,
  `PaperLib.CategoryTheory.AdjoinCells.lift_isOmegaPlusFunctor`,
  `PaperLib.CategoryTheory.AdjoinCells.hom_ext`: universal property of `AdjoinCells`.
- `PaperLib.CategoryTheory.Polygraph.extendLift_isOmegaPlusFunctor`,
  `PaperLib.CategoryTheory.Polygraph.extend_hom_ext`: universal property of iterated polygraph
  extensions.

## References

- R. Street, *Limits indexed by category-valued 2-functors*, J. Pure Appl. Algebra **8** (1976),
  149–181, DOI: 10.1016/0022-4049(76)90013-X.
- F. Métayer, *Resolutions by polygraphs*, Theory Appl. Categ. **11** (2003), 148–184,
  DOI: 10.70930/tac/867l8axg.
- Y. Guiraud, *Termination orders for three-dimensional rewriting*, J. Pure Appl. Algebra **207**
  (2006), no. 2, 341–371, DOI: 10.1016/j.jpaa.2005.10.011.
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory

universe u v

namespace AdjoinCells

section BoundaryProjections

variable {X : Type u} (D : StreetOmegaPlusCat X) {m : ℕ} {G : Type u} (srcG tgtG : G → X)
  (hglob : ∀ (k : ℕ), k < m → ∀ g : G,
    D.src k (srcG g) = D.src k (tgtG g) ∧ D.tgt k (srcG g) = D.tgt k (tgtG g))

/-- Underlying $k$-source in `X` of a promoted base cell `ofOld x`. -/
@[simp, grind =] lemma srcX_ofOld (k : Fin (m + 1)) (x : X) :
    srcX D srcG tgtG hglob k (ofOld D srcG tgtG hglob x) = D.src k.1 x := rfl

/-- Underlying $k$-target in `X` of a promoted base cell `ofOld x`. -/
@[simp, grind =] lemma tgtX_ofOld (k : Fin (m + 1)) (x : X) :
    tgtX D srcG tgtG hglob k (ofOld D srcG tgtG hglob x) = D.tgt k.1 x := rfl

/-- Underlying $k$-source in `X` of an adjoined $(m + 1)$-generator `ofGen g`. -/
@[simp, grind =] lemma srcX_ofGen (k : Fin (m + 1)) (g : G) :
    srcX D srcG tgtG hglob k (ofGen D srcG tgtG hglob g) = D.src k.1 (srcG g) := rfl

/-- Underlying $k$-target in `X` of an adjoined $(m + 1)$-generator `ofGen g`. -/
@[simp, grind =] lemma tgtX_ofGen (k : Fin (m + 1)) (g : G) :
    tgtX D srcG tgtG hglob k (ofGen D srcG tgtG hglob g) = D.tgt k.1 (tgtG g) := rfl

@[simp, grind =] lemma srcX_mkQuot (k : Fin (m + 1)) (w : WFCell (m := m) D srcG tgtG) :
    srcX D srcG tgtG hglob k (mkQuot D srcG tgtG hglob w) = w.src k := rfl

@[simp, grind =] lemma tgtX_mkQuot (k : Fin (m + 1)) (w : WFCell (m := m) D srcG tgtG) :
    tgtX D srcG tgtG hglob k (mkQuot D srcG tgtG hglob w) = w.tgt k := rfl

end BoundaryProjections

section LowerCellCharacterizations

variable {X : Type u} (D : StreetOmegaPlusCat X) {m : ℕ} {G : Type u} (srcG tgtG : G → X)
  (hglob : ∀ (k : ℕ), k < m → ∀ g : G,
    D.src k (srcG g) = D.src k (tgtG g) ∧ D.tgt k (srcG g) = D.tgt k (tgtG g))
  [IsStrictNCat m D]

/-- At any level $k \le m$, the $k$-source of `q` in `AdjoinCells.cat` is `ofOld` applied to
`srcX`. -/
lemma cat_src_le {k : ℕ} (hk : k ≤ m) (q : AdjoinCells D srcG tgtG hglob) :
    (cat D srcG tgtG hglob).src k q =
      ofOld D srcG tgtG hglob (srcX D srcG tgtG hglob ⟨k, Nat.lt_succ_of_le hk⟩ q) := by
  rw [StreetOmegaPlusCat.src_def, cat_level_le D srcG tgtG hglob hk]; rfl

/-- At any level $k \le m$, the $k$-target of `q` in `AdjoinCells.cat` is `ofOld` applied to
`tgtX`. -/
lemma cat_tgt_le {k : ℕ} (hk : k ≤ m) (q : AdjoinCells D srcG tgtG hglob) :
    (cat D srcG tgtG hglob).tgt k q =
      ofOld D srcG tgtG hglob (tgtX D srcG tgtG hglob ⟨k, Nat.lt_succ_of_le hk⟩ q) := by
  rw [StreetOmegaPlusCat.tgt_def, cat_level_le D srcG tgtG hglob hk]; rfl

/-- A promoted base cell `ofOld x` is a $k$-cell in `AdjoinCells.cat` if and only if `x` is a
$k$-cell in `D`. -/
@[grind =] lemma isNCell_ofOld_iff (k : ℕ) (x : X) :
    (cat D srcG tgtG hglob).IsNCell k (ofOld D srcG tgtG hglob x) ↔ D.IsNCell k x := by
  rw [StreetOmegaPlusCat.isNCell_iff, StreetOmegaPlusCat.isNCell_iff, cat_src_ofOld]
  exact (ofOld_injective D srcG tgtG hglob).eq_iff

/-- An element of `AdjoinCells D srcG tgtG hglob` is an $m$-cell of `AdjoinCells.cat` if and only
if it lies in the image of `ofOld`. -/
lemma isNCell_self_iff_exists_ofOld (q : AdjoinCells D srcG tgtG hglob) :
    (cat D srcG tgtG hglob).IsNCell m q ↔ ∃ x : X, ofOld D srcG tgtG hglob x = q := by
  refine ⟨fun hq ↦ ?_, ?_⟩
  · rw [StreetOmegaPlusCat.isNCell_iff, cat_src_le D srcG tgtG hglob (Nat.le_refl m) q] at hq
    exact ⟨srcX D srcG tgtG hglob (Fin.last m) q, hq⟩
  · rintro ⟨x, rfl⟩
    exact (isNCell_ofOld_iff D srcG tgtG hglob m x).mpr (IsStrictNCat.isNCell (n := m) x)

/-- For $k \le m$, an element of `AdjoinCells D srcG tgtG hglob` is a $k$-cell of
`AdjoinCells.cat` if and only if it is `ofOld x` for some $k$-cell `x` of `D`. -/
lemma isNCell_le_iff {k : ℕ} (hk : k ≤ m) (q : AdjoinCells D srcG tgtG hglob) :
    (cat D srcG tgtG hglob).IsNCell k q ↔
      ∃ x : X, D.IsNCell k x ∧ ofOld D srcG tgtG hglob x = q := by
  refine ⟨fun hq ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := (isNCell_self_iff_exists_ofOld D srcG tgtG hglob q).mp
      ((cat D srcG tgtG hglob).isNCell_mono hk hq)
    exact ⟨x, (isNCell_ofOld_iff D srcG tgtG hglob k x).mp hq, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact (isNCell_ofOld_iff D srcG tgtG hglob k x).mpr hx

end LowerCellCharacterizations

/-- Evaluate a raw pasting expression in a target $\omega^+$-category `E` along base map `fOld`
and generator map `fGen`. -/
@[expose]
noncomputable def evalRaw {m : ℕ} {X G : Type u} {Y : Type v}
    (E : StreetOmegaPlusCat Y) (fOld : X → Y) (fGen : G → Y) :
    RawExtCell m X G → Y
  | .ofOld x => fOld x
  | .gen g => fGen g
  | .comp k a b =>
    @dite Y (E.tgt k.1 (evalRaw E fOld fGen a) = E.src k.1 (evalRaw E fOld fGen b))
      (Classical.propDecidable _)
      (fun h ↦ StreetOmegaPlusCat.dcomp E k.1 (evalRaw E fOld fGen a) (evalRaw E fOld fGen b) h)
      (fun _ ↦ evalRaw E fOld fGen a)

lemma evalRaw_def {m : ℕ} {X G : Type u} {Y : Type v}
    (E : StreetOmegaPlusCat Y) (fOld : X → Y) (fGen : G → Y) (c : RawExtCell m X G) :
    evalRaw E fOld fGen c = match c with
      | .ofOld x => fOld x
      | .gen g => fGen g
      | .comp k a b =>
        @dite Y (E.tgt k.1 (evalRaw E fOld fGen a) = E.src k.1 (evalRaw E fOld fGen b))
          (Classical.propDecidable _)
          (fun h ↦ StreetOmegaPlusCat.dcomp E k.1 (evalRaw E fOld fGen a) (evalRaw E fOld fGen b) h)
          (fun _ ↦ evalRaw E fOld fGen a) := by
  cases c <;> rfl

private lemma evalWF_comp {X : Type u} (D : StreetOmegaPlusCat X) {m : ℕ} {G : Type u}
    (srcG tgtG : G → X) {Y : Type v} (E : StreetOmegaPlusCat Y)
    (fOld : X → Y) (fGen : G → Y)
    (k : Fin (m + 1)) (a b : WFCell (m := m) D srcG tgtG) (hab : a.tgt k = b.src k)
    (hE : E.tgt k.1 (evalRaw E fOld fGen a.1) = E.src k.1 (evalRaw E fOld fGen b.1)) :
    evalRaw E fOld fGen (WFCell.comp k a b hab).1 =
      StreetOmegaPlusCat.dcomp E k.1 (evalRaw E fOld fGen a.1) (evalRaw E fOld fGen b.1) hE := by
  rw [WFCell.comp_def]; simp only [evalRaw, hE, ↓reduceDIte]

section UniversalLift

variable {X : Type u} (D : StreetOmegaPlusCat X) {m : ℕ} {G : Type u} (srcG tgtG : G → X)
  (hglob : ∀ (k : ℕ), k < m → ∀ g : G,
    D.src k (srcG g) = D.src k (tgtG g) ∧ D.tgt k (srcG g) = D.tgt k (tgtG g))
  [IsStrictNCat m D]

private lemma evalRaw_gen_src_tgt {Y : Type v} (E : StreetOmegaPlusCat Y)
    (fOld : X → Y) (hfOld : IsOmegaPlusFunctor D E fOld)
    (fGen : G → Y) (hSrc : ∀ g : G, E.src m (fGen g) = fOld (srcG g))
    (hTgt : ∀ g : G, E.tgt m (fGen g) = fOld (tgtG g)) (g : G) (l : Fin (m + 1)) :
    E.src l.1 (fGen g) = fOld (D.src l.1 (srcG g)) ∧
    E.tgt l.1 (fGen g) = fOld (D.tgt l.1 (tgtG g)) := by
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l.2) with hl_eq | hl_lt
  · rw [hl_eq, hSrc g, hTgt g, IsStrictNCat.src_eq_self D (Nat.le_refl m) (srcG g),
      IsStrictNCat.tgt_eq_self D (Nat.le_refl m) (tgtG g)]
    exact ⟨rfl, rfl⟩
  · exact ⟨by rw [← E.src_low_src_high hl_lt (fGen g), hSrc g, ← hfOld.map_src l.1 (srcG g)],
      by rw [← E.tgt_low_tgt_high hl_lt (fGen g), hTgt g, ← hfOld.map_tgt l.1 (tgtG g)]⟩

section LiftData

variable {Y : Type v} (E : StreetOmegaPlusCat Y)
  (fOld : X → Y) (hfOld : IsOmegaPlusFunctor D E fOld)
  (fGen : G → Y) (hSrc : ∀ g : G, E.src m (fGen g) = fOld (srcG g))
  (hTgt : ∀ g : G, E.tgt m (fGen g) = fOld (tgtG g))

include hglob hfOld hSrc hTgt in
private lemma evalRaw_src_tgt {c : RawExtCell m X G} (hc : c.wf D srcG tgtG) (l : Fin (m + 1)) :
    E.src l.1 (evalRaw E fOld fGen c) = fOld (c.rawSrc D srcG l) ∧
    E.tgt l.1 (evalRaw E fOld fGen c) = fOld (c.rawTgt D tgtG l) := by
  induction c generalizing l with
  | ofOld x => exact ⟨(hfOld.map_src l.1 x).symm, (hfOld.map_tgt l.1 x).symm⟩
  | gen g => exact evalRaw_gen_src_tgt D srcG tgtG E fOld hfOld fGen hSrc hTgt g l
  | comp j a b iha ihb =>
    rw [RawExtCell.wf_comp] at hc; rcases hc with ⟨ha, hb, hab⟩
    have h_comp : E.tgt j.1 (evalRaw E fOld fGen a) = E.src j.1 (evalRaw E fOld fGen b) :=
      (iha ha j).2.trans ((congrArg fOld hab).trans (ihb hb j).1.symm)
    have heval : evalRaw E fOld fGen (.comp j a b) =
        StreetOmegaPlusCat.dcomp E j.1 (evalRaw E fOld fGen a) (evalRaw E fOld fGen b) h_comp := by
      simp only [evalRaw, h_comp, ↓reduceDIte]
    rw [heval]
    rcases le_or_gt l.1 j.1 with hlj | hjl
    · have hlj' : l ≤ j := hlj
      rw [RawExtCell.rawSrc_comp_le D srcG hlj', RawExtCell.rawTgt_comp_le D tgtG hlj']
      rcases Nat.eq_or_lt_of_le hlj with heq | hlt
      · rw [heq, StreetOmegaPlusCat.dcomp_src E j.1 h_comp,
          StreetOmegaPlusCat.dcomp_tgt E j.1 h_comp]
        have hfin : l = j := Fin.ext heq; subst hfin; exact ⟨(iha ha l).1, (ihb hb l).2⟩
      · exact ⟨(StreetOmegaPlusCat.dcomp_src_low E hlt h_comp).trans (iha ha l).1,
          (StreetOmegaPlusCat.dcomp_tgt_low E hlt h_comp).trans (ihb hb l).2⟩
    · have hjl' : j < l := hjl
      obtain ⟨_, hat_s, _, hat_t⟩ := RawExtCell.glob_raw D srcG tgtG hglob ha hjl'
      obtain ⟨hbs_s, _, hbs_t, _⟩ := RawExtCell.glob_raw D srcG tgtG hglob hb hjl'
      have hs_D : D.tgt j.1 (a.rawSrc D srcG l) = D.src j.1 (b.rawSrc D srcG l) :=
        hat_s.trans (hab.trans hbs_s.symm)
      have ht_D : D.tgt j.1 (a.rawTgt D tgtG l) = D.src j.1 (b.rawTgt D tgtG l) :=
        hat_t.trans (hab.trans hbs_t.symm)
      rw [RawExtCell.rawSrc_comp_gt D srcG hjl' hs_D, RawExtCell.rawTgt_comp_gt D tgtG hjl' ht_D]
      obtain ⟨has_E, hat_E⟩ := iha ha l; obtain ⟨hbs_E, hbt_E⟩ := ihb hb l
      have hs_f : E.tgt j.1 (fOld (a.rawSrc D srcG l)) = E.src j.1 (fOld (b.rawSrc D srcG l)) := by
        rw [← hfOld.map_tgt, ← hfOld.map_src, hs_D]
      have ht_f : E.tgt j.1 (fOld (a.rawTgt D tgtG l)) = E.src j.1 (fOld (b.rawTgt D tgtG l)) := by
        rw [← hfOld.map_tgt, ← hfOld.map_src, ht_D]
      have hs_E : E.tgt j.1 (E.src l.1 (evalRaw E fOld fGen a)) =
          E.src j.1 (E.src l.1 (evalRaw E fOld fGen b)) := by rw [has_E, hbs_E]; exact hs_f
      have ht_E : E.tgt j.1 (E.tgt l.1 (evalRaw E fOld fGen a)) =
          E.src j.1 (E.tgt l.1 (evalRaw E fOld fGen b)) := by rw [hat_E, hbt_E]; exact ht_f
      exact ⟨(StreetOmegaPlusCat.dcomp_src_high E hjl h_comp hs_E).trans
          ((StreetOmegaPlusCat.dcomp_congr_cells has_E hbs_E hs_E hs_f).trans
            (IsOmegaPlusFunctor.map_dcomp hfOld j.1 hs_D hs_f).symm),
        (StreetOmegaPlusCat.dcomp_tgt_high E hjl h_comp ht_E).trans
          ((StreetOmegaPlusCat.dcomp_congr_cells hat_E hbt_E ht_E ht_f).trans
            (IsOmegaPlusFunctor.map_dcomp hfOld j.1 ht_D ht_f).symm)⟩

include hglob hfOld hSrc hTgt in
private lemma evalWF_composable {k : Fin (m + 1)} {a b : WFCell (m := m) D srcG tgtG}
    (hab : a.tgt k = b.src k) :
    E.tgt k.1 (evalRaw E fOld fGen a.1) = E.src k.1 (evalRaw E fOld fGen b.1) :=
  (evalRaw_src_tgt D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt a.2 k).2.trans
    ((congrArg fOld hab).trans
      (evalRaw_src_tgt D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt b.2 k).1.symm)

include hfOld hSrc hTgt in
/-- Evaluation of well-formed pasting expressions in `E` is invariant under `ExtAxRel`. -/
lemma evalRaw_respects_extAxRel {a b : WFCell (m := m) D srcG tgtG}
    (hrel : ExtAxRel D srcG tgtG hglob a b) :
    evalRaw E fOld fGen a.1 = evalRaw E fOld fGen b.1 := by
  have compE := fun {k : Fin (m + 1)} {u v : WFCell (m := m) D srcG tgtG}
      (huv : u.tgt k = v.src k) ↦
    evalWF_composable D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt huv
  have evalC := fun (k : Fin (m + 1)) (u v : WFCell (m := m) D srcG tgtG)
      (huv : u.tgt k = v.src k) ↦
    evalWF_comp D srcG tgtG E fOld fGen k u v huv (compE huv)
  induction hrel with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | @comp_left k u u' v _ h h' ih =>
    rw [evalC k u v h, evalC k u' v h']; exact StreetOmegaPlusCat.dcomp_congr_cells ih rfl _ _
  | @comp_right k u v v' _ h h' ih =>
    rw [evalC k u v h, evalC k u v' h']; exact StreetOmegaPlusCat.dcomp_congr_cells rfl ih _ _
  | @ofOld_comp k _ x y h =>
    let hw := (WFCell.tgt_ofOld (D := D) (m := m) (srcG := srcG) (tgtG := tgtG) k x).trans
      (h.trans (WFCell.src_ofOld (D := D) (m := m) (srcG := srcG) (tgtG := tgtG) k y).symm)
    rw [evalC k (WFCell.ofOld x) (WFCell.ofOld y) hw, ← StreetOmegaPlusCat.dcomp_def D k.1 x y h]
    exact (IsOmegaPlusFunctor.map_dcomp hfOld k.1 h (compE hw)).symm
  | @comp_assoc k u v w huv hvw =>
    let huv_w := (WFCell.tgt_comp_le (Nat.le_refl k.1) huv).trans hvw
    let hu_vw := huv.trans (WFCell.src_comp_le (Nat.le_refl k.1) hvw).symm
    rw [evalC k (WFCell.comp k u v huv) w huv_w, evalC k u (WFCell.comp k v w hvw) hu_vw]
    exact (StreetOmegaPlusCat.dcomp_congr_cells (evalC k u v huv) rfl _
        ((StreetOmegaPlusCat.dcomp_tgt E k.1 (compE huv)).trans (compE hvw))).trans
      ((StreetOmegaPlusCat.dcomp_assoc E k.1 (compE huv) (compE hvw)).trans
        (StreetOmegaPlusCat.dcomp_congr_cells rfl (evalC k v w hvw).symm _ _))
  | comp_left_id k u =>
    rw [evalC k (WFCell.ofOld (u.src k)) u (WFCell.tgt_ofOld_src_eq k u)]
    have hs := (evalRaw_src_tgt D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt u.2 k).1
    exact (StreetOmegaPlusCat.dcomp_congr_cells hs.symm rfl _ (E.tgt_src k.1 _)).trans
      (StreetOmegaPlusCat.dcomp_src_left E k.1 (evalRaw E fOld fGen u.1))
  | comp_right_id k u =>
    rw [evalC k u (WFCell.ofOld (u.tgt k)) (WFCell.tgt_eq_src_ofOld_tgt k u)]
    have ht := (evalRaw_src_tgt D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt u.2 k).2
    exact (StreetOmegaPlusCat.dcomp_congr_cells rfl ht.symm _ (E.src_tgt k.1 _).symm).trans
      (StreetOmegaPlusCat.dcomp_tgt_right E k.1 (evalRaw E fOld fGen u.1))
  | @interchange i j hij u v w z huv hwz huw hvz =>
    let ho₁ := WFCell.interchange_comp₁ hglob hij huv hwz huw
    let ho₂ := WFCell.interchange_comp₂ hglob hij huv hwz huw hvz
    rw [evalC i (WFCell.comp j u v huv) (WFCell.comp j w z hwz) ho₁,
      evalC j (WFCell.comp i u w huw) (WFCell.comp i v z hvz) ho₂]
    have h_uv := evalC j u v huv; have h_wz := evalC j w z hwz
    have h_uw := evalC i u w huw; have h_vz := evalC i v z hvz
    have ho₁_E : E.tgt i.1 (StreetOmegaPlusCat.dcomp E j.1 _ _ (compE huv)) =
        E.src i.1 (StreetOmegaPlusCat.dcomp E j.1 _ _ (compE hwz)) := by
      rw [← h_uv, ← h_wz]; exact compE ho₁
    have ho₂_E : E.tgt j.1 (StreetOmegaPlusCat.dcomp E i.1 _ _ (compE huw)) =
        E.src j.1 (StreetOmegaPlusCat.dcomp E i.1 _ _ (compE hvz)) := by
      rw [← h_uw, ← h_vz]; exact compE ho₂
    exact (StreetOmegaPlusCat.dcomp_congr_cells h_uv h_wz (compE ho₁) ho₁_E).trans
      ((StreetOmegaPlusCat.dcomp_interchange E hij (compE huv) (compE hwz)
          (compE huw) (compE hvz) ho₁_E ho₂_E).trans
        (StreetOmegaPlusCat.dcomp_congr_cells h_uw.symm h_vz.symm ho₂_E (compE ho₂)))

/-- Universal lifting map out of `AdjoinCells D srcG tgtG hglob` into any single-sorted
$\omega^+$-category `E`, induced by an $\omega^+$-functor `fOld : X → Y` on `D` and an assignment
`fGen : G → Y` of formal $(m + 1)$-generators with matching $m$-sources and $m$-targets. -/
@[expose]
noncomputable def lift : AdjoinCells D srcG tgtG hglob → Y :=
  liftQuot D srcG tgtG hglob (fun w ↦ evalRaw E fOld fGen w.1)
    (fun _ _ hr ↦ evalRaw_respects_extAxRel D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt hr)

lemma lift_def : lift D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt =
    liftQuot D srcG tgtG hglob (fun w ↦ evalRaw E fOld fGen w.1) (fun _ _ hr ↦
      evalRaw_respects_extAxRel D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt hr) := rfl

@[simp, grind =] lemma lift_ofOld (x : X) :
    lift D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt (ofOld D srcG tgtG hglob x) = fOld x := rfl

@[simp, grind =] lemma lift_ofGen (g : G) :
    lift D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt (ofGen D srcG tgtG hglob g) = fGen g := rfl

private lemma lift_src_le {k : ℕ} (hk : k ≤ m) (q : AdjoinCells D srcG tgtG hglob) :
    lift D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt ((cat D srcG tgtG hglob).src k q) =
      E.src k (lift D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt q) := by
  rw [cat_src_le D srcG tgtG hglob hk q, lift_ofOld]
  exact Quotient.inductionOn q fun w ↦ (evalRaw_src_tgt D srcG tgtG hglob E fOld hfOld fGen
    hSrc hTgt w.2 ⟨k, Nat.lt_succ_of_le hk⟩).1.symm

private lemma lift_tgt_le {k : ℕ} (hk : k ≤ m) (q : AdjoinCells D srcG tgtG hglob) :
    lift D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt ((cat D srcG tgtG hglob).tgt k q) =
      E.tgt k (lift D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt q) := by
  rw [cat_tgt_le D srcG tgtG hglob hk q, lift_ofOld]
  exact Quotient.inductionOn q fun w ↦ (evalRaw_src_tgt D srcG tgtG hglob E fOld hfOld fGen
    hSrc hTgt w.2 ⟨k, Nat.lt_succ_of_le hk⟩).2.symm

/-- `AdjoinCells.lift` preserves diagrammatic $k$-composites for every $k \le m$. -/
lemma lift_dcomp {k : ℕ} (hk : k ≤ m) {q₁ q₂ : AdjoinCells D srcG tgtG hglob}
    (h : (cat D srcG tgtG hglob).tgt k q₁ = (cat D srcG tgtG hglob).src k q₂)
    (h' : E.tgt k (lift D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt q₁) =
      E.src k (lift D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt q₂)) :
    lift D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt
        (StreetOmegaPlusCat.dcomp (cat D srcG tgtG hglob) k q₁ q₂ h) =
      StreetOmegaPlusCat.dcomp E k (lift D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt q₁)
        (lift D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt q₂) h' := by
  revert h h'; refine Quotient.inductionOn₂ q₁ q₂ fun a b h h' ↦ ?_
  let kf : Fin (m + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have hab : a.tgt kf = b.src kf := ofOld_injective D srcG tgtG hglob
    ((cat_tgt_le D srcG tgtG hglob hk (mkQuot D srcG tgtG hglob a)).symm.trans
      (h.trans (cat_src_le D srcG tgtG hglob hk (mkQuot D srcG tgtG hglob b))))
  change lift D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt
    (StreetOmegaPlusCat.dcomp (cat D srcG tgtG hglob) kf.1
    (mkQuot D srcG tgtG hglob a) (mkQuot D srcG tgtG hglob b) h) = _
  rw [cat_dcomp_mkQuot D srcG tgtG hglob kf a b hab h]
  exact evalWF_comp D srcG tgtG E fOld fGen kf a b hab h'

/-- When every image `fGen g` is an $(m + 1)$-cell of `E`, `AdjoinCells.lift` is an
$\omega^+$-functor from `AdjoinCells.cat D srcG tgtG hglob` to `E`. -/
lemma lift_isOmegaPlusFunctor_of_isNCell (hCell : ∀ g : G, E.IsNCell (m + 1) (fGen g)) :
    IsOmegaPlusFunctor (cat D srcG tgtG hglob) E
      (lift D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt) := by
  let L := lift D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt
  have hL_cell : ∀ q : AdjoinCells D srcG tgtG hglob, E.IsNCell (m + 1) (L q) := by
    refine term_induction D srcG tgtG hglob ?_ hCell ?_
    · exact fun x ↦
        hfOld.map_isNCell (D.isNCell_mono (Nat.le_succ m) (IsStrictNCat.isNCell (n := m) x))
    · intro k a b h iha ihb
      have h' : E.tgt k.1 (L a) = E.src k.1 (L b) := by
        rw [← lift_tgt_le D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt
            (Nat.le_of_lt_succ k.2) a,
          ← lift_src_le D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt
            (Nat.le_of_lt_succ k.2) b, h]
      rw [show L (StreetOmegaPlusCat.dcomp (cat D srcG tgtG hglob) k.1 a b h) =
            StreetOmegaPlusCat.dcomp E k.1 (L a) (L b) h' from
        lift_dcomp D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt (Nat.le_of_lt_succ k.2) h h']
      exact StreetOmegaPlusCat.isNCell_dcomp E k.1 iha ihb h'
  intro n
  rw [isStreetOneFunctor_iff]
  by_cases hn : n ≤ m
  · refine ⟨fun q ↦ ?_, fun q ↦ ?_, fun q₁ q₂ h ↦ ?_⟩
    · simp only [StreetOmegaPlusCat.level_src]
      exact lift_src_le D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt hn q
    · simp only [StreetOmegaPlusCat.level_tgt]
      exact lift_tgt_le D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt hn q
    · simp only [StreetOmegaPlusCat.level_src, StreetOmegaPlusCat.level_tgt,
        StreetOmegaPlusCat.level_comp] at h ⊢
      have h' : E.src n (L q₁) = E.tgt n (L q₂) := by
        rw [← lift_src_le D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt hn q₁,
          ← lift_tgt_le D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt hn q₂, h]
      exact ⟨h', lift_dcomp D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt hn h.symm h'.symm⟩
  · have hgt : m < n := Nat.lt_of_not_ge hn
    have hmn : m + 1 ≤ n := Nat.succ_le_of_lt hgt
    rw [cat_level_gt D srcG tgtG hglob hgt]
    refine ⟨fun q ↦ ?_, fun q ↦ ?_, fun q₁ q₂ h ↦ ?_⟩
    · simp only [StreetOneCat.discrete_src, StreetOmegaPlusCat.level_src]
      exact (E.src_eq_self_of_isNCell hmn (hL_cell q)).symm
    · simp only [StreetOneCat.discrete_tgt, StreetOmegaPlusCat.level_tgt]
      exact (E.tgt_eq_self_of_isNCell hmn (hL_cell q)).symm
    · simp only [StreetOneCat.discrete_src, StreetOneCat.discrete_tgt] at h; subst h
      simp only [StreetOmegaPlusCat.level_src, StreetOmegaPlusCat.level_tgt,
        StreetOmegaPlusCat.level_comp]
      have h' : E.src n (L q₁) = E.tgt n (L q₁) := by
        rw [E.src_eq_self_of_isNCell hmn (hL_cell q₁), E.tgt_eq_self_of_isNCell hmn (hL_cell q₁)]
      exact ⟨h', (E.comp_eq_of_isNCell (E.isNCell_mono hmn (hL_cell q₁)) h').symm⟩

end LiftData

/-- When the target `E` is a strict $(m + 1)$-category, `AdjoinCells.lift` is unconditionally an
$\omega^+$-functor from `AdjoinCells.cat D srcG tgtG hglob` to `E`. -/
lemma lift_isOmegaPlusFunctor {Y : Type v} (E : StreetOmegaPlusCat Y) [IsStrictNCat (m + 1) E]
    (fOld : X → Y) (hfOld : IsOmegaPlusFunctor D E fOld)
    (fGen : G → Y) (hSrc : ∀ g : G, E.src m (fGen g) = fOld (srcG g))
    (hTgt : ∀ g : G, E.tgt m (fGen g) = fOld (tgtG g)) :
    IsOmegaPlusFunctor (cat D srcG tgtG hglob) E
      (lift D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt) :=
  lift_isOmegaPlusFunctor_of_isNCell D srcG tgtG hglob E fOld hfOld fGen hSrc hTgt
    fun g ↦ IsStrictNCat.isNCell (n := m + 1) (fGen g)

/-- Uniqueness of $\omega^+$-functors out of `AdjoinCells`: two $\omega^+$-functors into `E` that
agree on `ofOld` and `ofGen` are equal. -/
lemma hom_ext {Y : Type v} {E : StreetOmegaPlusCat Y}
    {F₁ F₂ : AdjoinCells D srcG tgtG hglob → Y}
    (hF₁ : IsOmegaPlusFunctor (cat D srcG tgtG hglob) E F₁)
    (hF₂ : IsOmegaPlusFunctor (cat D srcG tgtG hglob) E F₂)
    (hOld : ∀ x : X, F₁ (ofOld D srcG tgtG hglob x) = F₂ (ofOld D srcG tgtG hglob x))
    (hGen : ∀ g : G, F₁ (ofGen D srcG tgtG hglob g) = F₂ (ofGen D srcG tgtG hglob g)) :
    F₁ = F₂ := by
  funext q
  refine term_induction D srcG tgtG hglob hOld hGen ?_ q
  intro k a b h iha ihb
  have h₁ : E.tgt k.1 (F₁ a) = E.src k.1 (F₁ b) := by rw [← hF₁.map_tgt, ← hF₁.map_src, h]
  have h₂ : E.tgt k.1 (F₂ a) = E.src k.1 (F₂ b) := by rw [← hF₂.map_tgt, ← hF₂.map_src, h]
  exact (IsOmegaPlusFunctor.map_dcomp hF₁ k.1 h h₁).trans
    ((StreetOmegaPlusCat.dcomp_congr_cells iha ihb h₁ h₂).trans
      (IsOmegaPlusFunctor.map_dcomp hF₂ k.1 h h₂).symm)

/-- Extract the base functor and generator boundary data from a `StrictNCat (m + 1)` morphism out
of `AdjoinCells`. -/
@[expose]
noncomputable def strictNCatHomToData (T : StrictNCat.{u} (m + 1))
    (F : StrictNCat.of (m + 1) (AdjoinCells D srcG tgtG hglob) (cat D srcG tgtG hglob) ⟶ T) :
    Σ fOld : StreetOmegaPlusFunctor D T.str,
      { fGen : G → T //
        (∀ g : G, T.str.src m (fGen g) = fOld.toFun (srcG g)) ∧
        (∀ g : G, T.str.tgt m (fGen g) = fOld.toFun (tgtG g)) } :=
  ⟨StreetOmegaPlusFunctor.ofIsOmegaPlusFunctor (fun x ↦ F.fn (ofOld D srcG tgtG hglob x))
      ((ofOld_isOmegaPlusFunctor D srcG tgtG hglob).comp F.isFunctor),
    ⟨fun g ↦ F.fn (ofGen D srcG tgtG hglob g),
      fun g ↦ (F.isFunctor.map_src m (ofGen D srcG tgtG hglob g)).symm.trans
        (congrArg F.fn (cat_src_self_ofGen D srcG tgtG hglob g)),
      fun g ↦ (F.isFunctor.map_tgt m (ofGen D srcG tgtG hglob g)).symm.trans
        (congrArg F.fn (cat_tgt_self_ofGen D srcG tgtG hglob g))⟩⟩

/-- Universal property of `AdjoinCells` in `StrictNCat (m + 1)`: morphisms out of the cellular
extension into any strict $(m + 1)$-category `T` correspond bijectively to pairs `(fOld, fGen)`
with matching codimension-`m` boundaries. -/
@[expose]
noncomputable def strictNCatHomEquiv (T : StrictNCat.{u} (m + 1)) :
    (StrictNCat.of (m + 1) (AdjoinCells D srcG tgtG hglob) (cat D srcG tgtG hglob) ⟶ T) ≃
      Σ fOld : StreetOmegaPlusFunctor D T.str,
        { fGen : G → T //
          (∀ g : G, T.str.src m (fGen g) = fOld.toFun (srcG g)) ∧
          (∀ g : G, T.str.tgt m (fGen g) = fOld.toFun (tgtG g)) } where
  toFun := strictNCatHomToData D srcG tgtG hglob T
  invFun d := StrictNCat.Hom.mk'
    (lift D srcG tgtG hglob T.str d.1.toFun d.1.isOmegaPlusFunctor d.2.1 d.2.2.1 d.2.2.2)
    (lift_isOmegaPlusFunctor D srcG tgtG hglob T.str d.1.toFun d.1.isOmegaPlusFunctor
      d.2.1 d.2.2.1 d.2.2.2)
  left_inv F := by
    let d := strictNCatHomToData D srcG tgtG hglob T F
    exact OmegaPlusCat.Hom.ext_fn <| hom_ext D srcG tgtG hglob
      (lift_isOmegaPlusFunctor D srcG tgtG hglob T.str d.1.toFun d.1.isOmegaPlusFunctor
        d.2.1 d.2.2.1 d.2.2.2) F.isFunctor (fun _ ↦ rfl) (fun _ ↦ rfl)
  right_inv d := by
    rcases d with ⟨fOld, ⟨fGen, hSrc, hTgt⟩⟩
    exact Sigma.ext (StreetOmegaPlusFunctor.ext rfl) (heq_of_eq (Subtype.ext rfl))

lemma strictNCatHomEquiv_def (T : StrictNCat.{u} (m + 1)) :
    strictNCatHomEquiv D srcG tgtG hglob T =
      ⟨strictNCatHomToData D srcG tgtG hglob T,
        (strictNCatHomEquiv D srcG tgtG hglob T).invFun,
        (strictNCatHomEquiv D srcG tgtG hglob T).left_inv,
        (strictNCatHomEquiv D srcG tgtG hglob T).right_inv⟩ := rfl

@[simp, grind =] lemma strictNCatHomEquiv_apply_fst_toFun (T : StrictNCat.{u} (m + 1))
    (F : StrictNCat.of (m + 1) (AdjoinCells D srcG tgtG hglob) (cat D srcG tgtG hglob) ⟶ T)
    (x : X) :
    (strictNCatHomEquiv D srcG tgtG hglob T F).1.toFun x = F.fn (ofOld D srcG tgtG hglob x) := rfl

@[simp, grind =] lemma strictNCatHomEquiv_apply_snd_val (T : StrictNCat.{u} (m + 1))
    (F : StrictNCat.of (m + 1) (AdjoinCells D srcG tgtG hglob) (cat D srcG tgtG hglob) ⟶ T)
    (g : G) :
    (strictNCatHomEquiv D srcG tgtG hglob T F).2.1 g = F.fn (ofGen D srcG tgtG hglob g) := rfl

@[simp, grind =] lemma strictNCatHomEquiv_symm_apply_fn (T : StrictNCat.{u} (m + 1))
    (d : Σ fOld : StreetOmegaPlusFunctor D T.str,
      { fGen : G → T //
        (∀ g : G, T.str.src m (fGen g) = fOld.toFun (srcG g)) ∧
        (∀ g : G, T.str.tgt m (fGen g) = fOld.toFun (tgtG g)) }) :
    OmegaPlusCat.Hom.fn ((strictNCatHomEquiv D srcG tgtG hglob T).symm d) =
      lift D srcG tgtG hglob T.str d.1.toFun d.1.isOmegaPlusFunctor d.2.1 d.2.2.1 d.2.2.2 := rfl

end UniversalLift

end AdjoinCells

/-- Recursive bundle simultaneously defining the type of Burroni $n$-polygraphs, their free cell
carriers, their free single-sorted $\omega^+$-category structures, and their strict $n$-category
witnesses. -/
@[expose]
noncomputable def polygraphBundle (n : ℕ) :
    Σ (Pol : Type (u + 1)) (FreeCat : Pol → Type u),
      { freeCatStr : ∀ P : Pol, StreetOmegaPlusCat (FreeCat P) //
        ∀ P : Pol, IsStrictNCat n (freeCatStr P) } :=
  Nat.rec
    (motive := fun k ↦
      Σ (Pol : Type (u + 1)) (FreeCat : Pol → Type u),
        { freeCatStr : ∀ P : Pol, StreetOmegaPlusCat (FreeCat P) //
          ∀ P : Pol, IsStrictNCat k (freeCatStr P) })
    ⟨Type u, fun G₀ ↦ G₀,
      ⟨fun G₀ ↦ StreetOmegaPlusCat.discrete G₀, fun _ ↦ inferInstance⟩⟩
    (fun l B ↦
      ⟨Σ (P : B.1) (G : Type u),
          { st : (G → B.2.1 P) × (G → B.2.1 P) //
            ∀ (k : ℕ), k < l → ∀ g : G,
              (B.2.2.1 P).src k (st.1 g) = (B.2.2.1 P).src k (st.2 g) ∧
              (B.2.2.1 P).tgt k (st.1 g) = (B.2.2.1 P).tgt k (st.2 g) },
        fun ⟨P, _, ⟨st, hglob⟩⟩ ↦ AdjoinCells (B.2.2.1 P) st.1 st.2 hglob,
        ⟨fun ⟨P, _, ⟨st, hglob⟩⟩ ↦
            @AdjoinCells.cat _ (B.2.2.1 P) l _ st.1 st.2 hglob (B.2.2.2 P),
          fun ⟨P, _, ⟨st, hglob⟩⟩ ↦
            @AdjoinCells.instIsStrictNCatSucc _ (B.2.2.1 P) l _ st.1 st.2 hglob (B.2.2.2 P)⟩⟩)
    n

/-- Iterated Burroni $n$-polygraph ($n$-computad) in universe `u`: a $0$-polygraph is a carrier
type of $0$-generators, and an $(n + 1)$-polygraph extends an $n$-polygraph `P` by a type of
$(n + 1)$-generators equipped with parallel boundary maps into `P.FreeCat`. -/
@[expose]
def Polygraph (n : ℕ) : Type (u + 1) := (polygraphBundle.{u} n).1

namespace Polygraph

lemma polygraph_def (n : ℕ) : Polygraph.{u} n = (polygraphBundle.{u} n).1 := rfl

section Basic

variable {n : ℕ} (P : Polygraph.{u} n)

/-- Underlying carrier type of cells of the free strict $n$-category generated by `P`. -/
@[expose]
def FreeCat : Type u := (polygraphBundle.{u} n).2.1 P

lemma freeCat_def : P.FreeCat = (polygraphBundle.{u} n).2.1 P := rfl

/-- Canonical single-sorted $\omega^+$-category structure on `P.FreeCat`. -/
@[expose]
noncomputable def freeCatStr : StreetOmegaPlusCat P.FreeCat := (polygraphBundle.{u} n).2.2.1 P

lemma freeCatStr_def : P.freeCatStr = (polygraphBundle.{u} n).2.2.1 P := rfl

/-- `P.freeCatStr` is a single-sorted strict $n$-category. -/
@[expose]
instance instIsStrictNCatFreeCat : IsStrictNCat n P.freeCatStr := (polygraphBundle.{u} n).2.2.2 P

/-- `P.freeCatStr` is a cellular strict $\omega$-category. -/
@[expose]
instance instIsOmegaCatFreeCat : IsOmegaCat P.freeCatStr := (instIsStrictNCatFreeCat P).isOmegaCat

/-- Bundled free strict $n$-category in `StrictNCat.{u} n` generated by `P`. -/
@[expose]
noncomputable def freeStrictNCat : StrictNCat.{u} n := StrictNCat.of n P.FreeCat P.freeCatStr

lemma freeStrictNCat_def : P.freeStrictNCat = StrictNCat.of n P.FreeCat P.freeCatStr := rfl

@[simp, grind =] lemma freeStrictNCat_carrier : P.freeStrictNCat.Carrier = P.FreeCat := rfl

@[simp, grind =] lemma freeStrictNCat_str : P.freeStrictNCat.str = P.freeCatStr := rfl

end Basic

/-- Construct a $0$-polygraph from a type `G₀` of $0$-generators. -/
@[expose]
def zero (G₀ : Type u) : Polygraph.{u} 0 := G₀

lemma zero_def (G₀ : Type u) : zero G₀ = G₀ := rfl

@[simp, grind =] lemma zero_freeCat (G₀ : Type u) : (zero G₀).FreeCat = G₀ := rfl

@[simp, grind =] lemma zero_freeCatStr (G₀ : Type u) :
    (zero G₀).freeCatStr = StreetOmegaPlusCat.discrete G₀ := rfl

section Extend

variable {n : ℕ} (P : Polygraph.{u} n) (G : Type u) (srcG tgtG : G → P.FreeCat)
  (hglob : ∀ (k : ℕ), k < n → ∀ g : G,
    P.freeCatStr.src k (srcG g) = P.freeCatStr.src k (tgtG g) ∧
    P.freeCatStr.tgt k (srcG g) = P.freeCatStr.tgt k (tgtG g))

/-- Extend an $n$-polygraph `P` to an $(n + 1)$-polygraph by adjoining $(n + 1)$-generators `G`
with $n$-boundary maps `srcG, tgtG : G → P.FreeCat` satisfying globularity below `n`. -/
@[expose]
def extend : Polygraph.{u} (n + 1) := ⟨P, G, ⟨(srcG, tgtG), hglob⟩⟩

lemma extend_def : P.extend G srcG tgtG hglob = ⟨P, G, ⟨(srcG, tgtG), hglob⟩⟩ := rfl

@[simp, grind =] lemma extend_freeCat :
    (P.extend G srcG tgtG hglob).FreeCat = AdjoinCells P.freeCatStr srcG tgtG hglob := rfl

@[simp, grind =] lemma extend_freeCatStr :
    (P.extend G srcG tgtG hglob).freeCatStr = AdjoinCells.cat P.freeCatStr srcG tgtG hglob := rfl

/-- Inclusion of cells from `P.FreeCat` into `(P.extend G srcG tgtG hglob).FreeCat`. -/
@[expose]
noncomputable def ofOld (x : P.FreeCat) : (P.extend G srcG tgtG hglob).FreeCat :=
  AdjoinCells.ofOld P.freeCatStr srcG tgtG hglob x

lemma ofOld_def (x : P.FreeCat) :
    P.ofOld G srcG tgtG hglob x = AdjoinCells.ofOld P.freeCatStr srcG tgtG hglob x := rfl

/-- Inclusion of formal $(n + 1)$-generators from `G` into
`(P.extend G srcG tgtG hglob).FreeCat`. -/
@[expose]
noncomputable def ofGen (g : G) : (P.extend G srcG tgtG hglob).FreeCat :=
  AdjoinCells.ofGen P.freeCatStr srcG tgtG hglob g

lemma ofGen_def (g : G) :
    P.ofGen G srcG tgtG hglob g = AdjoinCells.ofGen P.freeCatStr srcG tgtG hglob g := rfl

/-- `Polygraph.ofOld` is an $\omega^+$-functor from `P.freeCatStr` into
`(P.extend G srcG tgtG hglob).freeCatStr`. -/
lemma ofOld_isOmegaPlusFunctor :
    IsOmegaPlusFunctor P.freeCatStr (P.extend G srcG tgtG hglob).freeCatStr
      (P.ofOld G srcG tgtG hglob) :=
  AdjoinCells.ofOld_isOmegaPlusFunctor P.freeCatStr srcG tgtG hglob

section ExtendLift

variable {Y : Type v} (E : StreetOmegaPlusCat Y)
  (fOld : P.FreeCat → Y) (hfOld : IsOmegaPlusFunctor P.freeCatStr E fOld)
  (fGen : G → Y) (hSrc : ∀ g : G, E.src n (fGen g) = fOld (srcG g))
  (hTgt : ∀ g : G, E.tgt n (fGen g) = fOld (tgtG g))

/-- Universal lifting out of `(P.extend G srcG tgtG hglob).FreeCat` into any single-sorted
$\omega^+$-category `E`, extending an $\omega^+$-functor `fOld : P.FreeCat → Y` along a boundary-
compatible generator map `fGen : G → Y`. -/
@[expose]
noncomputable def extendLift : (P.extend G srcG tgtG hglob).FreeCat → Y :=
  AdjoinCells.lift P.freeCatStr srcG tgtG hglob E fOld hfOld fGen hSrc hTgt

lemma extendLift_def :
    P.extendLift G srcG tgtG hglob E fOld hfOld fGen hSrc hTgt =
      AdjoinCells.lift P.freeCatStr srcG tgtG hglob E fOld hfOld fGen hSrc hTgt := rfl

@[simp, grind =] lemma extendLift_ofOld (x : P.FreeCat) :
    P.extendLift G srcG tgtG hglob E fOld hfOld fGen hSrc hTgt (P.ofOld G srcG tgtG hglob x) =
      fOld x := rfl

@[simp, grind =] lemma extendLift_ofGen (g : G) :
    P.extendLift G srcG tgtG hglob E fOld hfOld fGen hSrc hTgt (P.ofGen G srcG tgtG hglob g) =
      fGen g := rfl

end ExtendLift

/-- When `E` is a strict $(n + 1)$-category, `Polygraph.extendLift` is an $\omega^+$-functor from
`(P.extend G srcG tgtG hglob).freeCatStr` to `E`. -/
lemma extendLift_isOmegaPlusFunctor {Y : Type v} (E : StreetOmegaPlusCat Y) [IsStrictNCat (n + 1) E]
    (fOld : P.FreeCat → Y) (hfOld : IsOmegaPlusFunctor P.freeCatStr E fOld)
    (fGen : G → Y) (hSrc : ∀ g : G, E.src n (fGen g) = fOld (srcG g))
    (hTgt : ∀ g : G, E.tgt n (fGen g) = fOld (tgtG g)) :
    IsOmegaPlusFunctor (P.extend G srcG tgtG hglob).freeCatStr E
      (P.extendLift G srcG tgtG hglob E fOld hfOld fGen hSrc hTgt) :=
  AdjoinCells.lift_isOmegaPlusFunctor P.freeCatStr srcG tgtG hglob E fOld hfOld fGen hSrc hTgt

/-- Uniqueness of $\omega^+$-functors out of `(P.extend G srcG tgtG hglob).freeCatStr`: two
$\omega^+$-functors into `E` agreeing on `Polygraph.ofOld` and `Polygraph.ofGen` are equal. -/
lemma extend_hom_ext {Y : Type v} {E : StreetOmegaPlusCat Y}
    {F₁ F₂ : (P.extend G srcG tgtG hglob).FreeCat → Y}
    (hF₁ : IsOmegaPlusFunctor (P.extend G srcG tgtG hglob).freeCatStr E F₁)
    (hF₂ : IsOmegaPlusFunctor (P.extend G srcG tgtG hglob).freeCatStr E F₂)
    (hOld : ∀ x : P.FreeCat, F₁ (P.ofOld G srcG tgtG hglob x) = F₂ (P.ofOld G srcG tgtG hglob x))
    (hGen : ∀ g : G, F₁ (P.ofGen G srcG tgtG hglob g) = F₂ (P.ofGen G srcG tgtG hglob g)) :
    F₁ = F₂ :=
  AdjoinCells.hom_ext P.freeCatStr srcG tgtG hglob hF₁ hF₂ hOld hGen

end Extend

/-- Extend a $0$-polygraph `P` to a $1$-polygraph by adjoining $1$-generators `G` with source and
target maps `srcG, tgtG : G → P.FreeCat` (vacuously globular since $k < 0$ is impossible). -/
@[expose]
def extendOne (P : Polygraph.{u} 0) (G : Type u) (srcG tgtG : G → P.FreeCat) : Polygraph.{u} 1 :=
  P.extend G srcG tgtG (fun _ hk ↦ absurd hk (Nat.not_lt_zero _))

lemma extendOne_def (P : Polygraph.{u} 0) (G : Type u) (srcG tgtG : G → P.FreeCat) :
    P.extendOne G srcG tgtG = P.extend G srcG tgtG (fun _ hk ↦ absurd hk (Nat.not_lt_zero _)) :=
  rfl

/-- Extend an $(m + 1)$-polygraph `P` to an $(m + 2)$-polygraph by adjoining $(m + 2)$-generators
`G` whose boundaries agree at the top codimension `m` (propagating globularity to all $k < m + 1$
via `StreetOmegaPlusCat.of_pred_glob`). -/
@[expose]
def extendSucc {m : ℕ} (P : Polygraph.{u} (m + 1)) (G : Type u) (srcG tgtG : G → P.FreeCat)
    (hpred : ∀ g : G,
      P.freeCatStr.src m (srcG g) = P.freeCatStr.src m (tgtG g) ∧
      P.freeCatStr.tgt m (srcG g) = P.freeCatStr.tgt m (tgtG g)) :
    Polygraph.{u} (m + 2) :=
  P.extend G srcG tgtG (StreetOmegaPlusCat.of_pred_glob P.freeCatStr srcG tgtG hpred)

lemma extendSucc_def {m : ℕ} (P : Polygraph.{u} (m + 1)) (G : Type u) (srcG tgtG : G → P.FreeCat)
    (hpred : ∀ g : G,
      P.freeCatStr.src m (srcG g) = P.freeCatStr.src m (tgtG g) ∧
      P.freeCatStr.tgt m (srcG g) = P.freeCatStr.tgt m (tgtG g)) :
    P.extendSucc G srcG tgtG hpred =
      P.extend G srcG tgtG (StreetOmegaPlusCat.of_pred_glob P.freeCatStr srcG tgtG hpred) := rfl

end Polygraph

namespace StreetOneCat

/-- Single-sorted $1$-category associated to an additive monoid `A` (viewed as a delooping with
unique $0$-cell `0`), where functional partial composition `comp a b _` is `b + a` so that
diagrammatic composition `dcomp` is `a + b`. -/
@[expose]
def ofAddMonoid (A : Type u) [AddMonoid A] : StreetOneCat A where
  src _ := 0
  tgt _ := 0
  comp a b _ := b + a
  src_src _ := rfl; tgt_src _ := rfl; tgt_tgt _ := rfl; src_tgt _ := rfl
  src_comp _ := rfl; tgt_comp_eq _ := rfl
  comp_right_id hv _ := by rw [← hv, zero_add]
  comp_left_id hu _ := by rw [← hu, add_zero]
  comp_assoc' {a b c} _ _ _ _ := add_assoc c b a

lemma ofAddMonoid_def (A : Type u) [AddMonoid A] :
    ofAddMonoid A =
      { src := fun _ ↦ 0, tgt := fun _ ↦ 0, comp := fun a b _ ↦ b + a
        src_src := fun _ ↦ rfl, tgt_src := fun _ ↦ rfl, tgt_tgt := fun _ ↦ rfl
        src_tgt := fun _ ↦ rfl, src_comp := fun _ ↦ rfl, tgt_comp_eq := fun _ ↦ rfl
        comp_right_id := (ofAddMonoid A).comp_right_id, comp_left_id := (ofAddMonoid A).comp_left_id
        comp_assoc' := (ofAddMonoid A).comp_assoc' } := rfl

@[simp, grind =] lemma ofAddMonoid_src {A : Type u} [AddMonoid A] (x : A) :
    (ofAddMonoid A).src x = 0 := rfl

@[simp, grind =] lemma ofAddMonoid_tgt {A : Type u} [AddMonoid A] (x : A) :
    (ofAddMonoid A).tgt x = 0 := rfl

@[simp, grind =] lemma ofAddMonoid_comp {A : Type u} [AddMonoid A] (a b : A)
    (h : (ofAddMonoid A).src a = (ofAddMonoid A).tgt b) :
    (ofAddMonoid A).comp a b h = b + a := rfl

/-- An element of `A` is a $0$-cell of `StreetOneCat.ofAddMonoid A` if and only if it is `0`. -/
@[grind =] lemma isZeroCell_ofAddMonoid_iff {A : Type u} [AddMonoid A] (x : A) :
    (ofAddMonoid A).IsZeroCell x ↔ x = 0 := by
  rw [_root_.CategoryTheory.StreetOneCat.isZeroCell_iff, ofAddMonoid_src, eq_comm]

end StreetOneCat

/-- The additive monoid $(\mathbb{N}, +, 0)$ promoted to a single-sorted strict $1$-category via
`StreetOneCat.ofAddMonoid ℕ`. -/
@[expose]
def natAddOmegaCat : StreetOmegaPlusCat ℕ :=
  StreetOmegaPlusCat.ofOneCat (StreetOneCat.ofAddMonoid ℕ)

lemma natAddOmegaCat_def :
    natAddOmegaCat = StreetOmegaPlusCat.ofOneCat (StreetOneCat.ofAddMonoid ℕ) := rfl

/-- `natAddOmegaCat` is a single-sorted strict $1$-category. -/
@[expose]
instance instIsStrictNCatNatAddOmegaCat : IsStrictNCat 1 natAddOmegaCat :=
  StreetOmegaPlusCat.instIsStrictNCatOneOfOneCat (StreetOneCat.ofAddMonoid ℕ)

@[simp, grind =] lemma natAddOmegaCat_src_zero (x : ℕ) : natAddOmegaCat.src 0 x = 0 := rfl

@[simp, grind =] lemma natAddOmegaCat_tgt_zero (x : ℕ) : natAddOmegaCat.tgt 0 x = 0 := rfl

@[simp, grind =] lemma natAddOmegaCat_comp_zero (a b : ℕ)
    (h : natAddOmegaCat.src 0 a = natAddOmegaCat.tgt 0 b) :
    natAddOmegaCat.comp 0 a b h = b + a := rfl

@[simp, grind =] lemma natAddOmegaCat_dcomp_zero (a b : ℕ)
    (h : natAddOmegaCat.tgt 0 a = natAddOmegaCat.src 0 b) :
    StreetOmegaPlusCat.dcomp natAddOmegaCat 0 a b h = a + b := rfl

@[simp, grind =] lemma natAddOmegaCat_src_succ (n x : ℕ) : natAddOmegaCat.src (n + 1) x = x := rfl

@[simp, grind =] lemma natAddOmegaCat_tgt_succ (n x : ℕ) : natAddOmegaCat.tgt (n + 1) x = x := rfl

/-- The one-wire $1$-polygraph having a unique $0$-generator `PUnit.unit` and a unique looping
$1$-generator `PUnit.unit`. -/
@[expose]
def oneWirePolygraph : Polygraph.{0} 1 :=
  (Polygraph.zero PUnit).extendOne PUnit (fun _ ↦ PUnit.unit) (fun _ ↦ PUnit.unit)

lemma oneWirePolygraph_def :
    oneWirePolygraph =
      (Polygraph.zero PUnit).extendOne PUnit (fun _ ↦ PUnit.unit) (fun _ ↦ PUnit.unit) := rfl

/-- Vacuous globularity below dimension $0$ for `oneWirePolygraph`. -/
lemma oneWireGlob :
    ∀ (k : ℕ), k < 0 → ∀ _ : PUnit,
      (Polygraph.zero PUnit).freeCatStr.src k PUnit.unit =
        (Polygraph.zero PUnit).freeCatStr.src k PUnit.unit ∧
      (Polygraph.zero PUnit).freeCatStr.tgt k PUnit.unit =
        (Polygraph.zero PUnit).freeCatStr.tgt k PUnit.unit :=
  fun _ hk ↦ absurd hk (Nat.not_lt_zero _)

/-- Unique promoted $0$-cell of `oneWirePolygraph.FreeCat`. -/
@[expose]
noncomputable def oneWireZeroCell : oneWirePolygraph.FreeCat :=
  (Polygraph.zero PUnit).ofOld PUnit (fun _ ↦ PUnit.unit) (fun _ ↦ PUnit.unit) oneWireGlob .unit

lemma oneWireZeroCell_def :
    oneWireZeroCell = (Polygraph.zero PUnit).ofOld PUnit
      (fun _ ↦ PUnit.unit) (fun _ ↦ PUnit.unit) oneWireGlob .unit := rfl

/-- Generating $1$-cell of `oneWirePolygraph.FreeCat`. -/
@[expose]
noncomputable def oneWireGenCell : oneWirePolygraph.FreeCat :=
  (Polygraph.zero PUnit).ofGen PUnit (fun _ ↦ PUnit.unit) (fun _ ↦ PUnit.unit) oneWireGlob .unit

lemma oneWireGenCell_def :
    oneWireGenCell = (Polygraph.zero PUnit).ofGen PUnit
      (fun _ ↦ PUnit.unit) (fun _ ↦ PUnit.unit) oneWireGlob .unit := rfl

@[simp, grind =] lemma oneWirePolygraph_src_zero (q : oneWirePolygraph.FreeCat) :
    oneWirePolygraph.freeCatStr.src 0 q = oneWireZeroCell :=
  (AdjoinCells.cat_src_le (Polygraph.zero PUnit).freeCatStr
    (fun _ : PUnit ↦ PUnit.unit) (fun _ : PUnit ↦ PUnit.unit) oneWireGlob (Nat.le_refl 0) q).trans
    (congrArg _ (Subsingleton.elim _ PUnit.unit))

@[simp, grind =] lemma oneWirePolygraph_tgt_zero (q : oneWirePolygraph.FreeCat) :
    oneWirePolygraph.freeCatStr.tgt 0 q = oneWireZeroCell :=
  (AdjoinCells.cat_tgt_le (Polygraph.zero PUnit).freeCatStr
    (fun _ : PUnit ↦ PUnit.unit) (fun _ : PUnit ↦ PUnit.unit) oneWireGlob (Nat.le_refl 0) q).trans
    (congrArg _ (Subsingleton.elim _ PUnit.unit))

/-- Any two cells of `oneWirePolygraph.FreeCat` are $0$-composable. -/
lemma oneWireComposable (q₁ q₂ : oneWirePolygraph.FreeCat) :
    oneWirePolygraph.freeCatStr.tgt 0 q₁ = oneWirePolygraph.freeCatStr.src 0 q₂ := by
  rw [oneWirePolygraph_tgt_zero, oneWirePolygraph_src_zero]

/-- Iterated $0$-composite of `n` copies of the generating $1$-cell in
`oneWirePolygraph.FreeCat`. -/
@[expose]
noncomputable def oneWireCell : ℕ → oneWirePolygraph.FreeCat
  | 0 => oneWireZeroCell
  | n + 1 => StreetOmegaPlusCat.dcomp oneWirePolygraph.freeCatStr 0 (oneWireCell n) oneWireGenCell
      (oneWireComposable (oneWireCell n) oneWireGenCell)

lemma oneWireCell_def (n : ℕ) :
    oneWireCell n = match n with
      | 0 => oneWireZeroCell
      | m + 1 => StreetOmegaPlusCat.dcomp oneWirePolygraph.freeCatStr 0
          (oneWireCell m) oneWireGenCell
          (oneWireComposable (oneWireCell m) oneWireGenCell) := by cases n <;> rfl

@[simp, grind =] lemma oneWireCell_zero : oneWireCell 0 = oneWireZeroCell := rfl

lemma oneWireCell_succ (n : ℕ) :
    oneWireCell (n + 1) =
      StreetOmegaPlusCat.dcomp oneWirePolygraph.freeCatStr 0 (oneWireCell n) oneWireGenCell
      (oneWireComposable (oneWireCell n) oneWireGenCell) := rfl

/-- The constant map `PUnit → ℕ` at `0` is an $\omega^+$-functor from the discrete category on
`PUnit` to `natAddOmegaCat`. -/
lemma zeroConst_isOmegaPlusFunctor :
    IsOmegaPlusFunctor (Polygraph.zero PUnit).freeCatStr natAddOmegaCat (fun _ ↦ 0)
  | 0 => (isStreetOneFunctor_iff _ _ _).mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩
  | _ + 1 => (isStreetOneFunctor_iff _ _ _).mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩

/-- Arity (generator-count) functor from `oneWirePolygraph.FreeCat` to `ℕ`, defined via
`Polygraph.extendLift` sending the unique $0$-generator to `0` and the unique $1$-generator to
`1`. -/
@[expose]
noncomputable def oneWireArity : oneWirePolygraph.FreeCat → ℕ :=
  (Polygraph.zero PUnit).extendLift PUnit (fun _ ↦ PUnit.unit) (fun _ ↦ PUnit.unit) oneWireGlob
    natAddOmegaCat (fun _ ↦ 0) zeroConst_isOmegaPlusFunctor (fun _ ↦ 1) (fun _ ↦ rfl) (fun _ ↦ rfl)

lemma oneWireArity_def :
    oneWireArity = (Polygraph.zero PUnit).extendLift PUnit
      (fun _ ↦ PUnit.unit) (fun _ ↦ PUnit.unit) oneWireGlob natAddOmegaCat (fun _ ↦ 0)
      zeroConst_isOmegaPlusFunctor (fun _ ↦ 1) (fun _ ↦ rfl) (fun _ ↦ rfl) := rfl

@[simp, grind =] lemma oneWireArity_zeroCell : oneWireArity oneWireZeroCell = 0 := rfl

@[simp, grind =] lemma oneWireArity_genCell : oneWireArity oneWireGenCell = 1 := rfl

/-- `oneWireArity` is an $\omega^+$-functor from `oneWirePolygraph.freeCatStr` to
`natAddOmegaCat`. -/
lemma oneWireArity_isOmegaPlusFunctor :
    IsOmegaPlusFunctor oneWirePolygraph.freeCatStr natAddOmegaCat oneWireArity := by
  have hStrict : IsStrictNCat (0 + 1) natAddOmegaCat := instIsStrictNCatNatAddOmegaCat
  exact (Polygraph.zero PUnit).extendLift_isOmegaPlusFunctor PUnit
    (fun _ ↦ PUnit.unit) (fun _ ↦ PUnit.unit) oneWireGlob natAddOmegaCat
    (fun _ ↦ 0) zeroConst_isOmegaPlusFunctor (fun _ ↦ 1) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `oneWireArity` sends diagrammatic $0$-composition in `oneWirePolygraph` to addition in `ℕ`. -/
@[simp, grind =] lemma oneWireArity_dcomp_zero (q₁ q₂ : oneWirePolygraph.FreeCat)
    (h : oneWirePolygraph.freeCatStr.tgt 0 q₁ = oneWirePolygraph.freeCatStr.src 0 q₂) :
    oneWireArity (StreetOmegaPlusCat.dcomp oneWirePolygraph.freeCatStr 0 q₁ q₂ h) =
      oneWireArity q₁ + oneWireArity q₂ :=
  IsOmegaPlusFunctor.map_dcomp oneWireArity_isOmegaPlusFunctor 0 h rfl

/-- Evaluating `oneWireArity` on `oneWireCell n` recovers `n`. -/
@[simp, grind =] lemma oneWireArity_oneWireCell (n : ℕ) : oneWireArity (oneWireCell n) = n := by
  induction n with
  | zero => rfl
  | succ m ih => rw [oneWireCell_succ, oneWireArity_dcomp_zero, ih, oneWireArity_genCell]

/-- `oneWireCell` sends addition in `ℕ` to diagrammatic $0$-composition in `oneWirePolygraph`. -/
@[simp, grind =] lemma oneWireCell_add (a b : ℕ) :
    oneWireCell (a + b) =
      StreetOmegaPlusCat.dcomp oneWirePolygraph.freeCatStr 0 (oneWireCell a) (oneWireCell b)
      (oneWireComposable (oneWireCell a) (oneWireCell b)) := by
  induction b with
  | zero =>
    rw [Nat.add_zero]
    exact (StreetOmegaPlusCat.dcomp_right_id oneWirePolygraph.freeCatStr 0
      (oneWirePolygraph_tgt_zero oneWireZeroCell) _).symm
  | succ k ih =>
    rw [Nat.add_succ, oneWireCell_succ, oneWireCell_succ]
    have h₁ := oneWireComposable (oneWireCell a) (oneWireCell k)
    have h₂ := oneWireComposable (oneWireCell k) oneWireGenCell
    exact (StreetOmegaPlusCat.dcomp_congr_cells ih rfl _
        ((StreetOmegaPlusCat.dcomp_tgt oneWirePolygraph.freeCatStr 0 h₁).trans h₂)).trans
      (StreetOmegaPlusCat.dcomp_assoc oneWirePolygraph.freeCatStr 0 h₁ h₂)

/-- Every cell of `oneWirePolygraph.FreeCat` is canonically of the form
`oneWireCell (oneWireArity q)`. -/
@[simp, grind =] lemma oneWireCell_oneWireArity (q : oneWirePolygraph.FreeCat) :
    oneWireCell (oneWireArity q) = q := by
  refine AdjoinCells.term_induction (Polygraph.zero PUnit).freeCatStr
    (fun _ : PUnit ↦ PUnit.unit) (fun _ : PUnit ↦ PUnit.unit) oneWireGlob ?_ ?_ ?_ q
  · rintro ⟨⟩; rfl
  · rintro ⟨⟩; change oneWireCell 1 = oneWireGenCell; rw [oneWireCell_succ, oneWireCell_zero]
    exact StreetOmegaPlusCat.dcomp_left_id oneWirePolygraph.freeCatStr 0
      (oneWirePolygraph_src_zero oneWireZeroCell) _
  · rintro ⟨val, isLt⟩ a b h iha ihb
    cases Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ isLt)
    let qa : oneWirePolygraph.FreeCat := a; let qb : oneWirePolygraph.FreeCat := b
    have hq : oneWirePolygraph.freeCatStr.tgt 0 qa = oneWirePolygraph.freeCatStr.src 0 qb := h
    exact (congrArg oneWireCell (oneWireArity_dcomp_zero qa qb hq)).trans
      ((oneWireCell_add (oneWireArity qa) (oneWireArity qb)).trans
        (StreetOmegaPlusCat.dcomp_congr_cells iha ihb _ hq))

/-- `oneWireCell` is an $\omega^+$-functor from `natAddOmegaCat` to
`oneWirePolygraph.freeCatStr`. -/
lemma oneWireCell_isOmegaPlusFunctor :
    IsOmegaPlusFunctor natAddOmegaCat oneWirePolygraph.freeCatStr oneWireCell :=
  IsOmegaPlusFunctor.of_bijective_inv oneWireArity_isOmegaPlusFunctor
    oneWireArity_oneWireCell oneWireCell_oneWireArity

/-- Canonical bijection between cells of `oneWirePolygraph.FreeCat` and natural numbers `ℕ`. -/
@[expose]
noncomputable def oneWireEquivNat : oneWirePolygraph.FreeCat ≃ ℕ :=
  ⟨oneWireArity, oneWireCell, oneWireCell_oneWireArity, oneWireArity_oneWireCell⟩

lemma oneWireEquivNat_def :
    oneWireEquivNat =
      ⟨oneWireArity, oneWireCell, oneWireCell_oneWireArity, oneWireArity_oneWireCell⟩ := rfl

@[simp, grind =] lemma oneWireEquivNat_apply (q : oneWirePolygraph.FreeCat) :
    oneWireEquivNat q = oneWireArity q := rfl

@[simp, grind =] lemma oneWireEquivNat_symm_apply (n : ℕ) :
    oneWireEquivNat.symm n = oneWireCell n := rfl

/-- Bundled isomorphism in `StrictNCat.{0} 1` between the free strict $1$-category on the one-wire
$1$-polygraph and the additive monoid $(\mathbb{N}, +, 0)$. -/
@[expose]
noncomputable def oneWireStrictNCatIso :
    oneWirePolygraph.freeStrictNCat ≅ StrictNCat.of 1 ℕ natAddOmegaCat where
  hom := StrictNCat.Hom.mk' oneWireArity oneWireArity_isOmegaPlusFunctor
  inv := StrictNCat.Hom.mk' oneWireCell oneWireCell_isOmegaPlusFunctor
  hom_inv_id := OmegaPlusCat.Hom.ext_fn (funext oneWireCell_oneWireArity)
  inv_hom_id := OmegaPlusCat.Hom.ext_fn (funext oneWireArity_oneWireCell)

lemma oneWireStrictNCatIso_def :
    oneWireStrictNCatIso =
      ⟨StrictNCat.Hom.mk' oneWireArity oneWireArity_isOmegaPlusFunctor,
        StrictNCat.Hom.mk' oneWireCell oneWireCell_isOmegaPlusFunctor,
        OmegaPlusCat.Hom.ext_fn (funext oneWireCell_oneWireArity),
        OmegaPlusCat.Hom.ext_fn (funext oneWireArity_oneWireCell)⟩ := rfl

@[simp, grind =] lemma oneWireStrictNCatIso_hom_fn :
    OmegaPlusCat.Hom.fn oneWireStrictNCatIso.hom = oneWireArity := rfl

@[simp, grind =] lemma oneWireStrictNCatIso_inv_fn :
    OmegaPlusCat.Hom.fn oneWireStrictNCatIso.inv = oneWireCell := rfl

end PaperLib.CategoryTheory
