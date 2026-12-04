/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Grid.Bennequin
public import TauCeti.KnotTheory.Grid.Grading.Southwest
public import TauCeti.KnotTheory.Grid.Homology.EulerCharacteristic

import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Block-Diagonal Disjoint Union of Grid Diagrams and Split-Link State-Sum Vanishing

Placing two grid diagrams in complementary diagonal blocks produces a grid presentation of the
distant (split) disjoint union of the links they represent. This module constructs the
block-diagonal disjoint union on `TauCeti.GridState`, `TauCeti.GridDiagram`, and
`TauCeti.OddComponentGridDiagram`, proves exact additivity of component cycle types, planar
crossings, signed crossing sums, Legendrian invariants, and split-state Maslov and Alexander
gradings, and shows that the Alexander weight matrix determinant, alternating Alexander state sum,
and graded chain and homology Euler characteristics vanish identically on every nontrivial split
grid diagram. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.KnotTheory.Grid.GridState.disjointUnion`: block-diagonal disjoint union of grid states.
* `PaperLib.KnotTheory.Grid.GridDiagram.disjointUnion`: block-diagonal disjoint union of grid
  diagrams.
* `PaperLib.KnotTheory.Grid.OddComponentGridDiagram.disjointUnion`: disjoint union packaged as an
  odd-component grid diagram.

## Main results

* `PaperLib.KnotTheory.Grid.GridState.pointSet_disjointUnion`,
  `PaperLib.KnotTheory.Grid.GridState.sign_toPerm_disjointUnion`,
  `PaperLib.KnotTheory.Grid.GridState.transpose_disjointUnion`,
  `PaperLib.KnotTheory.Grid.GridState.disjointUnion_inj`: point-set decomposition, sign
  multiplicativity, transposition compatibility, and injectivity for disjoint unions of grid states.
* `PaperLib.KnotTheory.Grid.GridDiagram.componentCycleType_disjointUnion`,
  `PaperLib.KnotTheory.Grid.GridDiagram.componentCount_disjointUnion`,
  `PaperLib.KnotTheory.Grid.GridDiagram.not_isKnot_disjointUnion`: additivity of component cycle
  types and component counts, and non-knottedness of nontrivial split grid diagrams.
* `PaperLib.KnotTheory.Grid.GridDiagram.crossings_disjointUnion`,
  `PaperLib.KnotTheory.Grid.GridDiagram.writhe_disjointUnion`,
  `PaperLib.KnotTheory.Grid.GridDiagram.thurstonBennequin_disjointUnion`,
  `PaperLib.KnotTheory.Grid.GridDiagram.rotationNumber_disjointUnion`: disjoint block decomposition
  of planar crossings and Legendrian cusps, and additivity of writhe, Thurston–Bennequin number,
  and rotation number.
* `PaperLib.KnotTheory.Grid.GridDiagram.maslovOInt_disjointUnion`,
  `PaperLib.KnotTheory.Grid.GridDiagram.maslovXInt_disjointUnion`,
  `PaperLib.KnotTheory.Grid.GridDiagram.alexanderTwoInt_disjointUnion`,
  `PaperLib.KnotTheory.Grid.GridDiagram.maslovO_disjointUnion`,
  `PaperLib.KnotTheory.Grid.GridDiagram.maslovX_disjointUnion`,
  `PaperLib.KnotTheory.Grid.GridDiagram.alexander_disjointUnion`: split-state Maslov and Alexander
  grading additivity formulas.
* `PaperLib.KnotTheory.Grid.GridDiagram.det_weightMatrix_disjointUnion_eq_zero`,
  `PaperLib.KnotTheory.Grid.GridDiagram.stateSum_disjointUnion_eq_zero`,
  `PaperLib.KnotTheory.Grid.OddComponentGridDiagram.gradedEulerChar_disjointUnion_eq_zero`,
  `PaperLib.KnotTheory.Grid.OddComponentGridDiagram.gradedHomologyEulerChar_disjointUnion_eq_zero`,
  `GridDiagram.exists_isKnot_stateSum_ne_zero_and_disjointUnion_stateSum_eq_zero`:
  vanishing of the weight-matrix determinant, alternating state sum, and graded Euler
  characteristics on nontrivial split grid diagrams, together with a concrete separation example.

## References

* P. S. Ozsváth, A. I. Stipsicz, and Z. Szabó, *Grid Homology for Knots and Links*, Mathematical
  Surveys and Monographs **208**, American Mathematical Society, 2015, Chapter 3,
  `doi:10.1090/surv/208`.
* C. Manolescu, P. Ozsváth, Z. Szabó, and D. Thurston, *On combinatorial link Floer homology*,
  Geom. Topol. **11** (2007), 2339–2412, `doi:10.2140/gt.2007.11.2339`.
* C. Manolescu, P. Ozsváth, and S. Sarkar, *A combinatorial description of knot Floer homology*,
  Ann. of Math. (2) **169** (2009), 633–660, `doi:10.4007/annals.2009.169.633`.
* W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics **175**,
  Springer-Verlag, New York, 1997, Chapter 6, ISBN 0-387-98254-X,
  `doi:10.1007/978-1-4612-0691-0`.
-/

public section

open LaurentPolynomial Set

namespace PaperLib.KnotTheory.Grid

open TauCeti

private theorem disjoint_map_castAddEmb_map_natAddEmb {n m : ℕ}
    (s : Finset (Fin n × Fin n)) (t : Finset (Fin m × Fin m)) :
    Disjoint (s.map ((Fin.castAddEmb m).prodMap (Fin.castAddEmb m)))
      (t.map ((Fin.natAddEmb n).prodMap (Fin.natAddEmb n))) := by
  rw [Finset.disjoint_left]; intro p hp₁ hp₂
  rcases Finset.mem_map.mp hp₁ with ⟨⟨c, _⟩, -, rfl⟩
  rcases Finset.mem_map.mp hp₂ with ⟨⟨d, _⟩, -, heq⟩
  have hval : (Fin.natAdd n d : ℕ) = (Fin.castAdd m c : ℕ) :=
    congrArg (fun z : Fin (n + m) × Fin (n + m) ↦ (z.1 : ℕ)) heq
  simp only [Fin.val_natAdd, Fin.val_castAdd] at hval; omega

private theorem castAdd_ne_natAdd {n m : ℕ} (c : Fin n) (d : Fin m) :
    Fin.castAdd m c ≠ Fin.natAdd n d := by
  intro h; have hval : (Fin.castAdd m c : ℕ) = (Fin.natAdd n d : ℕ) := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hval; omega

private theorem card_pointSet_filter_isSouthWest_eq_southwestCount {N : ℕ}
    (z : GridState N) (k q : Fin N) :
    (z.pointSet.filter fun p ↦ GridPoint.IsSouthWest p (k, q)).card = z.southwestCount k q := by
  have hp : z.pointSet = Finset.univ.image fun c : Fin N ↦ (c, z c) :=
    TauCeti.GridState.equivPerm_symm_pointSet z.toPerm
  rw [hp, z.southwestCount_def, Finset.filter_image,
    Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.fst h]
  rfl

namespace GridState

open TauCeti.GridState

section DisjointUnion

variable {n m : ℕ}

/-- Block-diagonal disjoint union of grid states `x : GridState n` and `y : GridState m`. -/
def disjointUnion (x : GridState n) (y : GridState m) : GridState (n + m) where
  toPerm := finSumFinEquiv.symm.trans ((Equiv.Perm.sumCongr x.toPerm y.toPerm).trans finSumFinEquiv)

/-- Underlying permutation of `disjointUnion x y` via `finSumFinEquiv`. -/
theorem disjointUnion_toPerm (x : GridState n) (y : GridState m) :
    (disjointUnion x y).toPerm =
      finSumFinEquiv.symm.trans ((Equiv.Perm.sumCongr x.toPerm y.toPerm).trans finSumFinEquiv) := by
  rfl

private theorem disjointUnion_toPerm_eq_permCongr (x : GridState n) (y : GridState m) :
    (disjointUnion x y).toPerm =
      finSumFinEquiv.permCongr (Equiv.Perm.sumCongr x.toPerm y.toPerm) := by
  rw [Equiv.permCongr_def, disjointUnion_toPerm, Equiv.trans_assoc]

/-- `disjointUnion x y` acts as `x` on the lower-left `Fin n` block. -/
@[simp, grind =]
theorem disjointUnion_apply_castAdd (x : GridState n) (y : GridState m) (c : Fin n) :
    disjointUnion x y (Fin.castAdd m c) = Fin.castAdd m (x c) := by
  rw [show disjointUnion x y (Fin.castAdd m c) = (disjointUnion x y).toPerm (Fin.castAdd m c)
    from rfl, disjointUnion_toPerm, Equiv.trans_apply, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_castAdd, Equiv.Perm.sumCongr_apply, Sum.map_inl,
    finSumFinEquiv_apply_left]

/-- `disjointUnion x y` acts as `y` shifted by `n` on the upper-right `Fin m` block. -/
@[simp, grind =]
theorem disjointUnion_apply_natAdd (x : GridState n) (y : GridState m) (d : Fin m) :
    disjointUnion x y (Fin.natAdd n d) = Fin.natAdd n (y d) := by
  rw [show disjointUnion x y (Fin.natAdd n d) = (disjointUnion x y).toPerm (Fin.natAdd n d)
    from rfl, disjointUnion_toPerm, Equiv.trans_apply, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_natAdd, Equiv.Perm.sumCongr_apply, Sum.map_inr,
    finSumFinEquiv_apply_right]

/-- Diagonal reflection distributes over `GridState.disjointUnion`. -/
@[simp, grind =] theorem transpose_disjointUnion (x : GridState n) (y : GridState m) :
    (disjointUnion x y).transpose = disjointUnion x.transpose y.transpose := by
  refine TauCeti.GridState.ext fun k ↦ Fin.addCases (fun c ↦ ?_) (fun d ↦ ?_) k <;>
    apply (disjointUnion x y).toPerm.injective
  · change disjointUnion x y ((disjointUnion x y).transpose (Fin.castAdd m c)) =
      disjointUnion x y (disjointUnion x.transpose y.transpose (Fin.castAdd m c))
    rw [apply_transpose_apply, disjointUnion_apply_castAdd, disjointUnion_apply_castAdd,
      apply_transpose_apply]
  · change disjointUnion x y ((disjointUnion x y).transpose (Fin.natAdd n d)) =
      disjointUnion x y (disjointUnion x.transpose y.transpose (Fin.natAdd n d))
    rw [apply_transpose_apply, disjointUnion_apply_natAdd, disjointUnion_apply_natAdd,
      apply_transpose_apply]

/-- Embedded point sets of `x` and `y` in complementary diagonal blocks are disjoint. -/
theorem disjoint_map_pointSet (x : GridState n) (y : GridState m) :
    Disjoint (x.pointSet.map ((Fin.castAddEmb m).prodMap (Fin.castAddEmb m)))
      (y.pointSet.map ((Fin.natAddEmb n).prodMap (Fin.natAddEmb n))) :=
  disjoint_map_castAddEmb_map_natAddEmb x.pointSet y.pointSet

/-- Point set of `disjointUnion x y` as a disjoint union of the two mapped block point sets. -/
theorem pointSet_disjointUnion (x : GridState n) (y : GridState m) :
    (disjointUnion x y).pointSet =
      (x.pointSet.map ((Fin.castAddEmb m).prodMap (Fin.castAddEmb m))).disjUnion
        (y.pointSet.map ((Fin.natAddEmb n).prodMap (Fin.natAddEmb n)))
        (disjoint_map_pointSet x y) := by
  ext ⟨k, q⟩
  rw [Finset.mem_disjUnion, Finset.mem_map, Finset.mem_map, mk_mem_pointSet]
  refine Fin.addCases (fun c ↦ ?_) (fun d ↦ ?_) k
  · rw [disjointUnion_apply_castAdd]
    refine ⟨fun hq ↦ hq ▸ Or.inl ⟨(c, x c), (mk_mem_pointSet x c (x c)).mpr rfl, rfl⟩, ?_⟩
    rintro (⟨⟨c', r'⟩, hmem, heq⟩ | ⟨⟨d', _⟩, -, heq⟩)
    · rcases Prod.mk.inj heq with ⟨hc, hr⟩
      rw [← hr, ← (mk_mem_pointSet x c' r').mp hmem, Fin.castAdd_injective n m hc]; rfl
    · exact absurd (Prod.mk.inj heq).1.symm (castAdd_ne_natAdd c d')
  · rw [disjointUnion_apply_natAdd]
    refine ⟨fun hq ↦ hq ▸ Or.inr ⟨(d, y d), (mk_mem_pointSet y d (y d)).mpr rfl, rfl⟩, ?_⟩
    rintro (⟨⟨c', _⟩, -, heq⟩ | ⟨⟨d', r'⟩, hmem, heq⟩)
    · exact absurd (Prod.mk.inj heq).1 (castAdd_ne_natAdd c' d)
    · rcases Prod.mk.inj heq with ⟨hd, hr⟩
      rw [← hr, ← (mk_mem_pointSet y d' r').mp hmem, Fin.natAdd_injective m n hd]; rfl

/-- Permutation sign is multiplicative across `GridState.disjointUnion`. -/
@[simp] theorem sign_toPerm_disjointUnion (x : GridState n) (y : GridState m) :
    Equiv.Perm.sign (disjointUnion x y).toPerm =
      Equiv.Perm.sign x.toPerm * Equiv.Perm.sign y.toPerm := by
  rw [disjointUnion_toPerm_eq_permCongr, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

/-- Block-diagonal disjoint union of grid states is jointly injective. -/
@[simp] theorem disjointUnion_inj {x₁ x₂ : GridState n} {y₁ y₂ : GridState m} :
    disjointUnion x₁ y₁ = disjointUnion x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ⟨TauCeti.GridState.ext fun c ↦ ?_, TauCeti.GridState.ext fun d ↦ ?_⟩,
    fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ rfl⟩
  · apply Fin.castAdd_injective n m
    simpa only [disjointUnion_apply_castAdd] using
      congrArg (fun z : GridState (n + m) ↦ z (Fin.castAdd m c)) h
  · apply Fin.natAdd_injective m n
    simpa only [disjointUnion_apply_natAdd] using
      congrArg (fun z : GridState (n + m) ↦ z (Fin.natAdd n d)) h

/-! ### Southwest counts and pairing numerators on block-diagonal grid states -/

private theorem southwestCount_disjointUnion_eq_sum (M₁ : GridState n) (M₂ : GridState m)
    (k q : Fin (n + m)) :
    (disjointUnion M₁ M₂).southwestCount k q =
      (∑ d : Fin n, if Fin.castAdd m d < k ∧ Fin.castAdd m (M₁ d) < q then 1 else 0) +
        ∑ d : Fin m, if Fin.natAdd n d < k ∧ Fin.natAdd n (M₂ d) < q then 1 else 0 := by
  rw [southwestCount_def, Finset.card_filter, Fin.sum_univ_add]
  simp only [disjointUnion_apply_castAdd, disjointUnion_apply_natAdd]

/-- Southwest count of `disjointUnion M₁ M₂` on the lower-left `n × n` block. -/
@[simp, grind =] theorem southwestCount_disjointUnion_castAdd_castAdd
    (M₁ : GridState n) (M₂ : GridState m) (c r : Fin n) :
    (disjointUnion M₁ M₂).southwestCount (Fin.castAdd m c) (Fin.castAdd m r) =
      M₁.southwestCount c r := by
  rw [southwestCount_disjointUnion_eq_sum, southwestCount_def, Finset.card_filter]
  have h₂ : ∑ d : Fin m,
      (if Fin.natAdd n d < Fin.castAdd m c ∧ Fin.natAdd n (M₂ d) < Fin.castAdd m r
        then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun d _ ↦ ite_eq_right_iff.mpr fun ⟨hlt, _⟩ ↦ by
      have hc := c.isLt
      simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hlt; omega
  rw [h₂, add_zero]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Fin.lt_def, Fin.val_castAdd]

/-- Southwest count of `disjointUnion M₁ M₂` on the upper-right `m × m` block. -/
@[simp, grind =] theorem southwestCount_disjointUnion_natAdd_natAdd
    (M₁ : GridState n) (M₂ : GridState m) (c r : Fin m) :
    (disjointUnion M₁ M₂).southwestCount (Fin.natAdd n c) (Fin.natAdd n r) =
      n + M₂.southwestCount c r := by
  rw [southwestCount_disjointUnion_eq_sum, southwestCount_def, Finset.card_filter]
  have h₁ : ∑ d : Fin n,
      (if Fin.castAdd m d < Fin.natAdd n c ∧ Fin.castAdd m (M₁ d) < Fin.natAdd n r
        then 1 else 0) = ∑ _d : Fin n, 1 :=
    Finset.sum_congr rfl fun d _ ↦ ite_eq_left_iff.mpr fun hnot ↦ (hnot <| by
      have hd := d.isLt; have hMd := (M₁ d).isLt
      simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega).elim
  rw [h₁, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  exact congrArg (n + ·) (Finset.sum_congr rfl fun _ _ ↦ by simp only [Fin.natAdd_lt_natAdd_iff])

/-- Southwest count of `disjointUnion M₁ M₂` on the upper-left off-diagonal block equals `c`. -/
@[simp, grind =] theorem southwestCount_disjointUnion_castAdd_natAdd
    (M₁ : GridState n) (M₂ : GridState m) (c : Fin n) (r : Fin m) :
    (disjointUnion M₁ M₂).southwestCount (Fin.castAdd m c) (Fin.natAdd n r) = c := by
  rw [southwestCount_disjointUnion_eq_sum]
  have h₂ : ∑ d : Fin m,
      (if Fin.natAdd n d < Fin.castAdd m c ∧ Fin.natAdd n (M₂ d) < Fin.natAdd n r
        then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun d _ ↦ ite_eq_right_iff.mpr fun ⟨hlt, _⟩ ↦ by
      have hc := c.isLt; simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hlt; omega
  have h₁ : ∑ d : Fin n,
      (if Fin.castAdd m d < Fin.castAdd m c ∧ Fin.castAdd m (M₁ d) < Fin.natAdd n r
        then 1 else 0) = (Finset.univ.filter fun d : Fin n ↦ d < c).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hMd := (M₁ d).isLt
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    by_cases hdc : (d : ℕ) < c
    · simp [hdc, show (M₁ d : ℕ) < n + r by omega]
    · simp [hdc]
  rw [h₂, add_zero, h₁, show (Finset.univ.filter fun d : Fin n ↦ d < c) = Finset.Iio c from
    Finset.ext fun _ ↦ by simp, Fin.card_Iio]

/-- Southwest count of `disjointUnion M₁ M₂` on the lower-right off-diagonal block equals `r`. -/
@[simp, grind =] theorem southwestCount_disjointUnion_natAdd_castAdd
    (M₁ : GridState n) (M₂ : GridState m) (c : Fin m) (r : Fin n) :
    (disjointUnion M₁ M₂).southwestCount (Fin.natAdd n c) (Fin.castAdd m r) = r := by
  rw [southwestCount_disjointUnion_eq_sum]
  have h₂ : ∑ d : Fin m,
      (if Fin.natAdd n d < Fin.natAdd n c ∧ Fin.natAdd n (M₂ d) < Fin.castAdd m r
        then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun d _ ↦ ite_eq_right_iff.mpr fun ⟨_, hlt⟩ ↦ by
      have hr := r.isLt; simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hlt; omega
  have h₁ : ∑ d : Fin n,
      (if Fin.castAdd m d < Fin.natAdd n c ∧ Fin.castAdd m (M₁ d) < Fin.castAdd m r
        then 1 else 0) = (Finset.univ.filter fun d : Fin n ↦ M₁ d < r).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hd := d.isLt
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    by_cases hMr : (M₁ d : ℕ) < r
    · simp [hMr, show (d : ℕ) < n + c by omega]
    · simp [hMr]
  rw [h₂, add_zero, h₁, M₁.card_filter_apply_lt r]

/-- Strict southwest count `GridPoint.I` on block-diagonal grid states adds `n * m`. -/
theorem I_pointSet_disjointUnion (u₁ v₁ : GridState n) (u₂ v₂ : GridState m) :
    GridPoint.I (disjointUnion u₁ u₂).pointSet (disjointUnion v₁ v₂).pointSet =
      GridPoint.I u₁.pointSet v₁.pointSet + GridPoint.I u₂.pointSet v₂.pointSet + n * m := by
  rw [GridPoint.I_eq_sum_card_filter_right, (disjointUnion v₁ v₂).sum_pointSet, Fin.sum_univ_add,
    GridPoint.I_eq_sum_card_filter_right u₁.pointSet, v₁.sum_pointSet,
    GridPoint.I_eq_sum_card_filter_right u₂.pointSet, v₂.sum_pointSet]
  simp_rw [card_pointSet_filter_isSouthWest_eq_southwestCount, disjointUnion_apply_castAdd,
    disjointUnion_apply_natAdd, southwestCount_disjointUnion_castAdd_castAdd,
    southwestCount_disjointUnion_natAdd_natAdd]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.mul_comm m n]; omega

/-- Marking-pairing numerator `GridPoint.JNumCenter` on block-diagonal states adds `2 * n * m`. -/
theorem JNumCenter_pointSet_disjointUnion (u₁ v₁ : GridState n) (u₂ v₂ : GridState m) :
    GridPoint.JNumCenter (disjointUnion u₁ u₂).pointSet (disjointUnion v₁ v₂).pointSet =
      GridPoint.JNumCenter u₁.pointSet v₁.pointSet +
        GridPoint.JNumCenter u₂.pointSet v₂.pointSet + 2 * n * m := by
  have hcast :
      (GridPoint.JNumCenter (disjointUnion u₁ u₂).pointSet (disjointUnion v₁ v₂).pointSet : ℤ) =
        (GridPoint.JNumCenter u₁.pointSet v₁.pointSet : ℤ) +
          (GridPoint.JNumCenter u₂.pointSet v₂.pointSet : ℤ) + 2 * (n : ℤ) * (m : ℤ) := by
    rw [JNumCenter_pointSet_eq_sum_southwestCount, Fin.sum_univ_add,
      JNumCenter_pointSet_eq_sum_southwestCount u₁ v₁,
      JNumCenter_pointSet_eq_sum_southwestCount u₂ v₂]
    simp only [disjointUnion_apply_castAdd, disjointUnion_apply_natAdd,
      southwestCount_disjointUnion_castAdd_castAdd, southwestCount_disjointUnion_natAdd_natAdd,
      Fin.val_castAdd, Fin.val_natAdd, Nat.cast_add]
    have h₁ (c : Fin n) :
        ((n : ℤ) + m) + 2 * (v₁.southwestCount c (u₁ c) : ℤ) - c - u₁ c =
        ((n : ℤ) + 2 * v₁.southwestCount c (u₁ c) - c - u₁ c) + m := by ring
    have h₂ (d : Fin m) :
        ((n : ℤ) + m) + 2 * (n + (v₂.southwestCount d (u₂ d) : ℤ)) - (n + d) - (n + u₂ d) =
        ((m : ℤ) + 2 * v₂.southwestCount d (u₂ d) - d - u₂ d) + n := by ring
    simp_rw [h₁, h₂, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  exact_mod_cast hcast

end DisjointUnion

end GridState

namespace GridDiagram

open TauCeti.GridDiagram

section DisjointUnion

variable {n m : ℕ}

/-- Block-diagonal disjoint union of grid diagrams `G : GridDiagram n` and `H : GridDiagram m`. -/
def disjointUnion (G : GridDiagram n) (H : GridDiagram m) : GridDiagram (n + m) where
  O := GridState.disjointUnion G.O H.O
  X := GridState.disjointUnion G.X H.X
  disjoint k := Fin.addCases
    (fun c h ↦ G.disjoint c (Fin.castAdd_injective n m (by simpa using h)))
    (fun d h ↦ H.disjoint d (Fin.natAdd_injective m n (by simpa using h))) k

/-- `O`-marking state of `disjointUnion G H`. -/
@[simp, grind =] theorem disjointUnion_O (G : GridDiagram n) (H : GridDiagram m) :
    (disjointUnion G H).O = GridState.disjointUnion G.O H.O := by rfl

/-- `X`-marking state of `disjointUnion G H`. -/
@[simp, grind =] theorem disjointUnion_X (G : GridDiagram n) (H : GridDiagram m) :
    (disjointUnion G H).X = GridState.disjointUnion G.X H.X := by rfl

/-- Diagonal transposition distributes over `GridDiagram.disjointUnion`. -/
@[simp, grind =] theorem transpose_disjointUnion (G : GridDiagram n) (H : GridDiagram m) :
    (disjointUnion G H).transpose = disjointUnion G.transpose H.transpose := by
  refine TauCeti.GridDiagram.ext ?_ ?_ <;> simp

/-- Marking exchange distributes over `GridDiagram.disjointUnion`. -/
@[simp, grind =] theorem swapMarkings_disjointUnion (G : GridDiagram n) (H : GridDiagram m) :
    (disjointUnion G H).swapMarkings = disjointUnion G.swapMarkings H.swapMarkings := by
  refine TauCeti.GridDiagram.ext ?_ ?_ <;> simp

/-- Block-diagonal disjoint union of grid diagrams is jointly injective. -/
@[simp] theorem disjointUnion_inj {G₁ G₂ : GridDiagram n} {H₁ H₂ : GridDiagram m} :
    disjointUnion G₁ H₁ = disjointUnion G₂ H₂ ↔ G₁ = G₂ ∧ H₁ = H₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hG, hH⟩ ↦ hG ▸ hH ▸ rfl⟩
  have hO := GridState.disjointUnion_inj.mp (congrArg TauCeti.GridDiagram.O h)
  have hX := GridState.disjointUnion_inj.mp (congrArg TauCeti.GridDiagram.X h)
  exact ⟨TauCeti.GridDiagram.ext hO.1 hX.1, TauCeti.GridDiagram.ext hO.2 hX.2⟩

/-! ### Link components, planar crossings, and signed crossing sums -/

/-- Component permutation of `disjointUnion G H` on the lower-left `Fin n` block. -/
@[simp high, grind =]
theorem componentPerm_disjointUnion_castAdd (G : GridDiagram n) (H : GridDiagram m) (c : Fin n) :
    (disjointUnion G H).componentPerm (Fin.castAdd m c) = Fin.castAdd m (G.componentPerm c) := by
  simp [componentPerm_apply]

/-- Component permutation of `disjointUnion G H` on the upper-right `Fin m` block. -/
@[simp high, grind =]
theorem componentPerm_disjointUnion_natAdd (G : GridDiagram n) (H : GridDiagram m) (d : Fin m) :
    (disjointUnion G H).componentPerm (Fin.natAdd n d) = Fin.natAdd n (H.componentPerm d) := by
  simp [componentPerm_apply]

/-- Component permutation of `disjointUnion G H` as a block sum across `finSumFinEquiv`. -/
theorem componentPerm_disjointUnion (G : GridDiagram n) (H : GridDiagram m) :
    (disjointUnion G H).componentPerm =
      finSumFinEquiv.permCongr (Equiv.Perm.sumCongr G.componentPerm H.componentPerm) := by
  ext k; refine Fin.addCases (fun c ↦ ?_) (fun d ↦ ?_) k
  · rw [componentPerm_disjointUnion_castAdd, Equiv.permCongr_apply,
      finSumFinEquiv_symm_apply_castAdd, Equiv.Perm.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_apply_left]
  · rw [componentPerm_disjointUnion_natAdd, Equiv.permCongr_apply,
      finSumFinEquiv_symm_apply_natAdd, Equiv.Perm.sumCongr_apply, Sum.map_inr,
      finSumFinEquiv_apply_right]

/-- Component-size multisets add under `GridDiagram.disjointUnion`. -/
@[simp, grind =] theorem componentCycleType_disjointUnion (G : GridDiagram n) (H : GridDiagram m) :
    (disjointUnion G H).componentCycleType = G.componentCycleType + H.componentCycleType := by
  rw [componentCycleType_def, componentCycleType_def, componentCycleType_def,
    componentPerm_disjointUnion, Equiv.Perm.cycleType_permCongr, Equiv.Perm.cycleType_sumCongr]

/-- Link component counts add under `GridDiagram.disjointUnion`. -/
@[simp, grind =] theorem componentCount_disjointUnion (G : GridDiagram n) (H : GridDiagram m) :
    (disjointUnion G H).componentCount = G.componentCount + H.componentCount := by
  rw [componentCount_def, componentCount_def, componentCount_def,
    componentCycleType_disjointUnion, Multiset.card_add]

/-- The disjoint union of two nonempty grid diagrams has at least two link components. -/
theorem two_le_componentCount_disjointUnion (G : GridDiagram n) (H : GridDiagram m)
    (hn : 0 < n) (hm : 0 < m) : 2 ≤ (disjointUnion G H).componentCount := by
  have hG := Nat.pos_of_ne_zero fun h ↦ hn.ne' (G.componentCount_eq_zero_iff.mp h)
  have hH := Nat.pos_of_ne_zero fun h ↦ hm.ne' (H.componentCount_eq_zero_iff.mp h)
  rw [componentCount_disjointUnion]; omega

/-- The disjoint union of two nonempty grid diagrams never represents a single-component knot. -/
theorem not_isKnot_disjointUnion (G : GridDiagram n) (H : GridDiagram m)
    (hn : 0 < n) (hm : 0 < m) : ¬(disjointUnion G H).IsKnot := by
  rw [isKnot_def]; have h := two_le_componentCount_disjointUnion G H hn hm; omega

/-- Planar crossings of `disjointUnion G H` in the lower-left block match those of `G`. -/
@[simp, grind =] theorem isCrossing_disjointUnion_castAdd_castAdd
    (G : GridDiagram n) (H : GridDiagram m) (c r : Fin n) :
    (disjointUnion G H).IsCrossing (Fin.castAdd m c, Fin.castAdd m r) ↔ G.IsCrossing (c, r) := by
  simp only [isCrossing_iff, mem_uIoo, disjointUnion_O, disjointUnion_X,
    GridState.transpose_disjointUnion, GridState.disjointUnion_apply_castAdd, Fin.lt_def,
    Fin.val_castAdd]

/-- Planar crossings of `disjointUnion G H` in the upper-right block match those of `H`. -/
@[simp, grind =] theorem isCrossing_disjointUnion_natAdd_natAdd
    (G : GridDiagram n) (H : GridDiagram m) (c r : Fin m) :
    (disjointUnion G H).IsCrossing (Fin.natAdd n c, Fin.natAdd n r) ↔ H.IsCrossing (c, r) := by
  simp only [isCrossing_iff, mem_uIoo, disjointUnion_O, disjointUnion_X,
    GridState.transpose_disjointUnion, GridState.disjointUnion_apply_natAdd,
    Fin.natAdd_lt_natAdd_iff]

/-- Upper-left off-diagonal squares are never planar crossings of `disjointUnion G H`. -/
@[simp] theorem not_isCrossing_disjointUnion_castAdd_natAdd
    (G : GridDiagram n) (H : GridDiagram m) (c : Fin n) (r : Fin m) :
    ¬(disjointUnion G H).IsCrossing (Fin.castAdd m c, Fin.natAdd n r) := by
  rw [isCrossing_iff, mem_uIoo]
  rintro ⟨hr, -⟩
  simp only [disjointUnion_O, disjointUnion_X, GridState.disjointUnion_apply_castAdd, Fin.lt_def,
    Fin.val_castAdd, Fin.val_natAdd] at hr
  have := (G.O c).isLt; have := (G.X c).isLt; omega

/-- Lower-right off-diagonal squares are never planar crossings of `disjointUnion G H`. -/
@[simp] theorem not_isCrossing_disjointUnion_natAdd_castAdd
    (G : GridDiagram n) (H : GridDiagram m) (c : Fin m) (r : Fin n) :
    ¬(disjointUnion G H).IsCrossing (Fin.natAdd n c, Fin.castAdd m r) := by
  rw [isCrossing_iff, mem_uIoo]
  rintro ⟨hr, -⟩
  simp only [disjointUnion_O, disjointUnion_X, GridState.disjointUnion_apply_natAdd, Fin.lt_def,
    Fin.val_castAdd, Fin.val_natAdd] at hr
  have := r.isLt; omega

/-- Embedded planar crossing sets of `G` and `H` in complementary blocks are disjoint. -/
theorem disjoint_map_crossings (G : GridDiagram n) (H : GridDiagram m) :
    Disjoint (G.crossings.map ((Fin.castAddEmb m).prodMap (Fin.castAddEmb m)))
      (H.crossings.map ((Fin.natAddEmb n).prodMap (Fin.natAddEmb n))) :=
  disjoint_map_castAddEmb_map_natAddEmb G.crossings H.crossings

/-- Planar crossing set of `disjointUnion G H` as a disjoint union of mapped block crossings. -/
theorem crossings_disjointUnion (G : GridDiagram n) (H : GridDiagram m) :
    (disjointUnion G H).crossings =
      (G.crossings.map ((Fin.castAddEmb m).prodMap (Fin.castAddEmb m))).disjUnion
        (H.crossings.map ((Fin.natAddEmb n).prodMap (Fin.natAddEmb n)))
        (disjoint_map_crossings G H) := by
  ext ⟨k, q⟩
  rw [Finset.mem_disjUnion, Finset.mem_map, Finset.mem_map, mem_crossings]
  refine Fin.addCases (fun c ↦ ?_) (fun d ↦ ?_) k <;>
    refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) q
  · rw [isCrossing_disjointUnion_castAdd_castAdd]
    refine ⟨fun hcr ↦ Or.inl ⟨(c, r), G.mem_crossings.mpr hcr, rfl⟩, ?_⟩
    rintro (⟨⟨c', r'⟩, hmem, heq⟩ | ⟨⟨d', _⟩, -, heq⟩)
    · rcases Prod.mk.inj heq with ⟨hc, hr⟩
      rw [← Fin.castAdd_injective n m hc, ← Fin.castAdd_injective n m hr]
      exact G.mem_crossings.mp hmem
    · exact absurd (Prod.mk.inj heq).1.symm (castAdd_ne_natAdd c d')
  · refine iff_of_false (not_isCrossing_disjointUnion_castAdd_natAdd G H c s) ?_
    rintro (⟨⟨_, r'⟩, -, heq⟩ | ⟨⟨d', _⟩, -, heq⟩)
    · exact castAdd_ne_natAdd r' s (Prod.mk.inj heq).2
    · exact castAdd_ne_natAdd c d' (Prod.mk.inj heq).1.symm
  · refine iff_of_false (not_isCrossing_disjointUnion_natAdd_castAdd G H d r) ?_
    rintro (⟨⟨c', _⟩, -, heq⟩ | ⟨⟨_, s'⟩, -, heq⟩)
    · exact castAdd_ne_natAdd c' d (Prod.mk.inj heq).1
    · exact castAdd_ne_natAdd r s' (Prod.mk.inj heq).2.symm
  · rw [isCrossing_disjointUnion_natAdd_natAdd]
    refine ⟨fun hds ↦ Or.inr ⟨(d, s), H.mem_crossings.mpr hds, rfl⟩, ?_⟩
    rintro (⟨⟨c', _⟩, -, heq⟩ | ⟨⟨d', s'⟩, hmem, heq⟩)
    · exact absurd (Prod.mk.inj heq).1 (castAdd_ne_natAdd c' d)
    · rcases Prod.mk.inj heq with ⟨hd, hs⟩
      rw [← Fin.natAdd_injective m n hd, ← Fin.natAdd_injective m n hs]
      exact H.mem_crossings.mp hmem

/-- Planar crossing counts add under `GridDiagram.disjointUnion`. -/
@[simp, grind =] theorem card_crossings_disjointUnion (G : GridDiagram n) (H : GridDiagram m) :
    (disjointUnion G H).crossings.card = G.crossings.card + H.crossings.card := by
  rw [crossings_disjointUnion, Finset.card_disjUnion, Finset.card_map, Finset.card_map]

/-- Crossing signs in the lower-left `n × n` block agree with those of `G`. -/
@[simp, grind =] theorem crossingSign_disjointUnion_castAdd_castAdd
    (G : GridDiagram n) (H : GridDiagram m) (c r : Fin n) :
    (disjointUnion G H).crossingSign (Fin.castAdd m c, Fin.castAdd m r) =
      G.crossingSign (c, r) := by
  rcases Int.units_eq_one_or (G.crossingSign (c, r)) with h | h
  · rw [h, crossingSign_eq_one_iff]
    simpa only [disjointUnion_O, disjointUnion_X, GridState.transpose_disjointUnion,
      GridState.disjointUnion_apply_castAdd, Fin.lt_def, Fin.val_castAdd] using
      G.crossingSign_eq_one_iff.mp h
  · rw [h, crossingSign_eq_neg_one_iff]
    simpa only [disjointUnion_O, disjointUnion_X, GridState.transpose_disjointUnion,
      GridState.disjointUnion_apply_castAdd, Fin.lt_def, Fin.val_castAdd] using
      G.crossingSign_eq_neg_one_iff.mp h

/-- Crossing signs in the upper-right `m × m` block agree with those of `H`. -/
@[simp, grind =] theorem crossingSign_disjointUnion_natAdd_natAdd
    (G : GridDiagram n) (H : GridDiagram m) (c r : Fin m) :
    (disjointUnion G H).crossingSign (Fin.natAdd n c, Fin.natAdd n r) = H.crossingSign (c, r) := by
  rcases Int.units_eq_one_or (H.crossingSign (c, r)) with h | h
  · rw [h, crossingSign_eq_one_iff]
    simpa only [disjointUnion_O, disjointUnion_X, GridState.transpose_disjointUnion,
      GridState.disjointUnion_apply_natAdd, Fin.natAdd_lt_natAdd_iff] using
      H.crossingSign_eq_one_iff.mp h
  · rw [h, crossingSign_eq_neg_one_iff]
    simpa only [disjointUnion_O, disjointUnion_X, GridState.transpose_disjointUnion,
      GridState.disjointUnion_apply_natAdd, Fin.natAdd_lt_natAdd_iff] using
      H.crossingSign_eq_neg_one_iff.mp h

/-- Diagrammatic writhe (sum of planar crossing signs) is additive under `disjointUnion`. -/
theorem sum_crossingSign_disjointUnion (G : GridDiagram n) (H : GridDiagram m) :
    (∑ p ∈ (disjointUnion G H).crossings, (((disjointUnion G H).crossingSign p : ℤˣ) : ℤ)) =
      (∑ p ∈ G.crossings, ((G.crossingSign p : ℤˣ) : ℤ)) +
        (∑ p ∈ H.crossings, ((H.crossingSign p : ℤˣ) : ℤ)) := by
  rw [crossings_disjointUnion, Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun ⟨_, _⟩ _ ↦ by simp)
    (Finset.sum_congr rfl fun ⟨_, _⟩ _ ↦ by simp)

/-- Planar writhe is additive under `GridDiagram.disjointUnion`. -/
@[simp, grind =] theorem writhe_disjointUnion (G : GridDiagram n) (H : GridDiagram m) :
    (disjointUnion G H).writhe = G.writhe + H.writhe := by
  simp only [writhe_def, sum_crossingSign_disjointUnion]

private theorem disjoint_map_fin_castAdd_natAdd
    (s : Finset (Fin n)) (t : Finset (Fin m)) :
    Disjoint (s.map (Fin.castAddEmb m)) (t.map (Fin.natAddEmb n)) := by
  rw [Finset.disjoint_left]; intro k hk₁ hk₂
  rcases Finset.mem_map.mp hk₁ with ⟨c, -, rfl⟩
  rcases Finset.mem_map.mp hk₂ with ⟨d, -, heq⟩
  exact castAdd_ne_natAdd c d heq.symm

private theorem filter_union_fin {P : Fin (n + m) → Prop} {Q : Fin n → Prop}
    {R : Fin m → Prop} [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (hL : ∀ c, P (Fin.castAdd m c) ↔ Q c) (hR : ∀ d, P (Fin.natAdd n d) ↔ R d) :
    Finset.univ.filter P =
      (Finset.univ.filter Q).map (Fin.castAddEmb m) ∪
        (Finset.univ.filter R).map (Fin.natAddEmb n) := by
  ext k
  rw [Finset.mem_filter, Finset.mem_union, Finset.mem_map, Finset.mem_map]
  refine Fin.addCases (fun c ↦ ?_) (fun d ↦ ?_) k
  · simp only [Finset.mem_univ, true_and, hL]
    refine ⟨fun hc ↦ Or.inl ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩, ?_⟩
    rintro (⟨c', hc', heq⟩ | ⟨d', -, heq⟩)
    · rw [← Fin.castAdd_injective n m heq]
      exact (Finset.mem_filter.mp hc').2
    · exact absurd heq.symm (castAdd_ne_natAdd c d')
  · simp only [Finset.mem_univ, true_and, hR]
    refine ⟨fun hd ↦ Or.inr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, rfl⟩, ?_⟩
    rintro (⟨c', -, heq⟩ | ⟨d', hd', heq⟩)
    · exact absurd heq (castAdd_ne_natAdd c' d)
    · rw [← Fin.natAdd_injective m n heq]
      exact (Finset.mem_filter.mp hd').2

/-- Embedded northeast `O`-corner sets of `G` and `H` are disjoint. -/
theorem disjoint_map_neOCorners (G : GridDiagram n) (H : GridDiagram m) :
    Disjoint (G.neOCorners.map (Fin.castAddEmb m)) (H.neOCorners.map (Fin.natAddEmb n)) :=
  disjoint_map_fin_castAdd_natAdd G.neOCorners H.neOCorners

/-- Northeast `O`-corners of `disjointUnion G H` in the lower-left `Fin n` block match `G`. -/
@[grind =]
theorem isNEOCorner_disjointUnion_castAdd (G : GridDiagram n) (H : GridDiagram m) (c : Fin n) :
    (disjointUnion G H).IsNEOCorner (Fin.castAdd m c) ↔ G.IsNEOCorner c := by
  simp only [isNEOCorner_iff, disjointUnion_O, disjointUnion_X, GridState.transpose_disjointUnion,
    GridState.disjointUnion_apply_castAdd, Fin.lt_def, Fin.val_castAdd]

/-- Northeast `O`-corners of `disjointUnion G H` in the upper-right `Fin m` block match `H`. -/
@[grind =]
theorem isNEOCorner_disjointUnion_natAdd (G : GridDiagram n) (H : GridDiagram m) (d : Fin m) :
    (disjointUnion G H).IsNEOCorner (Fin.natAdd n d) ↔ H.IsNEOCorner d := by
  simp only [isNEOCorner_iff, disjointUnion_O, disjointUnion_X, GridState.transpose_disjointUnion,
    GridState.disjointUnion_apply_natAdd, Fin.natAdd_lt_natAdd_iff]

/-- Northeast `O`-corner set of `disjointUnion G H` decomposes disjointly across the two blocks. -/
theorem neOCorners_disjointUnion (G : GridDiagram n) (H : GridDiagram m) :
    (disjointUnion G H).neOCorners =
      (G.neOCorners.map (Fin.castAddEmb m)).disjUnion
        (H.neOCorners.map (Fin.natAddEmb n))
        (disjoint_map_neOCorners G H) := by
  rw [Finset.disjUnion_eq_union, neOCorners_def, neOCorners_def, neOCorners_def]
  exact filter_union_fin (isNEOCorner_disjointUnion_castAdd G H)
    (isNEOCorner_disjointUnion_natAdd G H)

/-- Northeast `O`-corner counts add under `GridDiagram.disjointUnion`. -/
@[simp, grind =] theorem card_neOCorners_disjointUnion (G : GridDiagram n) (H : GridDiagram m) :
    (disjointUnion G H).neOCorners.card = G.neOCorners.card + H.neOCorners.card := by
  rw [neOCorners_disjointUnion, Finset.card_disjUnion, Finset.card_map, Finset.card_map]

/-- Embedded northeast `X`-corner sets of `G` and `H` are disjoint. -/
theorem disjoint_map_neXCorners (G : GridDiagram n) (H : GridDiagram m) :
    Disjoint (G.neXCorners.map (Fin.castAddEmb m)) (H.neXCorners.map (Fin.natAddEmb n)) :=
  disjoint_map_fin_castAdd_natAdd G.neXCorners H.neXCorners

/-- Northeast `X`-corners of `disjointUnion G H` in the lower-left `Fin n` block match `G`. -/
@[grind =]
theorem isNEXCorner_disjointUnion_castAdd (G : GridDiagram n) (H : GridDiagram m) (c : Fin n) :
    (disjointUnion G H).IsNEXCorner (Fin.castAdd m c) ↔ G.IsNEXCorner c := by
  simp only [isNEXCorner_iff, disjointUnion_O, disjointUnion_X, GridState.transpose_disjointUnion,
    GridState.disjointUnion_apply_castAdd, Fin.lt_def, Fin.val_castAdd]

/-- Northeast `X`-corners of `disjointUnion G H` in the upper-right `Fin m` block match `H`. -/
@[grind =]
theorem isNEXCorner_disjointUnion_natAdd (G : GridDiagram n) (H : GridDiagram m) (d : Fin m) :
    (disjointUnion G H).IsNEXCorner (Fin.natAdd n d) ↔ H.IsNEXCorner d := by
  simp only [isNEXCorner_iff, disjointUnion_O, disjointUnion_X, GridState.transpose_disjointUnion,
    GridState.disjointUnion_apply_natAdd, Fin.natAdd_lt_natAdd_iff]

/-- Northeast `X`-corner set of `disjointUnion G H` decomposes disjointly across the two blocks. -/
theorem neXCorners_disjointUnion (G : GridDiagram n) (H : GridDiagram m) :
    (disjointUnion G H).neXCorners =
      (G.neXCorners.map (Fin.castAddEmb m)).disjUnion
        (H.neXCorners.map (Fin.natAddEmb n))
        (disjoint_map_neXCorners G H) := by
  rw [Finset.disjUnion_eq_union, neXCorners_def, neXCorners_def, neXCorners_def]
  exact filter_union_fin (isNEXCorner_disjointUnion_castAdd G H)
    (isNEXCorner_disjointUnion_natAdd G H)

/-- Northeast `X`-corner counts add under `GridDiagram.disjointUnion`. -/
@[simp, grind =] theorem card_neXCorners_disjointUnion (G : GridDiagram n) (H : GridDiagram m) :
    (disjointUnion G H).neXCorners.card = G.neXCorners.card + H.neXCorners.card := by
  rw [neXCorners_disjointUnion, Finset.card_disjUnion, Finset.card_map, Finset.card_map]

/-- Embedded southwest `O`-corner sets of `G` and `H` are disjoint. -/
theorem disjoint_map_swOCorners (G : GridDiagram n) (H : GridDiagram m) :
    Disjoint (G.swOCorners.map (Fin.castAddEmb m)) (H.swOCorners.map (Fin.natAddEmb n)) :=
  disjoint_map_fin_castAdd_natAdd G.swOCorners H.swOCorners

/-- Southwest `O`-corners of `disjointUnion G H` in the lower-left `Fin n` block match `G`. -/
@[grind =]
theorem isSWOCorner_disjointUnion_castAdd (G : GridDiagram n) (H : GridDiagram m) (c : Fin n) :
    (disjointUnion G H).IsSWOCorner (Fin.castAdd m c) ↔ G.IsSWOCorner c := by
  simp only [isSWOCorner_iff, disjointUnion_O, disjointUnion_X, GridState.transpose_disjointUnion,
    GridState.disjointUnion_apply_castAdd, Fin.lt_def, Fin.val_castAdd]

/-- Southwest `O`-corners of `disjointUnion G H` in the upper-right `Fin m` block match `H`. -/
@[grind =]
theorem isSWOCorner_disjointUnion_natAdd (G : GridDiagram n) (H : GridDiagram m) (d : Fin m) :
    (disjointUnion G H).IsSWOCorner (Fin.natAdd n d) ↔ H.IsSWOCorner d := by
  simp only [isSWOCorner_iff, disjointUnion_O, disjointUnion_X, GridState.transpose_disjointUnion,
    GridState.disjointUnion_apply_natAdd, Fin.natAdd_lt_natAdd_iff]

/-- Southwest `O`-corner set of `disjointUnion G H` decomposes disjointly across the two blocks. -/
theorem swOCorners_disjointUnion (G : GridDiagram n) (H : GridDiagram m) :
    (disjointUnion G H).swOCorners =
      (G.swOCorners.map (Fin.castAddEmb m)).disjUnion
        (H.swOCorners.map (Fin.natAddEmb n))
        (disjoint_map_swOCorners G H) := by
  rw [Finset.disjUnion_eq_union, swOCorners_def, swOCorners_def, swOCorners_def]
  exact filter_union_fin (isSWOCorner_disjointUnion_castAdd G H)
    (isSWOCorner_disjointUnion_natAdd G H)

/-- Southwest `O`-corner counts add under `GridDiagram.disjointUnion`. -/
@[simp, grind =] theorem card_swOCorners_disjointUnion (G : GridDiagram n) (H : GridDiagram m) :
    (disjointUnion G H).swOCorners.card = G.swOCorners.card + H.swOCorners.card := by
  rw [swOCorners_disjointUnion, Finset.card_disjUnion, Finset.card_map, Finset.card_map]

/-- Embedded southwest `X`-corner sets of `G` and `H` are disjoint. -/
theorem disjoint_map_swXCorners (G : GridDiagram n) (H : GridDiagram m) :
    Disjoint (G.swXCorners.map (Fin.castAddEmb m)) (H.swXCorners.map (Fin.natAddEmb n)) :=
  disjoint_map_fin_castAdd_natAdd G.swXCorners H.swXCorners

/-- Southwest `X`-corners of `disjointUnion G H` in the lower-left `Fin n` block match `G`. -/
@[grind =]
theorem isSWXCorner_disjointUnion_castAdd (G : GridDiagram n) (H : GridDiagram m) (c : Fin n) :
    (disjointUnion G H).IsSWXCorner (Fin.castAdd m c) ↔ G.IsSWXCorner c := by
  simp only [isSWXCorner_iff, disjointUnion_O, disjointUnion_X, GridState.transpose_disjointUnion,
    GridState.disjointUnion_apply_castAdd, Fin.lt_def, Fin.val_castAdd]

/-- Southwest `X`-corners of `disjointUnion G H` in the upper-right `Fin m` block match `H`. -/
@[grind =]
theorem isSWXCorner_disjointUnion_natAdd (G : GridDiagram n) (H : GridDiagram m) (d : Fin m) :
    (disjointUnion G H).IsSWXCorner (Fin.natAdd n d) ↔ H.IsSWXCorner d := by
  simp only [isSWXCorner_iff, disjointUnion_O, disjointUnion_X, GridState.transpose_disjointUnion,
    GridState.disjointUnion_apply_natAdd, Fin.natAdd_lt_natAdd_iff]

/-- Southwest `X`-corner set of `disjointUnion G H` decomposes disjointly across the two blocks. -/
theorem swXCorners_disjointUnion (G : GridDiagram n) (H : GridDiagram m) :
    (disjointUnion G H).swXCorners =
      (G.swXCorners.map (Fin.castAddEmb m)).disjUnion
        (H.swXCorners.map (Fin.natAddEmb n))
        (disjoint_map_swXCorners G H) := by
  rw [Finset.disjUnion_eq_union, swXCorners_def, swXCorners_def, swXCorners_def]
  exact filter_union_fin (isSWXCorner_disjointUnion_castAdd G H)
    (isSWXCorner_disjointUnion_natAdd G H)

/-- Southwest `X`-corner counts add under `GridDiagram.disjointUnion`. -/
@[simp, grind =] theorem card_swXCorners_disjointUnion (G : GridDiagram n) (H : GridDiagram m) :
    (disjointUnion G H).swXCorners.card = G.swXCorners.card + H.swXCorners.card := by
  rw [swXCorners_disjointUnion, Finset.card_disjUnion, Finset.card_map, Finset.card_map]

/-- The Thurston–Bennequin number is additive under `GridDiagram.disjointUnion`. -/
@[simp, grind =] theorem thurstonBennequin_disjointUnion (G : GridDiagram n) (H : GridDiagram m) :
    (disjointUnion G H).thurstonBennequin = G.thurstonBennequin + H.thurstonBennequin := by
  simp only [thurstonBennequin_def, writhe_disjointUnion, card_neOCorners_disjointUnion,
    card_neXCorners_disjointUnion, Nat.cast_add]
  ring

/-- The doubled rotation number is additive under `GridDiagram.disjointUnion`. -/
@[simp, grind =]
theorem doubleRotationNumber_disjointUnion (G : GridDiagram n) (H : GridDiagram m) :
    (disjointUnion G H).doubleRotationNumber = G.doubleRotationNumber + H.doubleRotationNumber := by
  simp only [doubleRotationNumber_def, card_neOCorners_disjointUnion,
    card_swXCorners_disjointUnion, card_swOCorners_disjointUnion, card_neXCorners_disjointUnion,
    Nat.cast_add]; ring

/-- The integral rotation number is additive under `GridDiagram.disjointUnion`. -/
@[simp, grind =] theorem rotationNumber_disjointUnion (G : GridDiagram n) (H : GridDiagram m) :
    (disjointUnion G H).rotationNumber = G.rotationNumber + H.rotationNumber := by
  have h1 := (disjointUnion G H).two_mul_rotationNumber
  have hG := G.two_mul_rotationNumber
  have hH := H.two_mul_rotationNumber
  rw [doubleRotationNumber_disjointUnion] at h1; omega

/-! ### Split-state gradings, local Alexander weights, and vanishing of the split state sum -/

/-- Integer `O`-Maslov grading on split states: `M_O(x ⊕ y) = M_O(x) + M_O(y) - 1`. -/
@[simp high, grind =] theorem maslovOInt_disjointUnion (G : GridDiagram n) (H : GridDiagram m)
    (x : GridState n) (y : GridState m) :
    (disjointUnion G H).maslovOℤ (GridState.disjointUnion x y) =
      G.maslovOℤ x + H.maslovOℤ y - 1 := by
  simp only [maslovOℤ_def, OSet_def, disjointUnion_O, GridState.I_pointSet_disjointUnion,
    GridState.JNumCenter_pointSet_disjointUnion]
  push_cast; ring

/-- Integer `X`-Maslov grading on split states: `M_X(x ⊕ y) = M_X(x) + M_X(y) - 1`. -/
@[simp high, grind =] theorem maslovXInt_disjointUnion (G : GridDiagram n) (H : GridDiagram m)
    (x : GridState n) (y : GridState m) :
    (disjointUnion G H).maslovXℤ (GridState.disjointUnion x y) =
      G.maslovXℤ x + H.maslovXℤ y - 1 := by
  simp only [maslovXℤ_def, XSet_def, disjointUnion_X, GridState.I_pointSet_disjointUnion,
    GridState.JNumCenter_pointSet_disjointUnion]
  push_cast; ring

/-- Doubled integer Alexander grading on split states: `2A(x ⊕ y) = 2A(x) + 2A(y) - 1`. -/
@[simp high, grind =] theorem alexanderTwoInt_disjointUnion (G : GridDiagram n) (H : GridDiagram m)
    (x : GridState n) (y : GridState m) :
    (disjointUnion G H).alexanderTwoℤ (GridState.disjointUnion x y) =
      G.alexanderTwoℤ x + H.alexanderTwoℤ y - 1 := by
  simp only [alexanderTwoℤ_def, maslovOInt_disjointUnion, maslovXInt_disjointUnion]
  push_cast; ring

/-- Rational `O`-Maslov grading on split states: `M_O(x ⊕ y) = M_O(x) + M_O(y) - 1`. -/
@[simp high, grind =] theorem maslovO_disjointUnion (G : GridDiagram n) (H : GridDiagram m)
    (x : GridState n) (y : GridState m) :
    (disjointUnion G H).maslovO (GridState.disjointUnion x y) =
      G.maslovO x + H.maslovO y - 1 := by
  rw [maslovO_eq_intCast, G.maslovO_eq_intCast, H.maslovO_eq_intCast, maslovOInt_disjointUnion]
  push_cast; ring

/-- Rational `X`-Maslov grading on split states: `M_X(x ⊕ y) = M_X(x) + M_X(y) - 1`. -/
@[simp high, grind =] theorem maslovX_disjointUnion (G : GridDiagram n) (H : GridDiagram m)
    (x : GridState n) (y : GridState m) :
    (disjointUnion G H).maslovX (GridState.disjointUnion x y) =
      G.maslovX x + H.maslovX y - 1 := by
  rw [maslovX_eq_intCast, G.maslovX_eq_intCast, H.maslovX_eq_intCast, maslovXInt_disjointUnion]
  push_cast; ring

/-- Rational Alexander grading on split states: `A(x ⊕ y) = A(x) + A(y) - 1 / 2`. -/
@[simp high, grind =] theorem alexander_disjointUnion (G : GridDiagram n) (H : GridDiagram m)
    (x : GridState n) (y : GridState m) :
    (disjointUnion G H).alexander (GridState.disjointUnion x y) =
      G.alexander x + H.alexander y - 1 / 2 := by
  have h2 := (disjointUnion G H).two_mul_alexander_eq_intCast (GridState.disjointUnion x y)
  have hG := G.two_mul_alexander_eq_intCast x
  have hH := H.two_mul_alexander_eq_intCast y
  rw [alexanderTwoInt_disjointUnion] at h2
  push_cast at h2; linarith

private theorem alexanderTwoWeight_eq_two_mul_southwestCount_sub
    (G : GridDiagram n) (c r : Fin n) :
    G.alexanderTwoWeight c r =
      2 * ((G.X.southwestCount c r : ℤ) - (G.O.southwestCount c r : ℤ)) := by
  rw [alexanderTwoWeight_def]
  have hX : (G.X.JNumCenterAt c r : ℤ) + c + r = n + 2 * G.X.southwestCount c r := by
    exact_mod_cast G.X.JNumCenterAt_add_add c r
  have hO : (G.O.JNumCenterAt c r : ℤ) + c + r = n + 2 * G.O.southwestCount c r := by
    exact_mod_cast G.O.JNumCenterAt_add_add c r
  linarith

/-- Local Alexander weight in the lower-left `n × n` block agrees with `G`. -/
@[simp, grind =] theorem alexanderTwoWeight_disjointUnion_castAdd_castAdd
    (G : GridDiagram n) (H : GridDiagram m) (c r : Fin n) :
    (disjointUnion G H).alexanderTwoWeight (Fin.castAdd m c) (Fin.castAdd m r) =
      G.alexanderTwoWeight c r := by
  simp [alexanderTwoWeight_eq_two_mul_southwestCount_sub]

/-- Local Alexander weight in the upper-right `m × m` block agrees with `H`. -/
@[simp, grind =] theorem alexanderTwoWeight_disjointUnion_natAdd_natAdd
    (G : GridDiagram n) (H : GridDiagram m) (c r : Fin m) :
    (disjointUnion G H).alexanderTwoWeight (Fin.natAdd n c) (Fin.natAdd n r) =
      H.alexanderTwoWeight c r := by
  rw [alexanderTwoWeight_eq_two_mul_southwestCount_sub,
    alexanderTwoWeight_eq_two_mul_southwestCount_sub]
  simp only [disjointUnion_X, disjointUnion_O,
    GridState.southwestCount_disjointUnion_natAdd_natAdd, Nat.cast_add]
  ring

/-- Upper-left off-diagonal squares have zero local Alexander weight in `disjointUnion G H`. -/
@[simp, grind =] theorem alexanderTwoWeight_disjointUnion_castAdd_natAdd
    (G : GridDiagram n) (H : GridDiagram m) (c : Fin n) (r : Fin m) :
    (disjointUnion G H).alexanderTwoWeight (Fin.castAdd m c) (Fin.natAdd n r) = 0 := by
  simp [alexanderTwoWeight_eq_two_mul_southwestCount_sub]

/-- Lower-right off-diagonal squares have zero local Alexander weight in `disjointUnion G H`. -/
@[simp, grind =] theorem alexanderTwoWeight_disjointUnion_natAdd_castAdd
    (G : GridDiagram n) (H : GridDiagram m) (c : Fin m) (r : Fin n) :
    (disjointUnion G H).alexanderTwoWeight (Fin.natAdd n c) (Fin.castAdd m r) = 0 := by
  simp [alexanderTwoWeight_eq_two_mul_southwestCount_sub]

/-- Every grid square in column `0` has zero local Alexander weight. -/
theorem alexanderTwoWeight_zero_left (G : GridDiagram n) (hn : 0 < n) (r : Fin n) :
    G.alexanderTwoWeight ⟨0, hn⟩ r = 0 := by
  rw [alexanderTwoWeight_eq_two_mul_southwestCount_sub,
    Nat.le_zero.mp (G.X.southwestCount_le_left ⟨0, hn⟩ r),
    Nat.le_zero.mp (G.O.southwestCount_le_left ⟨0, hn⟩ r)]
  simp

/-- Every square at the boundary column `⟨n, _⟩` of `disjointUnion G H` has zero local weight. -/
@[simp] theorem alexanderTwoWeight_disjointUnion_mk_left
    (G : GridDiagram n) (H : GridDiagram m) (hm : 0 < m) (q : Fin (n + m)) :
    (disjointUnion G H).alexanderTwoWeight ⟨n, Nat.lt_add_of_pos_right hm⟩ q = 0 := by
  rw [show (⟨n, Nat.lt_add_of_pos_right hm⟩ : Fin (n + m)) = Fin.natAdd n ⟨0, hm⟩ from
    Fin.ext (by simp)]
  refine Fin.addCases (fun s ↦ alexanderTwoWeight_disjointUnion_natAdd_castAdd G H ⟨0, hm⟩ s)
    (fun r ↦ ?_) q
  rw [alexanderTwoWeight_disjointUnion_natAdd_natAdd]
  exact alexanderTwoWeight_zero_left H hm r

/-- Every square at column `Fin.natAdd n ⟨0, hm⟩` of `disjointUnion G H` has zero local weight. -/
@[grind =] theorem alexanderTwoWeight_disjointUnion_natAdd_zero
    (G : GridDiagram n) (H : GridDiagram m) (hm : 0 < m) (q : Fin (n + m)) :
    (disjointUnion G H).alexanderTwoWeight (Fin.natAdd n ⟨0, hm⟩) q = 0 := by
  simpa using alexanderTwoWeight_disjointUnion_mk_left G H hm q

/-- On any nontrivial disjoint union (`0 < n` and `0 < m`), `det W(G ⊕ H) = 0`. -/
theorem det_weightMatrix_disjointUnion_eq_zero (G : GridDiagram n) (H : GridDiagram m)
    (hn : 0 < n) (hm : 0 < m) : (disjointUnion G H).weightMatrix.det = 0 := by
  refine Matrix.det_zero_of_row_eq (castAdd_ne_natAdd (⟨0, hn⟩ : Fin n) (⟨0, hm⟩ : Fin m)) ?_
  funext q
  rw [weightMatrix_apply, weightMatrix_apply,
    show Fin.castAdd m (⟨0, hn⟩ : Fin n) = ⟨0, Nat.add_pos_left hn m⟩ from rfl,
    alexanderTwoWeight_zero_left (disjointUnion G H) (Nat.add_pos_left hn m) q,
    alexanderTwoWeight_disjointUnion_natAdd_zero G H hm q]

/-- On any nontrivial disjoint union (`0 < n` and `0 < m`), the Alexander state sum vanishes. -/
@[simp] theorem stateSum_disjointUnion_eq_zero (G : GridDiagram n) (H : GridDiagram m)
    (hn : 0 < n) (hm : 0 < m) : (disjointUnion G H).stateSum = 0 := by
  rw [(disjointUnion G H).stateSum_eq_smul_T_mul_det_weightMatrix,
    det_weightMatrix_disjointUnion_eq_zero G H hn hm, mul_zero, smul_zero]

/-! ### Separation example on the `2 × 2` unknot grid -/

/-- Separation example on `GridDiagram 2` and its `4 × 4` disjoint union: the `2 × 2` unknot grid
is a knot with nonzero state sum, while `disjointUnion G G` is not a knot and has vanishing state
sum. -/
theorem exists_isKnot_stateSum_ne_zero_and_disjointUnion_stateSum_eq_zero :
    ∃ (G : GridDiagram 2), G.IsKnot ∧ G.stateSum ≠ 0 ∧
      ¬(disjointUnion G G).IsKnot ∧ (disjointUnion G G).stateSum = 0 := by
  let G : GridDiagram 2 :=
    { O := ⟨1⟩, X := ⟨Equiv.swap 0 1⟩, disjoint := fun c ↦ by fin_cases c <;> decide }
  refine ⟨G, G.isKnot_of_two, ?_, not_isKnot_disjointUnion G G (by decide) (by decide),
    stateSum_disjointUnion_eq_zero G G (by decide) (by decide)⟩
  intro hsum
  have hw00 : G.alexanderTwoWeight 0 0 = 0 := alexanderTwoWeight_zero_left G (by decide) 0
  have hw01 : G.alexanderTwoWeight 0 1 = 0 := alexanderTwoWeight_zero_left G (by decide) 1
  have hw10 : G.alexanderTwoWeight 1 0 = 0 := by
    rw [G.alexanderTwoWeight_def, TauCeti.GridState.JNumCenterAt_eq_card,
      TauCeti.GridState.JNumCenterAt_eq_card]
    decide
  have hw11 : G.alexanderTwoWeight 1 1 = -2 := by
    rw [G.alexanderTwoWeight_def, TauCeti.GridState.JNumCenterAt_eq_card,
      TauCeti.GridState.JNumCenterAt_eq_card]
    decide
  have hdet : G.weightMatrix.det = T (-2) - 1 := by
    rw [Matrix.det_fin_two]
    simp only [weightMatrix_apply, hw00, hw01, hw10, hw11, T_zero]
    ring
  rw [G.stateSum_eq_smul_T_mul_det_weightMatrix, hdet] at hsum
  let u : ℤˣ := Equiv.Perm.sign G.O.toPerm * (((2 : ℕ) : ℤ) + 1).negOnePow
  have hmul_zero : (T G.alexanderTwoShift : ℤ[T;T⁻¹]) * (T (-2) - 1) = 0 := by
    simpa only [u, inv_smul_smul, smul_zero] using congrArg (u⁻¹ • ·) hsum
  have hmul := congrArg ((T (-G.alexanderTwoShift) : ℤ[T;T⁻¹]) * ·) hmul_zero
  simp only [mul_zero, ← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul] at hmul
  have hc0 : (T (-2) - T 0 : ℤ[T;T⁻¹]).coeff 0 = 0 := by rw [T_zero, hmul]; rfl
  have hsub : (T (-2) - T 0 : ℤ[T;T⁻¹]).coeff 0 =
      (T (-2) : ℤ[T;T⁻¹]).coeff 0 - (T 0 : ℤ[T;T⁻¹]).coeff 0 := rfl
  rw [hsub, T_apply, T_apply] at hc0
  norm_num at hc0

end DisjointUnion

end GridDiagram

namespace OddComponentGridDiagram

section DisjointUnion

variable {n m : ℕ}

/-- Disjoint union of two grid diagrams with `Odd (G.componentCount + H.componentCount)` packaged
as an `OddComponentGridDiagram (n + m)`. -/
def disjointUnion (G : GridDiagram n) (H : GridDiagram m)
    (hodd : Odd (G.componentCount + H.componentCount)) : OddComponentGridDiagram (n + m) :=
  ⟨GridDiagram.disjointUnion G H, by rwa [GridDiagram.componentCount_disjointUnion]⟩

/-- Underlying grid diagram of `OddComponentGridDiagram.disjointUnion G H hodd`. -/
@[simp] theorem val_disjointUnion (G : GridDiagram n) (H : GridDiagram m)
    (hodd : Odd (G.componentCount + H.componentCount)) :
    (disjointUnion G H hodd).1 = GridDiagram.disjointUnion G H := by rfl

/-- Graded chain Euler characteristic vanishes on any nontrivial odd-component disjoint union. -/
@[simp]
theorem gradedEulerChar_disjointUnion_eq_zero (R : Type*) [Semiring R] [StrongRankCondition R]
    (G : GridDiagram n) (H : GridDiagram m) (hn : 0 < n) (hm : 0 < m)
    (hodd : Odd (G.componentCount + H.componentCount)) :
    (disjointUnion G H hodd).gradedEulerChar R = 0 := by
  rw [(disjointUnion G H hodd).gradedEulerChar_eq_stateSum R, val_disjointUnion,
    GridDiagram.stateSum_disjointUnion_eq_zero G H hn hm]

/-- Graded fully blocked homology Euler characteristic over `ZMod 2` vanishes on any nontrivial
odd-component disjoint union. -/
theorem gradedHomologyEulerChar_disjointUnion_eq_zero
    (G : GridDiagram n) (H : GridDiagram m) (hn : 0 < n) (hm : 0 < m)
    (hodd : Odd (G.componentCount + H.componentCount)) :
    (disjointUnion G H hodd).gradedHomologyEulerChar = 0 := by
  rw [(disjointUnion G H hodd).gradedHomologyEulerChar_eq_gradedEulerChar,
    gradedEulerChar_disjointUnion_eq_zero (ZMod 2) G H hn hm hodd]

end DisjointUnion

end OddComponentGridDiagram

end PaperLib.KnotTheory.Grid
