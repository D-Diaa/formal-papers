/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Algebra.BrauerAlgebra.Basic
public import PaperLib.Combinatorics.Enumerative.Brauer.HalfDiagram
public import Mathlib.Order.Sigma
public import TauCeti.Algebra.Cellular.CellModule

/-!
# Half-Diagram Factorization and Graham–Lehrer Cellular Structure of Brauer Algebras

Vertical stacking factorization of Brauer diagrams in half-diagram coordinates, group-algebra
inversion anti-involution and integral cellular bases for symmetric groups of degree `p ≤ 2`,
Graham–Lehrer cellular inflation lifting inversion-compatible cellular bases of `R[S_p]`
(`0 ≤ p ≤ k`) to `TauCeti.BrauerAlgebra R δ k` with diagram-ideal filtration identification, and
explicit cell Gram matrices and cell-form nondegeneracy criteria on `B₂(δ)`.

## Main declarations

* `PaperLib.BrauerDiagram.flip_glueHalf`, `PaperLib.BrauerDiagram.middleLoopCount_glueHalf`,
  `PaperLib.BrauerDiagram.propagatingNumber_composeDiagram_glueHalf`,
  `PaperLib.BrauerDiagram.bottomHalf_composeDiagram_glueHalf_self_of_propagatingNumber_eq`,
  `PaperLib.BrauerDiagram.composeDiagram_glueHalf_of_propagatingNumber_eq`: reflection, middle-loop
  invariance, composite propagating-number invariance, and top-cap absorption on glued halves.
* `PaperLib.MonoidAlgebra.invMapLinearEquiv`, `PaperLib.MonoidAlgebra.invOpEquiv`,
  `PaperLib.CellularBasis.permUnique`, `PaperLib.CellularBasis.permTwo`,
  `PaperLib.CellularBasis.LowStrandCell`, `PaperLib.CellularBasis.permOfLeTwo`: group-algebra
  inversion anti-involution and integral cellular bases of `R[S_p]` (`p ≤ 2`).
* `PaperLib.BrauerAlgebra.glueHalfLinearMap`, `PaperLib.BrauerAlgebra.cellularBasisOfSymm`,
  `PaperLib.BrauerAlgebra.mem_span_cellularBasisOfSymm_le_iff_mem_diagramIdeal`,
  `PaperLib.BrauerAlgebra.mem_lowerSpan_cellularBasisOfSymm_iff_mem_diagramIdeal`: Graham–Lehrer
  cellular inflation and diagram-ideal filtration identification.
* `PaperLib.BrauerHalfDiagram.zeroTwo`, `PaperLib.BrauerHalfDiagram.instUniqueZeroTwo`,
  `PaperLib.BrauerHalfDiagram.instIsEmptyTwoOne`, `PaperLib.BrauerAlgebra.cellularBasisOfLeTwo`,
  `PaperLib.BrauerAlgebra.cellularBasisTwo`,
  `PaperLib.BrauerAlgebra.forall_nondegenerate_cellForm_cellularBasisTwo_iff`,
  `PaperLib.BrauerAlgebra.forall_nondegenerate_cellForm_cellularBasisTwo_iff_isSemisimpleRing`:
  integral cellular basis for `k ≤ 2`, cell Gram matrices on `B₂(δ)`, and nondegeneracy criteria.
-/

public section

open MulOpposite Equiv

namespace PaperLib

/-! ### 1. Vertical Stacking Factorization on Glued Half-Diagrams -/

namespace BrauerDiagram

section GlueStack
open TauCeti TauCeti.BrauerDiagram PaperLib.BrauerDiagram
variable {k p : ℕ}
/-- Vertical reflection exchanges the bottom and top half-diagrams of `glueHalf B T π` and inverts
the core permutation `π`. -/
@[simp, grind =] theorem flip_glueHalf (B T : BrauerHalfDiagram k p) (π : Equiv.Perm (Fin p)) :
    (glueHalf B T π).1.flip = (glueHalf T B π⁻¹).1 :=
  Subtype.ext <| Equiv.ext fun x ↦ by
    rcases x with j | i
    · rw [flip_val_inl, glueHalf_val_inr, glueHalf_val_inl]
      by_cases hj : T.val j = j <;> simp [hj, Perm.inv_def]
    · rw [flip_val_inr, glueHalf_val_inl, glueHalf_val_inr]
      by_cases hi : B.val i = i <;> simp [hi, Perm.inv_def]

private theorem glueHalf_val_inr_eq_inr_iff (B T : BrauerHalfDiagram k p) (π : Equiv.Perm (Fin p))
    (a b : Fin k) :
    (glueHalf B T π).1.val (Sum.inr a) = Sum.inr b ↔ T.val a ≠ a ∧ T.val a = b := by
  rw [glueHalf_val_inr]; by_cases ha : T.val a = a <;> simp [ha]

/-- The middle-loop count of `A` stacked above `glueHalf B T π` depends on `(B, T, π)` only
through the top half-diagram `T`. -/
@[simp, grind =] theorem middleLoopCount_glueHalf (A : BrauerDiagram k)
    (B T : BrauerHalfDiagram k p) (π : Equiv.Perm (Fin p)) :
    middleLoopCount A (glueHalf B T π).1 = middleLoopCount A (glueHalf T T 1).1 := by
  have hadj (x y : Fin k) : MiddleAdj A (glueHalf B T π).1 x y ↔
      MiddleAdj A (glueHalf T T 1).1 x y := by
    rw [middleAdj_def, middleAdj_def, glueHalf_val_inr_eq_inr_iff, glueHalf_val_inr_eq_inr_iff]
  have hrt (x y : Fin k) : Relation.ReflTransGen (MiddleAdj A (glueHalf B T π).1) x y ↔
      Relation.ReflTransGen (MiddleAdj A (glueHalf T T 1).1) x y :=
    ⟨Relation.ReflTransGen.mono (fun _ _ h ↦ (hadj _ _).mp h) x y,
     Relation.ReflTransGen.mono (fun _ _ h ↦ (hadj _ _).mpr h) x y⟩
  have hcup (B' : BrauerHalfDiagram k p) (π' : Equiv.Perm (Fin p)) (x : Fin k) :
      (glueHalf B' T π').1.IsCup (Sum.inr x) ↔ T.val x ≠ x := by
    rw [(glueHalf B' T π').1.isCup_def, glueHalf_val_inr]; by_cases hx : T.val x = x <;> simp [hx]
  rw [middleLoopCount_def, middleLoopCount_def]
  refine congrArg Set.ncard (Set.ext fun a ↦ ?_)
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, isMiddleLoopMin_def, isMiddleLoopMin_def,
    onMiddleLoop_def, onMiddleLoop_def]
  exact and_congr
    (forall_congr' fun b ↦ imp_congr (hrt a b)
      (by rw [isMiddleVertex_def, isMiddleVertex_def, hcup, hcup]))
    (forall_congr' fun b ↦ imp_congr_left (hrt a b))

private theorem stackWalk_glueHalf_iff (A : BrauerDiagram k) (B T : BrauerHalfDiagram k p)
    (π : Equiv.Perm (Fin p)) (s t : Fin k ⊕ Fin k) (j : Fin k) :
    (Relation.ReflTransGen (fun u v ↦ stackStep A (glueHalf B T π).1 u = Sum.inr v) s t ∧
      stackStep A (glueHalf B T π).1 t = Sum.inl (Sum.inr j)) ↔
    (Relation.ReflTransGen (fun u v ↦ stackStep A (glueHalf T T 1).1 u = Sum.inr v) s t ∧
      stackStep A (glueHalf T T 1).1 t = Sum.inl (Sum.inr j)) := by
  have hstep (u v : Fin k ⊕ Fin k) : stackStep A (glueHalf B T π).1 u = Sum.inr v ↔
      stackStep A (glueHalf T T 1).1 u = Sum.inr v := by
    rcases u with a | a
    · simp [stackStep_inl]
    · rw [stackStep_inr_eq_inr_iff, stackStep_inr_eq_inr_iff]
      exact exists_congr fun b ↦ and_congr_right fun _ ↦
        (glueHalf_val_inr_eq_inr_iff B T π a b).trans (glueHalf_val_inr_eq_inr_iff T T 1 a b).symm
  refine and_congr ⟨Relation.ReflTransGen.mono (fun _ _ h ↦ (hstep _ _).mp h) s t,
    Relation.ReflTransGen.mono (fun _ _ h ↦ (hstep _ _).mpr h) s t⟩ ?_
  rcases t with a | a
  · rw [stackStep_inl, stackStep_inl]
  · rw [stackStep_inr, stackStep_inr]
    rcases (glueHalf B T π).1.val (Sum.inr a) with _ | _ <;>
      rcases (glueHalf T T 1).1.val (Sum.inr a) with _ | _ <;> simp

private theorem composeDiagram_glueHalf_val_inl_defect_eq_inr_iff (A : BrauerDiagram k)
    (B T : BrauerHalfDiagram k p) (π : Equiv.Perm (Fin p)) (r : Fin p) (j : Fin k) :
    (composeDiagram A (glueHalf B T π).1).val (Sum.inl (B.defectOrderIso r).1) = Sum.inr j ↔
      (composeDiagram A (glueHalf T T 1).1).val (Sum.inl (T.defectOrderIso (π r)).1) =
        Sum.inr j := by
  rw [composeDiagram_val_eq_iff, composeDiagram_val_eq_iff]
  have hs1 : stackStart A (glueHalf B T π).1 (Sum.inl (B.defectOrderIso r).1) =
      Sum.inr (Sum.inl (T.defectOrderIso (π r)).1) := by
    rw [stackStart_inl, glueHalf_val_inl, dite_eq_left (B.defectOrderIso r).2]; simp
  have hs2 : stackStart A (glueHalf T T 1).1 (Sum.inl (T.defectOrderIso (π r)).1) =
      Sum.inr (Sum.inl (T.defectOrderIso (π r)).1) := by
    rw [stackStart_inl, glueHalf_val_inl, dite_eq_left (T.defectOrderIso (π r)).2]; simp
  rw [hs1, hs2]; simp only [reduceCtorEq, Sum.inr.injEq, false_or]
  exact exists_congr fun s ↦ exists_congr fun t ↦ and_congr_right fun _ ↦
    stackWalk_glueHalf_iff A B T π s t j

/-- The propagating number of `composeDiagram A (glueHalf B T π)` depends on `(B, T, π)` only
through the top half-diagram `T`. -/
@[simp, grind =] theorem propagatingNumber_composeDiagram_glueHalf (A : BrauerDiagram k)
    (B T : BrauerHalfDiagram k p) (π : Equiv.Perm (Fin p)) :
    (composeDiagram A (glueHalf B T π).1).propagatingNumber =
      (composeDiagram A (glueHalf T T 1).1).propagatingNumber := by
  have hthr (r : Fin p) :
      (composeDiagram A (glueHalf B T π).1).IsThrough (Sum.inl (B.defectOrderIso r).1) ↔
        (composeDiagram A (glueHalf T T 1).1).IsThrough (Sum.inl (T.defectOrderIso (π r)).1) := by
    have hiff (D : BrauerDiagram k) (i : Fin k) :
        D.IsThrough (Sum.inl i) ↔ ∃ j : Fin k, D.val (Sum.inl i) = Sum.inr j := by
      rcases h : D.val (Sum.inl i) with _ | _ <;> simp [D.isThrough_def, h]
    rw [hiff, hiff]
    exact exists_congr fun j ↦ composeDiagram_glueHalf_val_inl_defect_eq_inr_iff A B T π r j
  have hsub (B' T' : BrauerHalfDiagram k p) (π' : Equiv.Perm (Fin p))
      (i : (composeDiagram A (glueHalf B' T' π').1).bottomThrough) : B'.val i.1 = i.1 := by
    have hi := bottomThrough_composeDiagram_subset A (glueHalf B' T' π').1 i.2
    rwa [mem_bottomThrough, ← bottomHalf_apply_eq_self_iff, bottomHalf_glueHalf] at hi
  rw [propagatingNumber_def, propagatingNumber_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun i ↦
        let r := B.defectOrderIso.symm ⟨i.1, hsub B T π i⟩
        ⟨(T.defectOrderIso (π r)).1, (mem_bottomThrough _).mpr <|
          (hthr r).mp <| by simpa [r] using (mem_bottomThrough _).mp i.2⟩
      invFun := fun j ↦
        let r := π.symm (T.defectOrderIso.symm ⟨j.1, hsub T T 1 j⟩)
        ⟨(B.defectOrderIso r).1, (mem_bottomThrough _).mpr <|
          (hthr r).mpr <| by simpa [r] using (mem_bottomThrough _).mp j.2⟩
      left_inv := fun _ ↦ Subtype.ext (by simp), right_inv := fun _ ↦ Subtype.ext (by simp) }

/-- When `composeDiagram A (glueHalf T T 1)` retains full propagating number `p`, its bottom
half-diagram in `cellularEquiv k p` equals `T`. -/
theorem bottomHalf_composeDiagram_glueHalf_self_of_propagatingNumber_eq (A : BrauerDiagram k)
    (T : BrauerHalfDiagram k p)
    (hQ : (composeDiagram A (glueHalf T T 1).1).propagatingNumber = p) :
    (cellularEquiv k p ⟨composeDiagram A (glueHalf T T 1).1, hQ⟩).1 = T := by
  set Q := composeDiagram A (glueHalf T T 1).1
  have hcard : Q.bottomThrough.card = (glueHalf T T 1).1.bottomThrough.card := by
    rw [← Q.propagatingNumber_def, hQ, ← (glueHalf T T 1).1.propagatingNumber_def,
      (glueHalf T T 1).2]
  have hbt_eq := Finset.eq_of_subset_of_card_le (bottomThrough_composeDiagram_subset A _) hcard.ge
  refine PaperLib.BrauerHalfDiagram.ext fun i ↦ ?_
  change (bottomHalf Q).val i = T.val i
  rw [← bottomHalf_glueHalf T T (1 : Equiv.Perm (Fin p))]
  by_cases hi : i ∈ Q.bottomThrough
  · rw [(bottomHalf_apply_eq_self_iff Q i).mpr ((Q.mem_bottomThrough).mp hi),
      (bottomHalf_apply_eq_self_iff (glueHalf T T 1).1 i).mpr
        (((glueHalf T T 1).1.mem_bottomThrough).mp (hbt_eq ▸ hi))]
  · have hcQ := (Q.isCap_inl_iff i).mpr (Q.mem_bottomThrough.not.mp hi)
    have hcG := ((glueHalf T T 1).1.isCap_inl_iff i).mpr
      ((glueHalf T T 1).1.mem_bottomThrough.not.mp (hbt_eq ▸ hi))
    exact Sum.inl_injective <| (inl_bottomHalf_apply_of_isCap Q hcQ).trans
      (composeDiagram_val_inl_eq_inl_of_cap_lower A _
        (inl_bottomHalf_apply_of_isCap (glueHalf T T 1).1 hcG).symm)

/-- **Vertical stacking factorization on glued half-diagrams**: when `Q := composeDiagram A
(glueHalf T T 1)` retains propagating number `p`, stacking `A` above `glueHalf B T π` preserves
the bottom half `B`, replaces `T` by the top half `T_Q` of `Q`, and multiplies `π` on the left by
the core permutation `τ_Q` of `Q`. -/
theorem composeDiagram_glueHalf_of_propagatingNumber_eq (A : BrauerDiagram k)
    (B T : BrauerHalfDiagram k p) (π : Equiv.Perm (Fin p))
    (hQ : (composeDiagram A (glueHalf T T 1).1).propagatingNumber = p) :
    composeDiagram A (glueHalf B T π).1 =
      (glueHalf B (cellularEquiv k p ⟨composeDiagram A (glueHalf T T 1).1, hQ⟩).2.1
        ((cellularEquiv k p ⟨composeDiagram A (glueHalf T T 1).1, hQ⟩).2.2 * π)).1 := by
  set Q := composeDiagram A (glueHalf T T 1).1
  set cQ := cellularEquiv k p ⟨Q, hQ⟩
  have hQ_glue : Q = (glueHalf T cQ.2.1 cQ.2.2).1 := by
    have hsymm := (cellularEquiv k p).symm_apply_apply ⟨Q, hQ⟩
    rw [cellularEquiv_symm_apply,
      bottomHalf_composeDiagram_glueHalf_self_of_propagatingNumber_eq A T hQ] at hsymm
    exact (congrArg Subtype.val hsymm).symm
  set G := (glueHalf B cQ.2.1 (cQ.2.2 * π)).1
  have hbot (i : Fin k) : (composeDiagram A (glueHalf B T π).1).val (Sum.inl i) =
      G.val (Sum.inl i) := by
    by_cases hi : B.val i = i
    · set r := B.defectOrderIso.symm ⟨i, hi⟩
      have hr : (B.defectOrderIso r).1 = i := by simp [r]
      have hG_inl : G.val (Sum.inl i) = Sum.inr (cQ.2.1.defectOrderIso (cQ.2.2 (π r))).1 := by
        rw [glueHalf_val_inl, dite_eq_left hi, Perm.mul_apply]
      have hQ_inl : Q.val (Sum.inl (T.defectOrderIso (π r)).1) =
          Sum.inr (cQ.2.1.defectOrderIso (cQ.2.2 (π r))).1 := by
        rw [hQ_glue, glueHalf_val_inl, dite_eq_left (T.defectOrderIso (π r)).2]; simp
      have hcomp := (composeDiagram_glueHalf_val_inl_defect_eq_inr_iff A B T π r _).mpr hQ_inl
      rw [hr] at hcomp; exact hcomp.trans hG_inl.symm
    · have hB_cap : (glueHalf B T π).1.val (Sum.inl i) = Sum.inl (B.val i) := by
        rw [glueHalf_val_inl, dite_eq_right hi]
      rw [composeDiagram_val_inl_eq_inl_of_cap_lower A _ hB_cap, glueHalf_val_inl, dite_eq_right hi]
  refine Subtype.ext <| Equiv.ext fun x ↦ ?_
  rcases x with i | j
  · exact hbot i
  · rcases hdest : (composeDiagram A (glueHalf B T π).1).val (Sum.inr j) with i | j'
    · have hback := (composeDiagram A (glueHalf B T π).1).apply_eq_of_apply_eq hdest
      rw [hbot i] at hback; exact (G.apply_eq_of_apply_eq hback).symm
    · have hQj : Q.val (Sum.inr j) = Sum.inr j' := by
        rw [composeDiagram_val_eq_iff, stackStart_inr] at hdest ⊢
        exact (or_congr Iff.rfl (exists_congr fun s ↦ exists_congr fun t ↦ and_congr_right fun _ ↦
          stackWalk_glueHalf_iff A B T π s t j')).mp hdest
      rw [hQ_glue, glueHalf_val_inr] at hQj
      by_cases hj : cQ.2.1.val j = j
      · rw [dite_eq_left hj] at hQj; simp at hQj
      · rw [dite_eq_right hj] at hQj; rw [glueHalf_val_inr, dite_eq_right hj, hQj]
end GlueStack
end BrauerDiagram

/-! ### 2. Group-Algebra Inversion Anti-Involution and Low-Rank Symmetric Cellular Bases -/

section MonoidAlgebraInv
open MonoidAlgebra

namespace MonoidAlgebra

section Inv
variable {R G : Type*} [CommSemiring R] [Group G]
variable (R G) in
/-- Self-inverse `R`-linear equivalence on `MonoidAlgebra R G` extending `g ↦ g⁻¹`. -/
noncomputable def invMapLinearEquiv : MonoidAlgebra R G ≃ₗ[R] MonoidAlgebra R G :=
  mapDomainLinearEquiv R R (Equiv.inv G)

/-- `invMapLinearEquiv R G` acts by `mapDomainLinearEquiv R R (Equiv.inv G)`. -/
theorem invMapLinearEquiv_def (x : MonoidAlgebra R G) :
    invMapLinearEquiv R G x = mapDomainLinearEquiv R R (Equiv.inv G) x := by rfl

/-- The `g`-coefficient of `invMapLinearEquiv R G x` equals `x.coeff g⁻¹`. -/
@[simp, grind =] theorem coeff_invMapLinearEquiv (x : MonoidAlgebra R G) (g : G) :
    (invMapLinearEquiv R G x).coeff g = x.coeff g⁻¹ := by
  rw [invMapLinearEquiv_def, coeff_mapDomainLinearEquiv, Finsupp.equivMapDomain_apply,
    Equiv.inv_symm, Equiv.inv_apply]

/-- `invMapLinearEquiv R G` sends the monomial `single g r` to `single g⁻¹ r`. -/
@[simp, grind =] theorem invMapLinearEquiv_single (g : G) (r : R) :
    invMapLinearEquiv R G (single g r) = single g⁻¹ r :=
  mapDomainLinearEquiv_single (Equiv.inv G) r g

/-- Applying `invMapLinearEquiv R G` twice recovers the original element `x`. -/
@[simp, grind =] theorem invMapLinearEquiv_apply_apply (x : MonoidAlgebra R G) :
    invMapLinearEquiv R G (invMapLinearEquiv R G x) = x :=
  MonoidAlgebra.ext <| Finsupp.ext fun _ ↦ by simp

/-- `invMapLinearEquiv R G` is its own inverse `R`-linear equivalence. -/
@[simp] theorem invMapLinearEquiv_symm : (invMapLinearEquiv R G).symm = invMapLinearEquiv R G :=
  LinearEquiv.ext fun _ ↦ (invMapLinearEquiv R G).injective <| by simp

/-- `invMapLinearEquiv R G` fixes the multiplicative identity `1`. -/
@[simp, grind =] theorem invMapLinearEquiv_one : invMapLinearEquiv R G 1 = 1 := by
  rw [MonoidAlgebra.one_def, invMapLinearEquiv_single, inv_one]

/-- `invMapLinearEquiv R G` reverses multiplication order: `(x * y)ⁱⁿᵛ = yⁱⁿᵛ * xⁱⁿᵛ`. -/
@[simp, grind =] theorem invMapLinearEquiv_mul (x y : MonoidAlgebra R G) :
    invMapLinearEquiv R G (x * y) = invMapLinearEquiv R G y * invMapLinearEquiv R G x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx₁ hx₂ => rw [add_mul, map_add, map_add, mul_add, hx₁, hx₂]
  | single g₁ r₁ =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hy₁ hy₂ => rw [mul_add, map_add, map_add, add_mul, hy₁, hy₂]
    | single g₂ r₂ =>
      simp only [single_mul_single, invMapLinearEquiv_single, mul_inv_rev]; congr 1; ring

variable (R G) in
/-- **Group-algebra inversion anti-involution** `MonoidAlgebra R G ≃ₐ[R] (MonoidAlgebra R G)ᵐᵒᵖ`
sending `single g r` to `op (single g⁻¹ r)`. -/
noncomputable def invOpEquiv : MonoidAlgebra R G ≃ₐ[R] (MonoidAlgebra R G)ᵐᵒᵖ :=
  AlgEquiv.ofLinearEquiv ((invMapLinearEquiv R G).trans (MulOpposite.opLinearEquiv R))
    (op_injective.eq_iff.mpr <| by simp) (fun _ _ ↦ unop_injective <| by simp)

/-- Underlying action of `invOpEquiv R G`: `unop (invOpEquiv R G x) = invMapLinearEquiv R G x`. -/
@[simp, grind =] theorem unop_invOpEquiv_apply (x : MonoidAlgebra R G) :
    unop (invOpEquiv R G x) = invMapLinearEquiv R G x := by rfl

/-- `unop (invOpEquiv R G (single g r))` equals `single g⁻¹ r`. -/
@[grind =] theorem unop_invOpEquiv_single (g : G) (r : R) :
    unop (invOpEquiv R G (single g r)) = single g⁻¹ r := invMapLinearEquiv_single g r

/-- `(invOpEquiv R G).symm (op x)` equals `invMapLinearEquiv R G x`. -/
@[simp, grind =] theorem invOpEquiv_symm_op (x : MonoidAlgebra R G) :
    (invOpEquiv R G).symm (op x) = invMapLinearEquiv R G x := by
  change (invMapLinearEquiv R G).symm x = invMapLinearEquiv R G x; rw [invMapLinearEquiv_symm]
end Inv
end MonoidAlgebra
end MonoidAlgebraInv

namespace CellularBasis

section LowRankPerm
open TauCeti TauCeti.CellularBasis
variable (R : Type*) [CommRing R]
/-- Single-cell integral inversion-compatible Graham–Lehrer cellular basis of
`MonoidAlgebra R (Equiv.Perm (Fin p))` for `p ≤ 1`, with basis vector `1`. -/
noncomputable def permUnique {p : ℕ} (hp : p ≤ 1) :
    CellularBasis R (MonoidAlgebra R (Equiv.Perm (Fin p))) (fun _ : Unit ↦ Unit) where
  basis := (MonoidAlgebra.basis (Equiv.Perm (Fin p)) R).reindex
    { toFun := fun _ ↦ ⟨(), (), ()⟩, invFun := fun _ ↦ 1
      left_inv := fun g ↦ by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with rfl | rfl <;> exact Subsingleton.elim 1 g
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  antiInvolution := MonoidAlgebra.invOpEquiv R (Equiv.Perm (Fin p))
  unop_antiInvolution_basis _ _ _ := by simp [Module.Basis.reindex_apply, ← MonoidAlgebra.one_def]
  exists_mul_basis a _ _ := ⟨fun _ ↦ a.coeff 1, fun _ ↦ by
    have hsub : Subsingleton (Equiv.Perm (Fin p)) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with rfl | rfl <;> infer_instance
    have ha : a = a.coeff 1 • (1 : MonoidAlgebra R (Equiv.Perm (Fin p))) :=
      MonoidAlgebra.ext <| Finsupp.ext fun g ↦ by
        rw [hsub.elim g 1, MonoidAlgebra.coeff_smul, MonoidAlgebra.one_def,
          MonoidAlgebra.coeff_single]; simp
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      Module.Basis.coe_reindex, Function.comp_apply, Equiv.coe_fn_symm_mk,
      MonoidAlgebra.basis_apply, ← MonoidAlgebra.one_def, mul_one]
    rw [← ha, sub_self]; exact Submodule.zero_mem _⟩

/-- For `p ≤ 1`, the unique cellular basis vector of `permUnique R hp` is `1`. -/
@[simp, grind =] theorem permUnique_basis {p : ℕ} (hp : p ≤ 1) (u v : Unit) :
    (permUnique R hp).basis ⟨(), u, v⟩ = 1 := by
  rw [permUnique]; simp [Module.Basis.reindex_apply, ← MonoidAlgebra.one_def]

/-- The anti-involution of `permUnique R hp` is
`MonoidAlgebra.invOpEquiv R (Equiv.Perm (Fin p))`. -/
@[simp, grind =] theorem antiInvolution_permUnique {p : ℕ} (hp : p ≤ 1) :
    (permUnique R hp).antiInvolution = MonoidAlgebra.invOpEquiv R (Equiv.Perm (Fin p)) := by rfl

private theorem eq_one_or_eq_swap_fin_two (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have h : σ ∈ ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 2))) :=
    (by decide : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1}) ▸
      Finset.mem_univ σ
  simpa using h

/-- Unconditional two-cell integral inversion-compatible Graham–Lehrer cellular basis of
`MonoidAlgebra R (Equiv.Perm (Fin 2))` over `Fin 2` (`0 < 1`), with `C₀ = 1 + swap 0 1` and
`C₁ = 1`. -/
noncomputable def permTwo :
    CellularBasis R (MonoidAlgebra R (Equiv.Perm (Fin 2))) (fun _ : Fin 2 ↦ Unit) :=
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 :=
    Ne.symm (Equiv.swap_eq_one_iff.not.mpr Fin.zero_ne_one)
  let eFun : MonoidAlgebra R (Equiv.Perm (Fin 2)) ≃ₗ[R] ((Σ _ : Fin 2, Unit × Unit) → R) :=
    LinearEquiv.ofLinearMap
      { toFun := fun x i ↦
          if i.1 = 0 then x.coeff (Equiv.swap 0 1) else x.coeff 1 - x.coeff (Equiv.swap 0 1)
        map_add' := fun _ _ ↦ funext fun i ↦ by
          by_cases hi : i.1 = 0 <;> simp [hi, sub_add_sub_comm]
        map_smul' := fun _ _ ↦ funext fun i ↦ by by_cases hi : i.1 = 0 <;> simp [hi, mul_sub] }
      { toFun := fun f ↦ f ⟨0, (), ()⟩ • (1 + MonoidAlgebra.single (Equiv.swap (0 : Fin 2) 1) 1) +
          f ⟨1, (), ()⟩ • (1 : MonoidAlgebra R (Equiv.Perm (Fin 2)))
        map_add' := fun _ _ ↦ by simp only [Pi.add_apply]; module
        map_smul' := fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; module }
      (LinearMap.ext fun f ↦ funext fun ⟨i, _, _⟩ ↦ by
        fin_cases i <;> simp [MonoidAlgebra.one_def, hne, hne.symm])
      (LinearMap.ext fun x ↦ MonoidAlgebra.ext <| Finsupp.ext fun σ ↦ by
        rcases eq_one_or_eq_swap_fin_two σ with rfl | rfl <;>
          simp [MonoidAlgebra.one_def, hne, hne.symm])
  { basis := Module.Basis.ofEquivFun eFun
    antiInvolution := MonoidAlgebra.invOpEquiv R (Equiv.Perm (Fin 2))
    unop_antiInvolution_basis := fun μ _ _ ↦ by fin_cases μ <;> simp [eFun, LinearEquiv.ofLinearMap]
    exists_mul_basis := fun a μ _ ↦ by
      have hb0 (u v : Unit) : Module.Basis.ofEquivFun eFun ⟨0, u, v⟩ =
          1 + MonoidAlgebra.single (Equiv.swap 0 1) 1 := by simp [eFun, LinearEquiv.ofLinearMap]
      have hb1 (u v : Unit) : Module.Basis.ofEquivFun eFun ⟨1, u, v⟩ = 1 := by
        simp [eFun, LinearEquiv.ofLinearMap]
      set s : MonoidAlgebra R (Equiv.Perm (Fin 2)) := MonoidAlgebra.single (Equiv.swap 0 1) 1
      set c1 := a.coeff 1; set cs := a.coeff (Equiv.swap 0 1)
      have ha : a = c1 • 1 + cs • s := MonoidAlgebra.ext <| Finsupp.ext fun σ ↦ by
        rcases eq_one_or_eq_swap_fin_two σ with rfl | rfl <;>
          simp [s, c1, cs, MonoidAlgebra.one_def, hne, hne.symm]
      fin_cases μ
      · have hmul : a * (1 + s) = (c1 + cs) • (1 + s) := by
          have hss : s * s = 1 := by
            rw [MonoidAlgebra.single_mul_single, Equiv.swap_mul_self, mul_one,
              MonoidAlgebra.one_def]
          rw [ha]; simp only [add_mul, mul_add, smul_mul_assoc, one_mul, mul_one, hss]; module
        refine ⟨fun _ ↦ c1 + cs, fun _ ↦ ?_⟩
        simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Fin.zero_eta,
          hb0, hmul, sub_self, Submodule.zero_mem]
      · have hmul : a * 1 - (c1 - cs) • 1 = cs • (1 + s) := by rw [mul_one, ha]; module
        refine ⟨fun _ ↦ c1 - cs, fun _ ↦ ?_⟩
        simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Fin.mk_one,
          hb1, hmul, ← hb0 () ()]
        exact Submodule.smul_mem _ _
          (Submodule.subset_span ⟨⟨(0 : Fin 2), (), ()⟩, Fin.zero_lt_one, rfl⟩) }

/-- On cell `0`, the cellular basis vector of `permTwo R` is
`1 + MonoidAlgebra.single (Equiv.swap 0 1) 1`. -/
@[simp, grind =] theorem permTwo_basis_zero (u v : Unit) :
    (permTwo R).basis ⟨0, u, v⟩ = 1 + MonoidAlgebra.single (Equiv.swap 0 1) 1 := by
  simp [permTwo, LinearEquiv.ofLinearMap]

/-- On cell `1`, the cellular basis vector of `permTwo R` is `1`. -/
@[simp, grind =] theorem permTwo_basis_one (u v : Unit) : (permTwo R).basis ⟨1, u, v⟩ = 1 := by
  simp [permTwo, LinearEquiv.ofLinearMap]

/-- The anti-involution of `permTwo R` is `MonoidAlgebra.invOpEquiv R (Equiv.Perm (Fin 2))`. -/
@[simp, grind =] theorem antiInvolution_permTwo :
    (permTwo R).antiInvolution = MonoidAlgebra.invOpEquiv R (Equiv.Perm (Fin 2)) := by rfl

/-- Cell index poset for low-rank symmetric group algebras: `Unit` for `p ≤ 1` and `Fin 2` for
`2 ≤ p`. -/
@[expose] def LowStrandCell : ℕ → Type | 0 => Unit | 1 => Unit | _ + 2 => Fin 2

/-- Linear order on `LowStrandCell p` (`Unit` for `p ≤ 1`, `0 < 1` in `Fin 2` for `2 ≤ p`). -/
instance instLinearOrderLowStrandCell : ∀ p : ℕ, LinearOrder (LowStrandCell p)
  | 0 => inferInstanceAs (LinearOrder Unit) | 1 => inferInstanceAs (LinearOrder Unit)
  | _ + 2 => inferInstanceAs (LinearOrder (Fin 2))

/-- `Fintype` instance on `LowStrandCell p`. -/
instance instFintypeLowStrandCell : ∀ p : ℕ, Fintype (LowStrandCell p)
  | 0 => inferInstanceAs (Fintype Unit) | 1 => inferInstanceAs (Fintype Unit)
  | _ + 2 => inferInstanceAs (Fintype (Fin 2))

/-- Family of unconditional integral inversion-compatible cellular bases of
`MonoidAlgebra R (Equiv.Perm (Fin p))` for `p ≤ 2`. -/
@[expose] noncomputable def permOfLeTwo : ∀ {p : ℕ}, p ≤ 2 →
    CellularBasis R (MonoidAlgebra R (Equiv.Perm (Fin p))) (fun _ : LowStrandCell p ↦ Unit)
  | 0, _ => permUnique R (Nat.zero_le 1) | 1, _ => permUnique R le_rfl | 2, _ => permTwo R

/-- For every `p ≤ 2`, `(permOfLeTwo R hp).antiInvolution` is
`MonoidAlgebra.invOpEquiv R (Equiv.Perm (Fin p))`. -/
@[simp, grind =] theorem antiInvolution_permOfLeTwo : ∀ {p : ℕ} (hp : p ≤ 2),
    (permOfLeTwo R hp).antiInvolution = MonoidAlgebra.invOpEquiv R (Equiv.Perm (Fin p))
  | 0, _ => antiInvolution_permUnique R (Nat.zero_le 1)
  | 1, _ => antiInvolution_permUnique R le_rfl
  | 2, _ => antiInvolution_permTwo R
end LowRankPerm
end CellularBasis

/-! ### 3. Graham–Lehrer Cellular Inflation and Diagram-Ideal Filtration -/

namespace BrauerAlgebra

open TauCeti TauCeti.BrauerDiagram TauCeti.BrauerAlgebra TauCeti.CellularBasis
open PaperLib.BrauerDiagram PaperLib.MonoidAlgebra PaperLib.CellularBasis
section GlueHalfLinear
variable {R : Type*} [CommSemiring R]
variable (R) in
/-- `R`-linear gluing map `MonoidAlgebra R (Equiv.Perm (Fin p)) →ₗ[R] BrauerAlgebra R δ k` sending
each core permutation `π` to `of (glueHalf B T π).1`. -/
noncomputable def glueHalfLinearMap (δ : R) {k p : ℕ} (B T : BrauerHalfDiagram k p) :
    MonoidAlgebra R (Equiv.Perm (Fin p)) →ₗ[R] BrauerAlgebra R δ k :=
  (MonoidAlgebra.basis (Equiv.Perm (Fin p)) R).constr R fun π ↦ of (glueHalf B T π).1

/-- `glueHalfLinearMap R δ B T` sends `MonoidAlgebra.single π r` to
`r • of (glueHalf B T π).1`. -/
@[simp, grind =] theorem glueHalfLinearMap_single (δ : R) {k p : ℕ} (B T : BrauerHalfDiagram k p)
    (π : Equiv.Perm (Fin p)) (r : R) :
    glueHalfLinearMap R δ B T (MonoidAlgebra.single π r) = r • of (glueHalf B T π).1 := by
  have h1 : MonoidAlgebra.single π r = r • MonoidAlgebra.single π (1 : R) := by
    simp [MonoidAlgebra.smul_single]
  rw [h1, map_smul, glueHalfLinearMap, ← MonoidAlgebra.basis_apply, Module.Basis.constr_basis]

/-- Explicit expansion of `glueHalfLinearMap R δ B T x` over `π : Equiv.Perm (Fin p)`. -/
theorem glueHalfLinearMap_def (δ : R) {k p : ℕ} (B T : BrauerHalfDiagram k p)
    (x : MonoidAlgebra R (Equiv.Perm (Fin p))) :
    glueHalfLinearMap R δ B T x = ∑ π : Equiv.Perm (Fin p), x.coeff π • of (glueHalf B T π).1 := by
  rw [glueHalfLinearMap, Module.Basis.constr_apply_fintype]; rfl

/-- Diagram reflection intertwines `glueHalfLinearMap R δ B T` with `glueHalfLinearMap R δ T B`
composed with group-algebra inversion. -/
@[simp, grind =] theorem flipLinearEquiv_glueHalfLinearMap (δ : R) {k p : ℕ}
    (B T : BrauerHalfDiagram k p) (x : MonoidAlgebra R (Equiv.Perm (Fin p))) :
    flipLinearEquiv R δ k (glueHalfLinearMap R δ B T x) =
      glueHalfLinearMap R δ T B (MonoidAlgebra.invMapLinearEquiv R (Equiv.Perm (Fin p)) x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, ← map_add, ← map_add]
  | single _ _ => simp

/-- Left multiplication by `of A` on `glueHalfLinearMap R δ B T x` when
`composeDiagram A (glueHalf T T 1)` retains full propagating number `p`. -/
theorem of_mul_glueHalfLinearMap_of_propagatingNumber_eq (δ : R) {k p : ℕ} (A : BrauerDiagram k)
    (B T : BrauerHalfDiagram k p) (x : MonoidAlgebra R (Equiv.Perm (Fin p)))
    (hQ : (composeDiagram A (glueHalf T T 1).1).propagatingNumber = p) :
    (of A : BrauerAlgebra R δ k) * glueHalfLinearMap R δ B T x =
      glueHalfLinearMap R δ B (cellularEquiv k p ⟨composeDiagram A (glueHalf T T 1).1, hQ⟩).2.1
        (MonoidAlgebra.single (cellularEquiv k p ⟨composeDiagram A (glueHalf T T 1).1, hQ⟩).2.2
          (δ ^ middleLoopCount A (glueHalf T T 1).1) * x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => rw [map_add, mul_add, mul_add, map_add, hx, hy]
  | single π r =>
    simp only [glueHalfLinearMap_single, mul_smul_comm, of_mul_of, middleLoopCount_glueHalf,
      composeDiagram_glueHalf_of_propagatingNumber_eq A B T π hQ,
      MonoidAlgebra.single_mul_single, smul_smul, mul_comm]

/-- The `D`-coefficient of `glueHalfLinearMap R δ B T x` vanishes whenever
`D.propagatingNumber ≠ p`. -/
theorem coeff_glueHalfLinearMap_eq_zero_of_propagatingNumber_ne (δ : R) {k p : ℕ}
    (B T : BrauerHalfDiagram k p) (x : MonoidAlgebra R (Equiv.Perm (Fin p)))
    {D : BrauerDiagram k} (hD : D.propagatingNumber ≠ p) :
    (glueHalfLinearMap R δ B T x).coeff D = 0 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp [hx, hy]
  | single π _ =>
    have hne : (glueHalf B T π).1 ≠ D := fun h ↦ hD (h ▸ (glueHalf B T π).2)
    simp [glueHalfLinearMap_single, hne.symm]

/-- Coefficient of `glueHalfLinearMap R δ B T x` at `(glueHalf B' T' π').1`: `x.coeff π'` when
`(B', T') = (B, T)`, and `0` otherwise. -/
@[simp, grind =] theorem coeff_glueHalfLinearMap_glueHalf (δ : R) {k p : ℕ}
    (B T B' T' : BrauerHalfDiagram k p) (π' : Equiv.Perm (Fin p))
    (x : MonoidAlgebra R (Equiv.Perm (Fin p))) :
    (glueHalfLinearMap R δ B T x).coeff (glueHalf B' T' π').1 =
      if B' = B ∧ T' = T then x.coeff π' else 0 := by
  classical
  have hinj (π : Equiv.Perm (Fin p)) :
      (glueHalf B T π).1 = (glueHalf B' T' π').1 ↔ B = B' ∧ T = T' ∧ π = π' := by
    refine ⟨fun h ↦ ?_, fun ⟨hB, hT, hπ⟩ ↦ by subst hB hT hπ; rfl⟩
    have heq := congrArg (cellularEquiv k p) (Subtype.ext h)
    rw [← cellularEquiv_symm_apply (B, T, π), ← cellularEquiv_symm_apply (B', T', π'),
      Equiv.apply_symm_apply, Equiv.apply_symm_apply] at heq
    exact ⟨(Prod.mk.inj heq).1, (Prod.mk.inj (Prod.mk.inj heq).2).1,
      (Prod.mk.inj (Prod.mk.inj heq).2).2⟩
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy =>
    simp only [map_add, coeff_add, Finsupp.add_apply, hx, hy, MonoidAlgebra.coeff_add]
    split_ifs <;> simp
  | single π r =>
    by_cases hBT : B' = B ∧ T' = T
    · rcases hBT with ⟨rfl, rfl⟩
      simp [glueHalfLinearMap_single, Finsupp.single_apply, hinj, eq_comm]
    · have hne (π₀ : Equiv.Perm (Fin p)) : (glueHalf B' T' π').1 ≠ (glueHalf B T π₀).1 :=
        fun h ↦ hBT ⟨((hinj π₀).mp h.symm).1.symm, ((hinj π₀).mp h.symm).2.1.symm⟩
      simp [glueHalfLinearMap_single, hBT, hne]
end GlueHalfLinear

section CellularInflation
variable {R : Type*} [CommRing R]
private abbrev InflCell (k : ℕ) (Λ : Fin (k + 1) → Type*) (M : ∀ p, Λ p → Type*)
    (μ : Σₗ p : Fin (k + 1), Λ p) :=
  BrauerHalfDiagram k (ofLex μ).1 × M (ofLex μ).1 (ofLex μ).2

private abbrev InflIdx (k : ℕ) (Λ : Fin (k + 1) → Type*) (M : ∀ p, Λ p → Type*) :=
  Σ μ : (Σₗ p : Fin (k + 1), Λ p), InflCell k Λ M μ × InflCell k Λ M μ

private theorem coeff_sum_finset {δ : R} {k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → BrauerAlgebra R δ k) (D : BrauerDiagram k) :
    (∑ i ∈ s, f i).coeff D = ∑ i ∈ s, (f i).coeff D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

private theorem sliceLinearEquiv_leftInv (δ : R) (k : ℕ) (x : BrauerAlgebra R δ k) :
    (∑ p : Fin (k + 1), ∑ BT : BrauerHalfDiagram k p × BrauerHalfDiagram k p,
      glueHalfLinearMap R δ BT.1 BT.2 (MonoidAlgebra.ofCoeff
        ((Finsupp.linearEquivFunOnFinite R R (Equiv.Perm (Fin p))).symm
          fun π ↦ x.coeff (glueHalf BT.1 BT.2 π).1))) = x :=
  ext <| Finsupp.ext fun D ↦ by
    classical
    let pD : Fin (k + 1) := ⟨D.propagatingNumber, Nat.lt_succ_of_le D.propagatingNumber_le⟩
    set cD := cellularEquiv k pD ⟨D, rfl⟩
    have hD : D = (glueHalf cD.1 cD.2.1 cD.2.2).1 :=
      (congrArg Subtype.val ((cellularEquiv k pD).symm_apply_apply ⟨D, rfl⟩)).symm
    simp only [coeff_sum_finset]
    rw [Finset.sum_eq_single pD]
    · rw [hD, Finset.sum_eq_single (cD.1, cD.2.1)]
      · simp [Finsupp.linearEquivFunOnFinite]
      · rintro ⟨B, T⟩ _ hne
        rw [coeff_glueHalfLinearMap_glueHalf, ite_eq_right_iff]
        rintro ⟨rfl, rfl⟩; exact False.elim (hne rfl)
      · simp
    · intro p _ hp
      exact Finset.sum_eq_zero fun BT _ ↦ coeff_glueHalfLinearMap_eq_zero_of_propagatingNumber_ne
        δ BT.1 BT.2 _ (Fin.val_ne_of_ne hp).symm
    · simp

private theorem sliceLinearEquiv_rightInv (δ : R) (k : ℕ)
    (f : ∀ p : Fin (k + 1), BrauerHalfDiagram k p × BrauerHalfDiagram k p →
      MonoidAlgebra R (Equiv.Perm (Fin p))) :
    (fun (p : Fin (k + 1)) (BT : BrauerHalfDiagram k p × BrauerHalfDiagram k p) ↦
      MonoidAlgebra.ofCoeff
        ((Finsupp.linearEquivFunOnFinite R R (Equiv.Perm (Fin p))).symm fun π ↦
          (∑ q : Fin (k + 1), ∑ BT' : BrauerHalfDiagram k q × BrauerHalfDiagram k q,
            glueHalfLinearMap R δ BT'.1 BT'.2 (f q BT')).coeff (glueHalf BT.1 BT.2 π).1)) = f :=
  funext fun p ↦ funext fun ⟨B, T⟩ ↦ MonoidAlgebra.ext <| Finsupp.ext fun π ↦ by
    classical
    change (∑ q : Fin (k + 1), ∑ BT' : BrauerHalfDiagram k q × BrauerHalfDiagram k q,
      glueHalfLinearMap R δ BT'.1 BT'.2 (f q BT')).coeff (glueHalf B T π).1 = (f p (B, T)).coeff π
    simp only [coeff_sum_finset]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single (B, T)]
      · simp
      · rintro ⟨B', T'⟩ _ hne
        rw [coeff_glueHalfLinearMap_glueHalf, ite_eq_right_iff]
        rintro ⟨rfl, rfl⟩; exact False.elim (hne rfl)
      · simp
    · intro q _ hq
      exact Finset.sum_eq_zero fun BT' _ ↦ coeff_glueHalfLinearMap_eq_zero_of_propagatingNumber_ne
        δ BT'.1 BT'.2 _ ((glueHalf B T π).2.trans_ne (Fin.val_ne_of_ne hq.symm))
    · simp

private theorem inflatedPiBasis_apply (δ : R) {k : ℕ} {Λ : Fin (k + 1) → Type*}
    {M : ∀ p, Λ p → Type*}
    (bSymm : ∀ p : Fin (k + 1),
      Module.Basis (Σ l : Λ p, M p l × M p l) R (MonoidAlgebra R (Equiv.Perm (Fin p))))
    (eSlice : (∀ p : Fin (k + 1), BrauerHalfDiagram k p × BrauerHalfDiagram k p →
      MonoidAlgebra R (Equiv.Perm (Fin p))) ≃ₗ[R] BrauerAlgebra R δ k)
    (heSlice : ∀ f, eSlice f = ∑ p : Fin (k + 1),
      ∑ BT : BrauerHalfDiagram k p × BrauerHalfDiagram k p,
        glueHalfLinearMap R δ BT.1 BT.2 (f p BT))
    (eIdx : (Σ p : Fin (k + 1),
      (Σ _ : BrauerHalfDiagram k p × BrauerHalfDiagram k p, Σ l : Λ p, M p l × M p l)) ≃
      InflIdx k Λ M)
    (heIdx : ∀ (μ : Σₗ p : Fin (k + 1), Λ p) (Tu Bv : InflCell k Λ M μ),
      eIdx.symm ⟨μ, Tu, Bv⟩ = ⟨(ofLex μ).1, ⟨(Bv.1, Tu.1), ⟨(ofLex μ).2, Tu.2, Bv.2⟩⟩⟩)
    (μ : Σₗ p : Fin (k + 1), Λ p) (Tu Bv : InflCell k Λ M μ) :
    (((Pi.basis fun p : Fin (k + 1) ↦
      Pi.basis (Ms := fun _ : BrauerHalfDiagram k p × BrauerHalfDiagram k p ↦
        MonoidAlgebra R (Equiv.Perm (Fin p))) fun _ ↦ bSymm p).map eSlice).reindex eIdx)
      ⟨μ, Tu, Bv⟩ =
      glueHalfLinearMap R δ Bv.1 Tu.1 (bSymm (ofLex μ).1 ⟨(ofLex μ).2, Tu.2, Bv.2⟩) := by
  classical
  rw [Module.Basis.reindex_apply, heIdx μ Tu Bv, Module.Basis.map_apply, heSlice,
    Finset.sum_eq_single (ofLex μ).1]
  · rw [Finset.sum_eq_single (Bv.1, Tu.1)]
    · simp [Pi.basis_apply]
    · intro _ _ hne; simp [Pi.basis_apply, hne]
    · simp
  · intro _ _ hp; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Pi.basis_apply, hp]
  · simp

private def mkInflIdx {k : ℕ} {Λ : Fin (k + 1) → Type*} {M : ∀ p, Λ p → Type*}
    (p : Fin (k + 1)) (lam : Λ p) (T B : BrauerHalfDiagram k p) (u v : M p lam) :
    InflIdx k Λ M :=
  (Equiv.sigmaCongrLeft
    (β := fun μ : Σₗ q : Fin (k + 1), Λ q ↦ InflCell k Λ M μ × InflCell k Λ M μ) ofLex).symm
    ⟨⟨p, lam⟩, (T, u), (B, v)⟩

private theorem of_mem_span_inflatedBasis_of_propagatingNumber_eq (δ : R) {k : ℕ}
    {Λ : Fin (k + 1) → Type*} [∀ p, Preorder (Λ p)] {M : ∀ p, Λ p → Type*} [∀ p μ, Fintype (M p μ)]
    (c : ∀ p : Fin (k + 1), CellularBasis R (MonoidAlgebra R (Equiv.Perm (Fin p))) (M p))
    {b : Module.Basis (InflIdx k Λ M) R (BrauerAlgebra R δ k)}
    (hb : ∀ (μ : Σₗ p : Fin (k + 1), Λ p) (Tu Bv : InflCell k Λ M μ),
      b ⟨μ, Tu, Bv⟩ =
        glueHalfLinearMap R δ Bv.1 Tu.1 ((c (ofLex μ).1).basis ⟨(ofLex μ).2, Tu.2, Bv.2⟩))
    (D : BrauerDiagram k) (p' : Fin (k + 1)) (hp' : D.propagatingNumber = p')
    {S : Set (InflIdx k Λ M)}
    (hS : ∀ (μ : Σₗ q : Fin (k + 1), Λ q), (ofLex μ).1 = p' →
      ∀ s t : InflCell k Λ M μ, ⟨μ, s, t⟩ ∈ S) :
    (of D : BrauerAlgebra R δ k) ∈ Submodule.span R (b '' S) := by
  set cD := cellularEquiv k p' ⟨D, hp'⟩
  have hD : D = (glueHalf cD.1 cD.2.1 cD.2.2).1 :=
    (congrArg Subtype.val ((cellularEquiv k p').symm_apply_apply ⟨D, hp'⟩)).symm
  have hsingle : (of D : BrauerAlgebra R δ k) =
      glueHalfLinearMap R δ cD.1 cD.2.1 (MonoidAlgebra.single cD.2.2 1) := by
    rw [glueHalfLinearMap_single, one_smul, ← hD]
  rw [hsingle, ← (c p').basis.linearCombination_repr (MonoidAlgebra.single cD.2.2 1),
    Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun ⟨lam', u', v'⟩ _ ↦ ?_
  let idx' := mkInflIdx (M := M) p' lam' cD.2.1 cD.1 u' v'
  have hidx' : b idx' = glueHalfLinearMap R δ cD.1 cD.2.1 ((c p').basis ⟨lam', u', v'⟩) :=
    hb idx'.1 idx'.2.1 idx'.2.2
  rw [map_smul, ← hidx']
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx', hS idx'.1 rfl idx'.2.1 idx'.2.2, rfl⟩)

private theorem exists_mul_inflatedBasis (δ : R) {k : ℕ}
    {Λ : Fin (k + 1) → Type*} [∀ p, Preorder (Λ p)] {M : ∀ p, Λ p → Type*} [∀ p μ, Fintype (M p μ)]
    (c : ∀ p : Fin (k + 1), CellularBasis R (MonoidAlgebra R (Equiv.Perm (Fin p))) (M p))
    {b : Module.Basis (InflIdx k Λ M) R (BrauerAlgebra R δ k)}
    (hb : ∀ (μ : Σₗ p : Fin (k + 1), Λ p) (Tu Bv : InflCell k Λ M μ),
      b ⟨μ, Tu, Bv⟩ =
        glueHalfLinearMap R δ Bv.1 Tu.1 ((c (ofLex μ).1).basis ⟨(ofLex μ).2, Tu.2, Bv.2⟩))
    (a : BrauerAlgebra R δ k) (μ : Σₗ p : Fin (k + 1), Λ p) (Tu : InflCell k Λ M μ) :
    ∃ r : InflCell k Λ M μ → R, ∀ Bv : InflCell k Λ M μ,
      a * b ⟨μ, Tu, Bv⟩ - ∑ Tu', r Tu' • b ⟨μ, Tu', Bv⟩ ∈
        Submodule.span R (b '' {i | i.1 < μ}) := by
  classical
  have hof (A : BrauerDiagram k) : ∃ r : InflCell k Λ M μ → R, ∀ Bv : InflCell k Λ M μ,
      (of A : BrauerAlgebra R δ k) * b ⟨μ, Tu, Bv⟩ - ∑ Tu', r Tu' • b ⟨μ, Tu', Bv⟩ ∈
        Submodule.span R (b '' {i | i.1 < μ}) := by
    set Q := composeDiagram A (glueHalf Tu.1 Tu.1 1).1
    have hQ_le : Q.propagatingNumber ≤ (ofLex μ).1 :=
      (propagatingNumber_composeDiagram_le_right A _).trans_eq (glueHalf Tu.1 Tu.1 1).2
    rcases hQ_le.lt_or_eq with hlt | hQ
    · refine ⟨0, fun Bv ↦ ?_⟩
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero, hb μ Tu Bv]
      have hmem (x : MonoidAlgebra R (Equiv.Perm (Fin (ofLex μ).1))) :
          (of A : BrauerAlgebra R δ k) * glueHalfLinearMap R δ Bv.1 Tu.1 x ∈
            Submodule.span R (b '' {i | i.1 < μ}) := by
        induction x using MonoidAlgebra.induction_linear with
        | zero => simp
        | add _ _ hx hy => rw [map_add, mul_add]; exact Submodule.add_mem _ hx hy
        | single π _ =>
          rw [glueHalfLinearMap_single, mul_smul_comm, of_mul_of]
          set E := composeDiagram A (glueHalf Bv.1 Tu.1 π).1
          have hE : E.propagatingNumber < (ofLex μ).1 := by
            rw [propagatingNumber_composeDiagram_glueHalf A Bv.1 Tu.1 π]; exact hlt
          let p' : Fin (k + 1) := ⟨E.propagatingNumber, by omega⟩
          refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
          refine of_mem_span_inflatedBasis_of_propagatingNumber_eq δ c hb E p' rfl fun ν hν _ _ ↦ ?_
          exact Sigma.Lex.lt_def.mpr <| Or.inl (hν ▸ show p' < (ofLex μ).1 from hE)
      exact hmem _
    · set cQ := cellularEquiv k (ofLex μ).1 ⟨Q, hQ⟩
      set aSymm := MonoidAlgebra.single cQ.2.2 (δ ^ middleLoopCount A (glueHalf Tu.1 Tu.1 1).1)
      obtain ⟨rSymm, hrSymm⟩ := (c (ofLex μ).1).exists_mul_basis aSymm (ofLex μ).2 Tu.2
      refine ⟨fun Tu' ↦ if Tu'.1 = cQ.2.1 then rSymm Tu'.2 else 0, fun Bv ↦ ?_⟩
      rw [hb μ Tu Bv, of_mul_glueHalfLinearMap_of_propagatingNumber_eq δ A Bv.1 Tu.1 _ hQ]
      have hsum : ∑ Tu' : InflCell k Λ M μ,
          (if Tu'.1 = cQ.2.1 then rSymm Tu'.2 else 0) • b ⟨μ, Tu', Bv⟩ =
          glueHalfLinearMap R δ Bv.1 cQ.2.1
            (∑ u', rSymm u' • (c (ofLex μ).1).basis ⟨(ofLex μ).2, u', Bv.2⟩) := by
        rw [Fintype.sum_prod_type, map_sum]
        have hite (T' : BrauerHalfDiagram k (ofLex μ).1) :
            ∑ u', (if T' = cQ.2.1 then rSymm u' else 0) • b ⟨μ, (T', u'), Bv⟩ =
              if T' = cQ.2.1 then ∑ u', rSymm u' • b ⟨μ, (cQ.2.1, u'), Bv⟩ else 0 := by
          by_cases hT' : T' = cQ.2.1
          · subst hT'; simp
          · simp [hT']
        simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact Finset.sum_congr rfl fun u' _ ↦ by rw [hb μ (cQ.2.1, u') Bv, map_smul]
      change glueHalfLinearMap R δ Bv.1 cQ.2.1
          (aSymm * (c (ofLex μ).1).basis ⟨(ofLex μ).2, Tu.2, Bv.2⟩) -
        ∑ Tu', (if Tu'.1 = cQ.2.1 then rSymm Tu'.2 else 0) • b ⟨μ, Tu', Bv⟩ ∈ _
      rw [hsum, ← map_sub]
      refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
        (fun s _ _ hz ↦ by rw [map_smul]; exact Submodule.smul_mem _ s hz) (hrSymm Bv.2)
      obtain ⟨⟨lam', u', v'⟩, hlt_lam : lam' < (ofLex μ).2, rfl⟩ := hz
      let idx := mkInflIdx (M := M) (ofLex μ).1 lam' cQ.2.1 Bv.1 u' v'
      have hidx : b idx =
          glueHalfLinearMap R δ Bv.1 cQ.2.1 ((c (ofLex μ).1).basis ⟨lam', u', v'⟩) :=
        hb idx.1 idx.2.1 idx.2.2
      rw [← hidx]
      exact Submodule.subset_span ⟨idx, Sigma.Lex.lt_def.mpr (Or.inr ⟨rfl, hlt_lam⟩), rfl⟩
  obtain ⟨f, rfl⟩ := (coeffLinearEquiv R δ k).symm.surjective a
  induction f using Finsupp.induction_linear with
  | zero => exact ⟨0, fun _ ↦ by rw [(coeffLinearEquiv R δ k).symm.map_zero, zero_mul]; simp⟩
  | add _ _ hf₁ hf₂ =>
    obtain ⟨r₁, hr₁⟩ := hf₁; obtain ⟨r₂, hr₂⟩ := hf₂
    refine ⟨r₁ + r₂, fun Bv ↦ ?_⟩
    simp only [map_add, add_mul, Pi.add_apply, add_smul, Finset.sum_add_distrib, add_sub_add_comm]
    exact Submodule.add_mem _ (hr₁ Bv) (hr₂ Bv)
  | single A s =>
    simp only [coeffLinearEquiv_symm_apply, ofCoeff_single]
    obtain ⟨rA, hrA⟩ := hof A
    refine ⟨s • rA, fun Bv ↦ ?_⟩
    have hsmul : (s • of A) * b ⟨μ, Tu, Bv⟩ - ∑ Tu', (s • rA) Tu' • b ⟨μ, Tu', Bv⟩ =
        s • (of A * b ⟨μ, Tu, Bv⟩ - ∑ Tu', rA Tu' • b ⟨μ, Tu', Bv⟩) := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_sub, smul_mul_assoc]
    rw [hsmul]; exact Submodule.smul_mem _ s (hrA Bv)

/-- **Graham–Lehrer cellular inflation of the Brauer algebra**: given inversion-compatible cellular
bases `c p` of `R[S_p]` for all `0 ≤ p ≤ k`, half-diagram gluing along `Σₗ p : Fin (k + 1), Λ p`
equips `BrauerAlgebra R δ k` with a Graham–Lehrer cellular basis with respect to diagram reflection
`flipOpEquiv R δ k`. -/
noncomputable def cellularBasisOfSymm (δ : R) {k : ℕ}
    {Λ : Fin (k + 1) → Type*} [∀ p, Preorder (Λ p)]
    {M : ∀ p, Λ p → Type*} [∀ p μ, Fintype (M p μ)]
    (c : ∀ p : Fin (k + 1), CellularBasis R (MonoidAlgebra R (Equiv.Perm (Fin p))) (M p))
    (hinv : ∀ p, (c p).antiInvolution = MonoidAlgebra.invOpEquiv R (Equiv.Perm (Fin p))) :
    CellularBasis R (BrauerAlgebra R δ k)
      (fun μ : (Σₗ p : Fin (k + 1), Λ p) ↦
        BrauerHalfDiagram k (ofLex μ).1 × M (ofLex μ).1 (ofLex μ).2) :=
  let eSlice : (∀ p : Fin (k + 1), BrauerHalfDiagram k p × BrauerHalfDiagram k p →
      MonoidAlgebra R (Equiv.Perm (Fin p))) ≃ₗ[R] BrauerAlgebra R δ k :=
    LinearEquiv.ofLinearMap
      { toFun := fun f ↦ ∑ p : Fin (k + 1), ∑ BT : BrauerHalfDiagram k p × BrauerHalfDiagram k p,
          glueHalfLinearMap R δ BT.1 BT.2 (f p BT)
        map_add' := fun _ _ ↦ by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by
          simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum] }
      { toFun := fun x p BT ↦ MonoidAlgebra.ofCoeff
          ((Finsupp.linearEquivFunOnFinite R R (Equiv.Perm (Fin p))).symm
            fun π ↦ x.coeff (glueHalf BT.1 BT.2 π).1)
        map_add' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ MonoidAlgebra.ext <|
          Finsupp.ext fun _ ↦ by simp [Finsupp.linearEquivFunOnFinite]
        map_smul' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ MonoidAlgebra.ext <|
          Finsupp.ext fun _ ↦ by simp [Finsupp.linearEquivFunOnFinite] }
      (by exact LinearMap.ext (sliceLinearEquiv_leftInv δ k))
      (by exact LinearMap.ext (sliceLinearEquiv_rightInv δ k))
  let eIdx := (Equiv.sigmaCongrRight fun _ ↦
    { toFun := fun ⟨(B, T), ⟨lam, u, v⟩⟩ ↦ ⟨lam, (T, u), (B, v)⟩
      invFun := fun ⟨lam, (T, u), (B, v)⟩ ↦ ⟨(B, T), ⟨lam, u, v⟩⟩
      left_inv := fun ⟨(_, _), ⟨_, _, _⟩⟩ ↦ rfl
      right_inv := fun ⟨_, (_, _), (_, _)⟩ ↦ rfl }).trans <|
    (Equiv.sigmaAssoc (fun p : Fin (k + 1) ↦ fun lam : Λ p ↦
      (BrauerHalfDiagram k p × M p lam) × (BrauerHalfDiagram k p × M p lam))).symm.trans <|
      (Equiv.sigmaCongrLeft
        (β := fun μ : Σₗ p : Fin (k + 1), Λ p ↦
          (BrauerHalfDiagram k (ofLex μ).1 × M (ofLex μ).1 (ofLex μ).2) ×
            (BrauerHalfDiagram k (ofLex μ).1 × M (ofLex μ).1 (ofLex μ).2)) ofLex).symm
  { basis := ((Pi.basis fun p : Fin (k + 1) ↦
      Pi.basis (Ms := fun _ : BrauerHalfDiagram k p × BrauerHalfDiagram k p ↦
        MonoidAlgebra R (Equiv.Perm (Fin p))) fun _ ↦ (c p).basis).map eSlice).reindex eIdx
    antiInvolution := flipOpEquiv R δ k
    unop_antiInvolution_basis := fun μ Tu Bv ↦ by
      have hb := inflatedPiBasis_apply δ (fun q ↦ (c q).basis) eSlice (fun _ ↦ rfl) eIdx
        (fun _ _ _ ↦ rfl)
      rw [hb μ Tu Bv, hb μ Bv Tu, unop_flipOpEquiv_apply, flipLinearEquiv_glueHalfLinearMap,
        ← MonoidAlgebra.unop_invOpEquiv_apply, ← hinv (ofLex μ).1,
        (c (ofLex μ).1).unop_antiInvolution_basis]
    exists_mul_basis := by
      exact exists_mul_inflatedBasis δ c (inflatedPiBasis_apply δ
        (fun q ↦ (c q).basis) eSlice (fun _ ↦ rfl) eIdx (fun _ _ _ ↦ rfl)) }

/-- Evaluation of the inflated cellular basis `cellularBasisOfSymm δ c hinv` on `⟨μ, Tu, Bv⟩`. -/
@[simp, grind =] theorem cellularBasisOfSymm_basis (δ : R) {k : ℕ}
    {Λ : Fin (k + 1) → Type*} [∀ p, Preorder (Λ p)]
    {M : ∀ p, Λ p → Type*} [∀ p μ, Fintype (M p μ)]
    (c : ∀ p : Fin (k + 1), CellularBasis R (MonoidAlgebra R (Equiv.Perm (Fin p))) (M p))
    (hinv : ∀ p, (c p).antiInvolution = MonoidAlgebra.invOpEquiv R (Equiv.Perm (Fin p)))
    (μ : Σₗ p : Fin (k + 1), Λ p)
    (Tu Bv : BrauerHalfDiagram k (ofLex μ).1 × M (ofLex μ).1 (ofLex μ).2) :
    (cellularBasisOfSymm δ c hinv).basis ⟨μ, Tu, Bv⟩ =
      glueHalfLinearMap R δ Bv.1 Tu.1 ((c (ofLex μ).1).basis ⟨(ofLex μ).2, Tu.2, Bv.2⟩) :=
  inflatedPiBasis_apply δ (fun q ↦ (c q).basis) _ (fun _ ↦ rfl) _ (fun _ _ _ ↦ rfl) μ Tu Bv

/-- The anti-involution of `cellularBasisOfSymm δ c hinv` is vertical reflection
`flipOpEquiv R δ k`. -/
@[simp, grind =] theorem antiInvolution_cellularBasisOfSymm (δ : R) {k : ℕ}
    {Λ : Fin (k + 1) → Type*} [∀ p, Preorder (Λ p)]
    {M : ∀ p, Λ p → Type*} [∀ p μ, Fintype (M p μ)]
    (c : ∀ p : Fin (k + 1), CellularBasis R (MonoidAlgebra R (Equiv.Perm (Fin p))) (M p))
    (hinv : ∀ p, (c p).antiInvolution = MonoidAlgebra.invOpEquiv R (Equiv.Perm (Fin p))) :
    (cellularBasisOfSymm δ c hinv).antiInvolution = flipOpEquiv R δ k := by rfl

/-- The `R`-span of all inflated cellular basis vectors in propagating strata `p' + 2 * j ≤ k`
coincides with the `j`-th diagram ideal `diagramIdeal R δ k j`. -/
theorem mem_span_cellularBasisOfSymm_le_iff_mem_diagramIdeal {δ : R} {k j : ℕ}
    {Λ : Fin (k + 1) → Type*} [∀ p, Preorder (Λ p)]
    {M : ∀ p, Λ p → Type*} [∀ p μ, Fintype (M p μ)]
    (c : ∀ p : Fin (k + 1), CellularBasis R (MonoidAlgebra R (Equiv.Perm (Fin p))) (M p))
    (hinv : ∀ p, (c p).antiInvolution = MonoidAlgebra.invOpEquiv R (Equiv.Perm (Fin p)))
    {x : BrauerAlgebra R δ k} :
    x ∈ Submodule.span R
      ((cellularBasisOfSymm δ c hinv).basis '' {i | (ofLex i.1).1.val + 2 * j ≤ k}) ↔
      x ∈ diagramIdeal R δ k j := by
  have hspan_eq :
      Submodule.span R
        ((cellularBasisOfSymm δ c hinv).basis '' {i | (ofLex i.1).1.val + 2 * j ≤ k}) =
      Submodule.span R (of '' {D : BrauerDiagram k | D.propagatingNumber + 2 * j ≤ k}) := by
    apply le_antisymm <;> rw [Submodule.span_le]
    · rintro _ ⟨⟨μ, Tu, Bv⟩, hle : (ofLex μ).1.val + 2 * j ≤ k, rfl⟩
      rw [cellularBasisOfSymm_basis]
      have hmem (y : MonoidAlgebra R (Equiv.Perm (Fin (ofLex μ).1))) :
          glueHalfLinearMap R δ Bv.1 Tu.1 y ∈
            Submodule.span R (of '' {D : BrauerDiagram k | D.propagatingNumber + 2 * j ≤ k}) := by
        induction y using MonoidAlgebra.induction_linear with
        | zero => simp
        | add _ _ hy₁ hy₂ => rw [map_add]; exact Submodule.add_mem _ hy₁ hy₂
        | single π r =>
          rw [glueHalfLinearMap_single]
          refine Submodule.smul_mem _ r (Submodule.subset_span ⟨(glueHalf Bv.1 Tu.1 π).1, ?_, rfl⟩)
          change (glueHalf Bv.1 Tu.1 π).1.propagatingNumber + 2 * j ≤ k
          rwa [(glueHalf Bv.1 Tu.1 π).2]
      exact hmem _
    · rintro _ ⟨D, hD : D.propagatingNumber + 2 * j ≤ k, rfl⟩
      exact of_mem_span_inflatedBasis_of_propagatingNumber_eq δ c
        (cellularBasisOfSymm_basis δ c hinv) D
        ⟨D.propagatingNumber, Nat.lt_succ_of_le D.propagatingNumber_le⟩ rfl
        fun μ hμ _ _ ↦ by change (ofLex μ).1.val + 2 * j ≤ k; rwa [hμ]
  rw [hspan_eq, ← mem_diagramIdeal_iff_mem_span]

/-- For `1 ≤ j` with `2 * j ≤ k` and any minimal cell `lam₀` of `Λ_{k + 2 - 2j}`, the strict lower
cell ideal `lowerSpan (toLex ⟨k + 2 - 2 * j, lam₀⟩)` equals `diagramIdeal R δ k j`. -/
theorem mem_lowerSpan_cellularBasisOfSymm_iff_mem_diagramIdeal {δ : R} {k j : ℕ}
    (hj1 : 1 ≤ j) (h2j : 2 * j ≤ k)
    {Λ : Fin (k + 1) → Type*} [∀ p, Preorder (Λ p)]
    {M : ∀ p, Λ p → Type*} [∀ p μ, Fintype (M p μ)]
    (c : ∀ p : Fin (k + 1), CellularBasis R (MonoidAlgebra R (Equiv.Perm (Fin p))) (M p))
    (hinv : ∀ p, (c p).antiInvolution = MonoidAlgebra.invOpEquiv R (Equiv.Perm (Fin p)))
    {lam₀ : Λ ⟨k + 2 - 2 * j, by omega⟩} (hmin : IsMin lam₀)
    {x : BrauerAlgebra R δ k} :
    x ∈ (cellularBasisOfSymm δ c hinv).lowerSpan
      (toLex ⟨⟨k + 2 - 2 * j, by omega⟩, lam₀⟩) ↔ x ∈ diagramIdeal R δ k j := by
  let p₀ : Fin (k + 1) := ⟨k + 2 - 2 * j, by omega⟩
  rw [CellularBasis.lowerSpan_def, ← mem_span_cellularBasisOfSymm_le_iff_mem_diagramIdeal c hinv]
  suffices hspan :
      Submodule.span R
        ((cellularBasisOfSymm δ c hinv).basis '' {i | i.1 < toLex ⟨p₀, lam₀⟩}) =
      Submodule.span R
        ((cellularBasisOfSymm δ c hinv).basis '' {i | (ofLex i.1).1.val + 2 * j ≤ k}) by
    rw [hspan]
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ ⟨⟨μ, Tu, Bv⟩, hi : μ < toLex ⟨p₀, lam₀⟩, rfl⟩
    cases μ using Lex.rec with | h ql =>
    rcases ql with ⟨q, l⟩
    dsimp only [ofLex_toLex] at Tu Bv ⊢
    have hlt : q.val + 2 * j < k + 2 := by
      have hq0 : q < p₀ := by
        rcases hi with ⟨_, _, hq⟩ | ⟨_, _, hl⟩
        · exact hq
        · exact False.elim (not_lt_of_ge (hmin hl.le) hl)
      have hqv : q.val < k + 2 - 2 * j := hq0; omega
    obtain ⟨m, hm⟩ := Tu.1.even_sub_defects
    have : q.val ≤ k := Tu.1.defects_le
    have hq_le : q.val + 2 * j ≤ k := by omega
    exact Submodule.subset_span ⟨⟨toLex ⟨q, l⟩, Tu, Bv⟩, hq_le, rfl⟩
  · rintro _ ⟨⟨μ, Tu, Bv⟩, hi : (ofLex μ).1.val + 2 * j ≤ k, rfl⟩
    cases μ using Lex.rec with | h ql =>
    rcases ql with ⟨q, l⟩
    dsimp only [ofLex_toLex] at hi
    exact Submodule.subset_span
      ⟨⟨toLex ⟨q, l⟩, Tu, Bv⟩, Sigma.Lex.left _ _ (show q.val < k + 2 - 2 * j by omega), rfl⟩
end CellularInflation
end BrauerAlgebra

/-! ### 4. Unconditional Integral Cellular Basis for `k ≤ 2` and Cell Forms on `B₂(δ)` -/

namespace BrauerHalfDiagram

open TauCeti

/-- The unique defect-free Brauer half-diagram on `2` points, pairing `0` and `1`. -/
def zeroTwo : BrauerHalfDiagram 2 0 :=
  ⟨Equiv.swap 0 1, fun x ↦ by fin_cases x <;> decide, by decide⟩

/-- The underlying involution of `zeroTwo : BrauerHalfDiagram 2 0` is `Equiv.swap 0 1`. -/
@[simp, grind =] theorem val_zeroTwo : zeroTwo.val = Equiv.swap 0 1 := by rfl

/-- `Unique` instance on `BrauerHalfDiagram 2 0` with `zeroTwo` as its unique element. -/
instance instUniqueZeroTwo : Unique (BrauerHalfDiagram 2 0) where
  default := zeroTwo
  uniq H := ext fun x ↦ by
    have hne (y : Fin 2) : H.val y ≠ y := fun hy ↦
      Finset.notMem_empty y (Finset.card_eq_zero.mp H.card_defects ▸ (H.mem_defects y).mpr hy)
    fin_cases x
    · rcases Fin.exists_fin_two.mp ⟨H.val 0, rfl⟩ with h | h
      · exact False.elim (hne 0 h)
      · exact h
    · rcases Fin.exists_fin_two.mp ⟨H.val 1, rfl⟩ with h | h
      · exact h
      · exact False.elim (hne 1 h)

/-- `BrauerHalfDiagram 2 1` is empty by parity (`2 - 1 = 1` is odd). -/
instance instIsEmptyTwoOne : IsEmpty (BrauerHalfDiagram 2 1) :=
  ⟨fun H ↦ by have heven := H.even_sub_defects; norm_num at heven⟩
end BrauerHalfDiagram

namespace BrauerAlgebra

section LowStrands
open TauCeti TauCeti.BrauerDiagram TauCeti.BrauerAlgebra TauCeti.CellularBasis
open PaperLib.BrauerDiagram PaperLib.CellularBasis PaperLib.BrauerHalfDiagram
/-- **Unconditional integral Graham–Lehrer cellular basis of `BrauerAlgebra R δ k` for `k ≤ 2`**,
obtained by inflating `CellularBasis.permOfLeTwo`. -/
noncomputable def cellularBasisOfLeTwo (R : Type*) [CommRing R] (δ : R) {k : ℕ} (hk : k ≤ 2) :
    CellularBasis R (BrauerAlgebra R δ k)
      (fun μ : (Σₗ p : Fin (k + 1), LowStrandCell p) ↦ BrauerHalfDiagram k (ofLex μ).1 × Unit) :=
  cellularBasisOfSymm δ (fun p ↦ permOfLeTwo R (by omega))
    (fun p ↦ antiInvolution_permOfLeTwo R (by omega))

/-- Unconditional integral Graham–Lehrer cellular basis of `BrauerAlgebra R δ 2`. -/
noncomputable def cellularBasisTwo (R : Type*) [CommRing R] (δ : R) :
    CellularBasis R (BrauerAlgebra R δ 2)
      (fun μ : (Σₗ p : Fin 3, LowStrandCell p) ↦ BrauerHalfDiagram 2 (ofLex μ).1 × Unit) :=
  cellularBasisOfLeTwo R δ le_rfl

/-- Bottom `p = 0` cell `(0, ())` of `cellularBasisTwo R δ`. -/
@[expose] def cellTwoBottom : Σₗ p : Fin 3, LowStrandCell p := toLex ⟨0, ()⟩

/-- Empty `p = 1` cell `(1, ())` of `cellularBasisTwo R δ`. -/
@[expose] def cellTwoMid : Σₗ p : Fin 3, LowStrandCell p := toLex ⟨1, ()⟩

/-- Lower `p = 2` cell `(2, 0)` of `cellularBasisTwo R δ`. -/
@[expose] def cellTwoSymm : Σₗ p : Fin 3, LowStrandCell p := toLex ⟨2, (0 : Fin 2)⟩

/-- Top `p = 2` cell `(2, 1)` of `cellularBasisTwo R δ`. -/
@[expose] def cellTwoTop : Σₗ p : Fin 3, LowStrandCell p := toLex ⟨2, (1 : Fin 2)⟩

/-- Exhaustive enumeration of the four cell indices of `cellularBasisTwo`. -/
theorem eq_cellTwoBottom_or_mid_or_symm_or_top (μ : Σₗ p : Fin 3, LowStrandCell p) :
    μ = cellTwoBottom ∨ μ = cellTwoMid ∨ μ = cellTwoSymm ∨ μ = cellTwoTop := by
  cases μ using Lex.rec with | h pl =>
  rcases pl with ⟨p, l⟩
  fin_cases p
  · cases l; exact Or.inl rfl
  · cases l; exact Or.inr (Or.inl rfl)
  · dsimp only [Fin.reduceFinMk, LowStrandCell] at l
    fin_cases l
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

/-- Strict cell ordering `cellTwoBottom < cellTwoSymm`. -/
theorem cellTwoBottom_lt_cellTwoSymm : cellTwoBottom < cellTwoSymm :=
  Sigma.Lex.left _ _ (by decide)

/-- Strict cell ordering `cellTwoSymm < cellTwoTop`. -/
theorem cellTwoSymm_lt_cellTwoTop : cellTwoSymm < cellTwoTop :=
  Sigma.Lex.right _ _ (show (0 : Fin 2) < 1 by decide)

private theorem glueHalf_zeroTwo_eq_capCup (π : Equiv.Perm (Fin 0)) :
    (glueHalf BrauerHalfDiagram.zeroTwo BrauerHalfDiagram.zeroTwo π).1 = capCup 0 1 := by
  have hcard := (glueHalf BrauerHalfDiagram.zeroTwo BrauerHalfDiagram.zeroTwo π).2
  rcases (glueHalf BrauerHalfDiagram.zeroTwo BrauerHalfDiagram.zeroTwo
    π).1.eq_permToBrauer_one_or_eq_permToBrauer_swap_or_eq_capCup with h | h | h
  · rw [h, propagatingNumber_permToBrauer] at hcard; omega
  · rw [h, propagatingNumber_permToBrauer] at hcard; omega
  · exact h

private theorem glueHalf_id_eq_permToBrauer {k : ℕ} (π : Equiv.Perm (Fin k)) :
    (glueHalf (BrauerHalfDiagram.id k) (BrauerHalfDiagram.id k) π).1 = permToBrauer π := by
  have hdef : (BrauerHalfDiagram.id k).defectOrderIso =
      ⟨⟨fun i ↦ ⟨i, rfl⟩, fun i ↦ i.1, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩ :=
    Subsingleton.elim _ _
  refine Subtype.ext <| Equiv.ext fun x ↦ ?_
  rcases x with i | j
  · have hi : (BrauerHalfDiagram.id k).val i = i := rfl
    rw [glueHalf_val_inl, permToBrauer_val_inl, dite_eq_left hi, hdef]; rfl
  · have hj : (BrauerHalfDiagram.id k).val j = j := rfl
    rw [glueHalf_val_inr, permToBrauer_val_inr, dite_eq_left hj, hdef]; rfl

/-- On cell `cellTwoBottom`, the cellular basis element of `cellularBasisTwo R δ` is
`of (capCup 0 1)`. -/
@[simp, grind =] theorem cellularBasisTwo_basis_bottom {R : Type*} [CommRing R] (δ : R)
    (s t : BrauerHalfDiagram 2 (ofLex cellTwoBottom).1 × Unit) :
    (cellularBasisTwo R δ).basis ⟨cellTwoBottom, s, t⟩ = of (capCup 0 1) := by
  rw [cellularBasisTwo, cellularBasisOfLeTwo, cellularBasisOfSymm_basis]
  let B₀ : BrauerHalfDiagram 2 0 := t.1; let T₀ : BrauerHalfDiagram 2 0 := s.1
  change glueHalfLinearMap R δ B₀ T₀ ((permUnique R (Nat.zero_le 1)).basis ⟨(), s.2, t.2⟩) = _
  rw [Subsingleton.elim B₀ BrauerHalfDiagram.zeroTwo,
    Subsingleton.elim T₀ BrauerHalfDiagram.zeroTwo, permUnique_basis, MonoidAlgebra.one_def,
    glueHalfLinearMap_single, one_smul, glueHalf_zeroTwo_eq_capCup]

/-- On cell `cellTwoSymm`, the cellular basis element of `cellularBasisTwo R δ` is
`1 + of (permToBrauer (Equiv.swap 0 1))`. -/
@[simp, grind =] theorem cellularBasisTwo_basis_symm {R : Type*} [CommRing R] (δ : R)
    (s t : BrauerHalfDiagram 2 (ofLex cellTwoSymm).1 × Unit) :
    (cellularBasisTwo R δ).basis ⟨cellTwoSymm, s, t⟩ =
      1 + of (permToBrauer (Equiv.swap 0 1)) := by
  rw [cellularBasisTwo, cellularBasisOfLeTwo, cellularBasisOfSymm_basis]
  let B₂ : BrauerHalfDiagram 2 2 := t.1; let T₂ : BrauerHalfDiagram 2 2 := s.1
  change glueHalfLinearMap R δ B₂ T₂ ((permTwo R).basis ⟨0, s.2, t.2⟩) = _
  rw [Subsingleton.elim B₂ (BrauerHalfDiagram.id 2), Subsingleton.elim T₂ (BrauerHalfDiagram.id 2),
    permTwo_basis_zero, map_add, MonoidAlgebra.one_def, glueHalfLinearMap_single,
    glueHalfLinearMap_single, one_smul, one_smul, glueHalf_id_eq_permToBrauer,
    glueHalf_id_eq_permToBrauer, ← TauCeti.BrauerAlgebra.one_def]

/-- On cell `cellTwoTop`, the cellular basis element of `cellularBasisTwo R δ` is `1`. -/
@[simp, grind =] theorem cellularBasisTwo_basis_top {R : Type*} [CommRing R] (δ : R)
    (s t : BrauerHalfDiagram 2 (ofLex cellTwoTop).1 × Unit) :
    (cellularBasisTwo R δ).basis ⟨cellTwoTop, s, t⟩ = 1 := by
  rw [cellularBasisTwo, cellularBasisOfLeTwo, cellularBasisOfSymm_basis]
  let B₂ : BrauerHalfDiagram 2 2 := t.1; let T₂ : BrauerHalfDiagram 2 2 := s.1
  change glueHalfLinearMap R δ B₂ T₂ ((permTwo R).basis ⟨1, s.2, t.2⟩) = _
  rw [Subsingleton.elim B₂ (BrauerHalfDiagram.id 2), Subsingleton.elim T₂ (BrauerHalfDiagram.id 2),
    permTwo_basis_one, MonoidAlgebra.one_def, glueHalfLinearMap_single, one_smul,
    glueHalf_id_eq_permToBrauer, ← TauCeti.BrauerAlgebra.one_def]

private theorem gramMatrix_apply_of_basis_sq {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Preorder Λ] {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]
    (c : CellularBasis R A M) {μ : Λ} (s₀ t₀ : M μ) [Subsingleton (M μ)] {r : R}
    (hmul : c.basis ⟨μ, s₀, s₀⟩ * c.basis ⟨μ, s₀, s₀⟩ = r • c.basis ⟨μ, s₀, s₀⟩) :
    c.gramMatrix μ s₀ t₀ = r := by
  rw [Subsingleton.elim t₀ s₀]
  have hrep := c.repr_eq_of_sub_mem_lowerSpan (c.basis_mul_basis_sub_mem μ s₀ s₀ s₀ s₀) s₀ s₀
  rw [hmul, map_smul, map_smul, Module.Basis.repr_self, Finsupp.smul_single_one,
    Finsupp.smul_single_one, Finsupp.single_eq_same, Finsupp.single_eq_same] at hrep
  exact hrep.symm

/-- The `1 × 1` Gram matrix entry on the bottom cell `cellTwoBottom` of `B₂(δ)` equals `δ`. -/
@[simp, grind =] theorem gramMatrix_cellularBasisTwo_bottom {R : Type*} [CommRing R] (δ : R)
    (s t : BrauerHalfDiagram 2 (ofLex cellTwoBottom).1 × Unit) :
    (cellularBasisTwo R δ).gramMatrix cellTwoBottom s t = δ := by
  have _ : Subsingleton (BrauerHalfDiagram 2 (ofLex cellTwoBottom).1 × Unit) :=
    inferInstanceAs (Subsingleton (BrauerHalfDiagram 2 0 × Unit))
  exact gramMatrix_apply_of_basis_sq (cellularBasisTwo R δ) s t
    (by rw [cellularBasisTwo_basis_bottom]; exact of_capCup_mul_of_capCup (by decide))

/-- The `1 × 1` Gram matrix entry on cell `cellTwoSymm` of `B₂(δ)` equals `2`. -/
@[simp, grind =] theorem gramMatrix_cellularBasisTwo_symm {R : Type*} [CommRing R] (δ : R)
    (s t : BrauerHalfDiagram 2 (ofLex cellTwoSymm).1 × Unit) :
    (cellularBasisTwo R δ).gramMatrix cellTwoSymm s t = 2 := by
  have _ : Subsingleton (BrauerHalfDiagram 2 (ofLex cellTwoSymm).1 × Unit) :=
    inferInstanceAs (Subsingleton (BrauerHalfDiagram 2 2 × Unit))
  refine gramMatrix_apply_of_basis_sq (cellularBasisTwo R δ) s t ?_
  have hss : (of (permToBrauer (Equiv.swap (0 : Fin 2) 1)) *
      of (permToBrauer (Equiv.swap 0 1)) : BrauerAlgebra R δ 2) = 1 := by
    rw [of_permToBrauer_mul_of_permToBrauer, Equiv.swap_mul_self, TauCeti.BrauerAlgebra.one_def]
  rw [cellularBasisTwo_basis_symm]; simp only [add_mul, mul_add, one_mul, mul_one, hss, two_smul]
  abel

/-- The `1 × 1` Gram matrix entry on the top cell `cellTwoTop` of `B₂(δ)` equals `1`. -/
@[simp, grind =] theorem gramMatrix_cellularBasisTwo_top {R : Type*} [CommRing R] (δ : R)
    (s t : BrauerHalfDiagram 2 (ofLex cellTwoTop).1 × Unit) :
    (cellularBasisTwo R δ).gramMatrix cellTwoTop s t = 1 := by
  have _ : Subsingleton (BrauerHalfDiagram 2 (ofLex cellTwoTop).1 × Unit) :=
    inferInstanceAs (Subsingleton (BrauerHalfDiagram 2 2 × Unit))
  exact gramMatrix_apply_of_basis_sq (cellularBasisTwo R δ) s t
    (by rw [cellularBasisTwo_basis_top, mul_one, one_smul])

private theorem nondegenerate_cellForm_of_unique {K A Λ : Type*} [Field K] [Ring A]
    [Algebra K A] [Preorder Λ] {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]
    (c : CellularBasis K A M) {μ : Λ} (u₀ : M μ) [Subsingleton (M μ)] :
    (c.cellForm μ).Nondegenerate ↔ c.gramMatrix μ u₀ u₀ ≠ 0 := by
  let _ : Unique (M μ) := ⟨⟨u₀⟩, fun x ↦ Subsingleton.elim x u₀⟩
  have hmat : LinearMap.BilinForm.toMatrix (c.cellBasis μ) (c.cellForm μ) = c.gramMatrix μ :=
    Matrix.ext fun _ _ ↦ by simp [LinearMap.BilinForm.toMatrix_apply]
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (c.cellBasis μ), hmat, Matrix.det_unique]
  rfl

/-- Over any field `K`, the cell bilinear form on the bottom cell `cellTwoBottom` of `B₂(K, δ)` is
nondegenerate if and only if `δ ≠ 0`. -/
@[simp, grind =] theorem nondegenerate_cellForm_cellularBasisTwo_bottom {K : Type*} [Field K]
    {δ : K} : ((cellularBasisTwo K δ).cellForm cellTwoBottom).Nondegenerate ↔ δ ≠ 0 := by
  have _ : Subsingleton (BrauerHalfDiagram 2 (ofLex cellTwoBottom).1 × Unit) :=
    inferInstanceAs (Subsingleton (BrauerHalfDiagram 2 0 × Unit))
  let u₀ : BrauerHalfDiagram 2 (ofLex cellTwoBottom).1 × Unit := (BrauerHalfDiagram.zeroTwo, ())
  rw [nondegenerate_cellForm_of_unique (cellularBasisTwo K δ) u₀,
    gramMatrix_cellularBasisTwo_bottom]

/-- Over any field `K`, the cell bilinear form on the empty `p = 1` cell `cellTwoMid` of `B₂(K, δ)`
is unconditionally nondegenerate. -/
@[simp] theorem nondegenerate_cellForm_cellularBasisTwo_mid {K : Type*} [Field K] (δ : K) :
    ((cellularBasisTwo K δ).cellForm cellTwoMid).Nondegenerate := by
  have _ : IsEmpty (BrauerHalfDiagram 2 (ofLex cellTwoMid).1 × Unit) :=
    inferInstanceAs (IsEmpty (BrauerHalfDiagram 2 1 × Unit))
  exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero
    ((cellularBasisTwo K δ).cellBasis cellTwoMid)).mpr (by simp)

/-- Over any field `K`, the cell bilinear form on cell `cellTwoSymm` of `B₂(K, δ)` is nondegenerate
if and only if `(2 : K) ≠ 0`. -/
@[simp, grind =] theorem nondegenerate_cellForm_cellularBasisTwo_symm {K : Type*} [Field K]
    (δ : K) : ((cellularBasisTwo K δ).cellForm cellTwoSymm).Nondegenerate ↔ (2 : K) ≠ 0 := by
  have _ : Subsingleton (BrauerHalfDiagram 2 (ofLex cellTwoSymm).1 × Unit) :=
    inferInstanceAs (Subsingleton (BrauerHalfDiagram 2 2 × Unit))
  let u₀ : BrauerHalfDiagram 2 (ofLex cellTwoSymm).1 × Unit := (BrauerHalfDiagram.id 2, ())
  rw [nondegenerate_cellForm_of_unique (cellularBasisTwo K δ) u₀, gramMatrix_cellularBasisTwo_symm]

/-- Over any field `K`, the cell bilinear form on the top cell `cellTwoTop` of `B₂(K, δ)` is
unconditionally nondegenerate. -/
@[simp] theorem nondegenerate_cellForm_cellularBasisTwo_top {K : Type*} [Field K] (δ : K) :
    ((cellularBasisTwo K δ).cellForm cellTwoTop).Nondegenerate := by
  have _ : Subsingleton (BrauerHalfDiagram 2 (ofLex cellTwoTop).1 × Unit) :=
    inferInstanceAs (Subsingleton (BrauerHalfDiagram 2 2 × Unit))
  let u₀ : BrauerHalfDiagram 2 (ofLex cellTwoTop).1 × Unit := (BrauerHalfDiagram.id 2, ())
  exact (nondegenerate_cellForm_of_unique (cellularBasisTwo K δ) u₀).mpr
    (by rw [gramMatrix_cellularBasisTwo_top]; exact one_ne_zero)

/-- **Graham–Lehrer cell-form nondegeneracy criterion on `B₂(K, δ)`**: over any field `K`, every
cell bilinear form of `cellularBasisTwo K δ` is nondegenerate iff `(2 : K) ≠ 0` and `δ ≠ 0`. -/
theorem forall_nondegenerate_cellForm_cellularBasisTwo_iff {K : Type*} [Field K] {δ : K} :
    (∀ μ, ((cellularBasisTwo K δ).cellForm μ).Nondegenerate) ↔ (2 : K) ≠ 0 ∧ δ ≠ 0 := by
  refine ⟨fun h ↦ ⟨(nondegenerate_cellForm_cellularBasisTwo_symm δ).mp (h cellTwoSymm),
    nondegenerate_cellForm_cellularBasisTwo_bottom.mp (h cellTwoBottom)⟩,
    fun ⟨h2, hδ⟩ μ ↦ ?_⟩
  rcases eq_cellTwoBottom_or_mid_or_symm_or_top μ with rfl | rfl | rfl | rfl
  · exact nondegenerate_cellForm_cellularBasisTwo_bottom.mpr hδ
  · exact nondegenerate_cellForm_cellularBasisTwo_mid δ
  · exact (nondegenerate_cellForm_cellularBasisTwo_symm δ).mpr h2
  · exact nondegenerate_cellForm_cellularBasisTwo_top δ

/-- Over any field `K`, every cell bilinear form of `cellularBasisTwo K δ` is nondegenerate if and
only if `BrauerAlgebra K δ 2` is a semisimple ring. -/
theorem forall_nondegenerate_cellForm_cellularBasisTwo_iff_isSemisimpleRing
    {K : Type*} [Field K] {δ : K} :
    (∀ μ, ((cellularBasisTwo K δ).cellForm μ).Nondegenerate) ↔
      IsSemisimpleRing (BrauerAlgebra K δ 2) :=
  forall_nondegenerate_cellForm_cellularBasisTwo_iff.trans isSemisimpleRing_two_iff.symm

/-- Non-vacuity witness: over `ℚ` at `δ = 1`, every cell bilinear form of `cellularBasisTwo ℚ 1` is
nondegenerate. -/
theorem forall_nondegenerate_cellForm_cellularBasisTwo_rat_one :
    ∀ μ, ((cellularBasisTwo ℚ 1).cellForm μ).Nondegenerate :=
  forall_nondegenerate_cellForm_cellularBasisTwo_iff.mpr ⟨by norm_num, one_ne_zero⟩

/-- Non-tautology witness: over `ℚ` at `δ = 0`, not every cell bilinear form of
`cellularBasisTwo ℚ 0` is nondegenerate. -/
theorem not_forall_nondegenerate_cellForm_cellularBasisTwo_rat_zero :
    ¬ ∀ μ, ((cellularBasisTwo ℚ 0).cellForm μ).Nondegenerate :=
  fun h ↦ (forall_nondegenerate_cellForm_cellularBasisTwo_iff.mp h).2 rfl
end LowStrands
end BrauerAlgebra

end PaperLib
