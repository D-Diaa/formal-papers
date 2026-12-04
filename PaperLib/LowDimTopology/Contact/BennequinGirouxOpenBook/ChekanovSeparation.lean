/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LowDimTopology.Contact.BennequinGirouxOpenBook.ChekanovAlgebra
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stable Tame Equivalence and Chekanov's `m(5_2)` Legendrian Separation

This module establishes stabilization and stable-tame-equivalence invariance of the Chekanov
linearized Poincaré set and proves Chekanov's separation of the two 9-crossing Legendrian
representatives of `m(5_2)` with identical classical invariants (`tb = 1`, `rot = 0`) under
standard Lean axioms.

## Main definitions

- `PaperLib.LowDimTopology.Contact.chekanovStabilizeComplex`,
  `PaperLib.LowDimTopology.Contact.chekanovStabilizeMany`: elementary and iterated algebraic
  stabilizations of a `PaperLib.LowDimTopology.Contact.LegendrianDiskComplex`.
- `PaperLib.LowDimTopology.Contact.ChekanovStableTameEquiv`: stable tame equivalence of Legendrian
  disk complexes.
- `PaperLib.LowDimTopology.Contact.chekanovThurstonBennequin`: combinatorial Thurston–Bennequin
  invariant of a Legendrian disk complex.
- `PaperLib.LowDimTopology.Contact.chekanovM52A`,
  `PaperLib.LowDimTopology.Contact.chekanovM52B`: Chekanov's two 9-crossing Legendrian
  representatives of the mirror `5_2` knot.

## Main results

- `PaperLib.LowDimTopology.Contact.chekanovPoincareSet_stabilizeMany`,
  `PaperLib.LowDimTopology.Contact.chekanovPoincareSet_stabilize`,
  `PaperLib.LowDimTopology.Contact.chekanovPoincareSet_of_stableTameEquiv`: invariance of
  `PaperLib.LowDimTopology.Contact.chekanovPoincareSet` under stabilization and stable tame
  equivalence.
- `PaperLib.LowDimTopology.Contact.rulingAugmentation_chekanov_m52_sep`: `chekanovM52A` and
  `chekanovM52B` share `tb = 1` and `rot = 0` yet have distinct linearized Poincaré sets (`t + 2`
  vs. `t⁻² + t + t²`), proving they are not stably tame equivalent.

## References

- Yu. Chekanov, *Differential algebra of Legendrian links*, Invent. Math. **150** (2002), no. 3,
  441–483, `doi:10.1007/s002220200212`.
- J. B. Etnyre, *Legendrian and Transversal Knots*, in *Handbook of Knot Theory*, Elsevier B. V.,
  Amsterdam, 2005, pp. 105–185, `doi:10.1016/b978-044451452-3/50004-6`, `arXiv:math/0306256`.
- H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics,
  vol. 109, Cambridge University Press, Cambridge, 2008, `doi:10.1017/cbo9780511611438`.
-/

namespace PaperLib.LowDimTopology.Contact

open scoped BigOperators

private lemma add_self_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h : (1 + 1 : ZMod 2) = 0 := rfl
  calc
    x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = (1 + 1 : ZMod 2) • x := (add_smul (1 : ZMod 2) 1 x).symm
    _ = 0 := by rw [h, zero_smul]

/-! #### Algebraic Stabilizations and Stable Tame Equivalence -/

private theorem brokenDiskCount_sumElim_inl {ι β : Type*} [DecidableEq ι] [DecidableEq β]
    (disks : ι → Finset (List ι)) (dR : β → Finset (List (ι ⊕ β)))
    (x : ι) (u : List (ι ⊕ β)) :
    chekanovBrokenDiskCount
        (Sum.elim (fun a ↦ (disks a).image (List.map Sum.inl)) dR) (Sum.inl x) u =
      ∑ w₁ ∈ disks x, ∑ i : Fin w₁.length,
        ((disks (w₁[i])).filter
          (fun w₂ ↦ (chekanovSpliceWord w₁ i w₂).map Sum.inl = u)).card := by
  have hinj : Function.Injective (List.map (Sum.inl : ι → ι ⊕ β)) :=
    List.map_injective_iff.mpr Sum.inl_injective
  rw [chekanovBrokenDiskCount_def]
  simp only [Sum.elim_inl]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  apply Finset.sum_congr rfl
  intro w₁ _
  have hlen : (w₁.map (Sum.inl : ι → ι ⊕ β)).length = w₁.length := List.length_map _
  let eFin : Fin (w₁.map (Sum.inl : ι → ι ⊕ β)).length ≃ Fin w₁.length := finCongr hlen
  rw [← Equiv.sum_comp eFin.symm]
  apply Finset.sum_congr rfl
  intro i _
  have hget : (w₁.map (Sum.inl : ι → ι ⊕ β))[eFin.symm i] = Sum.inl (w₁[i]) := by
    simp [eFin]
  rw [hget, Sum.elim_inl]
  have hfilter :
      ((disks (w₁[i])).image (List.map Sum.inl)).filter
        (fun w₂ ↦ chekanovSpliceWord (w₁.map Sum.inl) (eFin.symm i) w₂ = u) =
      ((disks (w₁[i])).filter
        (fun w₂ ↦ (chekanovSpliceWord w₁ i w₂).map Sum.inl = u)).image (List.map Sum.inl) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨w₂, hw₂, rfl⟩, hsp⟩
      refine ⟨w₂, ⟨hw₂, ?_⟩, rfl⟩
      simpa [chekanovSpliceWord_def, eFin, List.map_take, List.map_drop] using hsp
    · rintro ⟨w₂, ⟨hw₂, hsp⟩, rfl⟩
      refine ⟨⟨w₂, hw₂, rfl⟩, ?_⟩
      simpa [chekanovSpliceWord_def, eFin, List.map_take, List.map_drop] using hsp
  rw [hfilter, Finset.card_image_of_injective _ hinj]

private theorem brokenDisk_even_sumElim_inl {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq β] (C : LegendrianDiskComplex ι) (dR : β → Finset (List (ι ⊕ β)))
    (x : ι) (u : List (ι ⊕ β)) :
    Even (chekanovBrokenDiskCount
      (Sum.elim (fun a ↦ (C.disks a).image (List.map Sum.inl)) dR) (Sum.inl x) u) := by
  rw [brokenDiskCount_sumElim_inl]
  by_cases hu : ∃ u₀ : List ι, u₀.map (Sum.inl : ι → ι ⊕ β) = u
  · rcases hu with ⟨u₀, rfl⟩
    have hinj : Function.Injective (List.map (Sum.inl : ι → ι ⊕ β)) :=
      List.map_injective_iff.mpr Sum.inl_injective
    have heq :
        (∑ w₁ ∈ C.disks x, ∑ i : Fin w₁.length,
          ((C.disks (w₁[i])).filter
            (fun w₂ ↦ (chekanovSpliceWord w₁ i w₂).map (Sum.inl : ι → ι ⊕ β) =
              u₀.map Sum.inl)).card) =
        chekanovBrokenDiskCount C.disks x u₀ := by
      rw [chekanovBrokenDiskCount_def]
      apply Finset.sum_congr rfl
      intro w₁ _
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      ext w₂
      simp [hinj.eq_iff]
    rw [heq]
    exact C.brokenDisk_even x u₀
  · have hzero :
        (∑ w₁ ∈ C.disks x, ∑ i : Fin w₁.length,
          ((C.disks (w₁[i])).filter
            (fun w₂ ↦ (chekanovSpliceWord w₁ i w₂).map (Sum.inl : ι → ι ⊕ β) = u)).card) = 0 := by
      apply Finset.sum_eq_zero
      intro w₁ _
      apply Finset.sum_eq_zero
      intro i _
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w₂ _ h
      exact hu ⟨chekanovSpliceWord w₁ i w₂, h⟩
    rw [hzero]
    exact Even.zero

public section

/-- Elementary stabilization of a `LegendrianDiskComplex` at degree `k`, adding two crossings
`Sum.inr true` (degree `k`) and `Sum.inr false` (degree `k - 1`) with `∂(true) = false`. -/
@[expose]
def chekanovStabilizeComplex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) (k : ZMod (2 * C.rot.natAbs)) :
    LegendrianDiskComplex (ι ⊕ Bool) where
  rot := C.rot
  deg := Sum.elim C.deg (fun b ↦ if b then k else k - 1)
  disks := Sum.elim
    (fun x ↦ (C.disks x).image (List.map Sum.inl))
    (fun b ↦ if b then {[Sum.inr false]} else ∅)
  deg_disk := by
    intro x w hw
    cases x with
    | inl a =>
      simp only [Sum.elim_inl, Finset.mem_image] at hw
      rcases hw with ⟨w₀, hw₀, rfl⟩
      rw [chekanovWordDeg_map]
      exact C.deg_disk a w₀ hw₀
    | inr b =>
      cases b
      · simp at hw
      · simp only [Sum.elim_inr, ↓reduceIte, Finset.mem_singleton] at hw
        subst hw
        simp
  brokenDisk_even := by
    intro x u
    cases x with
    | inl a => exact brokenDisk_even_sumElim_inl C _ a u
    | inr b =>
      cases b
      · rw [chekanovBrokenDiskCount_def]; simp
      · rw [chekanovBrokenDiskCount_def]; simp

@[simp]
theorem chekanovStabilizeComplex_rot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) (k : ZMod (2 * C.rot.natAbs)) :
    (chekanovStabilizeComplex C k).rot = C.rot := rfl

/-- Iterated stabilization adding `n` elementary stabilizing pairs with top degrees `ks`. -/
@[expose]
def chekanovStabilizeMany.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) {n : ℕ} (ks : Fin n → ZMod (2 * C.rot.natAbs)) :
    LegendrianDiskComplex (ι ⊕ ULift.{u} (Fin n × Bool)) where
  rot := C.rot
  deg := Sum.elim C.deg (fun p ↦ if p.down.2 then ks p.down.1 else ks p.down.1 - 1)
  disks := Sum.elim
    (fun x ↦ (C.disks x).image (List.map Sum.inl))
    (fun p ↦ if p.down.2 then {[Sum.inr ⟨(p.down.1, false)⟩]} else ∅)
  deg_disk := by
    intro x w hw
    cases x with
    | inl a =>
      simp only [Sum.elim_inl, Finset.mem_image] at hw
      rcases hw with ⟨w₀, hw₀, rfl⟩
      rw [chekanovWordDeg_map]
      exact C.deg_disk a w₀ hw₀
    | inr p =>
      rcases p with ⟨⟨j, b⟩⟩
      cases b
      · simp at hw
      · simp only [Sum.elim_inr, ↓reduceIte, Finset.mem_singleton] at hw
        subst hw
        simp
  brokenDisk_even := by
    intro x u
    cases x with
    | inl a => exact brokenDisk_even_sumElim_inl C _ a u
    | inr p =>
      rcases p with ⟨⟨j, b⟩⟩
      cases b
      · rw [chekanovBrokenDiskCount_def]; simp
      · rw [chekanovBrokenDiskCount_def]; simp

@[simp]
theorem chekanovStabilizeMany_rot.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) {n : ℕ} (ks : Fin n → ZMod (2 * C.rot.natAbs)) :
    (chekanovStabilizeMany C ks).rot = C.rot := rfl

/-- Stable tame equivalence: two `LegendrianDiskComplex`es become tame-isomorphic after
finitely many elementary stabilizations. -/
def ChekanovStableTameEquiv.{u} {ι₁ ι₂ : Type u} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (C₁ : LegendrianDiskComplex ι₁) (C₂ : LegendrianDiskComplex ι₂) : Prop :=
  ∃ (n₁ n₂ : ℕ) (ks₁ : Fin n₁ → ZMod (2 * C₁.rot.natAbs))
    (ks₂ : Fin n₂ → ZMod (2 * C₂.rot.natAbs)),
    Nonempty (TameIso (chekanovStabilizeMany C₁ ks₁) (chekanovStabilizeMany C₂ ks₂))

end

private noncomputable def restrictStabilizeManyAug.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) {n : ℕ} (ks : Fin n → ZMod (2 * C.rot.natAbs))
    (ε' : Augmentation (chekanovStabilizeMany C ks)) : Augmentation C where
  toAlgHom :=
    ε'.toAlgHom.comp (FreeAlgebra.lift (ZMod 2) (fun x ↦ FreeAlgebra.ι (ZMod 2) (Sum.inl x)))
  map_diff a := by
    let inL : FreeAlgebra (ZMod 2) ι →ₐ[ZMod 2]
        FreeAlgebra (ZMod 2) (ι ⊕ ULift.{u} (Fin n × Bool)) :=
      FreeAlgebra.lift (ZMod 2) (fun x ↦ FreeAlgebra.ι (ZMod 2) (Sum.inl x))
    have hcomm :
        ∀ b, inL (chekanovDiff C b) = chekanovDiff (chekanovStabilizeMany C ks) (inL b) := by
      intro b
      induction b using FreeAlgebra.induction with
      | grade0 r =>
        rw [Algebra.algebraMap_eq_smul_one, map_smul, chekanovDiff_one, smul_zero, map_zero,
          map_smul, map_one, map_smul, chekanovDiff_one, smul_zero]
      | grade1 x =>
        rw [chekanovDiff_ι, map_sum]
        have hx : inL (FreeAlgebra.ι (ZMod 2) x) = FreeAlgebra.ι (ZMod 2) (Sum.inl x) := by
          simp [inL]
        rw [hx, chekanovDiff_ι]
        change ∑ w ∈ C.disks x, inL (chekanovWordProd w) =
          ∑ w ∈ (C.disks x).image (List.map Sum.inl), chekanovWordProd w
        have hinj : Function.Injective (List.map (Sum.inl : ι → ι ⊕ ULift.{u} (Fin n × Bool))) :=
          List.map_injective_iff.mpr Sum.inl_injective
        rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
        have hword : ∀ w : List ι, inL (chekanovWordProd w) = chekanovWordProd (w.map Sum.inl) := by
          intro w
          induction w with
          | nil => simp
          | cons y t ih => simp [inL, ih]
        apply Finset.sum_congr rfl
        intro w _
        exact hword w
      | mul a₁ a₂ ha₁ ha₂ =>
        rw [chekanovDiff_mul, map_add, map_mul, map_mul, ha₁, ha₂, map_mul, chekanovDiff_mul]
      | add a₁ a₂ ha₁ ha₂ =>
        rw [map_add, map_add, map_add, map_add, ha₁, ha₂]
    change ε'.toAlgHom (inL (chekanovDiff C a)) = 0
    rw [hcomm a, ε'.map_diff]
  map_deg_ne_zero x hx := by
    simp only [AlgHom.comp_apply, FreeAlgebra.lift_ι_apply]
    exact ε'.map_deg_ne_zero (Sum.inl x) hx

private noncomputable def extendStabilizeManyAug.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) {n : ℕ} (ks : Fin n → ZMod (2 * C.rot.natAbs))
    (ε : Augmentation C) : Augmentation (chekanovStabilizeMany C ks) where
  toAlgHom := FreeAlgebra.lift (ZMod 2)
    (Sum.elim (fun x ↦ ε.toAlgHom (FreeAlgebra.ι (ZMod 2) x)) (fun _ ↦ 0))
  map_diff a := by
    let ε' : FreeAlgebra (ZMod 2) (ι ⊕ ULift.{u} (Fin n × Bool)) →ₐ[ZMod 2] ZMod 2 :=
      FreeAlgebra.lift (ZMod 2)
        (Sum.elim (fun x ↦ ε.toAlgHom (FreeAlgebra.ι (ZMod 2) x)) (fun _ ↦ 0))
    have hkill : ∀ x : ι ⊕ ULift.{u} (Fin n × Bool),
        ε' (chekanovDiff (chekanovStabilizeMany C ks) (FreeAlgebra.ι (ZMod 2) x)) = 0 := by
      intro x
      cases x with
      | inl y =>
        rw [chekanovDiff_ι, map_sum]
        have hinj : Function.Injective (List.map (Sum.inl : ι → ι ⊕ ULift.{u} (Fin n × Bool))) :=
          List.map_injective_iff.mpr Sum.inl_injective
        change ∑ w ∈ (C.disks y).image (List.map Sum.inl), ε' (chekanovWordProd w) = 0
        rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
        have hEq :
            ∀ w : List ι, ε' (chekanovWordProd (w.map Sum.inl)) =
              ε.toAlgHom (chekanovWordProd w) := by
          intro w
          induction w with
          | nil => simp
          | cons z t ih => simp [ε', ih]
        simp_rw [hEq, ← map_sum, ← chekanovDiff_ι]
        exact ε.map_diff _
      | inr p =>
        rcases p with ⟨⟨j, b⟩⟩
        cases b
        · simp [chekanovStabilizeMany]
        · simp [chekanovStabilizeMany, ε']
    induction a using FreeAlgebra.induction with
    | grade0 r =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, chekanovDiff_one, smul_zero, map_zero]
    | grade1 x => exact hkill x
    | mul a₁ a₂ ha₁ ha₂ =>
      rw [chekanovDiff_mul, map_add, map_mul, map_mul, ha₁, ha₂, mul_zero, zero_mul, add_zero]
    | add a₁ a₂ ha₁ ha₂ =>
      rw [map_add, map_add, ha₁, ha₂, add_zero]
  map_deg_ne_zero x hx := by
    cases x with
    | inl y => simpa using ε.map_deg_ne_zero y hx
    | inr p => simp

private theorem linearizedPoincare_stabilizeMany.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) {n : ℕ} (ks : Fin n → ZMod (2 * C.rot.natAbs))
    (ε' : Augmentation (chekanovStabilizeMany C ks)) (j : ZMod (2 * C.rot.natAbs)) :
    chekanovLinearizedPoincare (chekanovStabilizeMany C ks) ε' j =
      chekanovLinearizedPoincare C (restrictStabilizeManyAug C ks ε') j := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S := chekanovStabilizeMany C ks
  let jS : ZMod (2 * S.rot.natAbs) := j
  let ε := restrictStabilizeManyAug C ks ε'
  let β := ULift.{u} (Fin n × Bool)
  let E : ((ι ⊕ β) → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2) × (β → ZMod 2) :=
    LinearEquiv.sumArrowLequivProdArrow ι β (ZMod 2) (ZMod 2)
  let dR : (β → ZMod 2) →ₗ[ZMod 2] (β → ZMod 2) :=
    { toFun := fun w p ↦ if p.down.2 then 0 else w ⟨(p.down.1, true)⟩
      map_add' := fun u v ↦ by ext ⟨⟨i, b⟩⟩; cases b <;> simp
      map_smul' := fun c u ↦ by ext ⟨⟨i, b⟩⟩; cases b <;> simp }
  let degR : β → ZMod (2 * C.rot.natAbs) :=
    fun p ↦ if p.down.2 then ks p.down.1 else ks p.down.1 - 1
  have hε_inl :
      ∀ y : ι, ε'.toAlgHom (FreeAlgebra.ι (ZMod 2) (Sum.inl y)) =
        ε.toAlgHom (FreeAlgebra.ι (ZMod 2) y) := by
    intro y
    simp [ε, restrictStabilizeManyAug]
  have hL_inl :
      ∀ w : List ι,
        chekanovLinProj ε'.toAlgHom (chekanovWordProd (w.map Sum.inl)) =
          Sum.elim (chekanovLinProj ε.toAlgHom (chekanovWordProd w)) (fun _ ↦ 0) := by
    intro w
    induction w with
    | nil =>
      ext x; cases x <;> simp
    | cons y t ih =>
      have hεw :
          ∀ u : List ι, ε'.toAlgHom (chekanovWordProd (u.map Sum.inl)) =
            ε.toAlgHom (chekanovWordProd u) := by
        intro u
        induction u with
        | nil => simp
        | cons z r ihr =>
          simp only [List.map_cons, chekanovWordProd_cons, map_mul, ihr, hε_inl]
      simp only [List.map_cons, chekanovWordProd_cons, chekanovLinProj_mul, chekanovLinProj_ι,
        ih, hεw, hε_inl]
      ext x
      cases x with
      | inl z => simp [Pi.single_apply]
      | inr p => simp
  have hd_eq :
      ∀ v : (ι ⊕ β) → ZMod 2,
        E (chekanovLinearizedDiff S ε' v) =
          (chekanovLinearizedDiff C ε (E v).1, dR (E v).2) := by
    intro v
    have hbasis : v = ∑ x : ι ⊕ β, v x • Pi.single x (1 : ZMod 2) := by
      ext z; simp [Finset.sum_apply, Pi.single_apply]
    rw [hbasis, map_sum, map_sum, map_sum]
    have hprod_sum :
        (chekanovLinearizedDiff C ε (∑ x : ι ⊕ β, E (v x • Pi.single x 1)).1,
          dR (∑ x : ι ⊕ β, E (v x • Pi.single x 1)).2) =
        ∑ x : ι ⊕ β,
          (chekanovLinearizedDiff C ε (E (v x • Pi.single x 1)).1,
            dR (E (v x • Pi.single x 1)).2) := by
      apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum, map_sum]
    rw [hprod_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd]
    rw [← Prod.smul_mk]
    congr 1
    cases x with
    | inl y =>
      rw [chekanovLinearizedDiff_single, chekanovDiff_ι]
      have hinj : Function.Injective (List.map (Sum.inl : ι → ι ⊕ β)) :=
        List.map_injective_iff.mpr Sum.inl_injective
      have hsum :
          chekanovLinProj ε'.toAlgHom (∑ w ∈ S.disks (Sum.inl y), chekanovWordProd w) =
            Sum.elim (chekanovLinearizedDiff C ε (Pi.single y 1)) (fun _ ↦ 0) := by
        rw [map_sum, chekanovLinearizedDiff_single, chekanovDiff_ι, map_sum]
        change ∑ w ∈ (C.disks y).image (List.map Sum.inl),
            chekanovLinProj ε'.toAlgHom (chekanovWordProd w) = _
        rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
        simp_rw [hL_inl]
        ext z
        cases z <;> simp [Finset.sum_apply]
      rw [hsum]
      have hE1 : (E (Pi.single (Sum.inl y) (1 : ZMod 2))).1 = Pi.single y 1 := by
        ext z; simp [E, LinearEquiv.sumArrowLequivProdArrow, Pi.single_apply]
      have hE2 : (E (Pi.single (Sum.inl y) (1 : ZMod 2))).2 = 0 := by
        ext ⟨⟨i, b⟩⟩; simp [E, LinearEquiv.sumArrowLequivProdArrow]
      rw [hE1, hE2, map_zero]
      ext z
      · rfl
      · rfl
    | inr p =>
      rcases p with ⟨⟨i, b⟩⟩
      cases b
      · rw [chekanovLinearizedDiff_single, chekanovDiff_ι]
        have hdisk : S.disks (Sum.inr ⟨(i, false)⟩) = ∅ := rfl
        rw [hdisk, Finset.sum_empty, map_zero, map_zero]
        have hE1 : (E (Pi.single (Sum.inr ⟨(i, false)⟩) (1 : ZMod 2))).1 = 0 := by
          ext z; simp [E, LinearEquiv.sumArrowLequivProdArrow]
        rw [hE1, map_zero]
        ext z
        · rfl
        · rcases z with ⟨⟨i', b'⟩⟩
          cases b'
          · have hne : (ULift.up (i', true) : β) ≠ ULift.up (i, false) := fun h ↦
              Bool.noConfusion (congrArg (fun p : β ↦ p.down.2) h)
            simp [E, LinearEquiv.sumArrowLequivProdArrow, dR, hne]
          · simp [E, LinearEquiv.sumArrowLequivProdArrow, dR]
      · rw [chekanovLinearizedDiff_single, chekanovDiff_ι]
        have hdisk : S.disks (Sum.inr ⟨(i, true)⟩) = {[Sum.inr ⟨(i, false)⟩]} := rfl
        rw [hdisk, Finset.sum_singleton, chekanovWordProd_cons, chekanovWordProd_nil, mul_one,
          chekanovLinProj_ι]
        have hE1 : (E (Pi.single (Sum.inr ⟨(i, true)⟩) (1 : ZMod 2))).1 = 0 := by
          ext z; simp [E, LinearEquiv.sumArrowLequivProdArrow]
        rw [hE1, map_zero]
        ext z
        · simp [E, LinearEquiv.sumArrowLequivProdArrow]
        · rcases z with ⟨⟨i', b'⟩⟩
          cases b'
          · have hiff : ∀ b₀ : Bool, ((ULift.up (i', b₀) : β) = ULift.up (i, b₀)) ↔ i' = i :=
              fun _ ↦ ⟨fun h ↦ congrArg (fun p : β ↦ p.down.1) h, fun h ↦ by subst h; rfl⟩
            simp [E, LinearEquiv.sumArrowLequivProdArrow, dR, Pi.single_apply, hiff]
          · simp [E, LinearEquiv.sumArrowLequivProdArrow, dR]
  let ZR : Submodule (ZMod 2) (β → ZMod 2) :=
    chekanovGenGradedSubspace degR j ⊓ LinearMap.ker dR
  let BR : Submodule (ZMod 2) (β → ZMod 2) :=
    (chekanovGenGradedSubspace degR (j + 1)).map dR
  have hZR_eq_BR : ZR = BR := by
    ext w
    simp only [ZR, BR, Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_map,
      mem_chekanovGenGradedSubspace_iff]
    constructor
    · rintro ⟨hw_deg, hw_ker⟩
      let u : β → ZMod 2 := fun p ↦ if p.down.2 then w ⟨(p.down.1, false)⟩ else 0
      refine ⟨u, ?_, ?_⟩
      · intro p hp
        rcases p with ⟨⟨i, b⟩⟩
        cases b
        · simp [u]
        · simp only [u, ↓reduceIte]
          apply hw_deg ⟨(i, false)⟩
          intro h
          apply hp
          change ks i = j + 1
          have h' : ks i - 1 = j := h
          rw [← h', sub_add_cancel]
      · ext ⟨⟨i, b⟩⟩
        cases b
        · simp [dR, u]
        · have h0 := congrFun hw_ker ⟨(i, false)⟩
          simp only [dR, LinearMap.coe_mk, AddHom.coe_mk, Bool.false_eq_true, ↓reduceIte,
            Pi.zero_apply] at h0
          simp [dR, h0]
    · rintro ⟨u, hu_deg, rfl⟩
      refine ⟨?_, ?_⟩
      · intro p hp
        rcases p with ⟨⟨i, b⟩⟩
        cases b
        · simp only [dR, LinearMap.coe_mk, AddHom.coe_mk, Bool.false_eq_true, ↓reduceIte]
          apply hu_deg ⟨(i, true)⟩
          intro h
          apply hp
          change ks i - 1 = j
          have h' : ks i = j + 1 := h
          rw [h', add_sub_cancel_right]
        · simp [dR]
      · ext ⟨⟨i, b⟩⟩
        cases b <;> simp [dR]
  have hZmap :
      (chekanovLinearizedCycles S ε' jS).map E.toLinearMap =
        (chekanovLinearizedCycles C ε j).prod ZR := by
    ext ⟨u, w⟩
    simp only [Submodule.mem_map, Submodule.mem_prod, chekanovLinearizedCycles_def,
      Submodule.mem_inf, LinearMap.mem_ker, ZR, mem_chekanovGenGradedSubspace_iff]
    constructor
    · rintro ⟨v, ⟨hv_deg, hv_ker⟩, huv⟩
      have hEv : E v = (u, w) := huv
      have hker := hd_eq v
      rw [hv_ker, map_zero, hEv] at hker
      have hker1 : chekanovLinearizedDiff C ε u = 0 := (Prod.mk.inj hker).1.symm
      have hker2 : dR w = 0 := (Prod.mk.inj hker).2.symm
      refine ⟨⟨?_, hker1⟩, ⟨?_, hker2⟩⟩
      · intro x hx
        have h1 : u x = v (Sum.inl x) := congrFun (Prod.mk.inj hEv).1.symm x
        rw [h1]
        exact hv_deg (Sum.inl x) hx
      · intro p hp
        have h2 : w p = v (Sum.inr p) := congrFun (Prod.mk.inj hEv).2.symm p
        rw [h2]
        exact hv_deg (Sum.inr p) hp
    · rintro ⟨⟨hu_deg, hu_ker⟩, ⟨hw_deg, hw_ker⟩⟩
      refine ⟨E.symm (u, w), ⟨?_, ?_⟩, E.apply_symm_apply _⟩
      · intro x hx
        cases x with
        | inl y => exact hu_deg y hx
        | inr p => exact hw_deg p hx
      · apply E.injective
        rw [hd_eq, E.apply_symm_apply, hu_ker, hw_ker, map_zero]
        rfl
  have hBmap :
      (chekanovLinearizedBoundaries S ε' jS).map E.toLinearMap =
        (chekanovLinearizedBoundaries C ε j).prod BR := by
    ext ⟨u, w⟩
    simp only [Submodule.mem_map, Submodule.mem_prod, chekanovLinearizedBoundaries_def, BR,
      mem_chekanovGenGradedSubspace_iff]
    constructor
    · rintro ⟨_, ⟨v, hv_deg, rfl⟩, huv⟩
      have hEv : E (chekanovLinearizedDiff S ε' v) = (u, w) := huv
      rw [hd_eq] at hEv
      refine ⟨⟨(E v).1, ?_, (Prod.mk.inj hEv).1⟩, ⟨(E v).2, ?_, (Prod.mk.inj hEv).2⟩⟩
      · intro x hx; exact hv_deg (Sum.inl x) hx
      · intro p hp; exact hv_deg (Sum.inr p) hp
    · rintro ⟨⟨v₁, hv₁, rfl⟩, ⟨v₂, hv₂, rfl⟩⟩
      refine ⟨chekanovLinearizedDiff S ε' (E.symm (v₁, v₂)),
        ⟨E.symm (v₁, v₂), ?_, rfl⟩, ?_⟩
      · intro x hx
        cases x with
        | inl y => exact hv₁ y hx
        | inr p => exact hv₂ p hx
      · change E (chekanovLinearizedDiff S ε' (E.symm (v₁, v₂))) = _
        rw [hd_eq, E.apply_symm_apply]
  have hfin_prod :
      ∀ (P : Submodule (ZMod 2) (ι → ZMod 2)) (Q : Submodule (ZMod 2) (β → ZMod 2)),
        Module.finrank (ZMod 2) (P.prod Q) =
          Module.finrank (ZMod 2) P + Module.finrank (ZMod 2) Q := by
    intro P Q
    let ePQ : (P.prod Q) ≃ₗ[ZMod 2] (P × Q) :=
      { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
        invFun := fun p ↦ ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [ePQ.finrank_eq, Module.finrank_prod]
  change chekanovLinearizedPoincare S ε' jS = chekanovLinearizedPoincare C ε j
  rw [chekanovLinearizedPoincare_eq_sub, chekanovLinearizedPoincare_eq_sub]
  have hZfin :
      Module.finrank (ZMod 2) (chekanovLinearizedCycles S ε' jS) =
        Module.finrank (ZMod 2) (chekanovLinearizedCycles C ε j) +
          Module.finrank (ZMod 2) ZR := by
    rw [← LinearEquiv.finrank_map_eq E, hZmap, hfin_prod]
  have hBfin :
      Module.finrank (ZMod 2) (chekanovLinearizedBoundaries S ε' jS) =
        Module.finrank (ZMod 2) (chekanovLinearizedBoundaries C ε j) +
          Module.finrank (ZMod 2) BR := by
    rw [← LinearEquiv.finrank_map_eq E, hBmap, hfin_prod]
  rw [hZfin, hBfin, hZR_eq_BR]
  omega

public section

/-- Iterated stabilization preserves the Chekanov invariant `chekanovPoincareSet`. -/
theorem chekanovPoincareSet_stabilizeMany.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) {n : ℕ} (ks : Fin n → ZMod (2 * C.rot.natAbs)) :
    chekanovPoincareSet (chekanovStabilizeMany C ks) = chekanovPoincareSet C := by
  refine Set.ext fun (P : ZMod (2 * C.rot.natAbs) → ℕ) ↦ ?_
  have h1 := mem_chekanovPoincareSet_iff (chekanovStabilizeMany C ks) P
  have h2 := mem_chekanovPoincareSet_iff C P
  refine h1.trans (Iff.trans ?_ h2.symm)
  constructor
  · rintro ⟨ε', rfl⟩
    refine ⟨restrictStabilizeManyAug C ks ε', ?_⟩
    funext j
    exact (linearizedPoincare_stabilizeMany C ks ε' j).symm
  · rintro ⟨ε, rfl⟩
    refine ⟨extendStabilizeManyAug C ks ε, ?_⟩
    funext j
    have hres : restrictStabilizeManyAug C ks (extendStabilizeManyAug C ks ε) = ε := by
      apply Augmentation.ext
      intro x
      simp [restrictStabilizeManyAug, extendStabilizeManyAug]
    simpa [hres] using linearizedPoincare_stabilizeMany C ks (extendStabilizeManyAug C ks ε) j

/-- Elementary stabilization preserves the Chekanov invariant `chekanovPoincareSet`. -/
theorem chekanovPoincareSet_stabilize.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) (k : ZMod (2 * C.rot.natAbs)) :
    chekanovPoincareSet (chekanovStabilizeComplex C k) = chekanovPoincareSet C := by
  let e : ι ⊕ Bool ≃ ι ⊕ ULift.{u} (Fin 1 × Bool) :=
    Equiv.sumCongr (Equiv.refl ι)
      { toFun := fun b ↦ ⟨(0, b)⟩
        invFun := fun p ↦ p.down.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨i, b⟩⟩ ↦ by fin_cases i; rfl }
  let T : TameIso (chekanovStabilizeComplex C k) (chekanovStabilizeMany C ![k]) :=
    { hrot := rfl
      equiv := chekanovRelabelEquiv e
      isTame := ChekanovIsTameAlgEquiv.relabel e (by
        intro x
        cases x with
        | inl y => rfl
        | inr b => cases b <;> rfl)
      comm_diff := by
        intro a
        induction a using FreeAlgebra.induction with
        | grade0 r =>
          rw [Algebra.algebraMap_eq_smul_one, map_smul, chekanovDiff_one, smul_zero, map_zero,
            map_smul, map_one, map_smul, chekanovDiff_one, smul_zero]
        | grade1 x =>
          rw [chekanovDiff_ι, map_sum, chekanovRelabelEquiv_ι, chekanovDiff_ι]
          cases x with
          | inl y =>
            have hinj1 : Function.Injective (List.map (Sum.inl : ι → ι ⊕ Bool)) :=
              List.map_injective_iff.mpr Sum.inl_injective
            have hinj2 :
                Function.Injective (List.map (Sum.inl : ι → ι ⊕ ULift.{u} (Fin 1 × Bool))) :=
              List.map_injective_iff.mpr Sum.inl_injective
            change ∑ w ∈ (C.disks y).image (List.map Sum.inl),
                chekanovRelabelEquiv e (chekanovWordProd w) =
              ∑ w ∈ (C.disks y).image (List.map Sum.inl), chekanovWordProd w
            rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj1 h),
              Finset.sum_image (fun _ _ _ _ h ↦ hinj2 h)]
            have hword : ∀ w : List ι,
                chekanovRelabelEquiv e (chekanovWordProd (w.map Sum.inl)) =
                  chekanovWordProd (w.map Sum.inl) := by
              intro w
              induction w with
              | nil => simp
              | cons z t ih => simp [e, ih]
            apply Finset.sum_congr rfl
            intro w _
            exact hword w
          | inr b =>
            cases b
            · simp [chekanovStabilizeComplex, chekanovStabilizeMany, e]
            · simp [chekanovStabilizeComplex, chekanovStabilizeMany, e]
        | mul a₁ a₂ ha₁ ha₂ =>
          rw [chekanovDiff_mul, map_add, map_mul, map_mul, ha₁, ha₂, map_mul, chekanovDiff_mul]
        | add a₁ a₂ ha₁ ha₂ =>
          rw [map_add, map_add, map_add, map_add, ha₁, ha₂] }
  have h1 := chekanovPoincareSet_of_tameIso T rfl
  rw [chekanovPoincareSet_stabilizeMany] at h1
  exact h1

/-- Stable tame equivalence preserves the Chekanov invariant `chekanovPoincareSet`. -/
theorem chekanovPoincareSet_of_stableTameEquiv.{u} {ι₁ ι₂ : Type u}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {C₁ : LegendrianDiskComplex ι₁} {C₂ : LegendrianDiskComplex ι₂}
    (h : ChekanovStableTameEquiv C₁ C₂) (hrot : C₁.rot = C₂.rot) :
    chekanovPoincareSet C₁ =
      (fun P k ↦ P (hrot.symm ▸ k)) ⁻¹' chekanovPoincareSet C₂ := by
  rcases h with ⟨n₁, n₂, ks₁, ks₂, ⟨T⟩⟩
  have hT := chekanovPoincareSet_of_tameIso T hrot
  rw [chekanovPoincareSet_stabilizeMany, chekanovPoincareSet_stabilizeMany] at hT
  exact hT

end

/-! #### Chekanov's `m(5_2)` Legendrian Pair and Separation Theorem -/

public section

attribute [-instance] ZMod.instField in
/-- Combinatorial Thurston–Bennequin number `∑ x, (-1)^{deg x}` of a `LegendrianDiskComplex`. -/
def chekanovThurstonBennequin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) : ℤ :=
  ∑ x : ι,
    if ZMod.castHom (dvd_mul_right 2 C.rot.natAbs) (ZMod 2) (C.deg x) = 0 then 1 else -1

/-- First Chekanov 9-crossing Legendrian representative of `m(5_2)` (`rot = 0`, `tb = 1`),
with generators `a₁,a₂,a₃,a₄` (degree `1`) and `b₁,b₂,b₃,b₄,b₅` (degree `0`). -/
@[expose]
def chekanovM52A : LegendrianDiskComplex (Fin 9) where
  rot := 0
  deg := ![1, 1, 1, 1, 0, 0, 0, 0, 0]
  disks := ![{[], [4], [6], [4, 5, 6]}, {[], [4], [6], [6, 5, 4]},
    {[5], [7, 8]}, {[], [4], [8, 7]}, ∅, ∅, ∅, ∅, ∅]
  deg_disk := by
    intro x w hw
    fin_cases x
    · change w ∈ ({[], [4], [6], [4, 5, 6]} : Finset (List (Fin 9))) at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> simp
    · change w ∈ ({[], [4], [6], [6, 5, 4]} : Finset (List (Fin 9))) at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> simp
    · change w ∈ ({[5], [7, 8]} : Finset (List (Fin 9))) at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp
    · change w ∈ ({[], [4], [8, 7]} : Finset (List (Fin 9))) at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> simp
    · exact absurd hw (by simp)
    · exact absurd hw (by simp)
    · exact absurd hw (by simp)
    · exact absurd hw (by simp)
    · exact absurd hw (by simp)
  brokenDisk_even := by
    intro x u
    have hzero : chekanovBrokenDiskCount
        (![{[], [4], [6], [4, 5, 6]}, {[], [4], [6], [6, 5, 4]},
          {[5], [7, 8]}, {[], [4], [8, 7]}, ∅, ∅, ∅, ∅, ∅] : Fin 9 → Finset (List (Fin 9))) x u =
        0 := by
      rw [chekanovBrokenDiskCount_def]
      fin_cases x <;> simp [Fin.sum_univ_three]
    rw [hzero]
    exact Even.zero

/-- Second Chekanov 9-crossing Legendrian representative of `m(5_2)` (`rot = 0`, `tb = 1`),
with generators `a₁,a₂,a₃,a₄` (degree `1`), `b₁,b₂,b₃` (degree `0`), and `c₊, c₋`
(degrees `+2, -2`). -/
@[expose]
def chekanovM52B : LegendrianDiskComplex (Fin 9) where
  rot := 0
  deg := ![1, 1, 1, 1, 0, 0, 0, 2, -2]
  disks := ![{[], [4], [6], [4, 5, 6]}, {[], [4], [6], [6, 5, 4]},
    {[5], [7, 8]}, {[], [4], [8, 7]}, ∅, ∅, ∅, ∅, ∅]
  deg_disk := by
    intro x w hw
    fin_cases x
    · change w ∈ ({[], [4], [6], [4, 5, 6]} : Finset (List (Fin 9))) at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> simp
    · change w ∈ ({[], [4], [6], [6, 5, 4]} : Finset (List (Fin 9))) at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> simp
    · change w ∈ ({[5], [7, 8]} : Finset (List (Fin 9))) at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp
    · change w ∈ ({[], [4], [8, 7]} : Finset (List (Fin 9))) at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> simp
    · exact absurd hw (by simp)
    · exact absurd hw (by simp)
    · exact absurd hw (by simp)
    · exact absurd hw (by simp)
    · exact absurd hw (by simp)
  brokenDisk_even := by
    intro x u
    have hzero : chekanovBrokenDiskCount
        (![{[], [4], [6], [4, 5, 6]}, {[], [4], [6], [6, 5, 4]},
          {[5], [7, 8]}, {[], [4], [8, 7]}, ∅, ∅, ∅, ∅, ∅] : Fin 9 → Finset (List (Fin 9))) x u =
        0 := by
      rw [chekanovBrokenDiskCount_def]
      fin_cases x <;> simp [Fin.sum_univ_three]
    rw [hzero]
    exact Even.zero

end

private theorem finrank_genGradedSubspace {ι : Type*} [Fintype ι] {m : ℕ}
    (deg : ι → ZMod m) (k : ZMod m) :
    Module.finrank (ZMod 2) (chekanovGenGradedSubspace deg k) =
      (Finset.univ.filter (fun x : ι ↦ deg x = k)).card := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let E : chekanovGenGradedSubspace deg k ≃ₗ[ZMod 2] ({x : ι // deg x = k} → ZMod 2) :=
    { toFun := fun v x ↦ v.1 x.1
      invFun := fun f ↦
        ⟨fun x ↦ if h : deg x = k then f ⟨x, h⟩ else 0, by
          rw [mem_chekanovGenGradedSubspace_iff]
          intro x hx; simp [hx]⟩
      left_inv := fun v ↦ by
        ext x
        by_cases hx : deg x = k
        · simp [hx]
        · simp [hx, (mem_chekanovGenGradedSubspace_iff deg k v.1).mp v.2 x hx]
      right_inv := fun f ↦ by ext ⟨x, hx⟩; simp [hx]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [E.finrank_eq, Module.finrank_pi_fintype]
  simp [Fintype.card_subtype]

private theorem m52_aug_equations {C : LegendrianDiskComplex (Fin 9)}
    (hdisks : C.disks = ![{[], [4], [6], [4, 5, 6]}, {[], [4], [6], [6, 5, 4]},
      {[5], [7, 8]}, {[], [4], [8, 7]}, ∅, ∅, ∅, ∅, ∅])
    (ε : Augmentation C) :
    let β₁ := ε.toAlgHom (FreeAlgebra.ι (ZMod 2) (4 : Fin 9))
    let β₂ := ε.toAlgHom (FreeAlgebra.ι (ZMod 2) (5 : Fin 9))
    let β₃ := ε.toAlgHom (FreeAlgebra.ι (ZMod 2) (6 : Fin 9))
    let γ₁ := ε.toAlgHom (FreeAlgebra.ι (ZMod 2) (7 : Fin 9))
    let γ₂ := ε.toAlgHom (FreeAlgebra.ι (ZMod 2) (8 : Fin 9))
    1 + β₁ + β₃ + β₁ * β₂ * β₃ = 0 ∧ β₂ + γ₁ * γ₂ = 0 ∧ 1 + β₁ + γ₂ * γ₁ = 0 := by
  have h0 := ε.map_diff (FreeAlgebra.ι (ZMod 2) (0 : Fin 9))
  have h2 := ε.map_diff (FreeAlgebra.ι (ZMod 2) (2 : Fin 9))
  have h3 := ε.map_diff (FreeAlgebra.ι (ZMod 2) (3 : Fin 9))
  rw [chekanovDiff_ι, hdisks] at h0 h2 h3
  change ε.toAlgHom (∑ w ∈ ({[], [4], [6], [4, 5, 6]} : Finset (List (Fin 9))),
    chekanovWordProd w) = 0 at h0
  change ε.toAlgHom (∑ w ∈ ({[5], [7, 8]} : Finset (List (Fin 9))),
    chekanovWordProd w) = 0 at h2
  change ε.toAlgHom (∑ w ∈ ({[], [4], [8, 7]} : Finset (List (Fin 9))),
    chekanovWordProd w) = 0 at h3
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at h0
  rw [Finset.sum_insert (by decide), Finset.sum_singleton] at h2
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h3
  simp only [map_add, chekanovWordProd_nil, chekanovWordProd_cons, map_one, map_mul,
    mul_one] at h0 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · simpa [add_assoc, mul_assoc] using h0
  · exact h2
  · simpa [add_assoc] using h3

private noncomputable def mkM52Aug {C : LegendrianDiskComplex (Fin 9)}
    (hdisks : C.disks = ![{[], [4], [6], [4, 5, 6]}, {[], [4], [6], [6, 5, 4]},
      {[5], [7, 8]}, {[], [4], [8, 7]}, ∅, ∅, ∅, ∅, ∅])
    (val : Fin 9 → ZMod 2)
    (hdeg : ∀ x, C.deg x ≠ 0 → val x = 0)
    (h0 : 1 + val 4 + val 6 + val 4 * val 5 * val 6 = 0)
    (h2 : val 5 + val 7 * val 8 = 0)
    (h3 : 1 + val 4 + val 8 * val 7 = 0) : Augmentation C where
  toAlgHom := FreeAlgebra.lift (ZMod 2) val
  map_diff a := by
    let φ := FreeAlgebra.lift (ZMod 2) val
    have hkill : ∀ x : Fin 9, φ (chekanovDiff C (FreeAlgebra.ι (ZMod 2) x)) = 0 := by
      intro x
      rw [chekanovDiff_ι, hdisks]
      fin_cases x
      · change φ (∑ w ∈ ({[], [4], [6], [4, 5, 6]} : Finset (List (Fin 9))),
          chekanovWordProd w) = 0
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [map_add, chekanovWordProd_nil, chekanovWordProd_cons, map_one, map_mul,
          mul_one, φ, FreeAlgebra.lift_ι_apply]
        simpa [add_assoc, mul_assoc] using h0
      · change φ (∑ w ∈ ({[], [4], [6], [6, 5, 4]} : Finset (List (Fin 9))),
          chekanovWordProd w) = 0
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [map_add, chekanovWordProd_nil, chekanovWordProd_cons, map_one, map_mul,
          mul_one, φ, FreeAlgebra.lift_ι_apply]
        have hcomm : val 6 * (val 5 * val 4) = val 4 * val 5 * val 6 := by ring
        rw [hcomm]
        simpa [add_assoc, mul_assoc] using h0
      · change φ (∑ w ∈ ({[5], [7, 8]} : Finset (List (Fin 9))),
          chekanovWordProd w) = 0
        rw [Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [map_add, chekanovWordProd_cons, chekanovWordProd_nil, map_mul, mul_one,
          φ, FreeAlgebra.lift_ι_apply]
        exact h2
      · change φ (∑ w ∈ ({[], [4], [8, 7]} : Finset (List (Fin 9))),
          chekanovWordProd w) = 0
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [map_add, chekanovWordProd_nil, chekanovWordProd_cons, map_one, map_mul,
          mul_one, φ, FreeAlgebra.lift_ι_apply]
        simpa [add_assoc] using h3
      · simp
      · simp
      · simp
      · simp
      · simp
    induction a using FreeAlgebra.induction with
    | grade0 r =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, chekanovDiff_one, smul_zero, map_zero]
    | grade1 x => exact hkill x
    | mul a₁ a₂ ha₁ ha₂ =>
      rw [chekanovDiff_mul, map_add, map_mul, map_mul, ha₁, ha₂, mul_zero, zero_mul, add_zero]
    | add a₁ a₂ ha₁ ha₂ =>
      rw [map_add, map_add, ha₁, ha₂, add_zero]
  map_deg_ne_zero x hx := by
    simpa using hdeg x hx

private theorem m52_linDiff_deg1_cycles {C : LegendrianDiskComplex (Fin 9)}
    (hdisks : C.disks = ![{[], [4], [6], [4, 5, 6]}, {[], [4], [6], [6, 5, 4]},
      {[5], [7, 8]}, {[], [4], [8, 7]}, ∅, ∅, ∅, ∅, ∅])
    (hdeg1 : ∀ x : Fin 9, C.deg x = (1 : ZMod (2 * C.rot.natAbs)) ↔ x.1 < 4)
    (ε : Augmentation C) :
    chekanovLinearizedCycles C ε 1 =
      Submodule.span (ZMod 2) {Pi.single (0 : Fin 9) 1 + Pi.single 1 1} := by
  have heqs := m52_aug_equations hdisks ε
  set β₁ := ε.toAlgHom (FreeAlgebra.ι (ZMod 2) (4 : Fin 9))
  set β₂ := ε.toAlgHom (FreeAlgebra.ι (ZMod 2) (5 : Fin 9))
  set β₃ := ε.toAlgHom (FreeAlgebra.ι (ZMod 2) (6 : Fin 9))
  set γ₁ := ε.toAlgHom (FreeAlgebra.ι (ZMod 2) (7 : Fin 9))
  set γ₂ := ε.toAlgHom (FreeAlgebra.ι (ZMod 2) (8 : Fin 9))
  have h4_zero : β₁ * β₂ = 0 :=
    (by decide : ∀ a b c d : ZMod 2, b + c * d = 0 → 1 + a + d * c = 0 → a * b = 0)
      β₁ β₂ γ₁ γ₂ heqs.2.1 heqs.2.2
  have h6 : 1 + β₁ * β₂ = 1 := by rw [h4_zero, add_zero]
  have h6' : 1 + β₂ * β₁ = 1 := by rw [mul_comm, h4_zero, add_zero]
  have hd0 :
      chekanovLinearizedDiff C ε (Pi.single 0 1) =
        (1 + β₂ * β₃) • Pi.single 4 1 + (β₁ * β₃) • Pi.single 5 1 +
          Pi.single 6 1 := by
    rw [chekanovLinearizedDiff_single, chekanovDiff_ι, hdisks]
    change chekanovLinProj ε.toAlgHom
        (∑ w ∈ ({[], [4], [6], [4, 5, 6]} : Finset (List (Fin 9))), chekanovWordProd w) = _
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [map_add, chekanovWordProd_nil, chekanovWordProd_cons, chekanovLinProj_one,
      chekanovLinProj_mul, chekanovLinProj_ι, mul_one, map_mul, zero_add, smul_add, smul_smul]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, β₁, β₂, β₃]
    fin_cases i <;>
      simp only [Fin.isValue, Fin.reduceFinMk, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
        mul_zero, mul_one, zero_add, add_zero]
    exact h6
  have hd1 :
      chekanovLinearizedDiff C ε (Pi.single 1 1) =
        chekanovLinearizedDiff C ε (Pi.single 0 1) := by
    rw [hd0, chekanovLinearizedDiff_single, chekanovDiff_ι, hdisks]
    change chekanovLinProj ε.toAlgHom
        (∑ w ∈ ({[], [4], [6], [6, 5, 4]} : Finset (List (Fin 9))), chekanovWordProd w) = _
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [map_add, chekanovWordProd_nil, chekanovWordProd_cons, chekanovLinProj_one,
      chekanovLinProj_mul, chekanovLinProj_ι, mul_one, map_mul, zero_add, smul_add, smul_smul]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, β₁, β₂, β₃]
    fin_cases i <;>
      simp only [Fin.isValue, Fin.reduceFinMk, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
        mul_zero, mul_one, zero_add, add_zero]
    · rw [mul_comm]
    · rw [mul_comm]
    · exact h6'
  have hd2 :
      chekanovLinearizedDiff C ε (Pi.single 2 1) =
        Pi.single 5 1 + γ₂ • Pi.single 7 1 + γ₁ • Pi.single 8 1 := by
    rw [chekanovLinearizedDiff_single, chekanovDiff_ι, hdisks]
    change chekanovLinProj ε.toAlgHom
        (∑ w ∈ ({[5], [7, 8]} : Finset (List (Fin 9))), chekanovWordProd w) = _
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [map_add, chekanovWordProd_cons, chekanovWordProd_nil, mul_one,
      chekanovLinProj_mul, chekanovLinProj_ι]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, γ₁, γ₂]
    fin_cases i <;> simp
  have hd3 :
      chekanovLinearizedDiff C ε (Pi.single 3 1) =
        Pi.single 4 1 + γ₂ • Pi.single 7 1 + γ₁ • Pi.single 8 1 := by
    rw [chekanovLinearizedDiff_single, chekanovDiff_ι, hdisks]
    change chekanovLinProj ε.toAlgHom
        (∑ w ∈ ({[], [4], [8, 7]} : Finset (List (Fin 9))), chekanovWordProd w) = _
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [map_add, chekanovWordProd_nil, chekanovWordProd_cons, mul_one,
      chekanovLinProj_one, chekanovLinProj_mul, chekanovLinProj_ι, zero_add]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, γ₁, γ₂]
    fin_cases i <;> simp
  have hgen_mem :
      (Pi.single (0 : Fin 9) 1 + Pi.single 1 1 : Fin 9 → ZMod 2) ∈
        chekanovLinearizedCycles C ε 1 := by
    rw [chekanovLinearizedCycles_def, Submodule.mem_inf, mem_chekanovGenGradedSubspace_iff,
      LinearMap.mem_ker]
    refine ⟨?_, ?_⟩
    · intro x hx
      have hge : ¬ x.1 < 4 := fun h ↦ hx ((hdeg1 x).mpr h)
      have hx0 : x ≠ 0 := by intro h; subst h; exact hge (by decide)
      have hx1 : x ≠ 1 := by intro h; subst h; exact hge (by decide)
      simp [Pi.single_eq_of_ne hx0, Pi.single_eq_of_ne hx1]
    · rw [map_add, hd1, add_self_zmod2]
  apply le_antisymm
  · intro v hv
    rw [chekanovLinearizedCycles_def, Submodule.mem_inf, mem_chekanovGenGradedSubspace_iff,
      LinearMap.mem_ker] at hv
    rcases hv with ⟨hv_deg, hv_ker⟩
    have hv_hi : ∀ x : Fin 9, 4 ≤ x.1 → v x = 0 := by
      intro x hx
      apply hv_deg x
      intro h
      exact Nat.not_lt.mpr hx ((hdeg1 x).mp h)
    have hdecomp :
        v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 +
            v 2 • Pi.single 2 1 + v 3 • Pi.single 3 1 := by
      ext x
      fin_cases x
      · simp
      · simp
      · simp
      · simp
      · simp [hv_hi 4 (by decide)]
      · simp [hv_hi 5 (by decide)]
      · simp [hv_hi 6 (by decide)]
      · simp [hv_hi 7 (by decide)]
      · simp [hv_hi 8 (by decide)]
    rw [hdecomp, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      hd1, hd0, hd2, hd3] at hv_ker
    have hc6 : v 0 + v 1 = 0 := by
      have h := congrFun hv_ker 6
      simpa [Pi.single_apply] using h
    have hc5 : (v 0 + v 1) * (β₁ * β₃) + v 2 = 0 := by
      have h := congrFun hv_ker 5
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.single_apply] at h
      simpa [add_mul] using h
    have hc4 : (v 0 + v 1) * (1 + β₂ * β₃) + v 3 = 0 := by
      have h := congrFun hv_ker 4
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.single_apply] at h
      simpa [add_mul] using h
    have hv2 : v 2 = 0 := by rw [hc6, zero_mul, zero_add] at hc5; exact hc5
    have hv3 : v 3 = 0 := by rw [hc6, zero_mul, zero_add] at hc4; exact hc4
    have hv10 : v 1 = v 0 := by
      have h := congrArg (v 0 + ·) hc6
      rw [← add_assoc, add_self_zmod2, zero_add, add_zero] at h
      exact h
    rw [Submodule.mem_span_singleton]
    refine ⟨v 0, ?_⟩
    rw [hdecomp, hv10, hv2, hv3]
    simp [smul_add]
  · rw [Submodule.span_singleton_le_iff_mem]
    exact hgen_mem

private theorem m52_linPoincare_compute {C : LegendrianDiskComplex (Fin 9)}
    (hrot : C.rot = 0)
    (hdisks : C.disks = ![{[], [4], [6], [4, 5, 6]}, {[], [4], [6], [6, 5, 4]},
      {[5], [7, 8]}, {[], [4], [8, 7]}, ∅, ∅, ∅, ∅, ∅])
    (hdeg1 : ∀ x : Fin 9, C.deg x = (1 : ZMod (2 * C.rot.natAbs)) ↔ x.1 < 4)
    (ε : Augmentation C) (k : ZMod (2 * C.rot.natAbs)) :
    chekanovLinearizedPoincare C ε k =
      if k = 1 then 1
      else if k = 0 then (Finset.univ.filter (fun x : Fin 9 ↦ C.deg x = 0)).card - 3
      else (Finset.univ.filter (fun x : Fin 9 ↦ C.deg x = k)).card := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd_zero_ge4 : ∀ x : Fin 9, 4 ≤ x.1 → chekanovLinearizedDiff C ε (Pi.single x 1) = 0 := by
    intro x hx
    rw [chekanovLinearizedDiff_single, chekanovDiff_ι, hdisks]
    fin_cases x <;> simp_all
  have hd_zero_of_ne1 :
      ∀ j : ZMod (2 * C.rot.natAbs), j ≠ 1 →
        ∀ v ∈ chekanovGenGradedSubspace C.deg j, chekanovLinearizedDiff C ε v = 0 := by
    intro j hj v hv
    rw [mem_chekanovGenGradedSubspace_iff] at hv
    have hbasis : v = ∑ x : Fin 9, v x • Pi.single x (1 : ZMod 2) := by
      ext z; simp [Finset.sum_apply, Pi.single_apply]
    rw [hbasis, map_sum]
    apply Finset.sum_eq_zero
    intro x _
    rw [map_smul]
    by_cases hx : x.1 < 4
    · have hdx : C.deg x = 1 := (hdeg1 x).mpr hx
      have hne : C.deg x ≠ j := by rw [hdx]; exact hj.symm
      rw [hv x hne, zero_smul]
    · rw [hd_zero_ge4 x (Nat.not_lt.mp hx), smul_zero]
  have hZ1 : Module.finrank (ZMod 2) (chekanovLinearizedCycles C ε 1) = 1 := by
    rw [m52_linDiff_deg1_cycles hdisks hdeg1 ε]
    apply finrank_span_singleton
    intro h
    have h0 := congrFun h 0
    simp at h0
  have hV1 : Module.finrank (ZMod 2) (chekanovGenGradedSubspace C.deg 1) = 4 := by
    rw [finrank_genGradedSubspace]
    have hflt :
        Finset.univ.filter (fun x : Fin 9 ↦ C.deg x = (1 : ZMod (2 * C.rot.natAbs))) =
          Finset.univ.filter (fun x : Fin 9 ↦ x.1 < 4) := by
      ext x; simp [hdeg1 x]
    rw [hflt]
    decide
  have hB0 : Module.finrank (ZMod 2) (chekanovLinearizedBoundaries C ε 0) = 3 := by
    let f : chekanovGenGradedSubspace C.deg 1 →ₗ[ZMod 2] (Fin 9 → ZMod 2) :=
      (chekanovLinearizedDiff C ε).comp (chekanovGenGradedSubspace C.deg 1).subtype
    have hrange : LinearMap.range f = chekanovLinearizedBoundaries C ε 0 := by
      ext w
      simp [f, chekanovLinearizedBoundaries_def]
    have hker :
        (LinearMap.ker f).map (chekanovGenGradedSubspace C.deg 1).subtype =
          chekanovLinearizedCycles C ε 1 := by
      ext w
      simp only [f, chekanovLinearizedCycles_def, Submodule.mem_map, LinearMap.mem_ker,
        LinearMap.comp_apply, Submodule.coe_subtype, Submodule.mem_inf,
        mem_chekanovGenGradedSubspace_iff]
      constructor
      · rintro ⟨⟨u, hu⟩, hfu, rfl⟩
        exact ⟨(mem_chekanovGenGradedSubspace_iff C.deg 1 u).mp hu, hfu⟩
      · rintro ⟨hw_deg, hw_ker⟩
        exact ⟨⟨w, (mem_chekanovGenGradedSubspace_iff C.deg 1 w).mpr hw_deg⟩, hw_ker, rfl⟩
    have hker_fin : Module.finrank (ZMod 2) (LinearMap.ker f) = 1 := by
      rw [← Submodule.finrank_map_subtype_eq (chekanovGenGradedSubspace C.deg 1), hker, hZ1]
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, hker_fin, hV1] at hrn
    omega
  have h1ne0 : (1 : ZMod (2 * C.rot.natAbs)) ≠ 0 := by
    cases C with | mk rot deg disks dd bd =>
    dsimp only at hrot ⊢
    subst hrot
    change (1 : ℤ) ≠ 0
    decide
  rw [chekanovLinearizedPoincare_eq_sub]
  by_cases hk1 : k = 1
  · subst hk1
    have hB1 : chekanovLinearizedBoundaries C ε 1 = ⊥ := by
      rw [chekanovLinearizedBoundaries_def, eq_bot_iff]
      rintro _ ⟨v, hv, rfl⟩
      have h2ne1 : (1 + 1 : ZMod (2 * C.rot.natAbs)) ≠ 1 := by
        intro h
        exact h1ne0 (add_left_cancel (h.trans (add_zero (1 : ZMod (2 * C.rot.natAbs))).symm))
      exact hd_zero_of_ne1 (1 + 1) h2ne1 v hv
    rw [hZ1, hB1, finrank_bot]
    simp
  · have hZk : chekanovLinearizedCycles C ε k = chekanovGenGradedSubspace C.deg k := by
      rw [chekanovLinearizedCycles_def]
      apply le_antisymm inf_le_left
      intro v hv
      exact ⟨hv, hd_zero_of_ne1 k hk1 v hv⟩
    rw [hZk, finrank_genGradedSubspace]
    by_cases hk0 : k = 0
    · subst hk0
      rw [hB0]
      simp [h1ne0.symm]
    · have hBk : chekanovLinearizedBoundaries C ε k = ⊥ := by
        rw [chekanovLinearizedBoundaries_def, eq_bot_iff]
        rintro _ ⟨v, hv, rfl⟩
        have hk1ne : k + 1 ≠ 1 := by
          intro h
          exact hk0 (add_right_cancel (h.trans (zero_add (1 : ZMod (2 * C.rot.natAbs))).symm))
        exact hd_zero_of_ne1 (k + 1) hk1ne v hv
      rw [hBk, finrank_bot]
      simp [hk1, hk0]

private def m52A_vals : Fin 4 → Fin 9 → ZMod 2 :=
  ![![0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 1, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 1, 1, 1, 1]]

private noncomputable def m52A_augEquiv : Augmentation chekanovM52A ≃ Fin 4 :=
  let mkA : Fin 4 → Augmentation chekanovM52A := fun i ↦
    mkM52Aug (C := chekanovM52A) rfl (m52A_vals i)
      (by
        intro x hx
        have h : ∀ (j : Fin 4) (y : Fin 9), chekanovM52A.deg y ≠ 0 → m52A_vals j y = 0 := by
          decide
        exact h i x hx)
      (by fin_cases i <;> decide)
      (by fin_cases i <;> decide)
      (by fin_cases i <;> decide)
  { toFun := fun ε ↦
      let g1 := ε.toAlgHom (FreeAlgebra.ι (ZMod 2) (7 : Fin 9))
      let g2 := ε.toAlgHom (FreeAlgebra.ι (ZMod 2) (8 : Fin 9))
      if g1 = 0 ∧ g2 = 0 then 0
      else if g1 = 1 ∧ g2 = 0 then 1
      else if g1 = 0 ∧ g2 = 1 then 2
      else 3
    invFun := mkA
    left_inv := fun ε ↦ by
      have h0123 : ∀ x : Fin 9, x.1 < 4 → ε.toAlgHom (FreeAlgebra.ι (ZMod 2) x) = 0 := by
        intro x hx
        apply ε.map_deg_ne_zero x
        have h : ∀ y : Fin 9, y.1 < 4 → chekanovM52A.deg y ≠ 0 := by decide
        exact h x hx
      have heqs := m52_aug_equations (C := chekanovM52A) rfl ε
      set b1 := ε.toAlgHom (FreeAlgebra.ι (ZMod 2) (4 : Fin 9))
      set b2 := ε.toAlgHom (FreeAlgebra.ι (ZMod 2) (5 : Fin 9))
      set b3 := ε.toAlgHom (FreeAlgebra.ι (ZMod 2) (6 : Fin 9))
      set g1 := ε.toAlgHom (FreeAlgebra.ι (ZMod 2) (7 : Fin 9))
      set g2 := ε.toAlgHom (FreeAlgebra.ι (ZMod 2) (8 : Fin 9))
      let idx : Fin 4 :=
        if g1 = 0 ∧ g2 = 0 then 0
        else if g1 = 1 ∧ g2 = 0 then 1
        else if g1 = 0 ∧ g2 = 1 then 2
        else 3
      have hsol :
          ∀ a1 a2 a3 c1 c2 : ZMod 2,
            1 + a1 + a3 + a1 * a2 * a3 = 0 →
            a2 + c1 * c2 = 0 →
            1 + a1 + c2 * c1 = 0 →
            let j : Fin 4 :=
              if c1 = 0 ∧ c2 = 0 then 0
              else if c1 = 1 ∧ c2 = 0 then 1
              else if c1 = 0 ∧ c2 = 1 then 2
              else 3
            m52A_vals j 4 = a1 ∧ m52A_vals j 5 = a2 ∧ m52A_vals j 6 = a3 ∧
              m52A_vals j 7 = c1 ∧ m52A_vals j 8 = c2 := by
        decide
      have h0123v : ∀ (j : Fin 4) (y : Fin 9), y.1 < 4 → m52A_vals j y = 0 := by decide
      rcases hsol b1 b2 b3 g1 g2 heqs.1 heqs.2.1 heqs.2.2 with ⟨h4, h5, h6, h7, h8⟩
      apply Augmentation.ext
      intro x
      change FreeAlgebra.lift (ZMod 2) (m52A_vals idx) (FreeAlgebra.ι (ZMod 2) x) = _
      rw [FreeAlgebra.lift_ι_apply]
      fin_cases x
      · exact (h0123v idx 0 (by decide)).trans (h0123 0 (by decide)).symm
      · exact (h0123v idx 1 (by decide)).trans (h0123 1 (by decide)).symm
      · exact (h0123v idx 2 (by decide)).trans (h0123 2 (by decide)).symm
      · exact (h0123v idx 3 (by decide)).trans (h0123 3 (by decide)).symm
      · exact h4
      · exact h5
      · exact h6
      · exact h7
      · exact h8
    right_inv := fun i ↦ by
      fin_cases i <;> simp [mkA, mkM52Aug, m52A_vals] }

private noncomputable def m52B_augEquiv : Augmentation chekanovM52B ≃ Fin 1 :=
  let vB : Fin 9 → ZMod 2 := ![0, 0, 0, 0, 1, 0, 0, 0, 0]
  let mkB : Augmentation chekanovM52B :=
    mkM52Aug (C := chekanovM52B) rfl vB
      (by
        intro x hx
        have h : ∀ y : Fin 9, chekanovM52B.deg y ≠ 0 → vB y = 0 := by decide
        exact h x hx)
      (by decide) (by decide) (by decide)
  { toFun := fun _ ↦ 0
    invFun := fun _ ↦ mkB
    left_inv := fun ε ↦ by
      have h012378 : ∀ x : Fin 9, x.1 < 4 ∨ x = 7 ∨ x = 8 →
          ε.toAlgHom (FreeAlgebra.ι (ZMod 2) x) = 0 := by
        intro x hx
        apply ε.map_deg_ne_zero x
        have h : ∀ y : Fin 9, y.1 < 4 ∨ y = 7 ∨ y = 8 → chekanovM52B.deg y ≠ 0 := by decide
        exact h x hx
      have heqs := m52_aug_equations (C := chekanovM52B) rfl ε
      have hg1 : ε.toAlgHom (FreeAlgebra.ι (ZMod 2) (7 : Fin 9)) = 0 :=
        h012378 7 (Or.inr (Or.inl rfl))
      have hg2 : ε.toAlgHom (FreeAlgebra.ι (ZMod 2) (8 : Fin 9)) = 0 :=
        h012378 8 (Or.inr (Or.inr rfl))
      set b1 := ε.toAlgHom (FreeAlgebra.ι (ZMod 2) (4 : Fin 9))
      set b2 := ε.toAlgHom (FreeAlgebra.ι (ZMod 2) (5 : Fin 9))
      set b3 := ε.toAlgHom (FreeAlgebra.ι (ZMod 2) (6 : Fin 9))
      rw [hg1, hg2] at heqs
      have hsol :
          ∀ a1 a2 a3 : ZMod 2,
            1 + a1 + a3 + a1 * a2 * a3 = 0 →
            a2 + 0 * 0 = 0 →
            1 + a1 + 0 * 0 = 0 →
            a1 = 1 ∧ a2 = 0 ∧ a3 = 0 := by
        decide
      rcases hsol b1 b2 b3 heqs.1 heqs.2.1 heqs.2.2 with ⟨hb1, hb2, hb3⟩
      apply Augmentation.ext
      intro x
      change FreeAlgebra.lift (ZMod 2) vB (FreeAlgebra.ι (ZMod 2) x) = _
      rw [FreeAlgebra.lift_ι_apply]
      fin_cases x
      · exact (h012378 0 (Or.inl (by decide))).symm
      · exact (h012378 1 (Or.inl (by decide))).symm
      · exact (h012378 2 (Or.inl (by decide))).symm
      · exact (h012378 3 (Or.inl (by decide))).symm
      · exact hb1.symm
      · exact hb2.symm
      · exact hb3.symm
      · exact hg1.symm
      · exact hg2.symm
    right_inv := fun i ↦ by fin_cases i; rfl }

private theorem m52A_poincare (ε : Augmentation chekanovM52A) :
    chekanovLinearizedPoincare chekanovM52A ε =
      fun k ↦ if k = 0 then 2 else if k = 1 then 1 else 0 := by
  funext k
  rw [m52_linPoincare_compute (C := chekanovM52A) rfl rfl
    (by intro x; fin_cases x <;> decide) ε k]
  by_cases hk1 : k = 1
  · subst hk1
    have h1ne0 : (1 : ZMod (2 * chekanovM52A.rot.natAbs)) ≠ 0 := by decide
    simp [h1ne0]
  · by_cases hk0 : k = 0
    · subst hk0
      have hcard : (Finset.univ.filter (fun x : Fin 9 ↦ chekanovM52A.deg x = 0)).card = 5 := by
        decide
      simp [hk1, hcard]
    · have hcard :
          (Finset.univ.filter (fun x : Fin 9 ↦ chekanovM52A.deg x = k)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _
        have hk0' : (0 : ZMod (2 * chekanovM52A.rot.natAbs)) ≠ k := Ne.symm hk0
        have hk1' : (1 : ZMod (2 * chekanovM52A.rot.natAbs)) ≠ k := Ne.symm hk1
        fin_cases x <;> first | exact hk1' | exact hk0'
      simp [hk1, hk0, hcard]

private theorem m52B_poincare (ε : Augmentation chekanovM52B) :
    chekanovLinearizedPoincare chekanovM52B ε =
      fun k ↦ if k = -2 ∨ k = 1 ∨ k = 2 then 1 else 0 := by
  funext k
  rw [m52_linPoincare_compute (C := chekanovM52B) rfl rfl
    (by intro x; fin_cases x <;> decide) ε k]
  by_cases hk1 : k = 1
  · subst hk1; simp
  · by_cases hk0 : k = 0
    · subst hk0
      have hcard : (Finset.univ.filter (fun x : Fin 9 ↦ chekanovM52B.deg x = 0)).card = 3 := by
        decide
      have hne2 : (0 : ZMod (2 * chekanovM52B.rot.natAbs)) ≠ 2 := by decide
      have hnem2 : (0 : ZMod (2 * chekanovM52B.rot.natAbs)) ≠ -2 := by decide
      simp [hk1, hcard, hne2, hnem2]
    · by_cases hk2 : k = 2
      · subst hk2
        have hcard :
            (Finset.univ.filter (fun x : Fin 9 ↦ chekanovM52B.deg x = 2)).card = 1 := by
          decide
        simp [hk1, hk0, hcard]
      · by_cases hkm2 : k = -2
        · subst hkm2
          have hcard :
              (Finset.univ.filter (fun x : Fin 9 ↦ chekanovM52B.deg x = -2)).card = 1 := by
            decide
          simp [hk1, hk0, hcard]
        · have hcard :
              (Finset.univ.filter (fun x : Fin 9 ↦ chekanovM52B.deg x = k)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x _
            have hk0' : (0 : ZMod (2 * chekanovM52B.rot.natAbs)) ≠ k := Ne.symm hk0
            have hk1' : (1 : ZMod (2 * chekanovM52B.rot.natAbs)) ≠ k := Ne.symm hk1
            have hk2' : (2 : ZMod (2 * chekanovM52B.rot.natAbs)) ≠ k := Ne.symm hk2
            have hkm2' : (-2 : ZMod (2 * chekanovM52B.rot.natAbs)) ≠ k := Ne.symm hkm2
            fin_cases x <;> first | exact hk1' | exact hk0' | exact hk2' | exact hkm2'
          simp [hk1, hk0, hk2, hkm2, hcard]

public section

/-- Main theorem of Part 2: Chekanov's celebrated separation of the two 9-crossing
Legendrian `m(5_2)` knots (`chekanovM52A` and `chekanovM52B`). Both share identical classical
invariants (`tb = 1`, `rot = 0`), yet `chekanovM52A` has `4` graded augmentations all with
linearized Poincaré polynomial `t + 2`, whereas `chekanovM52B` has `1` graded augmentation
with linearized Poincaré polynomial `t⁻² + t + t²`, proving they are not stably tame
equivalent. -/
theorem rulingAugmentation_chekanov_m52_sep :
    chekanovThurstonBennequin chekanovM52A = 1 ∧
      chekanovThurstonBennequin chekanovM52B = 1 ∧
      chekanovM52A.rot = 0 ∧ chekanovM52B.rot = 0 ∧
      Nonempty (Augmentation chekanovM52A ≃ Fin 4) ∧
      (∀ ε : Augmentation chekanovM52A,
        chekanovLinearizedPoincare chekanovM52A ε =
          fun k ↦ if k = 0 then 2 else if k = 1 then 1 else 0) ∧
      Nonempty (Augmentation chekanovM52B ≃ Fin 1) ∧
      (∀ ε : Augmentation chekanovM52B,
        chekanovLinearizedPoincare chekanovM52B ε =
          fun k ↦ if k = -2 ∨ k = 1 ∨ k = 2 then 1 else 0) ∧
      chekanovPoincareSet chekanovM52A ≠ chekanovPoincareSet chekanovM52B ∧
      ¬ ChekanovStableTameEquiv chekanovM52A chekanovM52B := by
  have htbA : chekanovThurstonBennequin chekanovM52A = 1 := by
    unfold chekanovThurstonBennequin chekanovM52A
    decide
  have htbB : chekanovThurstonBennequin chekanovM52B = 1 := by
    unfold chekanovThurstonBennequin chekanovM52B
    decide
  have hsep : chekanovPoincareSet chekanovM52A ≠ chekanovPoincareSet chekanovM52B := by
    intro heq
    have hmemA :
        (fun k : ZMod (2 * chekanovM52A.rot.natAbs) ↦
          if k = 0 then 2 else if k = 1 then 1 else 0) ∈ chekanovPoincareSet chekanovM52A := by
      rw [mem_chekanovPoincareSet_iff]
      exact ⟨m52A_augEquiv.symm 0, m52A_poincare (m52A_augEquiv.symm 0)⟩
    have hmemB :
        (fun k : ZMod (2 * chekanovM52B.rot.natAbs) ↦
          if k = 0 then 2 else if k = 1 then 1 else 0) ∈ chekanovPoincareSet chekanovM52B :=
      heq ▸ hmemA
    rw [mem_chekanovPoincareSet_iff] at hmemB
    rcases hmemB with ⟨εB, hεB⟩
    rw [m52B_poincare εB] at hεB
    have h0 := congrFun hεB 0
    have hne1 : (0 : ZMod (2 * chekanovM52B.rot.natAbs)) ≠ 1 := by decide
    have hne2 : (0 : ZMod (2 * chekanovM52B.rot.natAbs)) ≠ 2 := by decide
    have hnem2 : (0 : ZMod (2 * chekanovM52B.rot.natAbs)) ≠ -2 := by decide
    simp [hne1, hne2, hnem2] at h0
  have hnot : ¬ ChekanovStableTameEquiv chekanovM52A chekanovM52B := by
    intro hst
    exact hsep (chekanovPoincareSet_of_stableTameEquiv hst rfl)
  exact ⟨htbA, htbB, rfl, rfl, ⟨m52A_augEquiv⟩, m52A_poincare, ⟨m52B_augEquiv⟩, m52B_poincare,
    hsep, hnot⟩

end

end PaperLib.LowDimTopology.Contact
