module

public import PaperLib.LowDimTopology.QuantumInvariant.DottedCobordism.Category

import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Symmetric Monoidal Structure, Bending, and Frobenius Trace on Dotted One-Cobordisms

This module equips `PaperLib.DottedCobordism.CobOne` with horizontal disjoint union
`PaperLib.DottedCobordism.CobOne.tensor`, source-to-target bending
`PaperLib.DottedCobordism.CobOne.bend`, nested cup cobordisms
`PaperLib.DottedCobordism.CobOne.cupCob`, and two-sided trace closure
`PaperLib.DottedCobordism.CobOne.trace`, establishing strict monoidal functoriality, geometric
cup-bending realization, Frobenius adjunction, and concrete 1-arc/cup gluing witnesses.

## Main definitions

* `PaperLib.DottedCobordism.CobOne.tensorBoundaryEquiv`,
  `PaperLib.DottedCobordism.CobOne.tensor`, `PaperLib.DottedCobordism.CobOne.bendBoundaryEquiv`,
  `PaperLib.DottedCobordism.CobOne.bend`, `PaperLib.DottedCobordism.CobOne.cupCob`.
* `PaperLib.DottedCobordism.CobOne.traceGluing`, `PaperLib.DottedCobordism.CobOne.trace`,
  `PaperLib.DottedCobordism.CobOne.twoOneArcs`, `PaperLib.DottedCobordism.CobOne.dottedCup`.

## Main results

* `PaperLib.DottedCobordism.CobOne.id_tensor_id`,
  `PaperLib.DottedCobordism.CobOne.tensor_id_zero`,
  `PaperLib.DottedCobordism.CobOne.recast_id_zero_tensor`,
  `PaperLib.DottedCobordism.CobOne.recast_tensor_assoc`,
  `PaperLib.DottedCobordism.CobOne.refl_tensor`,
  `PaperLib.DottedCobordism.CobOne.tensor_comp_tensor`.
* `PaperLib.DottedCobordism.CobOne.cupCob_eq_bend_id`,
  `PaperLib.DottedCobordism.CobOne.comp_tensor_id_cupCob`.
* `PaperLib.DottedCobordism.CobOne.trace_symm`, `PaperLib.DottedCobordism.CobOne.trace_refl`,
  `PaperLib.DottedCobordism.CobOne.refl_trace`,
  `PaperLib.DottedCobordism.CobOne.trace_eq_comp_refl_bend`,
  `PaperLib.DottedCobordism.CobOne.trace_zero_left`,
  `PaperLib.DottedCobordism.CobOne.trace_comp_left`,
  `PaperLib.DottedCobordism.CobOne.trace_comp_right`.
* `PaperLib.DottedCobordism.CobOne.dottedCup_zero`,
  `PaperLib.DottedCobordism.CobOne.trace_twoOneArcs_dottedCup`,
  `PaperLib.DottedCobordism.CobOne.comp_refl_dottedCup_twoOneArcs`,
  `PaperLib.DottedCobordism.CobOne.trace_dottedCup_self`,
  `PaperLib.DottedCobordism.CobOne.comp_refl_dottedCup_self`.

## References

* V. G. Turaev, *Quantum Invariants of Knots and 3-Manifolds*, De Gruyter Studies in
  Mathematics 18, Walter de Gruyter, Berlin, 1994. `doi:10.1515/9783110883275`
* J. Kock, *Frobenius Algebras and 2D Topological Quantum Field Theories*, London Mathematical
  Society Student Texts 59, Cambridge University Press, 2003. `doi:10.1017/cbo9780511615443`
* P. Selinger, *A Survey of Graphical Languages for Monoidal Categories*, in *New Structures for
  Physics*, Lecture Notes in Physics 813, Springer, 2010. `doi:10.1007/978-3-642-12821-9_4`
* G. I. Lehrer and R. B. Zhang, *The Brauer category and invariant theory*, J. Eur. Math. Soc. 17
  (2015). `doi:10.4171/jems/558`
-/
public section

namespace PaperLib.DottedCobordism
namespace CobOne

/-! ### 1. Horizontal disjoint union and strict monoidal functoriality -/

section Monoidal

/-- Canonical block-concatenation bijection
`(Fin (n₁ + n₂) ⊕ Fin (m₁ + m₂)) ≃ ((Fin n₁ ⊕ Fin m₁) ⊕ (Fin n₂ ⊕ Fin m₂))`. -/
@[expose] def tensorBoundaryEquiv (n₁ m₁ n₂ m₂ : ℕ) :
    (Fin (n₁ + n₂) ⊕ Fin (m₁ + m₂)) ≃ ((Fin n₁ ⊕ Fin m₁) ⊕ (Fin n₂ ⊕ Fin m₂)) :=
  (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
    (Equiv.sumSumSumComm (Fin n₁) (Fin n₂) (Fin m₁) (Fin m₂))

@[simp, grind =] theorem tensorBoundaryEquiv_inl_castAdd (n₁ m₁ n₂ m₂ : ℕ) (i₁ : Fin n₁) :
    tensorBoundaryEquiv n₁ m₁ n₂ m₂ (Sum.inl (Fin.castAdd n₂ i₁)) = Sum.inl (Sum.inl i₁) := by
  simp [tensorBoundaryEquiv]

@[simp, grind =] theorem tensorBoundaryEquiv_inl_natAdd (n₁ m₁ n₂ m₂ : ℕ) (i₂ : Fin n₂) :
    tensorBoundaryEquiv n₁ m₁ n₂ m₂ (Sum.inl (Fin.natAdd n₁ i₂)) = Sum.inr (Sum.inl i₂) := by
  simp [tensorBoundaryEquiv]

@[simp, grind =] theorem tensorBoundaryEquiv_inr_castAdd (n₁ m₁ n₂ m₂ : ℕ) (j₁ : Fin m₁) :
    tensorBoundaryEquiv n₁ m₁ n₂ m₂ (Sum.inr (Fin.castAdd m₂ j₁)) = Sum.inl (Sum.inr j₁) := by
  simp [tensorBoundaryEquiv]

@[simp, grind =] theorem tensorBoundaryEquiv_inr_natAdd (n₁ m₁ n₂ m₂ : ℕ) (j₂ : Fin m₂) :
    tensorBoundaryEquiv n₁ m₁ n₂ m₂ (Sum.inr (Fin.natAdd m₁ j₂)) = Sum.inr (Sum.inr j₂) := by
  simp [tensorBoundaryEquiv]

@[simp, grind =] theorem tensorBoundaryEquiv_symm_inl_inl (n₁ m₁ n₂ m₂ : ℕ) (i₁ : Fin n₁) :
    (tensorBoundaryEquiv n₁ m₁ n₂ m₂).symm (Sum.inl (Sum.inl i₁)) =
      Sum.inl (Fin.castAdd n₂ i₁) := by simp [tensorBoundaryEquiv]

@[simp, grind =] theorem tensorBoundaryEquiv_symm_inr_inl (n₁ m₁ n₂ m₂ : ℕ) (i₂ : Fin n₂) :
    (tensorBoundaryEquiv n₁ m₁ n₂ m₂).symm (Sum.inr (Sum.inl i₂)) =
      Sum.inl (Fin.natAdd n₁ i₂) := by simp [tensorBoundaryEquiv]

@[simp, grind =] theorem tensorBoundaryEquiv_symm_inl_inr (n₁ m₁ n₂ m₂ : ℕ) (j₁ : Fin m₁) :
    (tensorBoundaryEquiv n₁ m₁ n₂ m₂).symm (Sum.inl (Sum.inr j₁)) =
      Sum.inr (Fin.castAdd m₂ j₁) := by simp [tensorBoundaryEquiv]

@[simp, grind =] theorem tensorBoundaryEquiv_symm_inr_inr (n₁ m₁ n₂ m₂ : ℕ) (j₂ : Fin m₂) :
    (tensorBoundaryEquiv n₁ m₁ n₂ m₂).symm (Sum.inr (Sum.inr j₂)) =
      Sum.inr (Fin.natAdd m₁ j₂) := by simp [tensorBoundaryEquiv]

/-- Horizontal disjoint union `tensor M₁ M₂ : CobOne (n₁ + n₂) (m₁ + m₂)` of `M₁ : CobOne n₁ m₁`
and `M₂ : CobOne n₂ m₂`. -/
@[expose] noncomputable def tensor {n₁ m₁ n₂ m₂ : ℕ} (M₁ : CobOne n₁ m₁) (M₂ : CobOne n₂ m₂) :
    CobOne (n₁ + n₂) (m₁ + m₂) where
  arc := (tensorBoundaryEquiv n₁ m₁ n₂ m₂).symm.permCongr (Equiv.Perm.sumCongr M₁.arc M₂.arc)
  arc_involutive x := by
    apply (tensorBoundaryEquiv n₁ m₁ n₂ m₂).injective
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    rcases tensorBoundaryEquiv n₁ m₁ n₂ m₂ x with u₁ | u₂ <;> simp
  dots x := Sum.elim M₁.dots M₂.dots (tensorBoundaryEquiv n₁ m₁ n₂ m₂ x)
  dots_arc x := by
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    rcases tensorBoundaryEquiv n₁ m₁ n₂ m₂ x with u₁ | u₂ <;> simp
  closedIntervals := M₁.closedIntervals + M₂.closedIntervals
  closedCircles := M₁.closedCircles + M₂.closedCircles

/-- Unfolding formula for `CobOne.tensor`. -/
theorem tensor_def {n₁ m₁ n₂ m₂ : ℕ} (M₁ : CobOne n₁ m₁) (M₂ : CobOne n₂ m₂) :
    tensor M₁ M₂ =
      ⟨(tensorBoundaryEquiv n₁ m₁ n₂ m₂).symm.permCongr (Equiv.Perm.sumCongr M₁.arc M₂.arc),
        (tensor M₁ M₂).arc_involutive,
        fun x ↦ Sum.elim M₁.dots M₂.dots (tensorBoundaryEquiv n₁ m₁ n₂ m₂ x),
        (tensor M₁ M₂).dots_arc,
        M₁.closedIntervals + M₂.closedIntervals, M₁.closedCircles + M₂.closedCircles⟩ := rfl

@[simp, grind =] theorem tensor_arc_apply {n₁ m₁ n₂ m₂ : ℕ} (M₁ : CobOne n₁ m₁)
    (M₂ : CobOne n₂ m₂) (x : Fin (n₁ + n₂) ⊕ Fin (m₁ + m₂)) :
    (tensor M₁ M₂).arc x = (tensorBoundaryEquiv n₁ m₁ n₂ m₂).symm
        (Equiv.Perm.sumCongr M₁.arc M₂.arc (tensorBoundaryEquiv n₁ m₁ n₂ m₂ x)) := rfl

@[simp, grind =] theorem tensor_dots_apply {n₁ m₁ n₂ m₂ : ℕ} (M₁ : CobOne n₁ m₁)
    (M₂ : CobOne n₂ m₂) (x : Fin (n₁ + n₂) ⊕ Fin (m₁ + m₂)) :
    (tensor M₁ M₂).dots x = Sum.elim M₁.dots M₂.dots (tensorBoundaryEquiv n₁ m₁ n₂ m₂ x) := rfl

@[simp] theorem tensor_closedIntervals {n₁ m₁ n₂ m₂ : ℕ} (M₁ : CobOne n₁ m₁) (M₂ : CobOne n₂ m₂) :
    (tensor M₁ M₂).closedIntervals = M₁.closedIntervals + M₂.closedIntervals := rfl

@[simp] theorem tensor_closedCircles {n₁ m₁ n₂ m₂ : ℕ} (M₁ : CobOne n₁ m₁) (M₂ : CobOne n₂ m₂) :
    (tensor M₁ M₂).closedCircles = M₁.closedCircles + M₂.closedCircles := rfl

/-- Tensoring identity cobordisms gives the identity cobordism on the sum:
`tensor (id n₁) (id n₂) = id (n₁ + n₂)`. -/
@[simp] theorem id_tensor_id (n₁ n₂ : ℕ) : tensor (id n₁) (id n₂) = id (n₁ + n₂) := by
  ext x <;> [rcases x with i | j; rcases x with i | j; simp; simp]
  · rcases fin_add_cases i with ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩ <;> simp
  · rcases fin_add_cases j with ⟨j₁, rfl⟩ | ⟨j₂, rfl⟩ <;> simp
  · rcases fin_add_cases i with ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩ <;> simp
  · rcases fin_add_cases j with ⟨j₁, rfl⟩ | ⟨j₂, rfl⟩ <;> simp

/-- Right strict monoidal unit law: `tensor M (id 0) = M`. -/
@[simp] theorem tensor_id_zero {n m : ℕ} (M : CobOne n m) : tensor M (id 0) = M := by
  have hcast_n : ∀ i : Fin n, Fin.castAdd 0 i = i := fun i ↦ Fin.ext rfl
  have hcast_m : ∀ j : Fin m, Fin.castAdd 0 j = j := fun j ↦ Fin.ext rfl
  ext x
  · rcases x with i | j
    · rw [← hcast_n i, tensor_arc_apply, tensorBoundaryEquiv_inl_castAdd,
        Equiv.Perm.sumCongr_apply, Sum.map_inl, hcast_n i]
      rcases M.arc (Sum.inl i) with i' | j'
      · simp only [tensorBoundaryEquiv_symm_inl_inl, Sum.inl.injEq]; exact Fin.ext rfl
      · simp only [tensorBoundaryEquiv_symm_inl_inr, Sum.inr.injEq]; exact Fin.ext rfl
    · rw [← hcast_m j, tensor_arc_apply, tensorBoundaryEquiv_inr_castAdd,
        Equiv.Perm.sumCongr_apply, Sum.map_inl, hcast_m j]
      rcases M.arc (Sum.inr j) with i' | j'
      · simp only [tensorBoundaryEquiv_symm_inl_inl, Sum.inl.injEq]; exact Fin.ext rfl
      · simp only [tensorBoundaryEquiv_symm_inl_inr, Sum.inr.injEq]; exact Fin.ext rfl
  · rcases x with i | j
    · rw [← hcast_n i, tensor_dots_apply, tensorBoundaryEquiv_inl_castAdd]; rfl
    · rw [← hcast_m j, tensor_dots_apply, tensorBoundaryEquiv_inr_castAdd]; rfl
  · simp
  · simp

/-- Left strict monoidal unit law up to canonical index cast:
`recast (Nat.zero_add n) (Nat.zero_add m) (tensor (id 0) M) = M`. -/
theorem recast_id_zero_tensor {n m : ℕ} (M : CobOne n m) :
    recast (Nat.zero_add n) (Nat.zero_add m) (tensor (id 0) M) = M := by
  have hnat_n : ∀ i : Fin n, (finCongr (Nat.zero_add n)).symm i = Fin.natAdd 0 i :=
    fun i ↦ Fin.ext (by simp)
  have hnat_m : ∀ j : Fin m, (finCongr (Nat.zero_add m)).symm j = Fin.natAdd 0 j :=
    fun j ↦ Fin.ext (by simp)
  ext x
  · rcases x with i | j
    · change Equiv.sumCongr (finCongr (Nat.zero_add n)) (finCongr (Nat.zero_add m))
          ((tensor (id 0) M).arc ((Equiv.sumCongr (finCongr (Nat.zero_add n))
            (finCongr (Nat.zero_add m))).symm (Sum.inl i))) = M.arc (Sum.inl i)
      simp only [Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl, hnat_n,
        tensor_arc_apply, tensorBoundaryEquiv_inl_natAdd, Sum.map_inr]
      rcases M.arc (Sum.inl i) with i' | j' <;> simp [← hnat_n, ← hnat_m]
    · change Equiv.sumCongr (finCongr (Nat.zero_add n)) (finCongr (Nat.zero_add m))
          ((tensor (id 0) M).arc ((Equiv.sumCongr (finCongr (Nat.zero_add n))
            (finCongr (Nat.zero_add m))).symm (Sum.inr j))) = M.arc (Sum.inr j)
      simp only [Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr, hnat_m,
        tensor_arc_apply, tensorBoundaryEquiv_inr_natAdd, Sum.map_inr]
      rcases M.arc (Sum.inr j) with i' | j' <;> simp [← hnat_n, ← hnat_m]
  · rcases x with i | j
    · change (tensor (id 0) M).dots ((Equiv.sumCongr (finCongr (Nat.zero_add n))
          (finCongr (Nat.zero_add m))).symm (Sum.inl i)) = M.dots (Sum.inl i)
      simp only [Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl, hnat_n,
        tensor_dots_apply, tensorBoundaryEquiv_inl_natAdd, Sum.elim_inr]
    · change (tensor (id 0) M).dots ((Equiv.sumCongr (finCongr (Nat.zero_add n))
          (finCongr (Nat.zero_add m))).symm (Sum.inr j)) = M.dots (Sum.inr j)
      simp only [Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr, hnat_m,
        tensor_dots_apply, tensorBoundaryEquiv_inr_natAdd, Sum.elim_inr]
  · simp
  · simp

/-- Strict monoidal associativity up to canonical index cast:
`recast (Nat.add_assoc n₁ n₂ n₃) (Nat.add_assoc m₁ m₂ m₃) (tensor (tensor M₁ M₂) M₃) =
  tensor M₁ (tensor M₂ M₃)`. -/
theorem recast_tensor_assoc {n₁ m₁ n₂ m₂ n₃ m₃ : ℕ} (M₁ : CobOne n₁ m₁) (M₂ : CobOne n₂ m₂)
    (M₃ : CobOne n₃ m₃) :
    recast (Nat.add_assoc n₁ n₂ n₃) (Nat.add_assoc m₁ m₂ m₃) (tensor (tensor M₁ M₂) M₃) =
      tensor M₁ (tensor M₂ M₃) := by
  let α : ((Fin n₁ ⊕ Fin m₁) ⊕ (Fin n₂ ⊕ Fin m₂)) ⊕ (Fin n₃ ⊕ Fin m₃) ≃
      (Fin n₁ ⊕ Fin m₁) ⊕ ((Fin n₂ ⊕ Fin m₂) ⊕ (Fin n₃ ⊕ Fin m₃)) := Equiv.sumAssoc _ _ _
  let eL : Fin (n₁ + n₂ + n₃) ⊕ Fin (m₁ + m₂ + m₃) ≃
      ((Fin n₁ ⊕ Fin m₁) ⊕ (Fin n₂ ⊕ Fin m₂)) ⊕ (Fin n₃ ⊕ Fin m₃) :=
    (tensorBoundaryEquiv (n₁ + n₂) (m₁ + m₂) n₃ m₃).trans
      (Equiv.sumCongr (tensorBoundaryEquiv n₁ m₁ n₂ m₂) (Equiv.refl _))
  let eR : Fin (n₁ + (n₂ + n₃)) ⊕ Fin (m₁ + (m₂ + m₃)) ≃
      (Fin n₁ ⊕ Fin m₁) ⊕ ((Fin n₂ ⊕ Fin m₂) ⊕ (Fin n₃ ⊕ Fin m₃)) :=
    (tensorBoundaryEquiv n₁ m₁ (n₂ + n₃) (m₂ + m₃)).trans
      (Equiv.sumCongr (Equiv.refl _) (tensorBoundaryEquiv n₂ m₂ n₃ m₃))
  let c : Fin (n₁ + (n₂ + n₃)) ⊕ Fin (m₁ + (m₂ + m₃)) ≃ Fin (n₁ + n₂ + n₃) ⊕ Fin (m₁ + m₂ + m₃) :=
    Equiv.sumCongr (finCongr (Nat.add_assoc n₁ n₂ n₃)).symm
      (finCongr (Nat.add_assoc m₁ m₂ m₃)).symm
  have hcomm : ∀ x, α (eL (c x)) = eR x := by
    rintro (i | j)
    · rcases fin_add_cases i with ⟨i₁, rfl⟩ | ⟨i₂₃, rfl⟩
      · have hc : (finCongr (Nat.add_assoc n₁ n₂ n₃)).symm (Fin.castAdd (n₂ + n₃) i₁) =
            Fin.castAdd n₃ (Fin.castAdd n₂ i₁) := Fin.ext rfl
        simp only [α, eL, eR, c, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl]
        rw [hc]; simp
      · rcases fin_add_cases i₂₃ with ⟨i₂, rfl⟩ | ⟨i₃, rfl⟩
        · have hc : (finCongr (Nat.add_assoc n₁ n₂ n₃)).symm
              (Fin.natAdd n₁ (Fin.castAdd n₃ i₂)) = Fin.castAdd n₃ (Fin.natAdd n₁ i₂) :=
            Fin.ext (by simp)
          simp only [α, eL, eR, c, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl]
          rw [hc]; simp
        · have hc : (finCongr (Nat.add_assoc n₁ n₂ n₃)).symm
              (Fin.natAdd n₁ (Fin.natAdd n₂ i₃)) = Fin.natAdd (n₁ + n₂) i₃ :=
            Fin.ext (by simp [Nat.add_assoc])
          simp only [α, eL, eR, c, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl]
          rw [hc]; simp
    · rcases fin_add_cases j with ⟨j₁, rfl⟩ | ⟨j₂₃, rfl⟩
      · have hc : (finCongr (Nat.add_assoc m₁ m₂ m₃)).symm (Fin.castAdd (m₂ + m₃) j₁) =
            Fin.castAdd m₃ (Fin.castAdd m₂ j₁) := Fin.ext rfl
        simp only [α, eL, eR, c, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr]
        rw [hc]; simp
      · rcases fin_add_cases j₂₃ with ⟨j₂, rfl⟩ | ⟨j₃, rfl⟩
        · have hc : (finCongr (Nat.add_assoc m₁ m₂ m₃)).symm
              (Fin.natAdd m₁ (Fin.castAdd m₃ j₂)) = Fin.castAdd m₃ (Fin.natAdd m₁ j₂) :=
            Fin.ext (by simp)
          simp only [α, eL, eR, c, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr]
          rw [hc]; simp
        · have hc : (finCongr (Nat.add_assoc m₁ m₂ m₃)).symm
              (Fin.natAdd m₁ (Fin.natAdd m₂ j₃)) = Fin.natAdd (m₁ + m₂) j₃ :=
            Fin.ext (by simp [Nat.add_assoc])
          simp only [α, eL, eR, c, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr]
          rw [hc]; simp
  have heL_arc : ∀ y, eL ((tensor (tensor M₁ M₂) M₃).arc y) =
      Equiv.Perm.sumCongr (Equiv.Perm.sumCongr M₁.arc M₂.arc) M₃.arc (eL y) := by
    intro y; simp only [eL, Equiv.trans_apply, tensor_arc_apply, Equiv.apply_symm_apply,
      Equiv.sumCongr_apply]
    rcases tensorBoundaryEquiv (n₁ + n₂) (m₁ + m₂) n₃ m₃ y with u₁₂ | u₃ <;> simp
  have heR_arc : ∀ x, eR ((tensor M₁ (tensor M₂ M₃)).arc x) =
      Equiv.Perm.sumCongr M₁.arc (Equiv.Perm.sumCongr M₂.arc M₃.arc) (eR x) := by
    intro x; simp only [eR, Equiv.trans_apply, tensor_arc_apply, Equiv.apply_symm_apply,
      Equiv.sumCongr_apply]
    rcases tensorBoundaryEquiv n₁ m₁ (n₂ + n₃) (m₂ + m₃) x with u₁ | u₂₃ <;> simp
  have heL_dots : ∀ y, (tensor (tensor M₁ M₂) M₃).dots y =
      Sum.elim (Sum.elim M₁.dots M₂.dots) M₃.dots (eL y) := by
    intro y; simp only [eL, Equiv.trans_apply, tensor_dots_apply, Equiv.sumCongr_apply]
    rcases tensorBoundaryEquiv (n₁ + n₂) (m₁ + m₂) n₃ m₃ y with u₁₂ | u₃ <;> rfl
  have heR_dots : ∀ x, (tensor M₁ (tensor M₂ M₃)).dots x =
      Sum.elim M₁.dots (Sum.elim M₂.dots M₃.dots) (eR x) := by
    intro x; simp only [eR, Equiv.trans_apply, tensor_dots_apply, Equiv.sumCongr_apply]
    rcases tensorBoundaryEquiv n₁ m₁ (n₂ + n₃) (m₂ + m₃) x with u₁ | u₂₃ <;> rfl
  ext x
  · apply eR.injective
    have h1 : eR ((recast (Nat.add_assoc n₁ n₂ n₃) (Nat.add_assoc m₁ m₂ m₃)
        (tensor (tensor M₁ M₂) M₃)).arc x) = α (eL ((tensor (tensor M₁ M₂) M₃).arc (c x))) := by
      change eR (c.symm ((tensor (tensor M₁ M₂) M₃).arc (c x))) = _
      rw [← hcomm (c.symm _), Equiv.apply_symm_apply]
    have h3 : α (Equiv.Perm.sumCongr (Equiv.Perm.sumCongr M₁.arc M₂.arc) M₃.arc (eL (c x))) =
        Equiv.Perm.sumCongr M₁.arc (Equiv.Perm.sumCongr M₂.arc M₃.arc) (α (eL (c x))) := by
      rcases eL (c x) with (u₁ | u₂) | u₃ <;> rfl
    rw [h1, heL_arc, h3, hcomm, heR_arc]
  · change (tensor (tensor M₁ M₂) M₃).dots (c x) = (tensor M₁ (tensor M₂ M₃)).dots x
    rw [heL_dots, heR_dots, ← hcomm]; rcases eL (c x) with (u₁ | u₂) | u₃ <;> rfl
  · simp [add_assoc]
  · simp [add_assoc]

/-- Reflection commutes with horizontal disjoint union:
`refl (tensor M₁ M₂) = tensor (refl M₁) (refl M₂)`. -/
theorem refl_tensor {n₁ m₁ n₂ m₂ : ℕ} (M₁ : CobOne n₁ m₁) (M₂ : CobOne n₂ m₂) :
    refl (tensor M₁ M₂) = tensor (refl M₁) (refl M₂) := by
  have hcomm : ∀ x : Fin (m₁ + m₂) ⊕ Fin (n₁ + n₂),
      tensorBoundaryEquiv n₁ m₁ n₂ m₂ (Equiv.sumComm (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) x) =
        Equiv.sumCongr (Equiv.sumComm (Fin m₁) (Fin n₁)) (Equiv.sumComm (Fin m₂) (Fin n₂))
          (tensorBoundaryEquiv m₁ n₁ m₂ n₂ x) := by
    rintro (j | i) <;> [rcases fin_add_cases j with ⟨j₁, rfl⟩ | ⟨j₂, rfl⟩ <;> simp;
      rcases fin_add_cases i with ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩ <;> simp]
  have hswap : ∀ y, Equiv.sumComm (Fin (n₁ + n₂)) (Fin (m₁ + m₂))
      ((tensorBoundaryEquiv n₁ m₁ n₂ m₂).symm y) = (tensorBoundaryEquiv m₁ n₁ m₂ n₂).symm
        (Equiv.sumCongr (Equiv.sumComm (Fin n₁) (Fin m₁)) (Equiv.sumComm (Fin n₂) (Fin m₂)) y) := by
    intro y; apply (tensorBoundaryEquiv m₁ n₁ m₂ n₂).injective
    rw [Equiv.apply_symm_apply]
    have hc := hcomm (Equiv.sumComm (Fin (n₁ + n₂)) (Fin (m₁ + m₂))
      ((tensorBoundaryEquiv n₁ m₁ n₂ m₂).symm y))
    have hinv : ∀ z : Fin (n₁ + n₂) ⊕ Fin (m₁ + m₂),
        Equiv.sumComm (Fin (m₁ + m₂)) (Fin (n₁ + n₂))
          (Equiv.sumComm (Fin (n₁ + n₂)) (Fin (m₁ + m₂)) z) = z := by rintro (a | b) <;> rfl
    have hid : ∀ w : (Fin n₁ ⊕ Fin m₁) ⊕ (Fin n₂ ⊕ Fin m₂),
        Equiv.sumCongr (Equiv.sumComm (Fin m₁) (Fin n₁)) (Equiv.sumComm (Fin m₂) (Fin n₂))
          (Equiv.sumCongr (Equiv.sumComm (Fin n₁) (Fin m₁)) (Equiv.sumComm (Fin n₂) (Fin m₂)) w) =
          w := by rintro ((a | b) | (c | d)) <;> rfl
    rw [hinv, Equiv.apply_symm_apply] at hc
    exact (Equiv.sumCongr (Equiv.sumComm (Fin m₁) (Fin n₁))
      (Equiv.sumComm (Fin m₂) (Fin n₂))).injective (by rw [hid]; exact hc.symm)
  ext x
  · apply (tensorBoundaryEquiv m₁ n₁ m₂ n₂).injective
    simp only [refl_arc_apply, tensor_arc_apply, hcomm, hswap, Equiv.apply_symm_apply]
    rcases tensorBoundaryEquiv m₁ n₁ m₂ n₂ x with (j₁ | i₁) | (j₂ | i₂) <;> simp [refl_arc_apply]
  · simp only [refl_dots_apply, tensor_dots_apply, hcomm]
    rcases tensorBoundaryEquiv m₁ n₁ m₂ n₂ x with (j₁ | i₁) | (j₂ | i₂) <;> rfl
  · rfl
  · rfl

/-- Monoidal interchange law:
`comp (tensor g₁ g₂) (tensor f₁ f₂) = tensor (comp g₁ f₁) (comp g₂ f₂)`. -/
theorem tensor_comp_tensor {n₁ m₁ p₁ n₂ m₂ p₂ : ℕ} (g₁ : CobOne m₁ p₁) (f₁ : CobOne n₁ m₁)
    (g₂ : CobOne m₂ p₂) (f₂ : CobOne n₂ m₂) :
    comp (tensor g₁ g₂) (tensor f₁ f₂) = tensor (comp g₁ f₁) (comp g₂ f₂) := by
  let G := gluingSystem (tensor g₁ g₂) (tensor f₁ f₂)
  let G₁ := gluingSystem g₁ f₁; let G₂ := gluingSystem g₂ f₂
  let e : ((Fin (n₁ + n₂) ⊕ Fin (m₁ + m₂)) ⊕ (Fin (m₁ + m₂) ⊕ Fin (p₁ + p₂))) ≃
      (((Fin n₁ ⊕ Fin m₁) ⊕ (Fin m₁ ⊕ Fin p₁)) ⊕ ((Fin n₂ ⊕ Fin m₂) ⊕ (Fin m₂ ⊕ Fin p₂))) :=
    (Equiv.sumCongr (tensorBoundaryEquiv n₁ m₁ n₂ m₂) (tensorBoundaryEquiv m₁ p₁ m₂ p₂)).trans
      (Equiv.sumSumSumComm _ _ _ _)
  have harc : ∀ v, (G₁.sum G₂).arc (e v) = e (G.arc v) := by
    rintro (x | y)
    · simp only [G, gluingSystem_arc, Equiv.Perm.sumCongr_apply, tensor_arc_apply, e,
        Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply]
      rcases tensorBoundaryEquiv n₁ m₁ n₂ m₂ x with u₁ | u₂ <;> rfl
    · simp only [G, gluingSystem_arc, Equiv.Perm.sumCongr_apply, tensor_arc_apply, e,
        Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.apply_symm_apply]
      rcases tensorBoundaryEquiv m₁ p₁ m₂ p₂ y with v₁ | v₂ <;> rfl
  have hglue : ∀ v, (G₁.sum G₂).glue (e v) = e (G.glue v) := by
    intro v; change Equiv.Perm.sumCongr G₁.glue G₂.glue (e v) = e (G.glue v)
    rcases v with (i | j) | (j | l)
    · rcases fin_add_cases i with ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩ <;> simp [G, G₁, G₂, e, gluingSystem_glue]
    · rcases fin_add_cases j with ⟨j₁, rfl⟩ | ⟨j₂, rfl⟩ <;> simp [G, G₁, G₂, e, gluingSystem_glue]
    · rcases fin_add_cases j with ⟨j₁, rfl⟩ | ⟨j₂, rfl⟩ <;> simp [G, G₁, G₂, e, gluingSystem_glue]
    · rcases fin_add_cases l with ⟨l₁, rfl⟩ | ⟨l₂, rfl⟩ <;> simp [G, G₁, G₂, e, gluingSystem_glue]
  have hdots : ∀ v, (G₁.sum G₂).dots (e v) = G.dots v := by
    rintro (x | y)
    · simp only [G, gluingSystem_dots, Sum.elim_inl, tensor_dots_apply, e, Equiv.trans_apply,
        Equiv.sumCongr_apply, Sum.map_inl]
      rcases tensorBoundaryEquiv n₁ m₁ n₂ m₂ x with u₁ | u₂ <;> rfl
    · simp only [G, gluingSystem_dots, Sum.elim_inr, tensor_dots_apply, e, Equiv.trans_apply,
        Equiv.sumCongr_apply, Sum.map_inr]
      rcases tensorBoundaryEquiv m₁ p₁ m₂ p₂ y with v₁ | v₂ <;> rfl
  let ψ : (Fin (n₁ + n₂) ⊕ Fin (p₁ + p₂)) ≃ (G₁.sum G₂).Outer :=
    ((tensorBoundaryEquiv n₁ p₁ n₂ p₂).trans
      (Equiv.sumCongr (compOuterEquiv g₁ f₁) (compOuterEquiv g₂ f₂))).trans
      (G₁.sumOuterEquiv G₂).symm
  have hψ : ∀ x, TwoInvGluing.outerMap e hglue (compOuterEquiv (tensor g₁ g₂) (tensor f₁ f₂) x) =
      ψ x := by
    rintro (i | l)
    · rcases fin_add_cases i with ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩ <;>
        exact Subtype.ext (by rw [TwoInvGluing.coe_outerMap_apply]; simp [ψ, e]; rfl)
    · rcases fin_add_cases l with ⟨l₁, rfl⟩ | ⟨l₂, rfl⟩ <;>
        exact Subtype.ext (by rw [TwoInvGluing.coe_outerMap_apply]; simp [ψ, e]; rfl)
  ext x
  · apply (tensorBoundaryEquiv n₁ p₁ n₂ p₂).injective
    have harc_out : G.inducedArc (compOuterEquiv (tensor g₁ g₂) (tensor f₁ f₂) x) =
        (TwoInvGluing.outerMap e hglue).symm ((G₁.sum G₂).inducedArc (ψ x)) := by
      apply (TwoInvGluing.outerMap e hglue).injective
      rw [Equiv.apply_symm_apply, ← TwoInvGluing.inducedArc_outerMap e harc hglue, hψ]
    rw [comp_arc_apply, harc_out]
    have hψ_sum : G₁.sumOuterEquiv G₂ (ψ x) =
        Equiv.sumCongr (compOuterEquiv g₁ f₁) (compOuterEquiv g₂ f₂)
          (tensorBoundaryEquiv n₁ p₁ n₂ p₂ x) := by simp [ψ]
    have hsum_arc := G₁.sumOuterEquiv_inducedArc G₂ (ψ x); rw [hψ_sum] at hsum_arc
    have hψ_arc : (G₁.sum G₂).inducedArc (ψ x) =
        (G₁.sumOuterEquiv G₂).symm (Equiv.Perm.sumCongr G₁.inducedArc G₂.inducedArc
          (Equiv.sumCongr (compOuterEquiv g₁ f₁) (compOuterEquiv g₂ f₂)
            (tensorBoundaryEquiv n₁ p₁ n₂ p₂ x))) :=
      (G₁.sumOuterEquiv G₂).injective (by simpa using hsum_arc)
    have hψ_symm : ∀ u, ((g₁.tensor g₂).compOuterEquiv (f₁.tensor f₂)).symm
        ((TwoInvGluing.outerMap e hglue).symm u) = ψ.symm u := fun u ↦ by
      apply ψ.injective; rw [Equiv.apply_symm_apply, ← hψ, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
    rw [hψ_arc, tensor_arc_apply, Equiv.apply_symm_apply, hψ_symm]
    simp only [ψ, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
      Equiv.sumCongr_apply]
    rcases tensorBoundaryEquiv n₁ p₁ n₂ p₂ x with (i₁ | l₁) | (i₂ | l₂) <;> rfl
  · rw [comp_dots_apply, ← TwoInvGluing.inducedDots_outerMap e harc hglue hdots, hψ,
      G₁.inducedDots_sum G₂, tensor_dots_apply]
    have hψ_sum : G₁.sumOuterEquiv G₂ (ψ x) =
        Equiv.sumCongr (compOuterEquiv g₁ f₁) (compOuterEquiv g₂ f₂)
          (tensorBoundaryEquiv n₁ p₁ n₂ p₂ x) := by simp [ψ]
    rw [hψ_sum]; rcases tensorBoundaryEquiv n₁ p₁ n₂ p₂ x with (i₁ | l₁) | (i₂ | l₂) <;> rfl
  · dsimp only [comp_closedIntervals, tensor_closedIntervals]
    rw [TwoInvGluing.newIntervals_eq_of_equiv
        (S₁ := (g₁.tensor g₂).gluingSystem (f₁.tensor f₂)) (S₂ := G₁.sum G₂) e harc hglue hdots,
      G₁.newIntervals_sum G₂]; dsimp only [G₁, G₂]; abel_nf
  · dsimp only [comp_closedCircles, tensor_closedCircles]
    rw [TwoInvGluing.newCircles_eq_of_equiv
        (S₁ := (g₁.tensor g₂).gluingSystem (f₁.tensor f₂)) (S₂ := G₁.sum G₂) e harc hglue hdots,
      G₁.newCircles_sum G₂]; dsimp only [G₁, G₂]; abel_nf

end Monoidal

/-! ### 2. Source-to-target bending equivalence and nested cup cobordisms -/

section BendingAndCups

/-- Canonical order-concatenation bijection `(Fin n ⊕ Fin m) ≃ (Fin 0 ⊕ Fin (n + m))` sending
`Sum.inl i ↦ Sum.inr (Fin.castAdd m i)` and `Sum.inr j ↦ Sum.inr (Fin.natAdd n j)`. -/
@[expose] def bendBoundaryEquiv (n m : ℕ) : (Fin n ⊕ Fin m) ≃ (Fin 0 ⊕ Fin (n + m)) :=
  finSumFinEquiv.trans (Equiv.emptySum (Fin 0) (Fin (n + m))).symm

@[simp, grind =] theorem bendBoundaryEquiv_inl (n m : ℕ) (i : Fin n) :
    bendBoundaryEquiv n m (Sum.inl i) = Sum.inr (Fin.castAdd m i) := rfl

@[simp, grind =] theorem bendBoundaryEquiv_inr (n m : ℕ) (j : Fin m) :
    bendBoundaryEquiv n m (Sum.inr j) = Sum.inr (Fin.natAdd n j) := rfl

@[simp, grind =] theorem bendBoundaryEquiv_symm_inr_castAdd (n m : ℕ) (i : Fin n) :
    (bendBoundaryEquiv n m).symm (Sum.inr (Fin.castAdd m i)) = Sum.inl i := by
  simp [bendBoundaryEquiv]

@[simp, grind =] theorem bendBoundaryEquiv_symm_inr_natAdd (n m : ℕ) (j : Fin m) :
    (bendBoundaryEquiv n m).symm (Sum.inr (Fin.natAdd n j)) = Sum.inr j := by
  simp [bendBoundaryEquiv]

/-- Source-to-target bending bijection `bend : CobOne n m ≃ CobOne 0 (n + m)`. -/
@[expose] def bend {n m : ℕ} : CobOne n m ≃ CobOne 0 (n + m) where
  toFun M :=
    { arc := (bendBoundaryEquiv n m).permCongr M.arc
      arc_involutive := fun x ↦ by simp [Equiv.permCongr_apply]
      dots := fun x ↦ M.dots ((bendBoundaryEquiv n m).symm x)
      dots_arc := fun x ↦ by simp [Equiv.permCongr_apply]
      closedIntervals := M.closedIntervals
      closedCircles := M.closedCircles }
  invFun N :=
    { arc := (bendBoundaryEquiv n m).symm.permCongr N.arc
      arc_involutive := fun x ↦ by simp [Equiv.permCongr_apply]
      dots := fun x ↦ N.dots (bendBoundaryEquiv n m x)
      dots_arc := fun x ↦ by simp [Equiv.permCongr_apply]
      closedIntervals := N.closedIntervals
      closedCircles := N.closedCircles }
  left_inv M := by
    ext x <;> [simp [Equiv.permCongr_apply]; simp; rfl; rfl]
  right_inv N := by
    ext x <;> [simp [Equiv.permCongr_apply]; simp; rfl; rfl]

/-- Unfolding formula for `CobOne.bend`. -/
theorem bend_def {n m : ℕ} (M : CobOne n m) :
    bend M = ⟨(bendBoundaryEquiv n m).permCongr M.arc, (bend M).arc_involutive,
        fun x ↦ M.dots ((bendBoundaryEquiv n m).symm x), (bend M).dots_arc,
        M.closedIntervals, M.closedCircles⟩ := rfl

@[simp, grind =] theorem bend_arc_apply {n m : ℕ} (M : CobOne n m) (x : Fin 0 ⊕ Fin (n + m)) :
    (bend M).arc x = bendBoundaryEquiv n m (M.arc ((bendBoundaryEquiv n m).symm x)) := rfl

@[simp, grind =] theorem bend_dots_apply {n m : ℕ} (M : CobOne n m) (x : Fin 0 ⊕ Fin (n + m)) :
    (bend M).dots x = M.dots ((bendBoundaryEquiv n m).symm x) := rfl

@[simp] theorem bend_closedIntervals {n m : ℕ} (M : CobOne n m) :
    (bend M).closedIntervals = M.closedIntervals := rfl

@[simp] theorem bend_closedCircles {n m : ℕ} (M : CobOne n m) :
    (bend M).closedCircles = M.closedCircles := rfl

/-- The `n`-fold nested-cup cobordism `cupCob n : CobOne 0 (n + n)`, pairing
`Sum.inr (Fin.castAdd n i) ↔ Sum.inr (Fin.natAdd n i)` with zero dots and zero closed
components. -/
@[expose] def cupCob (n : ℕ) : CobOne 0 (n + n) where
  arc := (bendBoundaryEquiv n n).permCongr (Equiv.sumComm (Fin n) (Fin n))
  arc_involutive x := by simp [Equiv.permCongr_apply]
  dots _ := 0; dots_arc _ := rfl; closedIntervals := 0; closedCircles := 0

/-- Unfolding formula for `CobOne.cupCob`. -/
theorem cupCob_def (n : ℕ) :
    cupCob n = ⟨(bendBoundaryEquiv n n).permCongr (Equiv.sumComm (Fin n) (Fin n)),
        (cupCob n).arc_involutive, fun _ ↦ 0, fun _ ↦ rfl, 0, 0⟩ := rfl

/-- The `n`-fold nested cup cobordism `cupCob n` coincides with `bend (id n)`. -/
theorem cupCob_eq_bend_id (n : ℕ) : cupCob n = bend (id n) := by
  ext x <;> rfl

@[simp, grind =] theorem cupCob_arc_inr_castAdd (n : ℕ) (i : Fin n) :
    (cupCob n).arc (Sum.inr (Fin.castAdd n i)) = Sum.inr (Fin.natAdd n i) := by
  simp [cupCob, Equiv.permCongr_apply]

@[grind =] theorem cupCob_arc_inr_natAdd (n : ℕ) (i : Fin n) :
    (cupCob n).arc (Sum.inr (Fin.natAdd n i)) = Sum.inr (Fin.castAdd n i) := by
  simp only [cupCob, Equiv.permCongr_apply, bendBoundaryEquiv_symm_inr_natAdd,
    Equiv.sumComm_apply, Sum.swap_inr, bendBoundaryEquiv_inl]

@[simp, grind =] theorem cupCob_dots (n : ℕ) (x : Fin 0 ⊕ Fin (n + n)) :
    (cupCob n).dots x = 0 := rfl

@[simp] theorem cupCob_closedIntervals (n : ℕ) : (cupCob n).closedIntervals = 0 := rfl

@[simp] theorem cupCob_closedCircles (n : ℕ) : (cupCob n).closedCircles = 0 := rfl

private lemma cup_chain_inv {n m : ℕ} (M : CobOne n m) (i : Fin n) :
    ∀ z ∈ (({Sum.inr (Sum.inr (Fin.castAdd m i)), Sum.inr (Sum.inl (Fin.castAdd n i))} ∪
      {Sum.inl (Sum.inr (Fin.castAdd n i)), Sum.inl (Sum.inr (Fin.natAdd n i))}) :
      Finset ((Fin 0 ⊕ Fin (n + n)) ⊕ (Fin (n + n) ⊕ Fin (n + m)))),
      (gluingSystem (tensor (id n) M) (cupCob n)).arc z ∈
        (({Sum.inr (Sum.inr (Fin.castAdd m i)), Sum.inr (Sum.inl (Fin.castAdd n i))} ∪
          {Sum.inl (Sum.inr (Fin.castAdd n i)), Sum.inl (Sum.inr (Fin.natAdd n i))}) :
          Finset ((Fin 0 ⊕ Fin (n + n)) ⊕ (Fin (n + n) ⊕ Fin (n + m)))) := by
  rintro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
  rcases hz with (rfl | rfl) | (rfl | rfl) <;>
    [exact Or.inl (Or.inr (by simp [gluingSystem_arc]));
     exact Or.inl (Or.inl (by simp [gluingSystem_arc]));
     exact Or.inr (Or.inr (by simp [gluingSystem_arc]));
     exact Or.inr (Or.inl (by
       simp only [gluingSystem_arc, Equiv.Perm.sumCongr_apply, Sum.map_inl,
         cupCob_arc_inr_natAdd]))]

private lemma cup_chain_zero {n m : ℕ} (M : CobOne n m) (i : Fin n) :
    ∀ z ∈ (({Sum.inr (Sum.inr (Fin.castAdd m i)), Sum.inr (Sum.inl (Fin.castAdd n i))} ∪
      {Sum.inl (Sum.inr (Fin.castAdd n i)), Sum.inl (Sum.inr (Fin.natAdd n i))}) :
      Finset ((Fin 0 ⊕ Fin (n + n)) ⊕ (Fin (n + n) ⊕ Fin (n + m)))),
      (gluingSystem (tensor (id n) M) (cupCob n)).halfWeight z = 0 := by
  rintro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with (rfl | rfl) | (rfl | rfl)
  · simp [TwoInvGluing.halfWeight_def, gluingSystem_arc]
  · simp [TwoInvGluing.halfWeight_def, gluingSystem_arc]
  · simp [TwoInvGluing.halfWeight_def]
  · simp [TwoInvGluing.halfWeight_def]

/-- Geometric realization of source-to-target bending via nested cup cobordisms:
`comp (tensor (id n) M) (cupCob n) = bend M`. -/
theorem comp_tensor_id_cupCob {n m : ℕ} (M : CobOne n m) :
    comp (tensor (id n) M) (cupCob n) = bend M := by
  let G := gluingSystem (tensor (id n) M) (cupCob n)
  let θ := compOuterEquiv (tensor (id n) M) (cupCob n); let w := G.walkPerm
  have hstep : ∀ (k : ℕ) (x y z : (Fin 0 ⊕ Fin (n + n)) ⊕ (Fin (n + n) ⊕ Fin (n + m))),
      (w ^ k) x = y → w y = z → (w ^ (k + 1)) x = z := fun k x y z hk hw ↦ by
    rw [add_comm k 1, pow_add, pow_one, Equiv.Perm.mul_apply]; exact (congrArg (⇑w) hk).trans hw
  let v₁ : Fin n → (Fin 0 ⊕ Fin (n + n)) ⊕ (Fin (n + n) ⊕ Fin (n + m)) :=
    fun i ↦ Sum.inl (Sum.inr (Fin.castAdd n i))
  let v₂ : Fin n → (Fin 0 ⊕ Fin (n + n)) ⊕ (Fin (n + n) ⊕ Fin (n + m)) :=
    fun i ↦ Sum.inl (Sum.inr (Fin.natAdd n i))
  let s₁ : Fin n → (Fin 0 ⊕ Fin (n + n)) ⊕ (Fin (n + n) ⊕ Fin (n + m)) :=
    fun i ↦ Sum.inr (Sum.inl (Fin.castAdd n i))
  let s₂ : Fin n → (Fin 0 ⊕ Fin (n + n)) ⊕ (Fin (n + n) ⊕ Fin (n + m)) :=
    fun i ↦ Sum.inr (Sum.inl (Fin.natAdd n i))
  let u₁ : Fin n → (Fin 0 ⊕ Fin (n + n)) ⊕ (Fin (n + n) ⊕ Fin (n + m)) :=
    fun i ↦ Sum.inr (Sum.inr (Fin.castAdd m i))
  let u₂ : Fin m → (Fin 0 ⊕ Fin (n + n)) ⊕ (Fin (n + n) ⊕ Fin (n + m)) :=
    fun j ↦ Sum.inr (Sum.inr (Fin.natAdd n j))
  have hw_v₁ : ∀ i, w (v₁ i) = s₂ i := fun i ↦ by
    dsimp only [w, TwoInvGluing.walkPerm_apply, G, gluingSystem_arc, gluingSystem_glue, v₁, s₂]
    simp [cupCob_arc_inr_castAdd]
  have hw_v₂ : ∀ i, w (v₂ i) = s₁ i := fun i ↦ by
    dsimp only [w, TwoInvGluing.walkPerm_apply, G, gluingSystem_arc, gluingSystem_glue, v₂, s₁]
    simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl, cupCob_arc_inr_natAdd, interfaceSwap_inl_inr]
  have hw_s₁ : ∀ i, w (s₁ i) = u₁ i := fun i ↦ by
    dsimp only [w, TwoInvGluing.walkPerm_apply, G, gluingSystem_arc, gluingSystem_glue, s₁, u₁]
    simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, tensor_arc_apply,
      tensorBoundaryEquiv_inl_castAdd, id_arc, Equiv.sumComm_apply, Sum.swap_inl, Sum.map_inl,
      tensorBoundaryEquiv_symm_inl_inr, interfaceSwap_inr_inr]
  have hw_s₂ : ∀ i, w (s₂ i) = match M.arc (Sum.inl i) with
      | Sum.inl i' => v₂ i' | Sum.inr j => u₂ j := by
    intro i; dsimp only [w, TwoInvGluing.walkPerm_apply, G, gluingSystem_arc, gluingSystem_glue, s₂]
    simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, tensor_arc_apply,
      tensorBoundaryEquiv_inl_natAdd]
    rcases M.arc (Sum.inl i) with i' | j <;> rfl
  have hw_u₂ : ∀ j, w (u₂ j) = match M.arc (Sum.inr j) with
      | Sum.inl i => v₂ i | Sum.inr j' => u₂ j' := by
    intro j; dsimp only [w, TwoInvGluing.walkPerm_apply, G, gluingSystem_arc, gluingSystem_glue, u₂]
    simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, tensor_arc_apply,
      tensorBoundaryEquiv_inr_natAdd]
    rcases M.arc (Sum.inr j) with i | j' <;> rfl
  obtain ⟨hclosed_int, hclosed_cir⟩ := no_closed_of_all_outer G <| by
    have h_u₁ : ∀ i, G.hasOuter (Quotient.mk G.compSetoid (u₁ i)) :=
      fun i ↦ G.hasOuter_mk_outer (θ (Sum.inr (Fin.castAdd m i)))
    have h_s₁ : ∀ i, Quotient.mk G.compSetoid (s₁ i) = Quotient.mk G.compSetoid (u₁ i) :=
      fun i ↦ by
        rw [(G.mk_compSetoid_arc (s₁ i)).symm]; congr 1
        dsimp only [G, gluingSystem_arc, s₁, u₁]
        simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, tensor_arc_apply,
          tensorBoundaryEquiv_inl_castAdd, id_arc, Equiv.sumComm_apply, Sum.swap_inl, Sum.map_inl,
          tensorBoundaryEquiv_symm_inl_inr]
    have h_v₁ : ∀ i, Quotient.mk G.compSetoid (v₁ i) = Quotient.mk G.compSetoid (u₁ i) :=
      fun i ↦ (G.mk_compSetoid_glue (v₁ i)).symm.trans (h_s₁ i)
    have h_v₂ : ∀ i, Quotient.mk G.compSetoid (v₂ i) = Quotient.mk G.compSetoid (u₁ i) :=
      fun i ↦ by
        have h : Quotient.mk G.compSetoid (v₂ i) = Quotient.mk G.compSetoid (v₁ i) := by
          rw [(G.mk_compSetoid_arc (v₂ i)).symm]; congr 1
          dsimp only [G, gluingSystem_arc, v₂, v₁]
          simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl, cupCob_arc_inr_natAdd]
        exact h.trans (h_v₁ i)
    refine Quotient.ind fun v ↦ ?_; rcases v with (k | c) | (c | r)
    · exact Fin.elim0 k
    · rcases fin_add_cases c with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · change G.hasOuter (Quotient.mk G.compSetoid (v₁ i)); rw [h_v₁]; exact h_u₁ i
      · change G.hasOuter (Quotient.mk G.compSetoid (v₂ i)); rw [h_v₂]; exact h_u₁ i
    · rcases fin_add_cases c with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · change G.hasOuter (Quotient.mk G.compSetoid (s₁ i)); rw [h_s₁]; exact h_u₁ i
      · change G.hasOuter (Quotient.mk G.compSetoid (s₂ i))
        rw [(G.mk_compSetoid_glue (s₂ i)).symm.trans (h_v₂ i)]; exact h_u₁ i
    · rcases fin_add_cases r with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact h_u₁ i
      · exact G.hasOuter_mk_outer (θ (Sum.inr (Fin.natAdd n j)))
  have hwalk_bend : ∀ x : Fin n ⊕ Fin m,
      G.inducedArc (θ (bendBoundaryEquiv n m x)) = θ (bendBoundaryEquiv n m (M.arc x)) ∧
        G.inducedDots (θ (bendBoundaryEquiv n m x)) = M.dots x := by
    intro x; rcases x with i | j
    · cases hM : M.arc (Sum.inl i) with
      | inl i' =>
        have hw1 : w (u₁ i) = v₁ i := by
          dsimp only [w, TwoInvGluing.walkPerm_apply, G, gluingSystem_arc, gluingSystem_glue,
            u₁, v₁]
          simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, tensor_arc_apply,
            tensorBoundaryEquiv_inr_castAdd, id_arc, Equiv.sumComm_apply, Sum.swap_inr, Sum.map_inl,
            tensorBoundaryEquiv_symm_inl_inl, interfaceSwap_inr_inl]
        have hw2 : (w ^ 2) (u₁ i) = s₂ i :=
          hstep 1 _ _ (s₂ i) (by simpa [pow_one] using hw1) (hw_v₁ i)
        have hw3 : (w ^ 3) (u₁ i) = v₂ i' :=
          hstep 2 _ _ (v₂ i') hw2 (by rw [hw_s₂, hM])
        have hw4 : (w ^ 4) (u₁ i) = s₁ i' :=
          hstep 3 _ _ (s₁ i') hw3 (hw_v₂ i')
        have hw5 : (w ^ 5) (u₁ i) = u₁ i' :=
          hstep 4 _ _ (u₁ i') hw4 (hw_s₁ i')
        by_cases hii' : i' = i
        · subst i'
          have hper : Function.minimalPeriod w (u₁ i) = 5 :=
            minimalPeriod_eq_of_lt w _ (by omega) hw5 fun k _ _ ↦ by
              rcases k with _ | _ | _ | _ | _ | k
              · omega
              · simp [hw1, u₁, v₁]
              · simp [hw2, u₁, s₂]
              · simp [hw3, u₁, v₂]
              · simp [hw4, u₁, s₁]
              · omega
          refine ⟨Subtype.ext ?_, ?_⟩
          · dsimp only [G.coe_inducedArc_apply, θ, compOuterEquiv_inr, bendBoundaryEquiv_inl]
            change (if Even (Function.minimalPeriod w (u₁ i)) then
              (w ^ (Function.minimalPeriod w (u₁ i) / 2)) (u₁ i) else u₁ i) = u₁ i
            rw [hper, ite_eq_right (by decide : ¬Even 5)]
          · have hr5 : Finset.range 5 = {0, 1, 2, 3, 4} := by decide
            have hdisj5 : Disjoint ({s₂ i} :
                Finset ((Fin 0 ⊕ Fin (n + n)) ⊕ (Fin (n + n) ⊕ Fin (n + m))))
                ({u₁ i, s₁ i} ∪ {v₁ i, v₂ i}) := by
              rw [Finset.disjoint_left]; rintro z hz₁ hz₂
              simp only [Finset.mem_singleton, Finset.mem_union, Finset.mem_insert, u₁, s₁, v₁, v₂,
                s₂] at hz₁ hz₂
              rcases hz₂ with (h | h) | (h | h) <;>
                simp only [hz₁, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq] at h
              have := Fin.ext_iff.mp h; simp at this; omega
            dsimp only [bendBoundaryEquiv_inl]
            rw [← show G.dots (s₂ i) = M.dots (Sum.inl i) by
              simp only [G, gluingSystem_dots, Sum.elim_inr, s₂, tensor_dots_apply,
                tensorBoundaryEquiv_inl_natAdd]]
            refine inducedDots_of_period_single G (θ (Sum.inr (Fin.castAdd m i))) hper (s₂ i)
              ({u₁ i, s₁ i} ∪ {v₁ i, v₂ i}) ?_ hdisj5
              (by simp only [G, gluingSystem_arc, Equiv.Perm.sumCongr_apply, Sum.map_inr, s₂,
                tensor_arc_apply, tensorBoundaryEquiv_inl_natAdd, hM,
                tensorBoundaryEquiv_symm_inr_inl])
              (cup_chain_inv M i) (cup_chain_zero M i)
            change (Finset.range 5).image (fun k ↦ (w ^ k) (u₁ i)) = _
            rw [hr5]
            simp only [Finset.image_insert, Finset.image_singleton, pow_zero, pow_one,
              Equiv.Perm.coe_one, id_eq, hw1, hw2, hw3, hw4]
            ext z; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]; tauto
        · have hM' : M.arc (Sum.inl i') = Sum.inl i := by rw [← hM, M.arc_apply_arc]
          have hw1' : w (u₁ i') = v₁ i' := by
            dsimp only [w, TwoInvGluing.walkPerm_apply, G, gluingSystem_arc, gluingSystem_glue,
              u₁, v₁]
            simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, tensor_arc_apply,
              tensorBoundaryEquiv_inr_castAdd, id_arc, Equiv.sumComm_apply, Sum.swap_inr,
              Sum.map_inl, tensorBoundaryEquiv_symm_inl_inl, interfaceSwap_inr_inl]
          have hw6 : (w ^ 6) (u₁ i) = v₁ i' := hstep 5 _ _ (v₁ i') hw5 hw1'
          have hw7 : (w ^ 7) (u₁ i) = s₂ i' := hstep 6 _ _ (s₂ i') hw6 (hw_v₁ i')
          have hw8 : (w ^ 8) (u₁ i) = v₂ i :=
            hstep 7 _ _ (v₂ i) hw7 (by rw [hw_s₂, hM'])
          have hw9 : (w ^ 9) (u₁ i) = s₁ i := hstep 8 _ _ (s₁ i) hw8 (hw_v₂ i)
          have hw10 : (w ^ 10) (u₁ i) = u₁ i := hstep 9 _ _ (u₁ i) hw9 (hw_s₁ i)
          have hper : Function.minimalPeriod w (u₁ i) = 10 :=
            minimalPeriod_eq_of_lt w _ (by omega) hw10 fun k _ _ ↦ by
              rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
              · omega
              · simp [hw1, u₁, v₁]
              · simp [hw2, u₁, s₂]
              · simp [hw3, u₁, v₂]
              · simp [hw4, u₁, s₁]
              · simp [hw5, u₁, hii']
              · simp [hw6, u₁, v₁]
              · simp [hw7, u₁, s₂]
              · simp [hw8, u₁, v₂]
              · simp [hw9, u₁, s₁]
              · omega
          refine ⟨Subtype.ext ?_, ?_⟩
          · dsimp only [G.coe_inducedArc_apply, θ, compOuterEquiv_inr, bendBoundaryEquiv_inl]
            change (if Even (Function.minimalPeriod w (u₁ i)) then
              (w ^ (Function.minimalPeriod w (u₁ i) / 2)) (u₁ i) else u₁ i) = u₁ i'
            rw [hper]; exact hw5
          · have hr10 : Finset.range 10 = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
            have hdisj : Disjoint ({s₂ i, G.arc (s₂ i)} :
                Finset ((Fin 0 ⊕ Fin (n + n)) ⊕ (Fin (n + n) ⊕ Fin (n + m))))
                (({u₁ i, s₁ i} ∪ {v₁ i, v₂ i}) ∪ ({u₁ i', s₁ i'} ∪ {v₁ i', v₂ i'})) := by
              rw [Finset.disjoint_left]; rintro z hz₁ hz₂
              simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, G,
                gluingSystem_arc, s₂, Equiv.Perm.sumCongr_apply, Sum.map_inr, tensor_arc_apply,
                tensorBoundaryEquiv_inl_natAdd, hM, u₁, s₁, v₁, v₂] at hz₁ hz₂
              rcases hz₁ with rfl | rfl <;>
                rcases hz₂ with ((h | h) | (h | h)) | ((h | h) | (h | h))
              all_goals simp only [tensorBoundaryEquiv_symm_inr_inl, Sum.inr.injEq, Sum.inl.injEq,
                reduceCtorEq] at h
              all_goals { have := Fin.ext_iff.mp h; simp at this; omega }
            dsimp only [bendBoundaryEquiv_inl]
            rw [← show G.dots (s₂ i) = M.dots (Sum.inl i) by
              simp only [G, gluingSystem_dots, Sum.elim_inr, s₂, tensor_dots_apply,
                tensorBoundaryEquiv_inl_natAdd]]
            refine inducedDots_of_period_pair G (θ (Sum.inr (Fin.castAdd m i))) hper (s₂ i)
              (({u₁ i, s₁ i} ∪ {v₁ i, v₂ i}) ∪ ({u₁ i', s₁ i'} ∪ {v₁ i', v₂ i'})) ?_ hdisj ?_ ?_
            · change (Finset.range 10).image (fun k ↦ (w ^ k) (u₁ i)) = _
              rw [hr10]
              simp only [Finset.image_insert, Finset.image_singleton, pow_zero, pow_one,
                Equiv.Perm.coe_one, id_eq, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9]
              ext z; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, G,
                gluingSystem_arc, s₂, Equiv.Perm.sumCongr_apply, Sum.map_inr, tensor_arc_apply,
                tensorBoundaryEquiv_inl_natAdd, hM]; grind
            · rintro z hz; rcases Finset.mem_union.mp hz with h | h
              exacts [Finset.mem_union_left _ (cup_chain_inv M i z h),
                Finset.mem_union_right _ (cup_chain_inv M i' z h)]
            · rintro z hz; rcases Finset.mem_union.mp hz with h | h
              exacts [cup_chain_zero M i z h, cup_chain_zero M i' z h]
      | inr j =>
        have hM' : M.arc (Sum.inr j) = Sum.inl i := by rw [← hM, M.arc_apply_arc]
        have hw1 : w (u₁ i) = v₁ i := by
          dsimp only [w, TwoInvGluing.walkPerm_apply, G, gluingSystem_arc, gluingSystem_glue,
            u₁, v₁]
          simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, tensor_arc_apply,
            tensorBoundaryEquiv_inr_castAdd, id_arc, Equiv.sumComm_apply, Sum.swap_inr, Sum.map_inl,
            tensorBoundaryEquiv_symm_inl_inl, interfaceSwap_inr_inl]
        have hw2 : (w ^ 2) (u₁ i) = s₂ i :=
          hstep 1 _ _ (s₂ i) (by simpa [pow_one] using hw1) (hw_v₁ i)
        have hw3 : (w ^ 3) (u₁ i) = u₂ j :=
          hstep 2 _ _ (u₂ j) hw2 (by rw [hw_s₂, hM])
        have hw4 : (w ^ 4) (u₁ i) = v₂ i :=
          hstep 3 _ _ (v₂ i) hw3 (by rw [hw_u₂, hM'])
        have hw5 : (w ^ 5) (u₁ i) = s₁ i :=
          hstep 4 _ _ (s₁ i) hw4 (hw_v₂ i)
        have hw6 : (w ^ 6) (u₁ i) = u₁ i :=
          hstep 5 _ _ (u₁ i) hw5 (hw_s₁ i)
        have hper : Function.minimalPeriod w (u₁ i) = 6 :=
          minimalPeriod_eq_of_lt w _ (by omega) hw6 fun k _ _ ↦ by
            rcases k with _ | _ | _ | _ | _ | _ | k
            · omega
            · simp [hw1, u₁, v₁]
            · simp [hw2, u₁, s₂]
            · rw [hw3]; dsimp only [u₁, u₂]; intro h'
              injection h' with h''; injection h'' with h'''
              have := congrArg Fin.val h'''; simp at this; omega
            · simp [hw4, u₁, v₂]
            · simp [hw5, u₁, s₁]
            · omega
        refine ⟨Subtype.ext ?_, ?_⟩
        · dsimp only [G.coe_inducedArc_apply, θ, compOuterEquiv_inr, bendBoundaryEquiv_inl,
            bendBoundaryEquiv_inr]
          change (if Even (Function.minimalPeriod w (u₁ i)) then
            (w ^ (Function.minimalPeriod w (u₁ i) / 2)) (u₁ i) else u₁ i) = u₂ j
          rw [hper]; exact hw3
        · have hr6 : Finset.range 6 = {0, 1, 2, 3, 4, 5} := by decide
          have hdisj : Disjoint ({s₂ i, G.arc (s₂ i)} :
              Finset ((Fin 0 ⊕ Fin (n + n)) ⊕ (Fin (n + n) ⊕ Fin (n + m))))
              ({u₁ i, s₁ i} ∪ {v₁ i, v₂ i}) := by
            rw [Finset.disjoint_left]; rintro z hz₁ hz₂
            simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, G,
              gluingSystem_arc, s₂, u₁, s₁, v₁, v₂, Equiv.Perm.sumCongr_apply, Sum.map_inr,
              tensor_arc_apply, tensorBoundaryEquiv_inl_natAdd, hM] at hz₁ hz₂
            rcases hz₁ with rfl | rfl <;> rcases hz₂ with (h | h) | (h | h)
            all_goals simp only [tensorBoundaryEquiv_symm_inr_inr, Sum.inr.injEq, Sum.inl.injEq,
              reduceCtorEq] at h
            all_goals { have := Fin.ext_iff.mp h; simp at this; omega }
          dsimp only [bendBoundaryEquiv_inl]
          rw [← show G.dots (s₂ i) = M.dots (Sum.inl i) by
            simp only [G, gluingSystem_dots, Sum.elim_inr, s₂, tensor_dots_apply,
              tensorBoundaryEquiv_inl_natAdd]]
          refine inducedDots_of_period_pair G (θ (Sum.inr (Fin.castAdd m i))) hper (s₂ i)
            ({u₁ i, s₁ i} ∪ {v₁ i, v₂ i}) ?_ hdisj
            (cup_chain_inv M i) (cup_chain_zero M i)
          change (Finset.range 6).image (fun k ↦ (w ^ k) (u₁ i)) = _
          rw [hr6]
          simp only [Finset.image_insert, Finset.image_singleton, pow_zero, pow_one,
            Equiv.Perm.coe_one, id_eq, hw1, hw2, hw3, hw4, hw5]
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, G,
            gluingSystem_arc, s₂, Equiv.Perm.sumCongr_apply, Sum.map_inr, tensor_arc_apply,
            tensorBoundaryEquiv_inl_natAdd, hM]; grind
    · cases hM : M.arc (Sum.inr j) with
      | inl i =>
        have hM' : M.arc (Sum.inl i) = Sum.inr j := by rw [← hM, M.arc_apply_arc]
        have hw1 : w (u₂ j) = v₂ i := by rw [hw_u₂, hM]
        have hw2 : (w ^ 2) (u₂ j) = s₁ i :=
          hstep 1 _ _ (s₁ i) (by simpa [pow_one] using hw1) (hw_v₂ i)
        have hw3 : (w ^ 3) (u₂ j) = u₁ i :=
          hstep 2 _ _ (u₁ i) hw2 (hw_s₁ i)
        have hw4 : (w ^ 4) (u₂ j) = v₁ i :=
          hstep 3 _ _ (v₁ i) hw3 (by
            dsimp only [w, TwoInvGluing.walkPerm_apply, G, gluingSystem_arc, gluingSystem_glue,
              u₁, v₁]
            simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, tensor_arc_apply,
              tensorBoundaryEquiv_inr_castAdd, id_arc, Equiv.sumComm_apply, Sum.swap_inr,
              Sum.map_inl, tensorBoundaryEquiv_symm_inl_inl, interfaceSwap_inr_inl])
        have hw5 : (w ^ 5) (u₂ j) = s₂ i :=
          hstep 4 _ _ (s₂ i) hw4 (hw_v₁ i)
        have hw6 : (w ^ 6) (u₂ j) = u₂ j :=
          hstep 5 _ _ (u₂ j) hw5 (by rw [hw_s₂, hM'])
        have hper : Function.minimalPeriod w (u₂ j) = 6 :=
          minimalPeriod_eq_of_lt w _ (by omega) hw6 fun k _ _ ↦ by
            rcases k with _ | _ | _ | _ | _ | _ | k
            · omega
            · simp [hw1, u₂, v₂]
            · simp [hw2, u₂, s₁]
            · rw [hw3]; dsimp only [u₂, u₁]; intro h'
              injection h' with h''; injection h'' with h'''
              have := congrArg Fin.val h'''; simp at this; omega
            · simp [hw4, u₂, v₁]
            · simp [hw5, u₂, s₂]
            · omega
        refine ⟨Subtype.ext ?_, ?_⟩
        · dsimp only [G.coe_inducedArc_apply, θ, compOuterEquiv_inr, bendBoundaryEquiv_inl,
            bendBoundaryEquiv_inr]
          change (if Even (Function.minimalPeriod w (u₂ j)) then
            (w ^ (Function.minimalPeriod w (u₂ j) / 2)) (u₂ j) else u₂ j) = u₁ i
          rw [hper]; exact hw3
        · have hr6 : Finset.range 6 = {0, 1, 2, 3, 4, 5} := by decide
          have hdisj : Disjoint ({u₂ j, G.arc (u₂ j)} :
              Finset ((Fin 0 ⊕ Fin (n + n)) ⊕ (Fin (n + n) ⊕ Fin (n + m))))
              ({u₁ i, s₁ i} ∪ {v₁ i, v₂ i}) := by
            rw [Finset.disjoint_left]; rintro z hz₁ hz₂
            simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, u₂, u₁, s₁, v₁,
              v₂, G, gluingSystem_arc, Equiv.Perm.sumCongr_apply, Sum.map_inr, tensor_arc_apply,
              tensorBoundaryEquiv_inr_natAdd, hM] at hz₁ hz₂
            rcases hz₁ with rfl | rfl <;> rcases hz₂ with (h | h) | (h | h)
            all_goals simp only [tensorBoundaryEquiv_symm_inr_inl, Sum.inr.injEq, Sum.inl.injEq,
              reduceCtorEq] at h
            all_goals { have := Fin.ext_iff.mp h; simp at this; omega }
          rw [← show G.dots (u₂ j) = M.dots (Sum.inr j) by simp [G, gluingSystem_dots, u₂]]
          refine inducedDots_of_period_pair G (θ (Sum.inr (Fin.natAdd n j))) hper (u₂ j)
            ({u₁ i, s₁ i} ∪ {v₁ i, v₂ i}) ?_ hdisj
            (cup_chain_inv M i) (cup_chain_zero M i)
          change (Finset.range 6).image (fun k ↦ (w ^ k) (u₂ j)) = _
          rw [hr6]
          simp only [Finset.image_insert, Finset.image_singleton, pow_zero, pow_one,
            Equiv.Perm.coe_one, id_eq, hw1, hw2, hw3, hw4, hw5]
          have harc_u₂ : G.arc (u₂ j) = s₂ i := by
            simp only [G, gluingSystem_arc, Equiv.Perm.sumCongr_apply, Sum.map_inr, u₂,
              tensor_arc_apply, tensorBoundaryEquiv_inr_natAdd, hM,
              tensorBoundaryEquiv_symm_inr_inl, s₂]
          rw [harc_u₂]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
          grind
      | inr j' =>
        have hw1 : w (u₂ j) = u₂ j' := by rw [hw_u₂, hM]
        by_cases hjj' : j = j'
        · subst hjj'
          have hper : Function.minimalPeriod w (u₂ j) = 1 :=
            minimalPeriod_eq_of_lt w _ (by omega) (by simpa [pow_one] using hw1)
              (fun _ _ _ ↦ by omega)
          refine ⟨Subtype.ext ?_, ?_⟩
          · dsimp only [G.coe_inducedArc_apply, θ, compOuterEquiv_inr]
            change (if Even (Function.minimalPeriod w (u₂ j)) then
              (w ^ (Function.minimalPeriod w (u₂ j) / 2)) (u₂ j) else u₂ j) = u₂ j
            rw [hper]; simp [Nat.not_even_one]
          · rw [G.inducedDots_def, G.compDots_def, G.compFinset_mk_outer]
            change G.arcDotSum ((Finset.range (Function.minimalPeriod w (u₂ j))).image
              (fun k ↦ (w ^ k) (u₂ j))) = M.dots (Sum.inr j)
            rw [hper]; simp [G.arcDotSum_def, TwoInvGluing.halfWeight_def, u₂, hM, G]
        · have hM' : M.arc (Sum.inr j') = Sum.inr j := by rw [← hM, M.arc_apply_arc]
          have hw1' : w (u₂ j') = u₂ j := by rw [hw_u₂, hM']
          have hw2 : (w ^ 2) (u₂ j) = u₂ j :=
            hstep 1 _ _ (u₂ j) (by simpa [pow_one] using hw1) hw1'
          have hper : Function.minimalPeriod w (u₂ j) = 2 :=
            minimalPeriod_eq_of_lt w _ (by omega) hw2 fun k _ _ ↦ by
              rcases k with _ | _ | k
              · omega
              · simp [hw1, u₂, Ne.symm hjj']
              · omega
          refine ⟨Subtype.ext ?_, ?_⟩
          · dsimp only [G.coe_inducedArc_apply, θ, compOuterEquiv_inr]
            change (if Even (Function.minimalPeriod w (u₂ j)) then
              (w ^ (Function.minimalPeriod w (u₂ j) / 2)) (u₂ j) else u₂ j) = u₂ j'
            rw [hper]; exact hw1
          · have hr2 : Finset.range 2 = {0, 1} := by decide
            rw [G.inducedDots_def, G.compDots_def, G.compFinset_mk_outer]
            change G.arcDotSum ((Finset.range (Function.minimalPeriod w (u₂ j))).image
              (fun k ↦ (w ^ k) (u₂ j))) = M.dots (Sum.inr j)
            rw [hper, hr2]
            simp only [Finset.image_insert, Finset.image_singleton, pow_zero, pow_one,
              Equiv.Perm.coe_one, id_eq, hw1]
            have hpair : ({u₂ j, u₂ j'} :
                Finset ((Fin 0 ⊕ Fin (n + n)) ⊕ (Fin (n + n) ⊕ Fin (n + m)))) =
                {u₂ j, G.arc (u₂ j)} := by simp [G, gluingSystem_arc, u₂, hM]
            rw [hpair, G.arcDotSum_pair]; simp [G, gluingSystem_dots, u₂]
  ext y
  · obtain ⟨x, rfl⟩ := (bendBoundaryEquiv n m).surjective y
    rw [comp_arc_apply, (hwalk_bend x).1, θ.symm_apply_apply, bend_arc_apply,
      Equiv.symm_apply_apply]
  · obtain ⟨x, rfl⟩ := (bendBoundaryEquiv n m).surjective y
    rw [comp_dots_apply, (hwalk_bend x).2, bend_dots_apply, Equiv.symm_apply_apply]
  · rw [comp_closedIntervals, hclosed_int]; simp
  · rw [comp_closedCircles, hclosed_cir]; simp

end BendingAndCups

/-! ### 3. Two-sided trace closure and Frobenius adjunction -/

section TraceAndFrobenius

/-- Weighted two-involution system `traceGluing f g` on `(Fin n ⊕ Fin m) ⊕ (Fin n ⊕ Fin m)`
identifying corresponding outer boundary points of `f, g : CobOne n m` without free outer
boundary. -/
@[expose] def traceGluing {n m : ℕ} (f g : CobOne n m) :
    TwoInvGluing ((Fin n ⊕ Fin m) ⊕ (Fin n ⊕ Fin m)) where
  arc := Equiv.Perm.sumCongr f.arc g.arc; arc_involutive := by rintro (x | x) <;> simp
  glue := Equiv.sumComm (Fin n ⊕ Fin m) (Fin n ⊕ Fin m); glue_involutive := sumComm_involutive _
  dots := Sum.elim f.dots g.dots; dots_arc := by rintro (x | x) <;> simp

/-- Unfolding formula for `CobOne.traceGluing`. -/
theorem traceGluing_def {n m : ℕ} (f g : CobOne n m) :
    traceGluing f g = ⟨Equiv.Perm.sumCongr f.arc g.arc, (traceGluing f g).arc_involutive,
        Equiv.sumComm (Fin n ⊕ Fin m) (Fin n ⊕ Fin m), (traceGluing f g).glue_involutive,
        Sum.elim f.dots g.dots, (traceGluing f g).dots_arc⟩ := rfl

@[simp] theorem traceGluing_arc {n m : ℕ} (f g : CobOne n m) :
    (traceGluing f g).arc = Equiv.Perm.sumCongr f.arc g.arc := rfl

@[simp] theorem traceGluing_glue {n m : ℕ} (f g : CobOne n m) :
    (traceGluing f g).glue = Equiv.sumComm (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) := rfl

@[simp] theorem traceGluing_dots {n m : ℕ} (f g : CobOne n m) :
    (traceGluing f g).dots = Sum.elim f.dots g.dots := rfl

/-- Two-sided trace closure `trace f g : CobOne 0 0` of `f, g : CobOne n m`. -/
@[expose] noncomputable def trace {n m : ℕ} (f g : CobOne n m) : CobOne 0 0 where
  arc := 1; arc_involutive _ := rfl; dots := 0; dots_arc _ := rfl
  closedIntervals := f.closedIntervals + g.closedIntervals + (traceGluing f g).newIntervals
  closedCircles := f.closedCircles + g.closedCircles + (traceGluing f g).newCircles

/-- Unfolding formula for `CobOne.trace`. -/
theorem trace_def {n m : ℕ} (f g : CobOne n m) :
    trace f g = ⟨1, fun _ ↦ rfl, 0, fun _ ↦ rfl,
        f.closedIntervals + g.closedIntervals + (traceGluing f g).newIntervals,
        f.closedCircles + g.closedCircles + (traceGluing f g).newCircles⟩ := rfl

@[simp] theorem trace_closedIntervals {n m : ℕ} (f g : CobOne n m) :
    (trace f g).closedIntervals =
      f.closedIntervals + g.closedIntervals + (traceGluing f g).newIntervals := rfl

@[simp] theorem trace_closedCircles {n m : ℕ} (f g : CobOne n m) :
    (trace f g).closedCircles =
      f.closedCircles + g.closedCircles + (traceGluing f g).newCircles := rfl

/-- Symmetry of the two-sided trace closure: `trace f g = trace g f`. -/
theorem trace_symm {n m : ℕ} (f g : CobOne n m) : trace f g = trace g f := by
  let e := Equiv.sumComm (Fin n ⊕ Fin m) (Fin n ⊕ Fin m)
  apply ext_zero
  · dsimp only [trace_closedIntervals]
    rw [TwoInvGluing.newIntervals_eq_of_equiv (S₂ := traceGluing g f) e
      (by rintro (x | x) <;> simp [e]) (by rintro (x | x) <;> simp [e])
      (by rintro (x | x) <;> simp [e]), add_comm f.closedIntervals]
  · dsimp only [trace_closedCircles]
    rw [TwoInvGluing.newCircles_eq_of_equiv (S₂ := traceGluing g f) e
      (by rintro (x | x) <;> simp [e]) (by rintro (x | x) <;> simp [e])
      (by rintro (x | x) <;> simp [e]), add_comm f.closedCircles]

/-- Reflection invariance of the two-sided trace closure:
`trace (refl f) (refl g) = trace f g`. -/
theorem trace_refl {n m : ℕ} (f g : CobOne n m) : trace (refl f) (refl g) = trace f g := by
  let s := Equiv.sumComm (Fin m) (Fin n); let e := Equiv.sumCongr s s
  apply ext_zero
  · dsimp only [trace_closedIntervals, refl_closedIntervals]
    rw [TwoInvGluing.newIntervals_eq_of_equiv (S₂ := traceGluing f g) e
      (by rintro ((j | i) | (j | i)) <;> simp [e, s])
      (by rintro ((j | i) | (j | i)) <;> simp [e, s])
      (by rintro ((j | i) | (j | i)) <;> simp [e, s])]
  · dsimp only [trace_closedCircles, refl_closedCircles]
    rw [TwoInvGluing.newCircles_eq_of_equiv (S₂ := traceGluing f g) e
      (by rintro ((j | i) | (j | i)) <;> simp [e, s])
      (by rintro ((j | i) | (j | i)) <;> simp [e, s])
      (by rintro ((j | i) | (j | i)) <;> simp [e, s])]

/-- Every closed trace `trace f g : CobOne 0 0` is self-adjoint under reflection. -/
theorem refl_trace {n m : ℕ} (f g : CobOne n m) : refl (trace f g) = trace f g :=
  refl_eq_self_of_zero _

/-- Reduction of two-sided trace closure to bending and composition:
`trace f g = comp (refl (bend g)) (bend f)`. -/
theorem trace_eq_comp_refl_bend {n m : ℕ} (f g : CobOne n m) :
    trace f g = comp (refl (bend g)) (bend f) := by
  let e : ((Fin n ⊕ Fin m) ⊕ (Fin n ⊕ Fin m)) ≃ ((Fin 0 ⊕ Fin (n + m)) ⊕ (Fin (n + m) ⊕ Fin 0)) :=
    Equiv.sumCongr (bendBoundaryEquiv n m)
      ((bendBoundaryEquiv n m).trans (Equiv.sumComm (Fin 0) (Fin (n + m))))
  apply ext_zero
  · dsimp only [trace_closedIntervals, comp_closedIntervals, refl_closedIntervals,
      bend_closedIntervals]
    rw [TwoInvGluing.newIntervals_eq_of_equiv (S₂ := gluingSystem (refl (bend g)) (bend f)) e
      (by rintro ((i | j) | (i | j)) <;> simp [e])
      (by rintro ((i | j) | (i | j)) <;> rfl)
      (by rintro ((i | j) | (i | j)) <;> simp [e])]
  · dsimp only [trace_closedCircles, comp_closedCircles, refl_closedCircles, bend_closedCircles]
    rw [TwoInvGluing.newCircles_eq_of_equiv (S₂ := gluingSystem (refl (bend g)) (bend f)) e
      (by rintro ((i | j) | (i | j)) <;> simp [e])
      (by rintro ((i | j) | (i | j)) <;> rfl)
      (by rintro ((i | j) | (i | j)) <;> simp [e])]

/-- For cobordisms `x, y : CobOne 0 m` with empty source, `trace x y = comp (refl y) x`. -/
theorem trace_zero_left {m : ℕ} (x y : CobOne 0 m) : trace x y = comp (refl y) x := by
  let e : ((Fin 0 ⊕ Fin m) ⊕ (Fin 0 ⊕ Fin m)) ≃ ((Fin 0 ⊕ Fin m) ⊕ (Fin m ⊕ Fin 0)) :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm (Fin 0) (Fin m))
  apply ext_zero
  · dsimp only [trace_closedIntervals, comp_closedIntervals, refl_closedIntervals]
    rw [TwoInvGluing.newIntervals_eq_of_equiv (S₂ := gluingSystem (refl y) x) e
      (by rintro ((k | j) | (k | j)) <;> [exact Fin.elim0 k; rfl; exact Fin.elim0 k; rfl])
      (by rintro ((k | j) | (k | j)) <;> [exact Fin.elim0 k; rfl; exact Fin.elim0 k; rfl])
      (by rintro ((k | j) | (k | j)) <;> [exact Fin.elim0 k; rfl; exact Fin.elim0 k; rfl])]
  · dsimp only [trace_closedCircles, comp_closedCircles, refl_closedCircles]
    rw [TwoInvGluing.newCircles_eq_of_equiv (S₂ := gluingSystem (refl y) x) e
      (by rintro ((k | j) | (k | j)) <;> [exact Fin.elim0 k; rfl; exact Fin.elim0 k; rfl])
      (by rintro ((k | j) | (k | j)) <;> [exact Fin.elim0 k; rfl; exact Fin.elim0 k; rfl])
      (by rintro ((k | j) | (k | j)) <;> [exact Fin.elim0 k; rfl; exact Fin.elim0 k; rfl])]

/-- Frobenius adjunction on the left:
`trace (comp g f) h = trace f (comp (refl g) h)`. -/
theorem trace_comp_left {n m p : ℕ} (g : CobOne m p) (f : CobOne n m) (h : CobOne n p) :
    trace (comp g f) h = trace f (comp (refl g) h) := by
  let S₁ := (gluingSystem g f).sum (trivialGluing h)
  let g₁ : Equiv.Perm (((Fin n ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)) ⊕ (Fin n ⊕ Fin p)) :=
    Function.Involutive.toPerm (fun v ↦ match v with
      | Sum.inl (Sum.inl (Sum.inl i)) => Sum.inr (Sum.inl i)
      | Sum.inl (Sum.inl (Sum.inr j)) => Sum.inl (Sum.inl (Sum.inr j))
      | Sum.inl (Sum.inr (Sum.inl j)) => Sum.inl (Sum.inr (Sum.inl j))
      | Sum.inl (Sum.inr (Sum.inr l)) => Sum.inr (Sum.inr l)
      | Sum.inr (Sum.inl i) => Sum.inl (Sum.inl (Sum.inl i))
      | Sum.inr (Sum.inr l) => Sum.inl (Sum.inr (Sum.inr l)))
      (by rintro (((i | j) | (j | l)) | (i | l)) <;> rfl)
  have hg₁ : Function.Involutive g₁ := fun v ↦ g₁.left_inv v
  have hdisj₁ : ∀ v, S₁.glue v = v ∨ g₁ v = v := by
    rintro (((i | j) | (j | l)) | (i | l)) <;>
      [exact Or.inl rfl; exact Or.inr rfl; exact Or.inr rfl; exact Or.inl rfl;
       exact Or.inl rfl; exact Or.inl rfl]
  let b₁ : S₁.Outer ≃ (gluingSystem g f).Outer ⊕ (Fin n ⊕ Fin p) :=
    ((gluingSystem g f).sumOuterEquiv (trivialGluing h)).trans
      (Equiv.sumCongr (Equiv.refl _) (trivialOuterEquiv h).symm)
  let e₁ : S₁.Outer ≃ ((Fin n ⊕ Fin p) ⊕ (Fin n ⊕ Fin p)) :=
    b₁.trans (Equiv.sumCongr (compOuterEquiv g f).symm (Equiv.refl _))
  have h₁_arc : ∀ u, (traceGluing (comp g f) h).arc (e₁ u) =
      e₁ ((S₁.stageTwo hg₁ hdisj₁).arc u) := by
    intro u; dsimp only [e₁, Equiv.trans_apply]; rw [TwoInvGluing.stageTwo_arc]
    rw [sum_trivial_right_inducedArc (gluingSystem g f) h u]; rcases b₁ u with x | y
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, traceGluing_arc, comp_arc_apply]
      congr 1; apply (compOuterEquiv g f).injective
      rw [Equiv.apply_symm_apply _ x, Equiv.apply_symm_apply]
    · rfl
  have h₁_glue : ∀ u, (traceGluing (comp g f) h).glue (e₁ u) =
      e₁ ((S₁.stageTwo hg₁ hdisj₁).glue u) := by
    rintro ⟨((i | j) | (j | l)) | (i | l), hu⟩ <;> [rfl; cases hu; cases hu; rfl; rfl; rfl]
  have h₁_dots : ∀ u, (traceGluing (comp g f) h).dots (e₁ u) = (S₁.stageTwo hg₁ hdisj₁).dots u := by
    intro u; dsimp only [e₁, Equiv.trans_apply]; rw [TwoInvGluing.stageTwo_dots]
    rw [sum_trivial_right_inducedDots (gluingSystem g f) h u]; rcases b₁ u with x | y
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, traceGluing_dots, Sum.elim_inl,
        comp_dots_apply, Equiv.apply_symm_apply]
    · rfl
  let S₂ := (trivialGluing f).sum (gluingSystem (refl g) h)
  let g₂ : Equiv.Perm ((Fin n ⊕ Fin m) ⊕ ((Fin n ⊕ Fin p) ⊕ (Fin p ⊕ Fin m))) :=
    Function.Involutive.toPerm (fun v ↦ match v with
      | Sum.inl (Sum.inl i) => Sum.inr (Sum.inl (Sum.inl i))
      | Sum.inl (Sum.inr j) => Sum.inr (Sum.inr (Sum.inr j))
      | Sum.inr (Sum.inl (Sum.inl i)) => Sum.inl (Sum.inl i)
      | Sum.inr (Sum.inl (Sum.inr l)) => Sum.inr (Sum.inl (Sum.inr l))
      | Sum.inr (Sum.inr (Sum.inl l)) => Sum.inr (Sum.inr (Sum.inl l))
      | Sum.inr (Sum.inr (Sum.inr j)) => Sum.inl (Sum.inr j))
      (by rintro ((i | j) | ((i | l) | (l | j))) <;> rfl)
  have hg₂ : Function.Involutive g₂ := fun v ↦ g₂.left_inv v
  have hdisj₂ : ∀ v, S₂.glue v = v ∨ g₂ v = v := by
    rintro ((i | j) | ((i | l) | (l | j))) <;>
      [exact Or.inl rfl; exact Or.inl rfl; exact Or.inl rfl; exact Or.inr rfl;
       exact Or.inr rfl; exact Or.inl rfl]
  let b₂ : S₂.Outer ≃ (Fin n ⊕ Fin m) ⊕ (gluingSystem (refl g) h).Outer :=
    ((trivialGluing f).sumOuterEquiv (gluingSystem (refl g) h)).trans
      (Equiv.sumCongr (trivialOuterEquiv f).symm (Equiv.refl _))
  let e₂ : S₂.Outer ≃ ((Fin n ⊕ Fin m) ⊕ (Fin n ⊕ Fin m)) :=
    b₂.trans (Equiv.sumCongr (Equiv.refl _) (compOuterEquiv (refl g) h).symm)
  have h₂_arc : ∀ u, (traceGluing f (comp (refl g) h)).arc (e₂ u) =
      e₂ ((S₂.stageTwo hg₂ hdisj₂).arc u) := by
    intro u; dsimp only [e₂, Equiv.trans_apply]; rw [TwoInvGluing.stageTwo_arc]
    rw [trivial_left_sum_inducedArc f (gluingSystem (refl g) h) u]; rcases b₂ u with x | y
    · rfl
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, traceGluing_arc, comp_arc_apply]
      congr 1; apply (compOuterEquiv (refl g) h).injective
      rw [Equiv.apply_symm_apply _ y, Equiv.apply_symm_apply]
  have h₂_glue : ∀ u, (traceGluing f (comp (refl g) h)).glue (e₂ u) =
      e₂ ((S₂.stageTwo hg₂ hdisj₂).glue u) := by
    rintro ⟨(i | j) | ((i | l) | (l | j)), hu⟩ <;> [rfl; rfl; rfl; cases hu; cases hu; rfl]
  have h₂_dots : ∀ u, (traceGluing f (comp (refl g) h)).dots (e₂ u) =
      (S₂.stageTwo hg₂ hdisj₂).dots u := by
    intro u; dsimp only [e₂, Equiv.trans_apply]; rw [TwoInvGluing.stageTwo_dots]
    rw [trivial_left_sum_inducedDots f (gluingSystem (refl g) h) u]; rcases b₂ u with x | y
    · rfl
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, traceGluing_dots, Sum.elim_inr,
        comp_dots_apply, Equiv.apply_symm_apply]
  let α : (((Fin n ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)) ⊕ (Fin n ⊕ Fin p)) ≃
      ((Fin n ⊕ Fin m) ⊕ ((Fin n ⊕ Fin p) ⊕ (Fin p ⊕ Fin m))) :=
    (Equiv.sumAssoc (Fin n ⊕ Fin m) (Fin m ⊕ Fin p) (Fin n ⊕ Fin p)).trans
      (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumComm (Fin m ⊕ Fin p) (Fin n ⊕ Fin p)).trans
        (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm (Fin m) (Fin p)))))
  obtain ⟨hbr_i, hbr_c⟩ := two_stage_closed_bridge hg₁ hdisj₁ hg₂ hdisj₂ α
    (by rintro (((i | j) | (j | l)) | (i | l)) <;> rfl)
    (by rintro (((i | j) | (j | l)) | (i | l)) <;> rfl)
    (by rintro (((i | j) | (j | l)) | (i | l)) <;> rfl)
  rw [TwoInvGluing.newIntervals_sum_of_glue_eq_one_right (gluingSystem g f) (trivialGluing h) rfl,
    TwoInvGluing.newIntervals_sum (trivialGluing f) (gluingSystem (refl g) h),
    TwoInvGluing.newIntervals_of_glue_eq_one (S := trivialGluing f) rfl, zero_add] at hbr_i
  rw [TwoInvGluing.newCircles_sum_of_glue_eq_one_right (gluingSystem g f) (trivialGluing h) rfl,
    TwoInvGluing.newCircles_sum (trivialGluing f) (gluingSystem (refl g) h),
    TwoInvGluing.newCircles_of_glue_eq_one (S := trivialGluing f) rfl, zero_add] at hbr_c
  apply ext_zero
  · dsimp only [trace_closedIntervals, comp_closedIntervals, refl_closedIntervals]
    rw [← TwoInvGluing.newIntervals_eq_of_equiv (S₁ := S₁.stageTwo hg₁ hdisj₁)
        (S₂ := traceGluing (comp g f) h) e₁ h₁_arc h₁_glue h₁_dots,
      ← TwoInvGluing.newIntervals_eq_of_equiv (S₁ := S₂.stageTwo hg₂ hdisj₂)
        (S₂ := traceGluing f (comp (refl g) h)) e₂ h₂_arc h₂_glue h₂_dots,
      add_right_comm (f.closedIntervals + g.closedIntervals) _ h.closedIntervals,
      add_assoc (f.closedIntervals + g.closedIntervals + h.closedIntervals), hbr_i]; abel
  · dsimp only [trace_closedCircles, comp_closedCircles, refl_closedCircles]
    rw [← TwoInvGluing.newCircles_eq_of_equiv (S₁ := S₁.stageTwo hg₁ hdisj₁)
        (S₂ := traceGluing (comp g f) h) e₁ h₁_arc h₁_glue h₁_dots,
      ← TwoInvGluing.newCircles_eq_of_equiv (S₁ := S₂.stageTwo hg₂ hdisj₂)
        (S₂ := traceGluing f (comp (refl g) h)) e₂ h₂_arc h₂_glue h₂_dots,
      add_right_comm (f.closedCircles + g.closedCircles) _ h.closedCircles,
      add_assoc (f.closedCircles + g.closedCircles + h.closedCircles), hbr_c]; abel

/-- Frobenius adjunction on the right:
`trace (comp f g) h = trace f (comp h (refl g))`. -/
theorem trace_comp_right {n m p : ℕ} (f : CobOne m p) (g : CobOne n m) (h : CobOne n p) :
    trace (comp f g) h = trace f (comp h (refl g)) := by
  calc
    trace (comp f g) h = trace (refl (comp f g)) (refl h) := (trace_refl _ _).symm
    _ = trace (comp (refl g) (refl f)) (refl h) := by rw [refl_comp]
    _ = trace (refl f) (comp (refl (refl g)) (refl h)) := trace_comp_left _ _ _
    _ = trace (refl f) (comp g (refl h)) := by rw [refl_refl]
    _ = trace (refl (refl f)) (refl (comp g (refl h))) := (trace_refl _ _).symm
    _ = trace f (comp (refl (refl h)) (refl g)) := by rw [refl_refl, refl_comp]
    _ = trace f (comp h (refl g)) := by rw [refl_refl]

end TraceAndFrobenius

/-! ### 4. Concrete cup and 1-arc gluing computations -/

section Examples

/-- Cobordism `twoOneArcs a₁ a₂ : CobOne 0 2` consisting of two 1-arcs carrying `a₁` and `a₂`
dots and zero closed components. -/
@[expose] def twoOneArcs (a₁ a₂ : ℕ) : CobOne 0 2 where
  arc := 1; arc_involutive _ := rfl
  dots | Sum.inl k => Fin.elim0 k | Sum.inr j => if j = 0 then a₁ else a₂
  dots_arc _ := rfl; closedIntervals := 0; closedCircles := 0

@[simp] theorem twoOneArcs_arc (a₁ a₂ : ℕ) : (twoOneArcs a₁ a₂).arc = 1 := rfl

@[simp, grind =] theorem twoOneArcs_dots_inr_zero (a₁ a₂ : ℕ) :
    (twoOneArcs a₁ a₂).dots (Sum.inr 0) = a₁ := rfl

@[simp, grind =] theorem twoOneArcs_dots_inr_one (a₁ a₂ : ℕ) :
    (twoOneArcs a₁ a₂).dots (Sum.inr 1) = a₂ := rfl

@[simp] theorem twoOneArcs_closedIntervals (a₁ a₂ : ℕ) :
    (twoOneArcs a₁ a₂).closedIntervals = 0 := rfl

@[simp] theorem twoOneArcs_closedCircles (a₁ a₂ : ℕ) :
    (twoOneArcs a₁ a₂).closedCircles = 0 := rfl

/-- Cobordism `dottedCup b : CobOne 0 2` consisting of a single 2-arc cup carrying `b` dots and
zero closed components. -/
@[expose] def dottedCup (b : ℕ) : CobOne 0 2 where
  arc := Equiv.Perm.sumCongr 1 (Equiv.swap (0 : Fin 2) 1)
  arc_involutive := by rintro (k | j) <;> [exact Fin.elim0 k; fin_cases j <;> rfl]
  dots _ := b; dots_arc _ := rfl; closedIntervals := 0; closedCircles := 0

@[simp, grind =] theorem dottedCup_arc_inr_zero (b : ℕ) :
    (dottedCup b).arc (Sum.inr 0) = Sum.inr 1 := rfl

@[simp, grind =] theorem dottedCup_arc_inr_one (b : ℕ) :
    (dottedCup b).arc (Sum.inr 1) = Sum.inr 0 := rfl

@[simp, grind =] theorem dottedCup_dots (b : ℕ) (x : Fin 0 ⊕ Fin 2) :
    (dottedCup b).dots x = b := rfl

@[simp] theorem dottedCup_closedIntervals (b : ℕ) : (dottedCup b).closedIntervals = 0 := rfl

@[simp] theorem dottedCup_closedCircles (b : ℕ) : (dottedCup b).closedCircles = 0 := rfl

/-- The dotless cup `dottedCup 0` coincides with `cupCob 1`. -/
theorem dottedCup_zero : dottedCup 0 = cupCob 1 := by
  ext x
  · rcases x with k | j
    · exact Fin.elim0 k
    · fin_cases j <;> rfl
  · rfl
  · rfl
  · rfl

/-- Gluing `twoOneArcs a₁ a₂` against `dottedCup b` produces one `(a₁ + a₂ + b)`-dotted closed
interval and zero closed circles. -/
theorem trace_twoOneArcs_dottedCup (a₁ a₂ b : ℕ) :
    trace (twoOneArcs a₁ a₂) (dottedCup b) =
      ⟨1, fun _ ↦ rfl, 0, fun _ ↦ rfl, Finsupp.single (a₁ + a₂ + b) 1, 0⟩ := by
  let S := traceGluing (twoOneArcs a₁ a₂) (dottedCup b)
  let x₁ : (Fin 0 ⊕ Fin 2) ⊕ (Fin 0 ⊕ Fin 2) := Sum.inl (Sum.inr 0)
  let x₂ : (Fin 0 ⊕ Fin 2) ⊕ (Fin 0 ⊕ Fin 2) := Sum.inl (Sum.inr 1)
  let y₁ : (Fin 0 ⊕ Fin 2) ⊕ (Fin 0 ⊕ Fin 2) := Sum.inr (Sum.inr 0)
  let y₂ : (Fin 0 ⊕ Fin 2) ⊕ (Fin 0 ⊕ Fin 2) := Sum.inr (Sum.inr 1)
  let c₀ : S.Comp := Quotient.mk S.compSetoid x₁
  have hy₁ : Quotient.mk S.compSetoid y₁ = c₀ := S.mk_compSetoid_glue x₁
  have hy₂ : Quotient.mk S.compSetoid y₂ = c₀ := (S.mk_compSetoid_arc y₁).trans hy₁
  have hx₂ : Quotient.mk S.compSetoid x₂ = c₀ := (S.mk_compSetoid_glue x₂).symm.trans hy₂
  have huniv : (Finset.univ : Finset S.Comp) = {c₀} := by
    ext c; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    induction c using Quotient.inductionOn with | h v =>
    rcases v with (k | j) | (k | j) <;>
      [exact Fin.elim0 k; fin_cases j; exact Fin.elim0 k; fin_cases j]
    exacts [rfl, hx₂, hy₁, hy₂]
  have hcf : S.compFinset c₀ = ({x₁, x₂} : Finset _) ∪ {y₁, y₂} := by
    ext v; rcases v with (k | j) | (k | j) <;>
      [exact Fin.elim0 k; fin_cases j <;> simp [c₀, hx₂, x₁, x₂];
       exact Fin.elim0 k; fin_cases j <;> simp [c₀, hy₁, hy₂, y₁, y₂]]
  have hci : S.isClosedInterval c₀ := by
    rw [S.isClosedInterval_def, S.hasOuter_def, S.hasInner_def]
    refine ⟨?_, x₁, by simp [c₀], rfl⟩
    rintro ⟨(k | j) | (k | j), _, hv⟩ <;>
      [exact Fin.elim0 k; fin_cases j <;> cases hv; exact Fin.elim0 k; fin_cases j <;> cases hv]
  have hinvL : ∀ v ∈ ({x₁, x₂} : Finset _), S.arc v ∈ ({x₁, x₂} : Finset _) := by
    rintro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv with rfl | rfl; exacts [Or.inl rfl, Or.inr rfl]
  have hpairR : ({y₁, y₂} : Finset _) = {y₁, S.arc y₁} := rfl
  have hinvR : ∀ v ∈ ({y₁, y₂} : Finset _), S.arc v ∈ ({y₁, y₂} : Finset _) := by
    rw [hpairR]; rintro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv with rfl | rfl; exacts [Or.inr rfl, Or.inl (S.arc_apply_arc _)]
  have hdots : S.compDots c₀ = a₁ + a₂ + b := by
    rw [S.compDots_def, hcf, S.arcDotSum_union (by decide) hinvL hinvR, hpairR, S.arcDotSum_pair]
    have hL : S.arcDotSum {x₁, x₂} = a₁ + a₂ := by
      rw [S.arcDotSum_def, Finset.sum_insert (by decide), Finset.sum_singleton]
      have hh₁ : S.halfWeight x₁ = 2 * a₁ := by simp [S, TwoInvGluing.halfWeight_def, x₁]
      have hh₂ : S.halfWeight x₂ = 2 * a₂ := by simp [S, TwoInvGluing.halfWeight_def, x₂]
      rw [hh₁, hh₂]; omega
    rw [hL]; rfl
  apply ext_zero
  · simp only [trace_closedIntervals, twoOneArcs_closedIntervals, dottedCup_closedIntervals,
      zero_add]
    ext d; rw [S.newIntervals_apply, Finsupp.single_apply, huniv]
    by_cases hd : a₁ + a₂ + b = d <;> simp [Finset.filter_singleton, hci, hdots, hd]
  · simp only [trace_closedCircles, twoOneArcs_closedCircles, dottedCup_closedCircles, zero_add]
    ext d; rw [S.newCircles_apply, Finsupp.coe_zero, Pi.zero_apply, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    rintro c _ ⟨hcc, _⟩; rw [S.isClosedCircle_def, S.hasInner_def] at hcc
    exact hcc.2 ⟨x₁, by rw [huniv, Finset.mem_singleton] at *; subst c; simp [c₀], rfl⟩

/-- Composition form `comp (refl (dottedCup b)) (twoOneArcs a₁ a₂)` of the 1-arc/cup gluing. -/
theorem comp_refl_dottedCup_twoOneArcs (a₁ a₂ b : ℕ) :
    comp (refl (dottedCup b)) (twoOneArcs a₁ a₂) =
      ⟨1, fun _ ↦ rfl, 0, fun _ ↦ rfl, Finsupp.single (a₁ + a₂ + b) 1, 0⟩ := by
  rw [← trace_zero_left, trace_twoOneArcs_dottedCup]

/-- Gluing `dottedCup b` against itself produces zero closed intervals and one `(2 * b)`-dotted
closed circle. -/
theorem trace_dottedCup_self (b : ℕ) :
    trace (dottedCup b) (dottedCup b) =
      ⟨1, fun _ ↦ rfl, 0, fun _ ↦ rfl, 0, Finsupp.single (2 * b) 1⟩ := by
  let e : (Bool ⊕ Bool) ≃ ((Fin 0 ⊕ Fin 2) ⊕ (Fin 0 ⊕ Fin 2)) :=
    { toFun := fun x ↦ match x with
        | Sum.inl false => Sum.inl (Sum.inr 0) | Sum.inl true => Sum.inl (Sum.inr 1)
        | Sum.inr false => Sum.inr (Sum.inr 0) | Sum.inr true => Sum.inr (Sum.inr 1)
      invFun := fun y ↦ match y with
        | Sum.inl (Sum.inl k) => Fin.elim0 k
        | Sum.inl (Sum.inr j) => if j = 0 then Sum.inl false else Sum.inl true
        | Sum.inr (Sum.inl k) => Fin.elim0 k
        | Sum.inr (Sum.inr j) => if j = 0 then Sum.inr false else Sum.inr true
      left_inv := by rintro (c | c) <;> cases c <;> rfl
      right_inv := by rintro ((k | j) | (k | j)) <;>
        [exact Fin.elim0 k; fin_cases j <;> rfl; exact Fin.elim0 k; fin_cases j <;> rfl] }
  apply ext_zero
  · dsimp only [trace_closedIntervals]
    rw [← TwoInvGluing.newIntervals_eq_of_equiv (S₁ := TwoInvGluing.gluedTwoArcs b b) e
      (by rintro (c | c) <;> cases c <;> rfl)
      (by rintro (c | c) <;> cases c <;> rfl) (by rintro (c | c) <;> cases c <;> rfl),
      TwoInvGluing.newIntervals_gluedTwoArcs]; simp
  · dsimp only [trace_closedCircles]
    rw [← TwoInvGluing.newCircles_eq_of_equiv (S₁ := TwoInvGluing.gluedTwoArcs b b) e
      (by rintro (c | c) <;> cases c <;> rfl)
      (by rintro (c | c) <;> cases c <;> rfl) (by rintro (c | c) <;> cases c <;> rfl),
      TwoInvGluing.newCircles_gluedTwoArcs, show b + b = 2 * b by omega]; simp

/-- Composition form `comp (refl (dottedCup b)) (dottedCup b)` of the self-glued cup. -/
theorem comp_refl_dottedCup_self (b : ℕ) :
    comp (refl (dottedCup b)) (dottedCup b) =
      ⟨1, fun _ ↦ rfl, 0, fun _ ↦ rfl, 0, Finsupp.single (2 * b) 1⟩ := by
  rw [← trace_zero_left, trace_dottedCup_self]

end Examples

end CobOne
end PaperLib.DottedCobordism
