/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.RootSystem.Prod
public import PaperLib.LinearAlgebra.RootSystem.RestrictedRoot.Exceptional
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.DiagramAutomorphism

/-!
# Concrete Restricted Root System, Satake, and Coroot Examples

This module constructs explicit examples on rational root systems under standard Lean axioms
(`0` `PaperLib.Meta` imports and `0` `megatheorem` axioms), illustrating key structural phenomena
of restricted root systems, strongly orthogonal decompositions, and coroot lattice cones:

1. **Diagram-swap Satake involution on `A₂` (non-reduced, exceptional, rank `1`)**:
   `PaperLib.DynkinType.a2_swap_mem_diagramSymmetry` shows that the transposition `a2Swap` swapping
   the two simple nodes of `A₂` is a diagram symmetry; `PaperLib.RootSystem.a2SwapNegAut`
   (`(-id) * τ`) is a Satake involution on `A₂` whose restricted root system has rank `1`, is
   non-reduced and exceptional, and satisfies `ᾱ₀ = ᾱ₁ = α₀ + α₁` and `2 ᾱ₀ = Θ̄`.
2. **Negation Satake involution on `A₂` (reduced, non-exceptional, type `A₂`)**:
   `-id` is a Satake involution on `A₂` whose restricted root system is reduced, non-exceptional,
   and of Cartan type `A₂`.
3. **Highest short root decomposition on `B₂`**:
   on the rational `B₂` root system (`α₀` long, `α₁` short), the highest short root `θ = α₀ + α₁`
   and highest root `Θ = α₀ + 2 α₁` satisfy `2 θ = Θ + α₀` with `Θ` and `α₀` strongly orthogonal
   long roots.
4. **Incomparable dominant coroots on `A₁ ⊕ A₁`**:
   the two simple coroots of `A₁ ⊕ A₁` are nonzero dominant integral elements of the coroot lattice
   with neither difference lying in the positive coroot cone.

## Main definitions

* `PaperLib.DynkinType.a2Swap`: the transposition swapping the two simple nodes of `A₂`.
* `PaperLib.RootSystem.a2SwapNegAut`: the Satake involution `(-id) * τ` on rational `A₂`.

## Main results

* `PaperLib.DynkinType.a2_swap_mem_diagramSymmetry`
* `PaperLib.RootSystem.isSatakeInvolution_a2SwapNegAut`,
  `PaperLib.RootSystem.card_support_restrictedSimpleBase_a2SwapNegAut`,
  `PaperLib.RootSystem.not_isReduced_restrictedRootPairing_a2SwapNegAut`,
  `PaperLib.RootSystem.isExceptionalInvolution_a2SwapNegAut`,
  `PaperLib.RootSystem.two_smul_restrictedRoot_a2SwapNegAut_eq_highestRoot`
* `PaperLib.RootSystem.isSatakeInvolution_negAut_a2`,
  `PaperLib.RootSystem.isReduced_restrictedRootPairing_negAut_a2`,
  `PaperLib.RootSystem.not_isExceptionalInvolution_negAut_a2`,
  `PaperLib.RootSystem.hasCartanType_restrictedSimpleBase_negAut_a2`
* `PaperLib.RootSystem.isLongRoot_simpleZero_B2`,
  `PaperLib.RootSystem.areStronglyOrthogonal_highestRoot_simpleZero_B2`,
  `PaperLib.RootSystem.root_highestShortRoot_B2`,
  `PaperLib.RootSystem.root_highestRoot_B2`,
  `PaperLib.RootSystem.two_smul_root_highestShortRoot_B2`
* `PaperLib.RootSystem.isDominantIntegral_coroot_inl_a1Prod`,
  `PaperLib.RootSystem.isDominantIntegral_coroot_inr_a1Prod`,
  `PaperLib.RootSystem.coroot_inl_sub_inr_notMem_posRootCone_a1Prod`,
  `PaperLib.RootSystem.coroot_inr_sub_inl_notMem_posRootCone_a1Prod`

## References

* I. Satake, *On Representations and Compactifications of Symmetric Riemannian Spaces*,
  Ann. of Math. (2) 71 (1960), 77–110.
* S. Araki, *On root systems and an infinitesimal classification of irreducible symmetric spaces*,
  J. Math. Osaka City Univ. 13 (1962), 1–34.
* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Graduate Studies in
  Mathematics 34, AMS, 2001.
* A. W. Knapp, *Lie Groups Beyond an Introduction*, Birkhäuser, 1996.
-/

public section

open Function Module Set Submodule
open TauCeti (DynkinType)

noncomputable section

namespace PaperLib

namespace DynkinType

/-- The transposition swapping the two simple nodes of the `A₂` Dynkin diagram. -/
def a2Swap : Equiv.Perm (Fin (TauCeti.DynkinType.A 2).rank) :=
  Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩

/-- Definitional unfolding of `PaperLib.DynkinType.a2Swap`. -/
lemma a2Swap_def :
    a2Swap = Equiv.swap (⟨0, by decide⟩ : Fin (TauCeti.DynkinType.A 2).rank) ⟨1, by decide⟩ :=
  (rfl)

/-- `a2Swap` sends simple node `0` to `1`. -/
lemma a2Swap_apply_zero :
    a2Swap ⟨0, by decide⟩ = ⟨1, by decide⟩ := by
  rw [a2Swap_def]; exact Equiv.swap_apply_left _ _

/-- `a2Swap` sends simple node `1` to `0`. -/
lemma a2Swap_apply_one :
    a2Swap ⟨1, by decide⟩ = ⟨0, by decide⟩ := by
  rw [a2Swap_def]; exact Equiv.swap_apply_right _ _

/-- `a2Swap` is an involution (`a2Swap.symm = a2Swap`). -/
lemma a2Swap_symm : a2Swap.symm = a2Swap := by
  rw [a2Swap_def]; exact Equiv.symm_swap _ _

/-- The transposition swapping the two simple nodes of `A₂` belongs to its diagram symmetry
group. -/
theorem a2_swap_mem_diagramSymmetry :
    a2Swap ∈ (TauCeti.DynkinType.A 2).diagramSymmetry := by
  refine TauCeti.DynkinType.mem_diagramSymmetry_iff.mpr fun i j ↦ ?_
  rw [TauCeti.DynkinType.cartanMatrix_A]
  have hrank : (TauCeti.DynkinType.A 2).rank = 2 := by decide
  have hi : i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ := by
    rcases i with ⟨v, hv⟩
    have hv' : v = 0 ∨ v = 1 := by omega
    rcases hv' with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hj : j = ⟨0, by decide⟩ ∨ j = ⟨1, by decide⟩ := by
    rcases j with ⟨v, hv⟩
    have hv' : v = 0 ∨ v = 1 := by omega
    rcases hv' with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    simp only [a2Swap_apply_zero, a2Swap_apply_one, CartanMatrix.A] <;> rfl

end DynkinType

namespace RootSystem

section TypeAExamples

/-- Validity of the Dynkin type `A₂`. -/
lemma valid_A2 : (TauCeti.DynkinType.A 2).Valid := by decide

local instance instNonemptyFinNumRootsA2 :
    Nonempty (Fin (TauCeti.DynkinType.A 2).numRoots) :=
  ⟨(TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩⟩

private lemma a2_support_eq :
    (((TauCeti.DynkinType.A 2).rationalBase valid_A2).support : Set _) =
      {(TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩,
       (TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨1, by decide⟩} := by
  let e := (TauCeti.DynkinType.A 2).simpleSupportEquiv valid_A2
  ext x
  simp only [Finset.mem_coe, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := e.surjective ⟨x, hx⟩
    have hval := congrArg Subtype.val hk
    fin_cases k
    · rw [TauCeti.DynkinType.coe_simpleSupportEquiv] at hval; exact Or.inl hval.symm
    · rw [TauCeti.DynkinType.coe_simpleSupportEquiv] at hval; exact Or.inr hval.symm
  · rintro (rfl | rfl) <;> exact TauCeti.DynkinType.simpleIndex_mem_support _

private lemma a2_support_finset_eq :
    ((TauCeti.DynkinType.A 2).rationalBase valid_A2).support =
      {(TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩,
       (TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨1, by decide⟩} :=
  Finset.coe_injective (by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using a2_support_eq)

private lemma a2_pairing_simple :
    ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).pairingIn ℤ
      ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩)
      ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨1, by decide⟩) = -1 ∧
    ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).pairingIn ℤ
      ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨1, by decide⟩)
      ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩) = -1 := by
  have h01 : ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).pairingIn ℤ
      ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩)
      ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨1, by decide⟩) = -1 := by
    rw [← TauCeti.DynkinType.coe_simpleSupportEquiv (TauCeti.DynkinType.A 2) valid_A2
        ⟨0, by decide⟩,
      ← TauCeti.DynkinType.coe_simpleSupportEquiv (TauCeti.DynkinType.A 2) valid_A2
        ⟨1, by decide⟩]
    change ((TauCeti.DynkinType.A 2).rationalBase valid_A2).cartanMatrix _ _ = -1
    rw [TauCeti.DynkinType.cartanMatrix_rationalBase, TauCeti.DynkinType.cartanMatrix_A 2]
    decide
  have h10 : ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).pairingIn ℤ
      ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨1, by decide⟩)
      ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩) = -1 := by
    rw [← TauCeti.DynkinType.coe_simpleSupportEquiv (TauCeti.DynkinType.A 2) valid_A2
        ⟨1, by decide⟩,
      ← TauCeti.DynkinType.coe_simpleSupportEquiv (TauCeti.DynkinType.A 2) valid_A2
        ⟨0, by decide⟩]
    change ((TauCeti.DynkinType.A 2).rationalBase valid_A2).cartanMatrix _ _ = -1
    rw [TauCeti.DynkinType.cartanMatrix_rationalBase, TauCeti.DynkinType.cartanMatrix_A 2]
    decide
  exact ⟨h01, h10⟩

private lemma a2_simpleIndex_ne :
    (TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩ ≠
      (TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨1, by decide⟩ := fun h ↦ by
  have h0 : (TauCeti.DynkinType.A 2).simpleSupportEquiv valid_A2 ⟨0, by decide⟩ =
      (TauCeti.DynkinType.A 2).simpleSupportEquiv valid_A2 ⟨1, by decide⟩ :=
    Subtype.ext (by
      rw [TauCeti.DynkinType.coe_simpleSupportEquiv,
        TauCeti.DynkinType.coe_simpleSupportEquiv]
      exact h)
  have h1 := (TauCeti.DynkinType.simpleSupportEquiv (TauCeti.DynkinType.A 2) valid_A2).injective h0
  exact absurd (congrArg Fin.val h1) (by decide)

private lemma a2_highestRoot_eq :
    ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).root
        ((TauCeti.DynkinType.A 2).rationalBase valid_A2).highestRoot =
      ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).root
        ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩) +
      ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).root
        ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨1, by decide⟩) := by
  let P := (TauCeti.DynkinType.A 2).rationalRootSystem valid_A2
  let b := (TauCeti.DynkinType.A 2).rationalBase valid_A2
  let α₀ := (TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩
  let α₁ := (TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨1, by decide⟩
  obtain ⟨hp01, hp10⟩ := a2_pairing_simple
  have hne : α₀ ≠ α₁ := a2_simpleIndex_ne
  have hsupp_fin : b.support = {α₀, α₁} := a2_support_finset_eq
  have hadd_pos : P.root (P.reflectionPerm α₀ α₁) = P.root α₀ + P.root α₁ := by
    rw [P.root_reflectionPerm, P.reflection_apply_root, ← P.algebraMap_pairingIn ℤ, hp10]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_neg, Int.cast_one, neg_smul, one_smul,
      sub_neg_eq_add]
    abel
  let γ := P.reflectionPerm α₀ α₁
  have hγ_pos : b.IsPos γ := by
    rw [b.isPos_iff, b.height_eq_sum (f := fun _ ↦ (1 : ℤ)) (by
      rw [hsupp_fin, Finset.sum_pair hne]; simp only [one_smul]; exact hadd_pos)]
    rw [hsupp_fin, Finset.sum_pair hne]
    norm_num
  have hnot_add : ∀ k ∈ b.support, P.root γ + P.root k ∉ range P.root := by
    intro k hk ⟨m, hm⟩
    have hsupp := a2_support_eq
    have hk' : k ∈ ({α₀, α₁} : Set _) := hsupp ▸ hk
    have hpair_k : P.pairingIn ℤ γ k = 1 := by
      have hp00 : P.pairingIn ℤ α₀ α₀ = 2 := P.pairingIn_same ℤ α₀
      have hp11 : P.pairingIn ℤ α₁ α₁ = 2 := P.pairingIn_same ℤ α₁
      rw [P.pairingIn_eq_sum_of_root_eq_sum (s := {α₀, α₁}) (f := fun _ ↦ (1 : ℤ)) (by
        rw [Finset.sum_pair hne, one_zsmul, one_zsmul]; exact hadd_pos)]
      rw [Finset.sum_pair hne, one_mul, one_mul]
      rcases hk' with rfl | rfl
      · rw [hp00, hp10]; norm_num
      · rw [hp01, hp11]; norm_num
    have hmk : P.pairingIn ℤ m k = 3 := by
      apply Int.cast_injective (α := ℚ)
      change (algebraMap ℤ ℚ) (P.pairingIn ℤ m k) = (3 : ℚ)
      rw [P.algebraMap_pairingIn ℤ, ← P.root_coroot'_eq_pairing, hm, map_add,
        P.root_coroot'_eq_pairing, P.root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ,
        ← P.algebraMap_pairingIn ℤ, hpair_k, P.pairingIn_same ℤ k]
      norm_num
    let B₀ := P.posRootForm ℤ
    have hA := TauCeti.DynkinType.hasCartanType_rationalRootSystem (TauCeti.DynkinType.A 2) valid_A2
    have hconst :=
      b.rootLength_const_of_isSimplyLaced hA valid_A2 (TauCeti.DynkinType.isSimplyLaced_A 2) m k
    have hsw := B₀.pairingIn_mul_eq_pairingIn_mul_swap (S := ℤ) m k
    rw [hconst] at hsw
    have hk_pos := B₀.rootLength_pos k
    have hkm_eq : P.pairingIn ℤ m k = P.pairingIn ℤ k m := by nlinarith
    have hmem := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed m k
    rw [hmk, ← hkm_eq, hmk] at hmem
    simp at hmem
  exact (congrArg P.root
    (b.eq_highestRoot_of_forall_root_add_notMem hγ_pos hnot_add)).symm.trans hadd_pos

private lemma a2_isPos_reflectionPerm_self (k : Fin (TauCeti.DynkinType.A 2).numRoots) :
    ((TauCeti.DynkinType.A 2).rationalBase valid_A2).IsPos
        (((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).reflectionPerm k k) ↔
      ¬ ((TauCeti.DynkinType.A 2).rationalBase valid_A2).IsPos k := by
  let P := (TauCeti.DynkinType.A 2).rationalRootSystem valid_A2
  let b := (TauCeti.DynkinType.A 2).rationalBase valid_A2
  let := P.indexNeg
  rw [← P.indexNeg_neg k]
  exact RootPairing.Base.IsPos.neg_iff_not b k

private lemma a2_root_reflectionPerm_self (k : Fin (TauCeti.DynkinType.A 2).numRoots) :
    ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).root
        (((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).reflectionPerm k k) =
      -((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).root k := by
  let P := (TauCeti.DynkinType.A 2).rationalRootSystem valid_A2
  rw [P.root_reflectionPerm, P.reflection_apply_self]

private lemma a2_coroot_reflectionPerm_self (k : Fin (TauCeti.DynkinType.A 2).numRoots) :
    ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).coroot
        (((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).reflectionPerm k k) =
      -((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).coroot k := by
  let P := (TauCeti.DynkinType.A 2).rationalRootSystem valid_A2
  rw [P.coroot_reflectionPerm, P.coreflection_apply_self]

private lemma a2_reflectionPerm_self_idem (k : Fin (TauCeti.DynkinType.A 2).numRoots) :
    ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).reflectionPerm
      (((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).reflectionPerm k k)
      (((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).reflectionPerm k k) = k := by
  let P := (TauCeti.DynkinType.A 2).rationalRootSystem valid_A2
  exact P.root.injective (by
    rw [a2_root_reflectionPerm_self, a2_root_reflectionPerm_self, neg_neg])

private def a2SwapDiagramAut : ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).Aut :=
  TauCeti.DynkinType.rationalDiagramAut valid_A2 DynkinType.a2_swap_mem_diagramSymmetry

private lemma a2SwapDiagramAut_def :
    a2SwapDiagramAut =
      TauCeti.DynkinType.rationalDiagramAut valid_A2 DynkinType.a2_swap_mem_diagramSymmetry :=
  (rfl)

/-- The Satake involution `(-id) * τ` on the rational `A₂` root system, where `τ` is the
rational diagram automorphism induced by `a2Swap`. -/
def a2SwapNegAut : ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).Aut :=
  ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).negAut * a2SwapDiagramAut

/-- Definitional unfolding of `PaperLib.RootSystem.a2SwapNegAut`. -/
lemma a2SwapNegAut_def :
    a2SwapNegAut = ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).negAut *
      TauCeti.DynkinType.rationalDiagramAut valid_A2 DynkinType.a2_swap_mem_diagramSymmetry :=
  (rfl)

private lemma a2SwapDiagramAut_sq : a2SwapDiagramAut ^ 2 = 1 := by
  let P := (TauCeti.DynkinType.A 2).rationalRootSystem valid_A2
  refine RootPairing.Equiv.weightHom_injective P <| LinearEquiv.ext fun x ↦ ?_
  change a2SwapDiagramAut.weightEquiv (a2SwapDiagramAut.weightEquiv x) = x
  have hwm : ∀ z : Fin (TauCeti.DynkinType.A 2).rank → ℚ,
      a2SwapDiagramAut.weightEquiv z = fun j ↦ z (DynkinType.a2Swap j) := fun z ↦ by
    change a2SwapDiagramAut.toHom.weightMap z = _
    rw [a2SwapDiagramAut_def, TauCeti.DynkinType.rationalDiagramAut_weightMap valid_A2
      DynkinType.a2_swap_mem_diagramSymmetry]
    ext j
    change z (DynkinType.a2Swap.symm j) = z (DynkinType.a2Swap j)
    rw [DynkinType.a2Swap_symm]
  rw [hwm, hwm]
  ext j
  exact congrArg x (by
    conv_lhs => arg 2; rw [← DynkinType.a2Swap_symm]
    exact DynkinType.a2Swap.apply_symm_apply j)

/-- `a2SwapNegAut` is an involution (`a2SwapNegAut ^ 2 = 1`). -/
lemma a2SwapNegAut_sq : a2SwapNegAut ^ 2 = 1 := by
  let P := (TauCeti.DynkinType.A 2).rationalRootSystem valid_A2
  change (P.negAut * a2SwapDiagramAut) ^ 2 = 1
  rw [(P.commute_negAut a2SwapDiagramAut).mul_pow, P.negAut_sq, a2SwapDiagramAut_sq, one_mul]

private lemma a2SwapNegAut_isRootInvolution :
    ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).IsRootInvolution a2SwapNegAut :=
  ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).isRootInvolution_iff.mpr a2SwapNegAut_sq

private lemma a2SwapDiagramAut_indexEquiv_zero :
    a2SwapDiagramAut.indexEquiv ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩) =
      (TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨1, by decide⟩ := by
  rw [a2SwapDiagramAut_def, TauCeti.DynkinType.rationalDiagramAut_indexEquiv,
    TauCeti.DynkinType.diagramRootPerm_simpleIndex, DynkinType.a2Swap_apply_zero]

private lemma a2SwapDiagramAut_indexEquiv_one :
    a2SwapDiagramAut.indexEquiv ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨1, by decide⟩) =
      (TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩ := by
  rw [a2SwapDiagramAut_def, TauCeti.DynkinType.rationalDiagramAut_indexEquiv,
    TauCeti.DynkinType.diagramRootPerm_simpleIndex, DynkinType.a2Swap_apply_one]

/-- `a2SwapNegAut` sends simple root `0` to `-α₁`. -/
lemma a2SwapNegAut_indexEquiv_zero :
    a2SwapNegAut.indexEquiv ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩) =
      ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).reflectionPerm
        ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨1, by decide⟩)
        ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨1, by decide⟩) := by
  let P := (TauCeti.DynkinType.A 2).rationalRootSystem valid_A2
  change P.negAut.indexEquiv (a2SwapDiagramAut.indexEquiv _) = _
  rw [a2SwapDiagramAut_indexEquiv_zero, P.negAut_indexEquiv_apply]

/-- `a2SwapNegAut` sends simple root `1` to `-α₀`. -/
lemma a2SwapNegAut_indexEquiv_one :
    a2SwapNegAut.indexEquiv ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨1, by decide⟩) =
      ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).reflectionPerm
        ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩)
        ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩) := by
  let P := (TauCeti.DynkinType.A 2).rationalRootSystem valid_A2
  change P.negAut.indexEquiv (a2SwapDiagramAut.indexEquiv _) = _
  rw [a2SwapDiagramAut_indexEquiv_one, P.negAut_indexEquiv_apply]

private lemma a2SwapNegAut_indexEquiv_highestRoot :
    a2SwapNegAut.indexEquiv ((TauCeti.DynkinType.A 2).rationalBase valid_A2).highestRoot =
      ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).reflectionPerm
        ((TauCeti.DynkinType.A 2).rationalBase valid_A2).highestRoot
        ((TauCeti.DynkinType.A 2).rationalBase valid_A2).highestRoot := by
  let P := (TauCeti.DynkinType.A 2).rationalRootSystem valid_A2
  let b := (TauCeti.DynkinType.A 2).rationalBase valid_A2
  apply P.root.injective
  have hΘ := a2_highestRoot_eq
  rw [a2_root_reflectionPerm_self, ← RootPairing.Hom.root_weightMap_apply P P _ a2SwapNegAut.toHom,
    ← RootPairing.Equiv.weightEquiv_apply, hΘ, map_add, RootPairing.Equiv.weightEquiv_apply,
    RootPairing.Equiv.weightEquiv_apply,
    RootPairing.Hom.root_weightMap_apply P P _ a2SwapNegAut.toHom,
    RootPairing.Hom.root_weightMap_apply P P _ a2SwapNegAut.toHom, a2SwapNegAut_indexEquiv_zero,
    a2SwapNegAut_indexEquiv_one, a2_root_reflectionPerm_self, a2_root_reflectionPerm_self]
  abel

private lemma a2_pos_diff_notMem_range :
    ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).root
        ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩) -
      ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).root
        ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨1, by decide⟩) ∉
      range ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).root := by
  let P := (TauCeti.DynkinType.A 2).rationalRootSystem valid_A2
  let b := (TauCeti.DynkinType.A 2).rationalBase valid_A2
  let α₀ := (TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩
  let α₁ := (TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨1, by decide⟩
  have hne01 : α₀ ≠ α₁ := a2_simpleIndex_ne
  have hsupp_fin : b.support = {α₀, α₁} := a2_support_finset_eq
  rintro ⟨m, hm⟩
  rcases b.exists_root_eq_sum_nat_or_neg m with ⟨c, _, hm_eq | hm_eq⟩
  · have hlin : ∑ u : b.support,
        ((c u.1 : ℚ) - (if u.1 = α₀ then 1 else if u.1 = α₁ then -1 else 0)) •
          P.root u.1 = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, Finset.sum_coe_sort b.support
        (fun u ↦ (c u : ℚ) • P.root u)]
      have hsum_c : ∑ u ∈ b.support, (c u : ℚ) • P.root u =
          ∑ u ∈ b.support, c u • P.root u :=
        Finset.sum_congr rfl fun u _ ↦ Nat.cast_smul_eq_nsmul ℚ (c u) (P.root u)
      have hs : ∑ u ∈ b.support,
          (if u = α₀ then (1 : ℚ) else if u = α₁ then -1 else 0) • P.root u =
          P.root α₀ - P.root α₁ := by
        rw [hsupp_fin, Finset.sum_pair hne01]
        simp only [↓reduceIte, hne01.symm, one_smul, neg_smul]
        abel
      rw [hsum_c, ← hm_eq, hm, Finset.sum_coe_sort b.support
        (fun u ↦ (if u = α₀ then (1 : ℚ) else if u = α₁ then -1 else 0) • P.root u),
        hs, sub_self]
    have h1 := Fintype.linearIndependent_iff.mp b.linearIndepOn_root _ hlin
      ⟨α₁, TauCeti.DynkinType.simpleIndex_mem_support _⟩
    simp only [hne01.symm, ↓reduceIte, sub_neg_eq_add] at h1
    have : (c α₁ : ℚ) ≥ 0 := Nat.cast_nonneg _
    linarith
  · have hlin : ∑ u : b.support,
        ((c u.1 : ℚ) + (if u.1 = α₀ then 1 else if u.1 = α₁ then -1 else 0)) •
          P.root u.1 = 0 := by
      simp_rw [add_smul, Finset.sum_add_distrib, Finset.sum_coe_sort b.support
        (fun u ↦ (c u : ℚ) • P.root u)]
      have hsum_c : ∑ u ∈ b.support, (c u : ℚ) • P.root u =
          ∑ u ∈ b.support, c u • P.root u :=
        Finset.sum_congr rfl fun u _ ↦ Nat.cast_smul_eq_nsmul ℚ (c u) (P.root u)
      have hc_neg : ∑ u ∈ b.support, c u • P.root u = -P.root m := by rw [hm_eq, neg_neg]
      have hs : ∑ u ∈ b.support,
          (if u = α₀ then (1 : ℚ) else if u = α₁ then -1 else 0) • P.root u =
          P.root α₀ - P.root α₁ := by
        rw [hsupp_fin, Finset.sum_pair hne01]
        simp only [↓reduceIte, hne01.symm, one_smul, neg_smul]
        abel
      rw [hsum_c, hc_neg, Finset.sum_coe_sort b.support
        (fun u ↦ (if u = α₀ then (1 : ℚ) else if u = α₁ then -1 else 0) • P.root u),
        hs, hm]
      abel
    have h0 := Fintype.linearIndependent_iff.mp b.linearIndepOn_root _ hlin
      ⟨α₀, TauCeti.DynkinType.simpleIndex_mem_support _⟩
    simp only [↓reduceIte] at h0
    have : (c α₀ : ℚ) ≥ 0 := Nat.cast_nonneg _
    linarith

private lemma a2SwapNegAut_compactSimpleSet_empty :
    ((TauCeti.DynkinType.A 2).rationalBase valid_A2).compactSimpleSet a2SwapNegAut = ∅ := by
  let b := (TauCeti.DynkinType.A 2).rationalBase valid_A2
  let α₀ := (TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩
  let α₁ := (TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨1, by decide⟩
  ext k
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  obtain ⟨hk, heq⟩ := b.mem_compactSimpleSet.mp h
  have hk' : k ∈ ({α₀, α₁} : Set _) := a2_support_eq ▸ hk
  rcases hk' with rfl | rfl
  · rw [a2SwapNegAut_indexEquiv_zero] at heq
    have hpos := b.isPos_of_mem_support hk
    rw [← heq, a2_isPos_reflectionPerm_self] at hpos
    exact hpos (b.isPos_of_mem_support (TauCeti.DynkinType.simpleIndex_mem_support _))
  · rw [a2SwapNegAut_indexEquiv_one] at heq
    have hpos := b.isPos_of_mem_support hk
    rw [← heq, a2_isPos_reflectionPerm_self] at hpos
    exact hpos (b.isPos_of_mem_support (TauCeti.DynkinType.simpleIndex_mem_support _))

private lemma a2SwapNegAut_satakeDiagramAut :
    ((TauCeti.DynkinType.A 2).rationalBase valid_A2).satakeDiagramAut a2SwapNegAut =
      a2SwapDiagramAut := by
  let P := (TauCeti.DynkinType.A 2).rationalRootSystem valid_A2
  let b := (TauCeti.DynkinType.A 2).rationalBase valid_A2
  rw [b.satakeDiagramAut_def]
  have hwL : b.leviLongestElement (b.compactSimpleSubtype a2SwapNegAut) = 1 := by
    rw [show b.compactSimpleSubtype a2SwapNegAut = ∅ by
      ext k
      exact iff_of_false (fun hk ↦
        (Set.eq_empty_iff_forall_notMem.mp a2SwapNegAut_compactSimpleSet_empty k.1)
          (b.mem_compactSimpleSet.mpr ⟨k.2, b.mem_compactSimpleSubtype.mp hk⟩)) id]
    exact b.leviLongestElement_empty
  rw [hwL, Subgroup.coe_one, mul_one, show a2SwapNegAut = P.negAut * a2SwapDiagramAut from rfl,
    ← mul_assoc, ← sq, P.negAut_sq, one_mul]

/-- `a2SwapNegAut` is a normal involution of the rational `A₂` root system. -/
theorem isNormalInvolution_a2SwapNegAut :
    ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).IsNormalInvolution a2SwapNegAut := by
  let P := (TauCeti.DynkinType.A 2).rationalRootSystem valid_A2
  let b := (TauCeti.DynkinType.A 2).rationalBase valid_A2
  let α₀ := (TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩
  let α₁ := (TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨1, by decide⟩
  have hne01 : α₀ ≠ α₁ := a2_simpleIndex_ne
  have hsupp_fin : b.support = {α₀, α₁} := a2_support_finset_eq
  rw [P.isNormalInvolution_def]
  refine ⟨a2SwapNegAut_isRootInvolution, fun k ⟨m, hm⟩ ↦ ?_⟩
  have hk_eq : k = α₀ ∨ k = α₁ ∨ k = b.highestRoot ∨
      P.reflectionPerm k k = α₀ ∨ P.reflectionPerm k k = α₁ ∨
      P.reflectionPerm k k = b.highestRoot := by
    have hpos_cases : ∀ x : Fin (TauCeti.DynkinType.A 2).numRoots,
        b.IsPos x → x = α₀ ∨ x = α₁ ∨ x = b.highestRoot := by
      intro x hx
      obtain ⟨c, hc⟩ := (TauCeti.mem_posRootCone P b).mp
        (TauCeti.root_mem_posRootCone_of_mem_posRoots P b ((TauCeti.mem_posRoots P b x).mpr hx))
      have hht_le : b.height x ≤ 2 := by
        have h1 := b.height_le_height_highestRoot x
        have hΘ := a2_highestRoot_eq
        have hhtΘ : b.height b.highestRoot = 2 := by
          rw [b.height_eq_sum (f := fun _ ↦ (1 : ℤ)) (by
            rw [hΘ, hsupp_fin, Finset.sum_pair hne01]
            simp only [one_smul]; rfl)]
          rw [hsupp_fin, Finset.sum_pair hne01]; norm_num
        omega
      have hc_sum : c α₀ + c α₁ = 1 ∨ c α₀ + c α₁ = 2 := by
        have hht1 : 1 ≤ b.height x := (b.isPos_iff).mp hx
        have hsum_ht : b.height x = (c α₀ : ℤ) + (c α₁ : ℤ) := by
          rw [b.height_eq_sum (f := fun u ↦ (c u : ℤ)) (by
              simpa only [Int.cast_natCast, Nat.cast_smul_eq_nsmul] using hc),
            hsupp_fin, Finset.sum_pair hne01]
        omega
      have hc_eq : P.root x = c α₀ • P.root α₀ + c α₁ • P.root α₁ := by
        rw [hc, hsupp_fin, Finset.sum_pair hne01]
      rcases hc_sum with h1 | h2
      · have : c α₀ = 1 ∧ c α₁ = 0 ∨ c α₀ = 0 ∧ c α₁ = 1 := by omega
        rcases this with ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩
        · left; apply P.root.injective; rw [hc_eq, hc0, hc1, one_smul, zero_smul, add_zero]
        · right; left; apply P.root.injective
          rw [hc_eq, hc0, hc1, zero_smul, one_smul, zero_add]
      · have : (c α₀ = 2 ∧ c α₁ = 0) ∨
            (c α₀ = 0 ∧ c α₁ = 2) ∨ (c α₀ = 1 ∧ c α₁ = 1) := by
          omega
        rcases this with ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩
        · exfalso; refine P.two_smul_root_notMem_range α₀ ⟨x, ?_⟩
          rw [hc_eq, hc0, hc1, zero_smul, add_zero, ← Nat.cast_smul_eq_nsmul ℚ]
          norm_num
        · exfalso; refine P.two_smul_root_notMem_range α₁ ⟨x, ?_⟩
          rw [hc_eq, hc0, hc1, zero_smul, zero_add, ← Nat.cast_smul_eq_nsmul ℚ]
          norm_num
        · right; right; apply P.root.injective
          rw [hc_eq, hc0, hc1, one_smul, one_smul, ← a2_highestRoot_eq]
    by_cases hpk : b.IsPos k
    · rcases hpos_cases k hpk with rfl | rfl | rfl <;> tauto
    · have hnk : b.IsPos (P.reflectionPerm k k) := (a2_isPos_reflectionPerm_self k).mpr hpk
      rcases hpos_cases (P.reflectionPerm k k) hnk with h | h | h <;>
        simp only [h, true_or, or_true]
  rcases hk_eq with rfl | rfl | rfl | h | h | h
  · rw [a2SwapNegAut_indexEquiv_zero, a2_root_reflectionPerm_self, ← sub_eq_add_neg] at hm
    exact a2_pos_diff_notMem_range ⟨m, hm⟩
  · rw [a2SwapNegAut_indexEquiv_one, a2_root_reflectionPerm_self, ← sub_eq_add_neg] at hm
    exact a2_pos_diff_notMem_range
      ⟨P.reflectionPerm m m, by rw [a2_root_reflectionPerm_self, hm]; abel⟩
  · rw [a2SwapNegAut_indexEquiv_highestRoot, a2_root_reflectionPerm_self, add_neg_cancel] at hm
    exact P.ne_zero m hm
  · have hk' : k = P.reflectionPerm α₀ α₀ := by rw [← a2_reflectionPerm_self_idem k, h]
    have hσ_neg : a2SwapNegAut.indexEquiv (P.reflectionPerm α₀ α₀) = α₁ := by
      apply P.root.injective
      rw [← RootPairing.Hom.root_weightMap_apply P P _ a2SwapNegAut.toHom,
        ← RootPairing.Equiv.weightEquiv_apply, a2_root_reflectionPerm_self, map_neg,
        RootPairing.Equiv.weightEquiv_apply, RootPairing.Hom.root_weightMap_apply,
        a2SwapNegAut_indexEquiv_zero, a2_root_reflectionPerm_self, neg_neg]
    rw [hk', hσ_neg, a2_root_reflectionPerm_self] at hm
    exact a2_pos_diff_notMem_range
      ⟨P.reflectionPerm m m, by rw [a2_root_reflectionPerm_self, hm]; abel⟩
  · have hk' : k = P.reflectionPerm α₁ α₁ := by rw [← a2_reflectionPerm_self_idem k, h]
    have hσ_neg : a2SwapNegAut.indexEquiv (P.reflectionPerm α₁ α₁) = α₀ := by
      apply P.root.injective
      rw [← RootPairing.Hom.root_weightMap_apply P P _ a2SwapNegAut.toHom,
        ← RootPairing.Equiv.weightEquiv_apply, a2_root_reflectionPerm_self, map_neg,
        RootPairing.Equiv.weightEquiv_apply, RootPairing.Hom.root_weightMap_apply,
        a2SwapNegAut_indexEquiv_one, a2_root_reflectionPerm_self, neg_neg]
    rw [hk', hσ_neg, a2_root_reflectionPerm_self] at hm
    exact a2_pos_diff_notMem_range ⟨m, by rw [hm]; abel⟩
  · have hk' : k = P.reflectionPerm b.highestRoot b.highestRoot := by
      rw [← a2_reflectionPerm_self_idem k, h]
    have hσ_neg :
        a2SwapNegAut.indexEquiv (P.reflectionPerm b.highestRoot b.highestRoot) = b.highestRoot := by
      apply P.root.injective
      rw [← RootPairing.Hom.root_weightMap_apply P P _ a2SwapNegAut.toHom,
        ← RootPairing.Equiv.weightEquiv_apply, a2_root_reflectionPerm_self, map_neg,
        RootPairing.Equiv.weightEquiv_apply, RootPairing.Hom.root_weightMap_apply P P _
          a2SwapNegAut.toHom, a2SwapNegAut_indexEquiv_highestRoot,
        a2_root_reflectionPerm_self, neg_neg]
    rw [hk', hσ_neg, a2_root_reflectionPerm_self, neg_add_cancel] at hm
    exact P.ne_zero m hm

/-- `a2SwapNegAut` is a split involution for the rational `A₂` base. -/
theorem isSplitInvolution_a2SwapNegAut :
    ((TauCeti.DynkinType.A 2).rationalBase valid_A2).IsSplitInvolution a2SwapNegAut := by
  let b := (TauCeti.DynkinType.A 2).rationalBase valid_A2
  let α₀ := (TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩
  let α₁ := (TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨1, by decide⟩
  rw [b.isSplitInvolution_def]
  refine ⟨a2SwapNegAut_isRootInvolution, fun i hi ↦ ?_⟩
  have hi' : i ∈ ({α₀, α₁} : Set _) := a2_support_eq ▸ hi
  right
  rcases hi' with rfl | rfl
  · rw [a2SwapNegAut_indexEquiv_zero, a2_isPos_reflectionPerm_self]
    exact not_not.mpr (b.isPos_of_mem_support (TauCeti.DynkinType.simpleIndex_mem_support _))
  · rw [a2SwapNegAut_indexEquiv_one, a2_isPos_reflectionPerm_self]
    exact not_not.mpr (b.isPos_of_mem_support (TauCeti.DynkinType.simpleIndex_mem_support _))

/-- `a2SwapNegAut` is a Satake involution for the rational `A₂` base. -/
theorem isSatakeInvolution_a2SwapNegAut :
    ((TauCeti.DynkinType.A 2).rationalBase valid_A2).IsSatakeInvolution a2SwapNegAut := by
  let b := (TauCeti.DynkinType.A 2).rationalBase valid_A2
  let α₀ := (TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩
  let α₁ := (TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨1, by decide⟩
  rw [b.isSatakeInvolution_def]
  refine ⟨isSplitInvolution_a2SwapNegAut, isNormalInvolution_a2SwapNegAut, fun i hi hfix ↦ ?_⟩
  exfalso
  rw [a2SwapNegAut_satakeDiagramAut] at hfix
  have hi' : i ∈ ({α₀, α₁} : Set _) := a2_support_eq ▸ (b.mem_splitSimpleSet.mp hi).1
  rcases hi' with rfl | rfl
  · rw [a2SwapDiagramAut_indexEquiv_zero] at hfix
    exact a2_simpleIndex_ne hfix.symm
  · rw [a2SwapDiagramAut_indexEquiv_one] at hfix
    exact a2_simpleIndex_ne hfix

/-- Under `a2SwapNegAut`, the restricted simple root `ᾱ₀` equals `α₀ + α₁`. -/
theorem restrictedRoot_a2SwapNegAut_simpleZero :
    ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).restrictedRoot a2SwapNegAut
        ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩) =
      ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).root
        ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩) +
      ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).root
        ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨1, by decide⟩) := by
  let P := (TauCeti.DynkinType.A 2).rationalRootSystem valid_A2
  rw [P.restrictedRoot_def, a2SwapNegAut_indexEquiv_zero, a2_root_reflectionPerm_self,
    sub_neg_eq_add]

/-- Under `a2SwapNegAut`, the restricted simple root `ᾱ₁` equals `α₀ + α₁`. -/
theorem restrictedRoot_a2SwapNegAut_simpleOne :
    ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).restrictedRoot a2SwapNegAut
        ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨1, by decide⟩) =
      ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).root
        ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩) +
      ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).root
        ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨1, by decide⟩) := by
  let P := (TauCeti.DynkinType.A 2).rationalRootSystem valid_A2
  rw [P.restrictedRoot_def, a2SwapNegAut_indexEquiv_one, a2_root_reflectionPerm_self,
    sub_neg_eq_add, add_comm]

/-- Under `a2SwapNegAut`, the two simple roots of `A₂` have the same restricted root: `ᾱ₀ = ᾱ₁`. -/
theorem restrictedRoot_a2SwapNegAut_simple_eq :
    ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).restrictedRoot a2SwapNegAut
        ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩) =
      ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).restrictedRoot a2SwapNegAut
        ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨1, by decide⟩) :=
  restrictedRoot_a2SwapNegAut_simpleZero.trans restrictedRoot_a2SwapNegAut_simpleOne.symm

/-- Under `a2SwapNegAut`, twice the restricted simple root `ᾱ₀` equals the restricted highest
root `Θ̄`. -/
theorem two_smul_restrictedRoot_a2SwapNegAut_eq_highestRoot :
    (2 : ℚ) • ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).restrictedRoot a2SwapNegAut
        ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩) =
      ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).restrictedRoot a2SwapNegAut
        ((TauCeti.DynkinType.A 2).rationalBase valid_A2).highestRoot := by
  let P := (TauCeti.DynkinType.A 2).rationalRootSystem valid_A2
  rw [restrictedRoot_a2SwapNegAut_simpleZero, P.restrictedRoot_def,
    a2SwapNegAut_indexEquiv_highestRoot, a2_root_reflectionPerm_self, sub_neg_eq_add,
    a2_highestRoot_eq, two_smul]

/-- The restricted root system of `A₂` with respect to `a2SwapNegAut` has rank `1`. -/
theorem card_support_restrictedSimpleBase_a2SwapNegAut :
    (((TauCeti.DynkinType.A 2).rationalBase valid_A2).restrictedSimpleBase
      isNormalInvolution_a2SwapNegAut isSplitInvolution_a2SwapNegAut).support.card = 1 := by
  let P := (TauCeti.DynkinType.A 2).rationalRootSystem valid_A2
  let b := (TauCeti.DynkinType.A 2).rationalBase valid_A2
  let α₀ := (TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩
  let α₁ := (TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨1, by decide⟩
  have hsplit_eq : b.restrictedSimpleSet a2SwapNegAut = {P.root α₀ + P.root α₁} := by
    ext x
    rw [b.mem_restrictedSimpleSet, mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi' : i ∈ ({α₀, α₁} : Set _) :=
        a2_support_eq ▸ (b.mem_splitSimpleSet.mp hi).1
      rcases hi' with rfl | rfl
      · exact restrictedRoot_a2SwapNegAut_simpleZero
      · exact restrictedRoot_a2SwapNegAut_simpleOne
    · rintro rfl
      refine ⟨α₀, b.mem_splitSimpleSet.mpr
        ⟨TauCeti.DynkinType.simpleIndex_mem_support _, fun h ↦ ?_⟩,
        restrictedRoot_a2SwapNegAut_simpleZero⟩
      have hcomp := Set.eq_empty_iff_forall_notMem.mp a2SwapNegAut_compactSimpleSet_empty α₀
      exact hcomp (b.mem_compactSimpleSet.mpr ⟨TauCeti.DynkinType.simpleIndex_mem_support _, h⟩)
  let PR := P.restrictedRootPairing isNormalInvolution_a2SwapNegAut
  let v₀ : PR.indivisibleRoots :=
    ⟨⟨P.root α₀ + P.root α₁, by
        rw [← restrictedRoot_a2SwapNegAut_simpleZero]
        exact RootPairing.mem_restrictedRootSet_iff.mpr ⟨α₀, P.mem_nonFixedRoots.mpr (by
          intro h
          exact (Set.eq_empty_iff_forall_notMem.mp a2SwapNegAut_compactSimpleSet_empty α₀)
            (b.mem_compactSimpleSet.mpr
              ⟨TauCeti.DynkinType.simpleIndex_mem_support _, h⟩)), rfl⟩⟩,
      PR.mem_indivisibleRoots.mpr
        (b.isIndivisibleRoot_of_mem_restrictedSimpleSet isNormalInvolution_a2SwapNegAut
          isSplitInvolution_a2SwapNegAut (by rw [hsplit_eq]; exact mem_singleton _))⟩
  have hsupp_eq : (b.restrictedSimpleBase isNormalInvolution_a2SwapNegAut
      isSplitInvolution_a2SwapNegAut).support = {v₀} :=
    Finset.coe_injective (by
      ext v
      simp only [Finset.mem_coe, Finset.coe_singleton,
        b.mem_support_restrictedSimpleBase isNormalInvolution_a2SwapNegAut
          isSplitInvolution_a2SwapNegAut,
        hsplit_eq, mem_singleton_iff, Subtype.ext_iff]
      rfl)
  rw [hsupp_eq, Finset.card_singleton]

private lemma a2_pairingIn_simpleZero_refl_simpleOne :
    ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).pairingIn ℤ
      ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩)
      (((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).reflectionPerm
        ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨1, by decide⟩)
        ((TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨1, by decide⟩)) = 1 := by
  let P := (TauCeti.DynkinType.A 2).rationalRootSystem valid_A2
  let α₀ := (TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩
  let α₁ := (TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨1, by decide⟩
  apply Int.cast_injective (α := ℚ)
  change (algebraMap ℤ ℚ) (P.pairingIn ℤ α₀ (P.reflectionPerm α₁ α₁)) = (1 : ℚ)
  rw [P.algebraMap_pairingIn ℤ, ← P.root_coroot_eq_pairing,
    a2_coroot_reflectionPerm_self, map_neg, P.root_coroot_eq_pairing, ← P.algebraMap_pairingIn ℤ,
    a2_pairing_simple.1]
  norm_num

/-- The restricted root system of `A₂` with respect to `a2SwapNegAut` is non-reduced. -/
theorem not_isReduced_restrictedRootPairing_a2SwapNegAut :
    ¬ (((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).restrictedRootPairing
      isNormalInvolution_a2SwapNegAut).IsReduced := by
  let P := (TauCeti.DynkinType.A 2).rationalRootSystem valid_A2
  let b := (TauCeti.DynkinType.A 2).rationalBase valid_A2
  let α₀ := (TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩
  have hsplit0 : α₀ ∈ b.splitSimpleSet a2SwapNegAut :=
    b.mem_splitSimpleSet.mpr ⟨TauCeti.DynkinType.simpleIndex_mem_support _, fun h ↦
      (Set.eq_empty_iff_forall_notMem.mp a2SwapNegAut_compactSimpleSet_empty α₀)
        (b.mem_compactSimpleSet.mpr ⟨TauCeti.DynkinType.simpleIndex_mem_support _, h⟩)⟩
  have hpair1 : P.pairingIn ℤ α₀ (a2SwapNegAut.indexEquiv α₀) = 1 := by
    rw [a2SwapNegAut_indexEquiv_zero]
    exact a2_pairingIn_simpleZero_refl_simpleOne
  have h2 : ∃ i ∈ b.splitSimpleSet a2SwapNegAut, P.pairingIn ℤ i (a2SwapNegAut.indexEquiv i) = 1 :=
    ⟨α₀, hsplit0, hpair1⟩
  exact ((b.not_isReduced_restrictedRootPairing_iff isNormalInvolution_a2SwapNegAut
    isSplitInvolution_a2SwapNegAut).out 2 1).mp h2

/-- `a2SwapNegAut` is an exceptional involution of the rational `A₂` base. -/
theorem isExceptionalInvolution_a2SwapNegAut :
    ((TauCeti.DynkinType.A 2).rationalBase valid_A2).IsExceptionalInvolution a2SwapNegAut := by
  let b := (TauCeti.DynkinType.A 2).rationalBase valid_A2
  let α₀ := (TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩
  rw [b.isExceptionalInvolution_def]
  refine ⟨α₀, (b.isExceptionalSimpleRoot_def a2SwapNegAut α₀).mpr ⟨b.mem_splitSimpleSet.mpr
    ⟨TauCeti.DynkinType.simpleIndex_mem_support _, fun h ↦
      (Set.eq_empty_iff_forall_notMem.mp a2SwapNegAut_compactSimpleSet_empty α₀)
        (b.mem_compactSimpleSet.mpr ⟨TauCeti.DynkinType.simpleIndex_mem_support _, h⟩)⟩, ?_, ?_⟩⟩
  · rw [a2SwapNegAut_satakeDiagramAut, a2SwapDiagramAut_indexEquiv_zero]
    exact a2_simpleIndex_ne.symm
  · rw [a2SwapNegAut_indexEquiv_zero, a2_pairingIn_simpleZero_refl_simpleOne]
    decide

/-- On rational `A₂`, the negation automorphism `-id` is a normal involution. -/
theorem isNormalInvolution_negAut_a2 :
    ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).IsNormalInvolution
      ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).negAut := by
  let P := (TauCeti.DynkinType.A 2).rationalRootSystem valid_A2
  rw [P.isNormalInvolution_def]
  refine ⟨P.isRootInvolution_iff.mpr P.negAut_sq, fun k ⟨m, hm⟩ ↦ ?_⟩
  rw [P.negAut_indexEquiv_apply, a2_root_reflectionPerm_self, add_neg_cancel] at hm
  exact P.ne_zero m hm

/-- On rational `A₂`, the negation automorphism `-id` is a split involution. -/
theorem isSplitInvolution_negAut_a2 :
    ((TauCeti.DynkinType.A 2).rationalBase valid_A2).IsSplitInvolution
      ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).negAut := by
  let P := (TauCeti.DynkinType.A 2).rationalRootSystem valid_A2
  let b := (TauCeti.DynkinType.A 2).rationalBase valid_A2
  rw [b.isSplitInvolution_def]
  refine ⟨P.isRootInvolution_iff.mpr P.negAut_sq, fun i hi ↦ Or.inr ?_⟩
  rw [P.negAut_indexEquiv_apply, a2_isPos_reflectionPerm_self]
  exact not_not.mpr (b.isPos_of_mem_support hi)

/-- On rational `A₂`, the negation automorphism `-id` is a Satake involution. -/
theorem isSatakeInvolution_negAut_a2 :
    ((TauCeti.DynkinType.A 2).rationalBase valid_A2).IsSatakeInvolution
      ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).negAut := by
  let P := (TauCeti.DynkinType.A 2).rationalRootSystem valid_A2
  let b := (TauCeti.DynkinType.A 2).rationalBase valid_A2
  rw [b.isSatakeInvolution_def]
  refine ⟨isSplitInvolution_negAut_a2, isNormalInvolution_negAut_a2, fun i _ _ γ hγ ↦ ?_⟩
  exfalso
  rw [P.restrictedRoot_def, P.negAut_indexEquiv_apply, a2_root_reflectionPerm_self,
    sub_neg_eq_add, ← two_smul ℚ] at hγ
  exact P.two_smul_root_notMem_range i ⟨γ, hγ.symm⟩

/-- The restricted root system of rational `A₂` with respect to `-id` is reduced. -/
theorem isReduced_restrictedRootPairing_negAut_a2 :
    (((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).restrictedRootPairing
      isNormalInvolution_negAut_a2).IsReduced := by
  let P := (TauCeti.DynkinType.A 2).rationalRootSystem valid_A2
  let b := (TauCeti.DynkinType.A 2).rationalBase valid_A2
  by_contra hnot
  obtain ⟨i, hi_split, hi_pair⟩ :=
    ((b.not_isReduced_restrictedRootPairing_iff isNormalInvolution_negAut_a2
      isSplitInvolution_negAut_a2).out 1 2).mp hnot
  have h1 : P.pairingIn ℤ i (P.reflectionPerm i i) = 1 := by
    rwa [← P.negAut_indexEquiv_apply]
  have h2 : P.pairingIn ℤ i (P.reflectionPerm i i) = -2 := by
    apply Int.cast_injective (α := ℚ)
    change (algebraMap ℤ ℚ) (P.pairingIn ℤ i (P.reflectionPerm i i)) = (-2 : ℚ)
    rw [P.algebraMap_pairingIn ℤ, ← P.root_coroot_eq_pairing,
      a2_coroot_reflectionPerm_self, map_neg, P.root_coroot_eq_pairing, ← P.algebraMap_pairingIn ℤ,
      P.pairingIn_same ℤ i]
    norm_num
  omega

/-- On rational `A₂`, the negation automorphism `-id` is not exceptional. -/
theorem not_isExceptionalInvolution_negAut_a2 :
    ¬ ((TauCeti.DynkinType.A 2).rationalBase valid_A2).IsExceptionalInvolution
      ((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).negAut := fun hex ↦
  (((TauCeti.DynkinType.A 2).rationalBase valid_A2).not_isReduced_of_isExceptionalInvolution
    isNormalInvolution_negAut_a2 isSplitInvolution_negAut_a2 hex)
    isReduced_restrictedRootPairing_negAut_a2

/-- The indivisible restricted root system of rational `A₂` under `-id` has Cartan type `A₂`. -/
theorem hasCartanType_restrictedSimpleBase_negAut_a2 :
    TauCeti.HasCartanType
      (((TauCeti.DynkinType.A 2).rationalRootSystem valid_A2).restrictedRootPairing
        isNormalInvolution_negAut_a2).indivisiblePairing
      (((TauCeti.DynkinType.A 2).rationalBase valid_A2).restrictedSimpleBase
        isNormalInvolution_negAut_a2 isSplitInvolution_negAut_a2)
      (.A 2) := by
  let P := (TauCeti.DynkinType.A 2).rationalRootSystem valid_A2
  let b := (TauCeti.DynkinType.A 2).rationalBase valid_A2
  let α₀ := (TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨0, by decide⟩
  let α₁ := (TauCeti.DynkinType.A 2).simpleIndex valid_A2 ⟨1, by decide⟩
  let σ := P.negAut
  have hne01 : α₀ ≠ α₁ := a2_simpleIndex_ne
  have hne : (b.splitSimpleSet σ).Nonempty := by
    obtain ⟨k, hk⟩ := b.support_nonempty
    refine ⟨k, b.mem_splitSimpleSet.mpr ⟨hk, fun h ↦ ?_⟩⟩
    have hpos_k := b.isPos_of_mem_support hk
    rw [← h, P.negAut_indexEquiv_apply, a2_isPos_reflectionPerm_self] at hpos_k
    exact hpos_k (b.isPos_of_mem_support hk)
  let PR := P.restrictedRootPairing isNormalInvolution_negAut_a2
  let Qind := PR.indivisiblePairing
  let bInd := b.restrictedSimpleBase isNormalInvolution_negAut_a2 isSplitInvolution_negAut_a2
  let : Nonempty PR.indivisibleRoots :=
    ⟨⟨⟨P.restrictedRoot σ hne.choose,
        RootPairing.mem_restrictedRootSet_iff.mpr ⟨hne.choose,
          P.mem_nonFixedRoots.mpr (b.mem_splitSimpleSet.mp hne.choose_spec).2, rfl⟩⟩,
      PR.mem_indivisibleRoots.mpr
        (b.isIndivisibleRoot_of_mem_restrictedSimpleSet isNormalInvolution_negAut_a2
          isSplitInvolution_negAut_a2
          (by rw [RootPairing.Base.restrictedSimpleSet_def]
              exact ⟨hne.choose, hne.choose_spec, rfl⟩))⟩⟩
  let := b.isIrreducible_indivisible_restrictedRootPairing isNormalInvolution_negAut_a2
    isSplitInvolution_negAut_a2 hne
  have hsplit_all : ∀ k ∈ b.support, k ∈ b.splitSimpleSet σ := fun k hk ↦
    b.mem_splitSimpleSet.mpr ⟨hk, fun h ↦ by
      have hpos_k := b.isPos_of_mem_support hk
      rw [← h, P.negAut_indexEquiv_apply, a2_isPos_reflectionPerm_self] at hpos_k
      exact hpos_k (b.isPos_of_mem_support hk)⟩
  have hcm_eq : ∀ u v : b.support,
      PR.pairingIn ℤ ⟨P.restrictedRoot σ u.1, RootPairing.mem_restrictedRootSet_iff.mpr ⟨u.1,
          P.mem_nonFixedRoots.mpr (b.mem_splitSimpleSet.mp (hsplit_all u.1 u.2)).2, rfl⟩⟩
        ⟨P.restrictedRoot σ v.1, RootPairing.mem_restrictedRootSet_iff.mpr ⟨v.1,
          P.mem_nonFixedRoots.mpr (b.mem_splitSimpleSet.mp (hsplit_all v.1 v.2)).2, rfl⟩⟩ =
        P.pairingIn ℤ u.1 v.1 := fun u v ↦ by
    apply Int.cast_injective (α := ℚ)
    change (algebraMap ℤ ℚ) _ = (algebraMap ℤ ℚ) _
    dsimp only [PR]
    rw [(P.restrictedRootPairing isNormalInvolution_negAut_a2).algebraMap_pairingIn ℤ,
      P.algebraMap_pairingIn ℤ,
      ← (P.restrictedRootPairing isNormalInvolution_negAut_a2).root_coroot_eq_pairing,
      ← P.root_coroot_eq_pairing,
      P.restrictedRootPairing_toLinearMap_apply isNormalInvolution_negAut_a2,
      P.coe_restrictedRootPairing_root isNormalInvolution_negAut_a2,
      P.coe_restrictedRootPairing_coroot_of_eq isNormalInvolution_negAut_a2 _
        (P.mem_nonFixedRoots.mpr (b.mem_splitSimpleSet.mp (hsplit_all v.1 v.2)).2) rfl]
    change P.toLinearMap (P.restrictedRoot σ u.1) (P.restrictedCoroot σ v.1) =
      P.toLinearMap (P.root u.1) (P.coroot v.1)
    rw [P.restrictedRoot_def, P.negAut_indexEquiv_apply, a2_root_reflectionPerm_self,
      sub_neg_eq_add, ← two_smul ℚ,
      P.restrictedCoroot_of_root_neg (by
        rw [P.negAut_indexEquiv_apply, a2_root_reflectionPerm_self]),
      map_smul, LinearMap.map_smul_of_tower, LinearMap.smul_apply, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  have hsl : bInd.cartanMatrix.IsSimplyLaced := by
    rw [(TauCeti.isFiniteType_cartanMatrix bInd).isSimplyLaced_iff]
    intro x y hxy
    have hx :=
      (b.mem_support_restrictedSimpleBase isNormalInvolution_negAut_a2
        isSplitInvolution_negAut_a2 x.1).mp x.2
    rw [RootPairing.Base.restrictedSimpleSet_def] at hx
    obtain ⟨u₀, hu, hu_eq⟩ := hx
    let u : b.support := ⟨u₀, (b.mem_splitSimpleSet.mp hu).1⟩
    have hy :=
      (b.mem_support_restrictedSimpleBase isNormalInvolution_negAut_a2
        isSplitInvolution_negAut_a2 y.1).mp y.2
    rw [RootPairing.Base.restrictedSimpleSet_def] at hy
    obtain ⟨v₀, hv, hv_eq⟩ := hy
    let v : b.support := ⟨v₀, (b.mem_splitSimpleSet.mp hv).1⟩
    have huv : u ≠ v := fun h ↦ hxy (Subtype.ext (Subtype.ext (Subtype.ext (by
      have hval : u₀ = v₀ := congrArg Subtype.val h
      rw [← hu_eq, ← hv_eq, hval]))))
    have he1 : bInd.cartanMatrix x y = P.pairingIn ℤ u.1 v.1 := by
      change Qind.pairingIn ℤ x.1 y.1 = _
      rw [PR.indivisiblePairing_pairingIn]
      have hx1 : x.1.1 = ⟨P.restrictedRoot σ u.1, RootPairing.mem_restrictedRootSet_iff.mpr ⟨u.1,
          P.mem_nonFixedRoots.mpr (b.mem_splitSimpleSet.mp hu).2, rfl⟩⟩ :=
        Subtype.ext hu_eq.symm
      have hy1 : y.1.1 = ⟨P.restrictedRoot σ v.1, RootPairing.mem_restrictedRootSet_iff.mpr ⟨v.1,
          P.mem_nonFixedRoots.mpr (b.mem_splitSimpleSet.mp hv).2, rfl⟩⟩ :=
        Subtype.ext hv_eq.symm
      rw [hx1, hy1]
      exact hcm_eq u v
    have he2 : bInd.cartanMatrix y x = P.pairingIn ℤ v.1 u.1 := by
      change Qind.pairingIn ℤ y.1 x.1 = _
      rw [PR.indivisiblePairing_pairingIn]
      have hx1 : x.1.1 = ⟨P.restrictedRoot σ u.1, RootPairing.mem_restrictedRootSet_iff.mpr ⟨u.1,
          P.mem_nonFixedRoots.mpr (b.mem_splitSimpleSet.mp hu).2, rfl⟩⟩ :=
        Subtype.ext hu_eq.symm
      have hy1 : y.1.1 = ⟨P.restrictedRoot σ v.1, RootPairing.mem_restrictedRootSet_iff.mpr ⟨v.1,
          P.mem_nonFixedRoots.mpr (b.mem_splitSimpleSet.mp hv).2, rfl⟩⟩ :=
        Subtype.ext hv_eq.symm
      rw [hx1, hy1]
      exact hcm_eq v u
    rw [he1, he2]
    have hsl_P := (TauCeti.HasCartanType.isSimplyLaced_iff
      (TauCeti.DynkinType.hasCartanType_rationalRootSystem (TauCeti.DynkinType.A 2)
        valid_A2)).mpr (Or.inl (TauCeti.DynkinType.isSimplyLaced_A 2))
    exact (TauCeti.isFiniteType_cartanMatrix b).isSimplyLaced_iff.mp hsl_P u v huv
  have hcard2 : bInd.support.card = 2 := by
    have hinj :
        InjOn (fun k : b.support ↦ P.restrictedRoot σ k.1) (Set.univ : Set b.support) := by
      intro u _ v _ h
      dsimp only at h
      have h2 : (2 : ℚ) • P.root u.1 = (2 : ℚ) • P.root v.1 := by
        rw [P.restrictedRoot_def, P.restrictedRoot_def, P.negAut_indexEquiv_apply,
          P.negAut_indexEquiv_apply, a2_root_reflectionPerm_self, a2_root_reflectionPerm_self,
          sub_neg_eq_add, sub_neg_eq_add, ← two_smul ℚ, ← two_smul ℚ] at h
        exact h
      exact Subtype.ext (P.root.injective
        (smul_right_injective (Fin (TauCeti.DynkinType.A 2).rank → ℚ) two_ne_zero h2))
    have himg : (fun x : bInd.support ↦ x.1.1.1) '' (Set.univ : Set bInd.support) =
        (fun k : b.support ↦ P.restrictedRoot σ k.1) '' (Set.univ : Set b.support) := by
      ext z
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨x, rfl⟩
        have hx :=
          (b.mem_support_restrictedSimpleBase isNormalInvolution_negAut_a2
            isSplitInvolution_negAut_a2 x.1).mp x.2
        rw [RootPairing.Base.restrictedSimpleSet_def] at hx
        obtain ⟨k, hk, heq⟩ := hx
        exact ⟨⟨k, (b.mem_splitSimpleSet.mp hk).1⟩, heq⟩
      · rintro ⟨k, rfl⟩
        have hk := hsplit_all k.1 k.2
        let rv : P.restrictedRootSet σ :=
          ⟨P.restrictedRoot σ k.1, RootPairing.mem_restrictedRootSet_iff.mpr
            ⟨k.1, P.mem_nonFixedRoots.mpr (b.mem_splitSimpleSet.mp hk).2, rfl⟩⟩
        let iv : PR.indivisibleRoots := ⟨rv, PR.mem_indivisibleRoots.mpr
          (b.isIndivisibleRoot_of_mem_restrictedSimpleSet isNormalInvolution_negAut_a2
            isSplitInvolution_negAut_a2
            (by rw [RootPairing.Base.restrictedSimpleSet_def]; exact ⟨k.1, hk, rfl⟩))⟩
        exact ⟨⟨iv, (b.mem_support_restrictedSimpleBase isNormalInvolution_negAut_a2
          isSplitInvolution_negAut_a2 iv).mpr
          (by rw [RootPairing.Base.restrictedSimpleSet_def]; exact ⟨k.1, hk, rfl⟩)⟩, rfl⟩
    have hcard_eq : bInd.support.card = b.support.card := by
      rw [← Fintype.card_coe bInd.support, ← Fintype.card_coe b.support]
      have h1 : Fintype.card bInd.support =
          ((Finset.univ : Finset bInd.support).image (fun x : bInd.support ↦ x.1.1.1)).card :=
        (Finset.card_image_of_injective _
          fun x y h ↦ Subtype.ext (Subtype.ext (Subtype.ext h))).symm
      have h2 : Fintype.card b.support =
          ((Finset.univ : Finset b.support).image
            (fun k : b.support ↦ P.restrictedRoot σ k.1)).card :=
        (Finset.card_image_of_injOn
          (fun u _ v _ h ↦ hinj (Set.mem_univ u) (Set.mem_univ v) h)).symm
      rw [h1, h2]
      congr 1
      refine Finset.coe_injective ?_
      simpa only [Finset.coe_image, Finset.coe_univ] using himg
    have hsupp_fin : b.support = {α₀, α₁} := a2_support_finset_eq
    rw [hcard_eq, hsupp_fin, Finset.card_pair hne01]
  have hA := TauCeti.hasCartanType_A_of_isSimplyLaced_of_degree_le_two bInd hsl fun i ↦ by
    have hcard_coe : Fintype.card bInd.support = 2 :=
      (by convert Fintype.card_coe bInd.support :
        Fintype.card bInd.support = bInd.support.card).trans hcard2
    exact le_of_lt
      (lt_of_lt_of_eq ((TauCeti.diagramGraph bInd.cartanMatrix).degree_lt_card_verts i)
        hcard_coe)
  rwa [hcard2] at hA

end TypeAExamples

section TypeBAndProdExamples

/-- Validity of the Dynkin type `B₂`. -/
lemma valid_B2 : (TauCeti.DynkinType.B 2).Valid := by decide

local instance instNonemptyFinNumRootsB2 :
    Nonempty (Fin (TauCeti.DynkinType.B 2).numRoots) :=
  ⟨(TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨0, by decide⟩⟩

private lemma b2_pairing_simple :
    ((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).pairingIn ℤ
      ((TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨0, by decide⟩)
      ((TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨1, by decide⟩) = -2 ∧
    ((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).pairingIn ℤ
      ((TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨1, by decide⟩)
      ((TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨0, by decide⟩) = -1 := by
  let b := (TauCeti.DynkinType.B 2).rationalBase valid_B2
  have hp01 : ((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).pairingIn ℤ
      ((TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨0, by decide⟩)
      ((TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨1, by decide⟩) = -2 := by
    rw [← TauCeti.DynkinType.coe_simpleSupportEquiv (TauCeti.DynkinType.B 2) valid_B2
        ⟨0, by decide⟩,
      ← TauCeti.DynkinType.coe_simpleSupportEquiv (TauCeti.DynkinType.B 2) valid_B2
        ⟨1, by decide⟩]
    change b.cartanMatrix _ _ = -2
    rw [TauCeti.DynkinType.cartanMatrix_rationalBase, TauCeti.DynkinType.cartanMatrix_B 2,
      CartanMatrix.B_two]
    decide
  have hp10 : ((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).pairingIn ℤ
      ((TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨1, by decide⟩)
      ((TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨0, by decide⟩) = -1 := by
    rw [← TauCeti.DynkinType.coe_simpleSupportEquiv (TauCeti.DynkinType.B 2) valid_B2
        ⟨1, by decide⟩,
      ← TauCeti.DynkinType.coe_simpleSupportEquiv (TauCeti.DynkinType.B 2) valid_B2
        ⟨0, by decide⟩]
    change b.cartanMatrix _ _ = -1
    rw [TauCeti.DynkinType.cartanMatrix_rationalBase, TauCeti.DynkinType.cartanMatrix_B 2,
      CartanMatrix.B_two]
    decide
  exact ⟨hp01, hp10⟩

private lemma b2_simpleIndex_ne :
    (TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨0, by decide⟩ ≠
      (TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨1, by decide⟩ := fun h ↦ by
  have h0 : ((TauCeti.DynkinType.B 2).simpleSupportEquiv valid_B2 ⟨0, by decide⟩).1 =
      ((TauCeti.DynkinType.B 2).simpleSupportEquiv valid_B2 ⟨1, by decide⟩).1 := by
    rw [TauCeti.DynkinType.coe_simpleSupportEquiv,
      TauCeti.DynkinType.coe_simpleSupportEquiv]
    exact h
  have h1 :=
    (TauCeti.DynkinType.simpleSupportEquiv (TauCeti.DynkinType.B 2) valid_B2).injective
      (Subtype.ext h0)
  exact absurd (congrArg Fin.val h1) (by decide)

private lemma b2_support_eq :
    (((TauCeti.DynkinType.B 2).rationalBase valid_B2).support : Set _) =
      {(TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨0, by decide⟩,
       (TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨1, by decide⟩} := by
  ext x
  simp only [Finset.mem_coe, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hx
    obtain ⟨k, hk⟩ :=
      (TauCeti.DynkinType.simpleSupportEquiv (TauCeti.DynkinType.B 2) valid_B2).surjective
        ⟨x, hx⟩
    have hval := congrArg Subtype.val hk
    have hrank : (TauCeti.DynkinType.B 2).rank = 2 := by decide
    have hk' : k.1 = 0 ∨ k.1 = 1 := by omega
    rcases hk' with hk0 | hk1
    · have hk_eq : k = ⟨0, by decide⟩ := Fin.ext hk0
      rw [hk_eq, TauCeti.DynkinType.coe_simpleSupportEquiv] at hval
      exact Or.inl hval.symm
    · have hk_eq : k = ⟨1, by decide⟩ := Fin.ext hk1
      rw [hk_eq, TauCeti.DynkinType.coe_simpleSupportEquiv] at hval
      exact Or.inr hval.symm
  · rintro (rfl | rfl) <;> exact TauCeti.DynkinType.simpleIndex_mem_support _

private lemma b2_support_finset_eq :
    ((TauCeti.DynkinType.B 2).rationalBase valid_B2).support =
      {(TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨0, by decide⟩,
       (TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨1, by decide⟩} :=
  Finset.coe_injective (by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using b2_support_eq)

private lemma b2_rootLength_simple :
    (((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).posRootForm ℤ).rootLength
        ((TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨0, by decide⟩) =
      2 * (((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).posRootForm ℤ).rootLength
        ((TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨1, by decide⟩) := by
  obtain ⟨hp01, hp10⟩ := b2_pairing_simple
  let B₀ := ((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).posRootForm ℤ
  have hsw := B₀.pairingIn_mul_eq_pairingIn_mul_swap (S := ℤ)
    ((TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨1, by decide⟩)
    ((TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨0, by decide⟩)
  rw [hp01, hp10] at hsw
  dsimp only [B₀] at hsw
  omega

private lemma b2_rootLength_eq_or (j : Fin (TauCeti.DynkinType.B 2).numRoots) :
    (((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).posRootForm ℤ).rootLength j =
      (((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).posRootForm ℤ).rootLength
        ((TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨0, by decide⟩) ∨
    (((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).posRootForm ℤ).rootLength j =
      (((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).posRootForm ℤ).rootLength
        ((TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨1, by decide⟩) := by
  let P := (TauCeti.DynkinType.B 2).rationalRootSystem valid_B2
  let b := (TauCeti.DynkinType.B 2).rationalBase valid_B2
  let α₀ := (TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨0, by decide⟩
  let α₁ := (TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨1, by decide⟩
  obtain ⟨s, hs, w, hws⟩ := TauCeti.exists_mem_support_weylGroupToPerm_eq b j
  rw [← hws, P.rootLength_weylGroupToPerm]
  have hs' : s ∈ ({α₀, α₁} : Set _) := b2_support_eq ▸ hs
  rcases hs' with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma b2_isShortRoot_simpleOne :
    ((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).IsShortRoot
      (((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).posRootForm ℤ)
      ((TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨1, by decide⟩) := by
  rw [RootPairing.isShortRoot_def]
  intro j
  rcases b2_rootLength_eq_or j with h | h
  · rw [h, b2_rootLength_simple]
    have := (((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).posRootForm ℤ).rootLength_pos
      ((TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨1, by decide⟩)
    omega
  · exact h.ge

/-- In the rational `B₂` root system (`α₀` long, `α₁` short), the simple root `α₀` is long. -/
theorem isLongRoot_simpleZero_B2 :
    ((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).IsLongRoot
      (((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).posRootForm ℤ)
      ((TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨0, by decide⟩) := by
  rw [RootPairing.isLongRoot_def]
  intro j
  rcases b2_rootLength_eq_or j with h | h
  · exact h.le
  · rw [h, b2_rootLength_simple]
    have := (((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).posRootForm ℤ).rootLength_pos
      ((TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨1, by decide⟩)
    omega

private lemma b2_highestShortRoot_eq_reflectionPerm :
    ((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).reflectionPerm
        ((TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨0, by decide⟩)
        ((TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨1, by decide⟩) =
      ((TauCeti.DynkinType.B 2).rationalBase valid_B2).highestShortRoot
        (((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).posRootForm ℤ) := by
  let P := (TauCeti.DynkinType.B 2).rationalRootSystem valid_B2
  let b := (TauCeti.DynkinType.B 2).rationalBase valid_B2
  let B₀ := P.posRootForm ℤ
  let α₀ := (TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨0, by decide⟩
  let α₁ := (TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨1, by decide⟩
  obtain ⟨hp01, hp10⟩ := b2_pairing_simple
  have hp00 : P.pairingIn ℤ α₀ α₀ = 2 := P.pairingIn_same ℤ α₀
  have hp11 : P.pairingIn ℤ α₁ α₁ = 2 := P.pairingIn_same ℤ α₁
  have hne : α₀ ≠ α₁ := b2_simpleIndex_ne
  let θ_cand := P.reflectionPerm α₀ α₁
  have hθ_root : P.root θ_cand = P.root α₀ + P.root α₁ := by
    rw [P.root_reflectionPerm, P.reflection_apply_root, ← P.algebraMap_pairingIn ℤ, hp10]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_neg, Int.cast_one, neg_smul, one_smul,
      sub_neg_eq_add]
    abel
  have hθ_short : P.IsShortRoot B₀ θ_cand := by
    rw [P.isShortRoot_def]
    intro j
    change B₀.rootLength (P.reflectionPerm α₀ α₁) ≤ B₀.rootLength j
    rw [P.rootLength_reflectionPerm]
    exact (P.isShortRoot_def B₀ α₁).mp b2_isShortRoot_simpleOne j
  have hθ_dom : ∀ k ∈ b.support, 0 ≤ P.pairingIn ℤ θ_cand k := fun k hk ↦ by
    rw [P.pairingIn_eq_sum_of_root_eq_sum (s := {α₀, α₁}) (f := fun _ ↦ (1 : ℤ))
      (by rw [Finset.sum_pair hne, one_zsmul, one_zsmul]; exact hθ_root)]
    rw [Finset.sum_pair hne, one_mul, one_mul]
    have hk' : k ∈ ({α₀, α₁} : Set _) := b2_support_eq ▸ hk
    rcases hk' with rfl | rfl
    · rw [hp00, hp10]; norm_num
    · rw [hp01, hp11]; norm_num
  exact b.eq_highestShortRoot_of_isShortRoot_of_forall_pairingIn_nonneg B₀ hθ_short hθ_dom

private lemma b2_highestRoot_eq_reflectionPerm :
    ((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).reflectionPerm
        ((TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨1, by decide⟩)
        ((TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨0, by decide⟩) =
      ((TauCeti.DynkinType.B 2).rationalBase valid_B2).highestRoot := by
  let P := (TauCeti.DynkinType.B 2).rationalRootSystem valid_B2
  let b := (TauCeti.DynkinType.B 2).rationalBase valid_B2
  let B₀ := P.posRootForm ℤ
  let α₀ := (TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨0, by decide⟩
  let α₁ := (TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨1, by decide⟩
  obtain ⟨hp01, hp10⟩ := b2_pairing_simple
  have hp00 : P.pairingIn ℤ α₀ α₀ = 2 := P.pairingIn_same ℤ α₀
  have hp11 : P.pairingIn ℤ α₁ α₁ = 2 := P.pairingIn_same ℤ α₁
  have hne : α₀ ≠ α₁ := b2_simpleIndex_ne
  let Θ_cand := P.reflectionPerm α₁ α₀
  have hΘ_root : P.root Θ_cand = P.root α₀ + (2 : ℚ) • P.root α₁ := by
    rw [P.root_reflectionPerm, P.reflection_apply_root, ← P.algebraMap_pairingIn ℤ, hp01]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_neg, Int.cast_ofNat, neg_smul,
      sub_neg_eq_add]
  have hΘ_long : P.IsLongRoot B₀ Θ_cand := by
    rw [P.isLongRoot_def]
    intro j
    change B₀.rootLength j ≤ B₀.rootLength (P.reflectionPerm α₁ α₀)
    rw [P.rootLength_reflectionPerm]
    exact (P.isLongRoot_def B₀ α₀).mp isLongRoot_simpleZero_B2 j
  have hΘ_dom : ∀ k ∈ b.support, 0 ≤ P.pairingIn ℤ Θ_cand k := fun k hk ↦ by
    rw [P.pairingIn_eq_sum_of_root_eq_sum (s := {α₀, α₁})
      (f := fun u ↦ if u = α₀ then 1 else 2) (by
        rw [Finset.sum_pair hne]
        simp only [↓reduceIte, hne.symm, one_zsmul, two_zsmul, ← two_smul ℚ]
        exact hΘ_root)]
    rw [Finset.sum_pair hne]
    simp only [↓reduceIte, hne.symm]
    have hk' : k ∈ ({α₀, α₁} : Set _) := b2_support_eq ▸ hk
    rcases hk' with rfl | rfl
    · rw [one_mul, hp00, hp10]; norm_num
    · rw [one_mul, hp01, hp11]; norm_num
  exact b.eq_of_forall_pairingIn_nonneg_of_rootLength_eq B₀ hΘ_dom
    (fun k hk ↦ b.pairingIn_highestRoot_nonneg hk)
    (le_antisymm
      ((P.isLongRoot_def B₀ b.highestRoot).mp (b.isLongRoot_highestRoot B₀) Θ_cand)
      ((P.isLongRoot_def B₀ Θ_cand).mp hΘ_long b.highestRoot))

/-- In the rational `B₂` root system (`α₀` long, `α₁` short), the highest short root equals
`α₀ + α₁`. -/
theorem root_highestShortRoot_B2 :
    ((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).root
        (((TauCeti.DynkinType.B 2).rationalBase valid_B2).highestShortRoot
          (((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).posRootForm ℤ)) =
      ((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).root
        ((TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨0, by decide⟩) +
      ((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).root
        ((TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨1, by decide⟩) := by
  let P := (TauCeti.DynkinType.B 2).rationalRootSystem valid_B2
  rw [← b2_highestShortRoot_eq_reflectionPerm, P.root_reflectionPerm, P.reflection_apply_root,
    ← P.algebraMap_pairingIn ℤ, b2_pairing_simple.2]
  simp only [algebraMap_int_eq, eq_intCast, Int.cast_neg, Int.cast_one, neg_smul, one_smul,
    sub_neg_eq_add]
  abel

/-- In the rational `B₂` root system (`α₀` long, `α₁` short), the highest root equals
`α₀ + 2 α₁`. -/
theorem root_highestRoot_B2 :
    ((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).root
        ((TauCeti.DynkinType.B 2).rationalBase valid_B2).highestRoot =
      ((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).root
        ((TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨0, by decide⟩) +
      (2 : ℚ) • ((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).root
        ((TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨1, by decide⟩) := by
  let P := (TauCeti.DynkinType.B 2).rationalRootSystem valid_B2
  rw [← b2_highestRoot_eq_reflectionPerm, P.root_reflectionPerm, P.reflection_apply_root,
    ← P.algebraMap_pairingIn ℤ, b2_pairing_simple.1]
  simp only [algebraMap_int_eq, eq_intCast, Int.cast_neg, Int.cast_ofNat, neg_smul,
    sub_neg_eq_add]
  rfl

/-- In the rational `B₂` root system, the highest root `Θ` and the long simple root `α₀` are
strongly orthogonal. -/
theorem areStronglyOrthogonal_highestRoot_simpleZero_B2 :
    ((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).AreStronglyOrthogonal
      ((TauCeti.DynkinType.B 2).rationalBase valid_B2).highestRoot
      ((TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨0, by decide⟩) := by
  let P := (TauCeti.DynkinType.B 2).rationalRootSystem valid_B2
  let b := (TauCeti.DynkinType.B 2).rationalBase valid_B2
  let α₀ := (TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨0, by decide⟩
  let α₁ := (TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨1, by decide⟩
  have hθ := root_highestShortRoot_B2
  have hΘ := root_highestRoot_B2
  rw [P.areStronglyOrthogonal_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    refine P.two_smul_root_notMem_range (b.highestShortRoot (P.posRootForm ℤ)) ⟨m, ?_⟩
    rw [hm, hΘ, hθ]; module
  · rintro ⟨m, hm⟩
    refine P.two_smul_root_notMem_range α₁ ⟨m, ?_⟩
    rw [hm, hΘ]; module
  · intro h
    have h2 : (2 : ℚ) • P.root α₁ = 0 := by
      calc (2 : ℚ) • P.root α₁ = P.root α₀ + (2 : ℚ) • P.root α₁ - P.root α₀ :=
          (add_sub_cancel_left _ _).symm
        _ = P.root b.highestRoot - P.root α₀ := by rw [hΘ]
        _ = 0 := by rw [h, sub_self]
    exact P.ne_zero α₁ (smul_eq_zero.mp h2 |>.resolve_left two_ne_zero)
  · intro h
    have h' : P.root α₀ + P.root α₁ = 0 := by
      have h2 : (2 : ℚ) • (P.root α₀ + P.root α₁) = 0 := by
        calc (2 : ℚ) • (P.root α₀ + P.root α₁) =
            (P.root α₀ + (2 : ℚ) • P.root α₁) + P.root α₀ := by module
          _ = P.root b.highestRoot + P.root α₀ := by rw [hΘ]
          _ = 0 := by rw [h, neg_add_cancel]
      exact smul_eq_zero.mp h2 |>.resolve_left two_ne_zero
    have hlin : ∑ u : b.support, (1 : ℚ) • P.root u.1 = 0 := by
      rw [Finset.sum_coe_sort b.support (fun u ↦ (1 : ℚ) • P.root u),
        b2_support_finset_eq, Finset.sum_pair b2_simpleIndex_ne, one_smul, one_smul]
      exact h'
    exact one_ne_zero (Fintype.linearIndependent_iff.mp b.linearIndepOn_root _ hlin
      ⟨α₀, TauCeti.DynkinType.simpleIndex_mem_support _⟩)

/-- In the rational `B₂` root system (`α₀` long, `α₁` short), the highest short root satisfies
`2 θ = Θ + α₀`. -/
theorem two_smul_root_highestShortRoot_B2 :
    (2 : ℚ) • ((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).root
        (((TauCeti.DynkinType.B 2).rationalBase valid_B2).highestShortRoot
          (((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).posRootForm ℤ)) =
      ((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).root
        ((TauCeti.DynkinType.B 2).rationalBase valid_B2).highestRoot +
      ((TauCeti.DynkinType.B 2).rationalRootSystem valid_B2).root
        ((TauCeti.DynkinType.B 2).simpleIndex valid_B2 ⟨0, by decide⟩) := by
  rw [root_highestShortRoot_B2, root_highestRoot_B2]
  module

/-- Validity of the Dynkin type `A₁`. -/
lemma valid_A1 : (TauCeti.DynkinType.A 1).Valid := by decide

private lemma a1_support_eq :
    ((TauCeti.DynkinType.A 1).rationalBase valid_A1).support =
      {(TauCeti.DynkinType.A 1).simpleIndex valid_A1 ⟨0, by decide⟩} := by
  ext k
  simp only [Finset.mem_singleton]
  constructor
  · intro hk
    obtain ⟨j, hj⟩ :=
      (TauCeti.DynkinType.simpleSupportEquiv (TauCeti.DynkinType.A 1) valid_A1).surjective
        ⟨k, hk⟩
    have hrank : (TauCeti.DynkinType.A 1).rank = 1 := by decide
    have hj0 : j = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hj0
    have hval := congrArg Subtype.val hj
    rw [TauCeti.DynkinType.coe_simpleSupportEquiv] at hval
    exact hval.symm
  · rintro rfl; exact TauCeti.DynkinType.simpleIndex_mem_support _

private lemma a1Prod_support_eq :
    (((TauCeti.DynkinType.A 1).rationalBase valid_A1).prod
      ((TauCeti.DynkinType.A 1).rationalBase valid_A1)).support =
      {.inl ((TauCeti.DynkinType.A 1).simpleIndex valid_A1 ⟨0, by decide⟩),
       .inr ((TauCeti.DynkinType.A 1).simpleIndex valid_A1 ⟨0, by decide⟩)} := by
  rw [RootPairing.Base.support_prod, a1_support_eq]
  ext k
  rcases k with k₁ | k₂ <;>
    simp only [Finset.mem_disjSum, Finset.mem_insert, Finset.mem_singleton,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, exists_eq_left, and_false, exists_false,
      or_false, false_or, eq_comm]

private lemma a1Prod_isDominantIntegral_of_or
    (j : Fin (TauCeti.DynkinType.A 1).numRoots ⊕ Fin (TauCeti.DynkinType.A 1).numRoots)
    (hj : j = .inl ((TauCeti.DynkinType.A 1).simpleIndex valid_A1 ⟨0, by decide⟩) ∨
      j = .inr ((TauCeti.DynkinType.A 1).simpleIndex valid_A1 ⟨0, by decide⟩)) :
    (((TauCeti.DynkinType.A 1).rationalBase valid_A1).prod
      ((TauCeti.DynkinType.A 1).rationalBase valid_A1)).flip.IsDominantIntegral
      ((((TauCeti.DynkinType.A 1).rationalRootSystem valid_A1).prod
        ((TauCeti.DynkinType.A 1).rationalRootSystem valid_A1)).coroot j) := by
  let P₁ := (TauCeti.DynkinType.A 1).rationalRootSystem valid_A1
  let P := P₁.prod P₁
  let b₁ := (TauCeti.DynkinType.A 1).rationalBase valid_A1
  let b := b₁.prod b₁
  let α₀ := (TauCeti.DynkinType.A 1).simpleIndex valid_A1 ⟨0, by decide⟩
  rw [b.flip.isDominantIntegral_iff]
  intro k hk
  rw [b.flip_support, a1Prod_support_eq] at hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
  · refine ⟨2, ?_⟩
    change P.toLinearMap (P.root (.inl α₀)) (P.coroot (.inl α₀)) = ((2 : ℤ) : ℚ)
    rw [P.root_coroot_eq_pairing, P.pairing_same]; norm_num
  · refine ⟨0, ?_⟩
    change P.toLinearMap (P.root (.inr α₀)) (P.coroot (.inl α₀)) = ((0 : ℤ) : ℚ)
    rw [Int.cast_zero, P.root_coroot_eq_pairing, RootPairing.prod_pairing_inr_inl]
  · refine ⟨0, ?_⟩
    change P.toLinearMap (P.root (.inl α₀)) (P.coroot (.inr α₀)) = ((0 : ℤ) : ℚ)
    rw [Int.cast_zero, P.root_coroot_eq_pairing, RootPairing.prod_pairing_inl_inr]
  · refine ⟨2, ?_⟩
    change P.toLinearMap (P.root (.inr α₀)) (P.coroot (.inr α₀)) = ((2 : ℤ) : ℚ)
    rw [P.root_coroot_eq_pairing, P.pairing_same]; norm_num

/-- In `A₁ ⊕ A₁`, the first simple coroot `p₁ = (α₀)^∨ ⊕ 0` is dominant integral. -/
theorem isDominantIntegral_coroot_inl_a1Prod :
    (((TauCeti.DynkinType.A 1).rationalBase valid_A1).prod
      ((TauCeti.DynkinType.A 1).rationalBase valid_A1)).flip.IsDominantIntegral
      ((((TauCeti.DynkinType.A 1).rationalRootSystem valid_A1).prod
        ((TauCeti.DynkinType.A 1).rationalRootSystem valid_A1)).coroot
          (.inl ((TauCeti.DynkinType.A 1).simpleIndex valid_A1 ⟨0, by decide⟩))) :=
  a1Prod_isDominantIntegral_of_or _ (Or.inl rfl)

/-- In `A₁ ⊕ A₁`, the second simple coroot `p₂ = 0 ⊕ (α₀)^∨` is dominant integral. -/
theorem isDominantIntegral_coroot_inr_a1Prod :
    (((TauCeti.DynkinType.A 1).rationalBase valid_A1).prod
      ((TauCeti.DynkinType.A 1).rationalBase valid_A1)).flip.IsDominantIntegral
      ((((TauCeti.DynkinType.A 1).rationalRootSystem valid_A1).prod
        ((TauCeti.DynkinType.A 1).rationalRootSystem valid_A1)).coroot
          (.inr ((TauCeti.DynkinType.A 1).simpleIndex valid_A1 ⟨0, by decide⟩))) :=
  a1Prod_isDominantIntegral_of_or _ (Or.inr rfl)

private lemma a1Prod_pairing_nonneg_of_mem_posRootCone
    {x : (Fin (TauCeti.DynkinType.A 1).rank → ℚ) × (Fin (TauCeti.DynkinType.A 1).rank → ℚ)}
    (hx : x ∈ TauCeti.posRootCone
      (((TauCeti.DynkinType.A 1).rationalRootSystem valid_A1).prod
        ((TauCeti.DynkinType.A 1).rationalRootSystem valid_A1)).flip
      (((TauCeti.DynkinType.A 1).rationalBase valid_A1).prod
        ((TauCeti.DynkinType.A 1).rationalBase valid_A1)).flip)
    (j : Fin (TauCeti.DynkinType.A 1).numRoots ⊕ Fin (TauCeti.DynkinType.A 1).numRoots)
    (hj : j = .inl ((TauCeti.DynkinType.A 1).simpleIndex valid_A1 ⟨0, by decide⟩) ∨
      j = .inr ((TauCeti.DynkinType.A 1).simpleIndex valid_A1 ⟨0, by decide⟩)) :
    0 ≤ (((TauCeti.DynkinType.A 1).rationalRootSystem valid_A1).prod
      ((TauCeti.DynkinType.A 1).rationalRootSystem valid_A1)).toLinearMap
      ((((TauCeti.DynkinType.A 1).rationalRootSystem valid_A1).prod
        ((TauCeti.DynkinType.A 1).rationalRootSystem valid_A1)).root j) x := by
  let P₁ := (TauCeti.DynkinType.A 1).rationalRootSystem valid_A1
  let P := P₁.prod P₁
  let b₁ := (TauCeti.DynkinType.A 1).rationalBase valid_A1
  let b := b₁.prod b₁
  let α₀ := (TauCeti.DynkinType.A 1).simpleIndex valid_A1 ⟨0, by decide⟩
  obtain ⟨c, hc⟩ := (TauCeti.mem_posRootCone P.flip b.flip).mp hx
  rw [hc, map_sum]
  refine Finset.sum_nonneg fun i hi ↦ ?_
  rw [map_nsmul, nsmul_eq_mul]
  refine mul_nonneg (Nat.cast_nonneg _) ?_
  rw [b.flip_support, a1Prod_support_eq] at hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hj with rfl | rfl <;> rcases hi with rfl | rfl
  · change 0 ≤ P.toLinearMap (P.root (.inl α₀)) (P.coroot (.inl α₀))
    rw [P.root_coroot_eq_pairing, P.pairing_same]; norm_num
  · change 0 ≤ P.toLinearMap (P.root (.inl α₀)) (P.coroot (.inr α₀))
    rw [P.root_coroot_eq_pairing, RootPairing.prod_pairing_inl_inr]
  · change 0 ≤ P.toLinearMap (P.root (.inr α₀)) (P.coroot (.inl α₀))
    rw [P.root_coroot_eq_pairing, RootPairing.prod_pairing_inr_inl]
  · change 0 ≤ P.toLinearMap (P.root (.inr α₀)) (P.coroot (.inr α₀))
    rw [P.root_coroot_eq_pairing, P.pairing_same]; norm_num

/-- In `A₁ ⊕ A₁`, the difference `p₁ - p₂` of the two simple coroots does not lie in the
positive coroot cone. -/
theorem coroot_inl_sub_inr_notMem_posRootCone_a1Prod :
    (((TauCeti.DynkinType.A 1).rationalRootSystem valid_A1).prod
        ((TauCeti.DynkinType.A 1).rationalRootSystem valid_A1)).coroot
        (.inl ((TauCeti.DynkinType.A 1).simpleIndex valid_A1 ⟨0, by decide⟩)) -
      (((TauCeti.DynkinType.A 1).rationalRootSystem valid_A1).prod
        ((TauCeti.DynkinType.A 1).rationalRootSystem valid_A1)).coroot
        (.inr ((TauCeti.DynkinType.A 1).simpleIndex valid_A1 ⟨0, by decide⟩)) ∉
      TauCeti.posRootCone
        (((TauCeti.DynkinType.A 1).rationalRootSystem valid_A1).prod
          ((TauCeti.DynkinType.A 1).rationalRootSystem valid_A1)).flip
        (((TauCeti.DynkinType.A 1).rationalBase valid_A1).prod
          ((TauCeti.DynkinType.A 1).rationalBase valid_A1)).flip := by
  let P₁ := (TauCeti.DynkinType.A 1).rationalRootSystem valid_A1
  let P := P₁.prod P₁
  let α₀ := (TauCeti.DynkinType.A 1).simpleIndex valid_A1 ⟨0, by decide⟩
  intro hmem
  have hnonneg := a1Prod_pairing_nonneg_of_mem_posRootCone hmem (.inr α₀) (Or.inr rfl)
  rw [map_sub, P.root_coroot_eq_pairing, P.root_coroot_eq_pairing,
    RootPairing.prod_pairing_inr_inl, P.pairing_same] at hnonneg
  norm_num at hnonneg

/-- In `A₁ ⊕ A₁`, the difference `p₂ - p₁` of the two simple coroots does not lie in the
positive coroot cone. -/
theorem coroot_inr_sub_inl_notMem_posRootCone_a1Prod :
    (((TauCeti.DynkinType.A 1).rationalRootSystem valid_A1).prod
        ((TauCeti.DynkinType.A 1).rationalRootSystem valid_A1)).coroot
        (.inr ((TauCeti.DynkinType.A 1).simpleIndex valid_A1 ⟨0, by decide⟩)) -
      (((TauCeti.DynkinType.A 1).rationalRootSystem valid_A1).prod
        ((TauCeti.DynkinType.A 1).rationalRootSystem valid_A1)).coroot
        (.inl ((TauCeti.DynkinType.A 1).simpleIndex valid_A1 ⟨0, by decide⟩)) ∉
      TauCeti.posRootCone
        (((TauCeti.DynkinType.A 1).rationalRootSystem valid_A1).prod
          ((TauCeti.DynkinType.A 1).rationalRootSystem valid_A1)).flip
        (((TauCeti.DynkinType.A 1).rationalBase valid_A1).prod
          ((TauCeti.DynkinType.A 1).rationalBase valid_A1)).flip := by
  let P₁ := (TauCeti.DynkinType.A 1).rationalRootSystem valid_A1
  let P := P₁.prod P₁
  let α₀ := (TauCeti.DynkinType.A 1).simpleIndex valid_A1 ⟨0, by decide⟩
  intro hmem
  have hnonneg := a1Prod_pairing_nonneg_of_mem_posRootCone hmem (.inl α₀) (Or.inl rfl)
  rw [map_sub, P.root_coroot_eq_pairing, P.root_coroot_eq_pairing,
    RootPairing.prod_pairing_inl_inr, P.pairing_same] at hnonneg
  norm_num at hnonneg

end TypeBAndProdExamples

end RootSystem

end PaperLib
