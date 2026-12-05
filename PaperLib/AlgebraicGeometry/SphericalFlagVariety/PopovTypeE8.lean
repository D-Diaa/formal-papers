/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovShellEval
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovTable

import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

/-!
# Type $E_8$ Maximal-Parabolic Generic Multi-Transitivity Classification

This module completely classifies generic $n$-transitivity of a Chevalley group of type $E_8$ on
maximal-parabolic flag varieties $E_8 / P_i$ ($i \in \{1, \dots, 8\}$) over an algebraically
closed field $K$ of characteristic zero:
`IsGenericallyTransitiveOnFlag D K ({i}ᶜ) n ↔`
`n ≤ 2 ∨ DynkinType.E8.InPopovMaximalParabolicTable n (i.1 + 1)`.

Using the shell Lie algebra realization `shellLieEquivOfCartan` for `CartanMatrix.E 8`:
- Nodes `1..6` (Bourbaki `2..7`) each carry at least `83` negative roots, giving
  `3 * 83 = 249 > 248 = dim E_8` via `dim_bound_of_isGenericallyTransitiveOnFlag`.
- Node `7` (Bourbaki `8`) induces a $5$-grading with $\dim \mathfrak{g}_2 = 1$ (highest root
  $\theta$), obstructed at $n = 3$ via
  `not_isGenericallyTransitiveOnFlag_three_of_fiveGrading_injective`.
- Node `0` (Bourbaki `1`) induces a $5$-grading with $\dim \mathfrak{g}_2 = 14$, classified by
  `e8_quad_sos_a0_two` and obstructed at $n = 3$ via triangular certificates for
  `ad(W₁)^4` and `ad(Y₂)^2`.

## Main declarations

- `TauCeti.PopovProof.popov_typeE8_iff`: complete classification of generic $n$-transitivity on
  maximal-parabolic flag varieties $E_8 / P_{\{i\}^c}$.
-/

public section

namespace TauCeti.PopovProof

universe u

open TauCeti TauCeti.DynkinType
open PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic
open PaperLib.AlgebraicGeometry.SphericalFlagVariety
open scoped TensorProduct _root_.Matrix

section TypeE8

/-! ### Section 1: `E_8` Shell Setup and Diagram Symmetry -/

private abbrev e8I0 : Fin DynkinType.E8.rank := ⟨0, by decide⟩

private abbrev e8I1 : Fin DynkinType.E8.rank := ⟨1, by decide⟩

private abbrev e8I2 : Fin DynkinType.E8.rank := ⟨2, by decide⟩

private abbrev e8I3 : Fin DynkinType.E8.rank := ⟨3, by decide⟩

private abbrev e8I4 : Fin DynkinType.E8.rank := ⟨4, by decide⟩

private abbrev e8I5 : Fin DynkinType.E8.rank := ⟨5, by decide⟩

private abbrev e8I6 : Fin DynkinType.E8.rank := ⟨6, by decide⟩

private abbrev e8I7 : Fin DynkinType.E8.rank := ⟨7, by decide⟩

private theorem e8_hCM : DynkinType.E8.cartanMatrixᵀ = CartanMatrix.E 8 := by
  rw [DynkinType.cartanMatrix_E8]; exact CartanMatrix.E_isSymm 8

private noncomputable abbrev e8Phi (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ht : DynkinType.E8.Valid) :
    (K ⊗[ℚ] DynkinType.E8.lieAlgebra ht) ≃ₗ⁅K⁆
      (K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra (CartanMatrix.E 8)) :=
  shellLieEquivOfCartan (t := .E8) (ht := ht) K (CartanMatrix.E 8)
    (hB := instFactPosDefE8) (hev := instFactEvenDiagE 8)
    (CartanMatrix.E_diag 8) (CartanMatrix.E_off_diag_nonpos 8) e8_hCM

private theorem mulVec_comp_eq_of_submatrix_E8 {σ : Equiv.Perm (Fin 8)}
    (hσ : (CartanMatrix.E 8).submatrix σ σ = CartanMatrix.E 8)
    {v : Fin 8 → ℤ} (hv : v ∘ σ = v) :
    (CartanMatrix.E 8 *ᵥ v) ∘ σ = CartanMatrix.E 8 *ᵥ v := by
  conv_rhs => rw [← hσ, ← hv]
  rw [_root_.Matrix.submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm,
    Function.comp_id]

private theorem diagramSymmetry_E8_eq_bot : DynkinType.E8.diagramSymmetry = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro σ hσ
  have hsub : (CartanMatrix.E 8).submatrix σ σ = CartanMatrix.E 8 := by
    have h := DynkinType.mem_diagramSymmetry_iff_submatrix.mp hσ
    rwa [DynkinType.cartanMatrix_E8] at h
  have hfix := mulVec_comp_eq_of_submatrix_E8 hsub
    (mulVec_comp_eq_of_submatrix_E8 hsub
      (mulVec_comp_eq_of_submatrix_E8 hsub
        (mulVec_comp_eq_of_submatrix_E8 hsub (v := fun _ ↦ 1) rfl)))
  have hinj : Function.Injective (CartanMatrix.E 8 *ᵥ (CartanMatrix.E 8 *ᵥ
      (CartanMatrix.E 8 *ᵥ (CartanMatrix.E 8 *ᵥ fun _ ↦ (1 : ℤ))))) := by decide
  ext i
  exact congrArg Fin.val (hinj (congrFun hfix i))

private theorem e8_hself (ht : DynkinType.E8.Valid) (j : Fin DynkinType.E8.rank)
    (γ : Fin DynkinType.E8.numRoots) :
    rootCoord .E8 ht (longestRootPerm .E8 ht γ) j = -rootCoord .E8 ht γ j :=
  rootCoord_longestRootPerm_self_of_forall_diagramSymmetry .E8 ht (i := j)
    (fun σ hσ ↦ by rw [diagramSymmetry_E8_eq_bot, Subgroup.mem_bot] at hσ; rw [hσ]; rfl) γ

private theorem e8_ad_pow_apply (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ht : DynkinType.E8.Valid) (W : K ⊗[ℚ] DynkinType.E8.lieAlgebra ht) (r : ℕ)
    (z : K ⊗[ℚ] DynkinType.E8.lieAlgebra ht) :
    e8Phi K ht ((LieAlgebra.ad K _ W ^ r) z) =
      (LieAlgebra.ad K _ (e8Phi K ht W) ^ r) (e8Phi K ht z) := by
  induction r generalizing z with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    change e8Phi K ht ⁅W, (LieAlgebra.ad K _ W ^ r) z⁆ = _
    rw [LieEquiv.map_lie, ih]; rfl

private theorem e8_ad_pow_four_apply (K : Type u) [Field K] {L : Type*} [LieRing L]
    [LieAlgebra K L] (W y : L) :
    (LieAlgebra.ad K L W ^ 4) y = ⁅W, ⁅W, ⁅W, ⁅W, y⁆⁆⁆⁆ := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ', mul_apply_eq_comp,
    show (3 : ℕ) = 2 + 1 from rfl, pow_succ', mul_apply_eq_comp,
    show (2 : ℕ) = 1 + 1 from rfl, pow_succ', mul_apply_eq_comp, pow_one]; rfl

private theorem e8_ad_pow_two_apply (K : Type u) [Field K] {L : Type*} [LieRing L]
    [LieAlgebra K L] (W y : L) :
    (LieAlgebra.ad K L W ^ 2) y = ⁅W, ⁅W, y⁆⁆ := by
  rw [sq, mul_apply_eq_comp]; rfl

private def e8SumSpec : List (List ℤ) → ShellSpec
  | [] => cartanSpec (vecZero 8)
  | r :: rest => addSpec 8 (rootSpec 8 r) (e8SumSpec rest)

private theorem e8SumSpec_valid {rs : List (List ℤ)} (hrs : rs.all (eIsRoot 8) = true) :
    (e8SumSpec rs).Valid 8 = true := by
  induction rs with
  | nil => exact cartanSpec_valid (vecZero_length 8)
  | cons r rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hrs
    exact addSpec_valid (rootSpec_valid hrs.1) (ih hrs.2)

private theorem e8_shellRoot_mem_grade (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ht : DynkinType.E8.Valid) (j : Fin DynkinType.E8.rank) (m : ℤ)
    (a : (CartanMatrix.E 8).normTwoShell) (ha : a.1 j = m) :
    (e8Phi K ht).symm (shellRoot (CartanMatrix.E 8) K a) ∈ gradeSubmodule .E8 ht j m K := by
  rw [shell_mem_gradeSubmodule_iff K (ht := ht) (CartanMatrix.E 8) (hB := instFactPosDefE8)
    (hev := instFactEvenDiagE 8) (CartanMatrix.E_diag 8) (CartanMatrix.E_off_diag_nonpos 8)
    e8_hCM j m]
  have happ : shellLieEquivOfCartan (t := .E8) (ht := ht) K (CartanMatrix.E 8)
      (hB := instFactPosDefE8) (hev := instFactEvenDiagE 8) (CartanMatrix.E_diag 8)
      (CartanMatrix.E_off_diag_nonpos 8) e8_hCM
      ((e8Phi K ht).symm (shellRoot (CartanMatrix.E 8) K a)) =
      shellRoot (CartanMatrix.E 8) K a := LieEquiv.apply_symm_apply (e8Phi K ht) _
  rw [happ]
  refine ⟨fun _ q ↦ shellBasis_repr_shellRoot_inl (CartanMatrix.E 8) K a q, fun c hc ↦ ?_⟩
  have hne : a ≠ c := fun heq ↦ hc (heq ▸ ha)
  exact (shellBasis_repr_shellRoot_inr (CartanMatrix.E 8) K a c).trans (by simp [hne])

private theorem e8SumSpec_mem_grade (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ht : DynkinType.E8.Valid) (j : Fin DynkinType.E8.rank) (m : ℤ) {rs : List (List ℤ)}
    (hrs : rs.all (fun r ↦ eIsRoot 8 r && decide (r.getD j.1 0 = m)) = true) :
    (e8Phi K ht).symm (evalShellK K (CartanMatrix.E 8) (e8SumSpec rs)) ∈
      gradeSubmodule .E8 ht j m K := by
  induction rs with
  | nil =>
    simp only [e8SumSpec, evalShellK_cartanSpec, vecOfList_vecZero, shellCartan_def, map_zero,
      TensorProduct.tmul_zero]
    exact (gradeSubmodule .E8 ht j m K).zero_mem
  | cons r rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hrs
    simp only [e8SumSpec, evalShellK_addSpec, evalShellK_rootSpec K hrs.1.1, map_add]
    exact (gradeSubmodule .E8 ht j m K).add_mem
      (e8_shellRoot_mem_grade K ht j m _ hrs.1.2) (ih hrs.2)

/-! ### Section 2: Nodes `1..6` (`dim_bound`: `3 * 83 = 249 > 248`) -/

private def e8r (x0 x1 x2 x3 x4 x5 x6 x7 : ℤ) : List ℤ :=
  [x0, x1, x2, x3, x4, x5, x6, x7]

private def e8Neg1a : List (List ℤ) :=
  [ e8r (-2) (-3) (-4) (-6) (-5) (-4) (-3) (-2),
    e8r (-2) (-3) (-4) (-6) (-5) (-4) (-3) (-1),
    e8r (-2) (-3) (-4) (-6) (-5) (-4) (-2) (-1),
    e8r (-2) (-3) (-4) (-6) (-5) (-3) (-2) (-1),
    e8r (-2) (-3) (-4) (-6) (-4) (-3) (-2) (-1),
    e8r (-2) (-3) (-4) (-5) (-4) (-3) (-2) (-1),
    e8r (-2) (-3) (-3) (-5) (-4) (-3) (-2) (-1),
    e8r (-2) (-2) (-4) (-5) (-4) (-3) (-2) (-1),
    e8r (-2) (-2) (-3) (-5) (-4) (-3) (-2) (-1),
    e8r (-2) (-2) (-3) (-4) (-4) (-3) (-2) (-1),
    e8r (-2) (-2) (-3) (-4) (-3) (-3) (-2) (-1),
    e8r (-2) (-2) (-3) (-4) (-3) (-2) (-2) (-1),
    e8r (-2) (-2) (-3) (-4) (-3) (-2) (-1) (-1),
    e8r (-2) (-2) (-3) (-4) (-3) (-2) (-1) 0,
    e8r (-1) (-3) (-3) (-5) (-4) (-3) (-2) (-1),
    e8r (-1) (-2) (-3) (-5) (-4) (-3) (-2) (-1),
    e8r (-1) (-2) (-3) (-4) (-4) (-3) (-2) (-1),
    e8r (-1) (-2) (-3) (-4) (-3) (-3) (-2) (-1),
    e8r (-1) (-2) (-3) (-4) (-3) (-2) (-2) (-1),
    e8r (-1) (-2) (-3) (-4) (-3) (-2) (-1) (-1),
    e8r (-1) (-2) (-3) (-4) (-3) (-2) (-1) 0,
    e8r (-1) (-2) (-2) (-4) (-4) (-3) (-2) (-1),
    e8r (-1) (-2) (-2) (-4) (-3) (-3) (-2) (-1),
    e8r (-1) (-2) (-2) (-4) (-3) (-2) (-2) (-1),
    e8r (-1) (-2) (-2) (-4) (-3) (-2) (-1) (-1),
    e8r (-1) (-2) (-2) (-4) (-3) (-2) (-1) 0,
    e8r (-1) (-2) (-2) (-3) (-3) (-3) (-2) (-1),
    e8r (-1) (-2) (-2) (-3) (-3) (-2) (-2) (-1),
    e8r (-1) (-2) (-2) (-3) (-3) (-2) (-1) (-1),
    e8r (-1) (-2) (-2) (-3) (-3) (-2) (-1) 0,
    e8r (-1) (-2) (-2) (-3) (-2) (-2) (-2) (-1),
    e8r (-1) (-2) (-2) (-3) (-2) (-2) (-1) (-1),
    e8r (-1) (-2) (-2) (-3) (-2) (-2) (-1) 0,
    e8r (-1) (-2) (-2) (-3) (-2) (-1) (-1) (-1),
    e8r (-1) (-2) (-2) (-3) (-2) (-1) (-1) 0,
    e8r (-1) (-2) (-2) (-3) (-2) (-1) 0 0,
    e8r (-1) (-1) (-2) (-3) (-3) (-3) (-2) (-1),
    e8r (-1) (-1) (-2) (-3) (-3) (-2) (-2) (-1),
    e8r (-1) (-1) (-2) (-3) (-3) (-2) (-1) (-1),
    e8r (-1) (-1) (-2) (-3) (-3) (-2) (-1) 0,
    e8r (-1) (-1) (-2) (-3) (-2) (-2) (-2) (-1),
    e8r (-1) (-1) (-2) (-3) (-2) (-2) (-1) (-1) ]

private def e8Neg1b : List (List ℤ) :=
  [ e8r (-1) (-1) (-2) (-3) (-2) (-2) (-1) 0,
    e8r (-1) (-1) (-2) (-3) (-2) (-1) (-1) (-1),
    e8r (-1) (-1) (-2) (-3) (-2) (-1) (-1) 0,
    e8r (-1) (-1) (-2) (-3) (-2) (-1) 0 0,
    e8r (-1) (-1) (-2) (-2) (-2) (-2) (-2) (-1),
    e8r (-1) (-1) (-2) (-2) (-2) (-2) (-1) (-1),
    e8r (-1) (-1) (-2) (-2) (-2) (-2) (-1) 0,
    e8r (-1) (-1) (-2) (-2) (-2) (-1) (-1) (-1),
    e8r (-1) (-1) (-2) (-2) (-2) (-1) (-1) 0,
    e8r (-1) (-1) (-2) (-2) (-2) (-1) 0 0,
    e8r (-1) (-1) (-2) (-2) (-1) (-1) (-1) (-1),
    e8r (-1) (-1) (-2) (-2) (-1) (-1) (-1) 0,
    e8r (-1) (-1) (-2) (-2) (-1) (-1) 0 0,
    e8r (-1) (-1) (-2) (-2) (-1) 0 0 0,
    e8r (-1) (-1) (-1) (-2) (-2) (-2) (-2) (-1),
    e8r (-1) (-1) (-1) (-2) (-2) (-2) (-1) (-1),
    e8r (-1) (-1) (-1) (-2) (-2) (-2) (-1) 0,
    e8r (-1) (-1) (-1) (-2) (-2) (-1) (-1) (-1),
    e8r (-1) (-1) (-1) (-2) (-2) (-1) (-1) 0,
    e8r (-1) (-1) (-1) (-2) (-2) (-1) 0 0,
    e8r (-1) (-1) (-1) (-2) (-1) (-1) (-1) (-1),
    e8r (-1) (-1) (-1) (-2) (-1) (-1) (-1) 0,
    e8r (-1) (-1) (-1) (-2) (-1) (-1) 0 0,
    e8r (-1) (-1) (-1) (-2) (-1) 0 0 0,
    e8r (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1),
    e8r (-1) (-1) (-1) (-1) (-1) (-1) (-1) 0,
    e8r (-1) (-1) (-1) (-1) (-1) (-1) 0 0,
    e8r (-1) (-1) (-1) (-1) (-1) 0 0 0,
    e8r (-1) (-1) (-1) (-1) 0 0 0 0,
    e8r 0 (-1) (-1) (-2) (-2) (-2) (-2) (-1),
    e8r 0 (-1) (-1) (-2) (-2) (-2) (-1) (-1),
    e8r 0 (-1) (-1) (-2) (-2) (-2) (-1) 0,
    e8r 0 (-1) (-1) (-2) (-2) (-1) (-1) (-1),
    e8r 0 (-1) (-1) (-2) (-2) (-1) (-1) 0,
    e8r 0 (-1) (-1) (-2) (-2) (-1) 0 0,
    e8r 0 (-1) (-1) (-2) (-1) (-1) (-1) (-1),
    e8r 0 (-1) (-1) (-2) (-1) (-1) (-1) 0,
    e8r 0 (-1) (-1) (-2) (-1) (-1) 0 0,
    e8r 0 (-1) (-1) (-2) (-1) 0 0 0,
    e8r 0 (-1) (-1) (-1) (-1) (-1) (-1) (-1),
    e8r 0 (-1) (-1) (-1) (-1) (-1) (-1) 0 ]

private def e8Neg1 : List (List ℤ) := e8Neg1a ++ e8Neg1b

private def e8Neg2a : List (List ℤ) :=
  [ e8r (-2) (-3) (-4) (-6) (-5) (-4) (-3) (-2),
    e8r (-2) (-3) (-4) (-6) (-5) (-4) (-3) (-1),
    e8r (-2) (-3) (-4) (-6) (-5) (-4) (-2) (-1),
    e8r (-2) (-3) (-4) (-6) (-5) (-3) (-2) (-1),
    e8r (-2) (-3) (-4) (-6) (-4) (-3) (-2) (-1),
    e8r (-2) (-3) (-4) (-5) (-4) (-3) (-2) (-1),
    e8r (-2) (-3) (-3) (-5) (-4) (-3) (-2) (-1),
    e8r (-2) (-2) (-4) (-5) (-4) (-3) (-2) (-1),
    e8r (-2) (-2) (-3) (-5) (-4) (-3) (-2) (-1),
    e8r (-2) (-2) (-3) (-4) (-4) (-3) (-2) (-1),
    e8r (-2) (-2) (-3) (-4) (-3) (-3) (-2) (-1),
    e8r (-2) (-2) (-3) (-4) (-3) (-2) (-2) (-1),
    e8r (-2) (-2) (-3) (-4) (-3) (-2) (-1) (-1),
    e8r (-2) (-2) (-3) (-4) (-3) (-2) (-1) 0,
    e8r (-1) (-3) (-3) (-5) (-4) (-3) (-2) (-1),
    e8r (-1) (-2) (-3) (-5) (-4) (-3) (-2) (-1),
    e8r (-1) (-2) (-3) (-4) (-4) (-3) (-2) (-1),
    e8r (-1) (-2) (-3) (-4) (-3) (-3) (-2) (-1),
    e8r (-1) (-2) (-3) (-4) (-3) (-2) (-2) (-1),
    e8r (-1) (-2) (-3) (-4) (-3) (-2) (-1) (-1),
    e8r (-1) (-2) (-3) (-4) (-3) (-2) (-1) 0,
    e8r (-1) (-2) (-2) (-4) (-4) (-3) (-2) (-1),
    e8r (-1) (-2) (-2) (-4) (-3) (-3) (-2) (-1),
    e8r (-1) (-2) (-2) (-4) (-3) (-2) (-2) (-1),
    e8r (-1) (-2) (-2) (-4) (-3) (-2) (-1) (-1),
    e8r (-1) (-2) (-2) (-4) (-3) (-2) (-1) 0,
    e8r (-1) (-2) (-2) (-3) (-3) (-3) (-2) (-1),
    e8r (-1) (-2) (-2) (-3) (-3) (-2) (-2) (-1),
    e8r (-1) (-2) (-2) (-3) (-3) (-2) (-1) (-1),
    e8r (-1) (-2) (-2) (-3) (-3) (-2) (-1) 0,
    e8r (-1) (-2) (-2) (-3) (-2) (-2) (-2) (-1),
    e8r (-1) (-2) (-2) (-3) (-2) (-2) (-1) (-1),
    e8r (-1) (-2) (-2) (-3) (-2) (-2) (-1) 0,
    e8r (-1) (-2) (-2) (-3) (-2) (-1) (-1) (-1),
    e8r (-1) (-2) (-2) (-3) (-2) (-1) (-1) 0,
    e8r (-1) (-2) (-2) (-3) (-2) (-1) 0 0,
    e8r (-1) (-1) (-2) (-3) (-3) (-3) (-2) (-1),
    e8r (-1) (-1) (-2) (-3) (-3) (-2) (-2) (-1),
    e8r (-1) (-1) (-2) (-3) (-3) (-2) (-1) (-1),
    e8r (-1) (-1) (-2) (-3) (-3) (-2) (-1) 0,
    e8r (-1) (-1) (-2) (-3) (-2) (-2) (-2) (-1),
    e8r (-1) (-1) (-2) (-3) (-2) (-2) (-1) (-1) ]

private def e8Neg2b : List (List ℤ) :=
  [ e8r (-1) (-1) (-2) (-3) (-2) (-2) (-1) 0,
    e8r (-1) (-1) (-2) (-3) (-2) (-1) (-1) (-1),
    e8r (-1) (-1) (-2) (-3) (-2) (-1) (-1) 0,
    e8r (-1) (-1) (-2) (-3) (-2) (-1) 0 0,
    e8r (-1) (-1) (-2) (-2) (-2) (-2) (-2) (-1),
    e8r (-1) (-1) (-2) (-2) (-2) (-2) (-1) (-1),
    e8r (-1) (-1) (-2) (-2) (-2) (-2) (-1) 0,
    e8r (-1) (-1) (-2) (-2) (-2) (-1) (-1) (-1),
    e8r (-1) (-1) (-2) (-2) (-2) (-1) (-1) 0,
    e8r (-1) (-1) (-2) (-2) (-2) (-1) 0 0,
    e8r (-1) (-1) (-2) (-2) (-1) (-1) (-1) (-1),
    e8r (-1) (-1) (-2) (-2) (-1) (-1) (-1) 0,
    e8r (-1) (-1) (-2) (-2) (-1) (-1) 0 0,
    e8r (-1) (-1) (-2) (-2) (-1) 0 0 0,
    e8r (-1) (-1) (-1) (-2) (-2) (-2) (-2) (-1),
    e8r (-1) (-1) (-1) (-2) (-2) (-2) (-1) (-1),
    e8r (-1) (-1) (-1) (-2) (-2) (-2) (-1) 0,
    e8r (-1) (-1) (-1) (-2) (-2) (-1) (-1) (-1),
    e8r (-1) (-1) (-1) (-2) (-2) (-1) (-1) 0,
    e8r (-1) (-1) (-1) (-2) (-2) (-1) 0 0,
    e8r (-1) (-1) (-1) (-2) (-1) (-1) (-1) (-1),
    e8r (-1) (-1) (-1) (-2) (-1) (-1) (-1) 0,
    e8r (-1) (-1) (-1) (-2) (-1) (-1) 0 0,
    e8r (-1) (-1) (-1) (-2) (-1) 0 0 0,
    e8r (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1),
    e8r (-1) (-1) (-1) (-1) (-1) (-1) (-1) 0,
    e8r (-1) (-1) (-1) (-1) (-1) (-1) 0 0,
    e8r (-1) (-1) (-1) (-1) (-1) 0 0 0,
    e8r (-1) (-1) (-1) (-1) 0 0 0 0,
    e8r (-1) 0 (-1) (-1) (-1) (-1) (-1) (-1),
    e8r (-1) 0 (-1) (-1) (-1) (-1) (-1) 0,
    e8r (-1) 0 (-1) (-1) (-1) (-1) 0 0,
    e8r (-1) 0 (-1) (-1) (-1) 0 0 0,
    e8r (-1) 0 (-1) (-1) 0 0 0 0,
    e8r (-1) 0 (-1) 0 0 0 0 0,
    e8r 0 (-1) (-1) (-2) (-2) (-2) (-2) (-1),
    e8r 0 (-1) (-1) (-2) (-2) (-2) (-1) (-1),
    e8r 0 (-1) (-1) (-2) (-2) (-2) (-1) 0,
    e8r 0 (-1) (-1) (-2) (-2) (-1) (-1) (-1),
    e8r 0 (-1) (-1) (-2) (-2) (-1) (-1) 0,
    e8r 0 (-1) (-1) (-2) (-2) (-1) 0 0 ]

private def e8Neg2 : List (List ℤ) := e8Neg2a ++ e8Neg2b

private def e8Neg3a : List (List ℤ) :=
  [ e8r (-2) (-3) (-4) (-6) (-5) (-4) (-3) (-2),
    e8r (-2) (-3) (-4) (-6) (-5) (-4) (-3) (-1),
    e8r (-2) (-3) (-4) (-6) (-5) (-4) (-2) (-1),
    e8r (-2) (-3) (-4) (-6) (-5) (-3) (-2) (-1),
    e8r (-2) (-3) (-4) (-6) (-4) (-3) (-2) (-1),
    e8r (-2) (-3) (-4) (-5) (-4) (-3) (-2) (-1),
    e8r (-2) (-3) (-3) (-5) (-4) (-3) (-2) (-1),
    e8r (-2) (-2) (-4) (-5) (-4) (-3) (-2) (-1),
    e8r (-2) (-2) (-3) (-5) (-4) (-3) (-2) (-1),
    e8r (-2) (-2) (-3) (-4) (-4) (-3) (-2) (-1),
    e8r (-2) (-2) (-3) (-4) (-3) (-3) (-2) (-1),
    e8r (-2) (-2) (-3) (-4) (-3) (-2) (-2) (-1),
    e8r (-2) (-2) (-3) (-4) (-3) (-2) (-1) (-1),
    e8r (-2) (-2) (-3) (-4) (-3) (-2) (-1) 0,
    e8r (-1) (-3) (-3) (-5) (-4) (-3) (-2) (-1),
    e8r (-1) (-2) (-3) (-5) (-4) (-3) (-2) (-1),
    e8r (-1) (-2) (-3) (-4) (-4) (-3) (-2) (-1),
    e8r (-1) (-2) (-3) (-4) (-3) (-3) (-2) (-1),
    e8r (-1) (-2) (-3) (-4) (-3) (-2) (-2) (-1),
    e8r (-1) (-2) (-3) (-4) (-3) (-2) (-1) (-1),
    e8r (-1) (-2) (-3) (-4) (-3) (-2) (-1) 0,
    e8r (-1) (-2) (-2) (-4) (-4) (-3) (-2) (-1),
    e8r (-1) (-2) (-2) (-4) (-3) (-3) (-2) (-1),
    e8r (-1) (-2) (-2) (-4) (-3) (-2) (-2) (-1),
    e8r (-1) (-2) (-2) (-4) (-3) (-2) (-1) (-1),
    e8r (-1) (-2) (-2) (-4) (-3) (-2) (-1) 0,
    e8r (-1) (-2) (-2) (-3) (-3) (-3) (-2) (-1),
    e8r (-1) (-2) (-2) (-3) (-3) (-2) (-2) (-1),
    e8r (-1) (-2) (-2) (-3) (-3) (-2) (-1) (-1),
    e8r (-1) (-2) (-2) (-3) (-3) (-2) (-1) 0,
    e8r (-1) (-2) (-2) (-3) (-2) (-2) (-2) (-1),
    e8r (-1) (-2) (-2) (-3) (-2) (-2) (-1) (-1),
    e8r (-1) (-2) (-2) (-3) (-2) (-2) (-1) 0,
    e8r (-1) (-2) (-2) (-3) (-2) (-1) (-1) (-1),
    e8r (-1) (-2) (-2) (-3) (-2) (-1) (-1) 0,
    e8r (-1) (-2) (-2) (-3) (-2) (-1) 0 0,
    e8r (-1) (-1) (-2) (-3) (-3) (-3) (-2) (-1),
    e8r (-1) (-1) (-2) (-3) (-3) (-2) (-2) (-1),
    e8r (-1) (-1) (-2) (-3) (-3) (-2) (-1) (-1),
    e8r (-1) (-1) (-2) (-3) (-3) (-2) (-1) 0,
    e8r (-1) (-1) (-2) (-3) (-2) (-2) (-2) (-1),
    e8r (-1) (-1) (-2) (-3) (-2) (-2) (-1) (-1) ]

private def e8Neg3b : List (List ℤ) :=
  [ e8r (-1) (-1) (-2) (-3) (-2) (-2) (-1) 0,
    e8r (-1) (-1) (-2) (-3) (-2) (-1) (-1) (-1),
    e8r (-1) (-1) (-2) (-3) (-2) (-1) (-1) 0,
    e8r (-1) (-1) (-2) (-3) (-2) (-1) 0 0,
    e8r (-1) (-1) (-2) (-2) (-2) (-2) (-2) (-1),
    e8r (-1) (-1) (-2) (-2) (-2) (-2) (-1) (-1),
    e8r (-1) (-1) (-2) (-2) (-2) (-2) (-1) 0,
    e8r (-1) (-1) (-2) (-2) (-2) (-1) (-1) (-1),
    e8r (-1) (-1) (-2) (-2) (-2) (-1) (-1) 0,
    e8r (-1) (-1) (-2) (-2) (-2) (-1) 0 0,
    e8r (-1) (-1) (-2) (-2) (-1) (-1) (-1) (-1),
    e8r (-1) (-1) (-2) (-2) (-1) (-1) (-1) 0,
    e8r (-1) (-1) (-2) (-2) (-1) (-1) 0 0,
    e8r (-1) (-1) (-2) (-2) (-1) 0 0 0,
    e8r (-1) (-1) (-1) (-2) (-2) (-2) (-2) (-1),
    e8r (-1) (-1) (-1) (-2) (-2) (-2) (-1) (-1),
    e8r (-1) (-1) (-1) (-2) (-2) (-2) (-1) 0,
    e8r (-1) (-1) (-1) (-2) (-2) (-1) (-1) (-1),
    e8r (-1) (-1) (-1) (-2) (-2) (-1) (-1) 0,
    e8r (-1) (-1) (-1) (-2) (-2) (-1) 0 0,
    e8r (-1) (-1) (-1) (-2) (-1) (-1) (-1) (-1),
    e8r (-1) (-1) (-1) (-2) (-1) (-1) (-1) 0,
    e8r (-1) (-1) (-1) (-2) (-1) (-1) 0 0,
    e8r (-1) (-1) (-1) (-2) (-1) 0 0 0,
    e8r (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1),
    e8r (-1) (-1) (-1) (-1) (-1) (-1) (-1) 0,
    e8r (-1) (-1) (-1) (-1) (-1) (-1) 0 0,
    e8r (-1) (-1) (-1) (-1) (-1) 0 0 0,
    e8r (-1) (-1) (-1) (-1) 0 0 0 0,
    e8r (-1) 0 (-1) (-1) (-1) (-1) (-1) (-1),
    e8r (-1) 0 (-1) (-1) (-1) (-1) (-1) 0,
    e8r (-1) 0 (-1) (-1) (-1) (-1) 0 0,
    e8r (-1) 0 (-1) (-1) (-1) 0 0 0,
    e8r (-1) 0 (-1) (-1) 0 0 0 0,
    e8r 0 (-1) (-1) (-2) (-2) (-2) (-2) (-1),
    e8r 0 (-1) (-1) (-2) (-2) (-2) (-1) (-1),
    e8r 0 (-1) (-1) (-2) (-2) (-2) (-1) 0,
    e8r 0 (-1) (-1) (-2) (-2) (-1) (-1) (-1),
    e8r 0 (-1) (-1) (-2) (-2) (-1) (-1) 0,
    e8r 0 (-1) (-1) (-2) (-2) (-1) 0 0,
    e8r 0 (-1) (-1) (-2) (-1) (-1) (-1) (-1) ]

private def e8Neg3 : List (List ℤ) := e8Neg3a ++ e8Neg3b

private def e8Neg4a : List (List ℤ) :=
  [ e8r (-2) (-3) (-4) (-6) (-5) (-4) (-3) (-2),
    e8r (-2) (-3) (-4) (-6) (-5) (-4) (-3) (-1),
    e8r (-2) (-3) (-4) (-6) (-5) (-4) (-2) (-1),
    e8r (-2) (-3) (-4) (-6) (-5) (-3) (-2) (-1),
    e8r (-2) (-3) (-4) (-6) (-4) (-3) (-2) (-1),
    e8r (-2) (-3) (-4) (-5) (-4) (-3) (-2) (-1),
    e8r (-2) (-3) (-3) (-5) (-4) (-3) (-2) (-1),
    e8r (-2) (-2) (-4) (-5) (-4) (-3) (-2) (-1),
    e8r (-2) (-2) (-3) (-5) (-4) (-3) (-2) (-1),
    e8r (-2) (-2) (-3) (-4) (-4) (-3) (-2) (-1),
    e8r (-2) (-2) (-3) (-4) (-3) (-3) (-2) (-1),
    e8r (-2) (-2) (-3) (-4) (-3) (-2) (-2) (-1),
    e8r (-2) (-2) (-3) (-4) (-3) (-2) (-1) (-1),
    e8r (-2) (-2) (-3) (-4) (-3) (-2) (-1) 0,
    e8r (-1) (-3) (-3) (-5) (-4) (-3) (-2) (-1),
    e8r (-1) (-2) (-3) (-5) (-4) (-3) (-2) (-1),
    e8r (-1) (-2) (-3) (-4) (-4) (-3) (-2) (-1),
    e8r (-1) (-2) (-3) (-4) (-3) (-3) (-2) (-1),
    e8r (-1) (-2) (-3) (-4) (-3) (-2) (-2) (-1),
    e8r (-1) (-2) (-3) (-4) (-3) (-2) (-1) (-1),
    e8r (-1) (-2) (-3) (-4) (-3) (-2) (-1) 0,
    e8r (-1) (-2) (-2) (-4) (-4) (-3) (-2) (-1),
    e8r (-1) (-2) (-2) (-4) (-3) (-3) (-2) (-1),
    e8r (-1) (-2) (-2) (-4) (-3) (-2) (-2) (-1),
    e8r (-1) (-2) (-2) (-4) (-3) (-2) (-1) (-1),
    e8r (-1) (-2) (-2) (-4) (-3) (-2) (-1) 0,
    e8r (-1) (-2) (-2) (-3) (-3) (-3) (-2) (-1),
    e8r (-1) (-2) (-2) (-3) (-3) (-2) (-2) (-1),
    e8r (-1) (-2) (-2) (-3) (-3) (-2) (-1) (-1),
    e8r (-1) (-2) (-2) (-3) (-3) (-2) (-1) 0,
    e8r (-1) (-2) (-2) (-3) (-2) (-2) (-2) (-1),
    e8r (-1) (-2) (-2) (-3) (-2) (-2) (-1) (-1),
    e8r (-1) (-2) (-2) (-3) (-2) (-2) (-1) 0,
    e8r (-1) (-2) (-2) (-3) (-2) (-1) (-1) (-1),
    e8r (-1) (-2) (-2) (-3) (-2) (-1) (-1) 0,
    e8r (-1) (-2) (-2) (-3) (-2) (-1) 0 0,
    e8r (-1) (-1) (-2) (-3) (-3) (-3) (-2) (-1),
    e8r (-1) (-1) (-2) (-3) (-3) (-2) (-2) (-1),
    e8r (-1) (-1) (-2) (-3) (-3) (-2) (-1) (-1),
    e8r (-1) (-1) (-2) (-3) (-3) (-2) (-1) 0,
    e8r (-1) (-1) (-2) (-3) (-2) (-2) (-2) (-1),
    e8r (-1) (-1) (-2) (-3) (-2) (-2) (-1) (-1) ]

private def e8Neg4b : List (List ℤ) :=
  [ e8r (-1) (-1) (-2) (-3) (-2) (-2) (-1) 0,
    e8r (-1) (-1) (-2) (-3) (-2) (-1) (-1) (-1),
    e8r (-1) (-1) (-2) (-3) (-2) (-1) (-1) 0,
    e8r (-1) (-1) (-2) (-3) (-2) (-1) 0 0,
    e8r (-1) (-1) (-2) (-2) (-2) (-2) (-2) (-1),
    e8r (-1) (-1) (-2) (-2) (-2) (-2) (-1) (-1),
    e8r (-1) (-1) (-2) (-2) (-2) (-2) (-1) 0,
    e8r (-1) (-1) (-2) (-2) (-2) (-1) (-1) (-1),
    e8r (-1) (-1) (-2) (-2) (-2) (-1) (-1) 0,
    e8r (-1) (-1) (-2) (-2) (-2) (-1) 0 0,
    e8r (-1) (-1) (-2) (-2) (-1) (-1) (-1) (-1),
    e8r (-1) (-1) (-2) (-2) (-1) (-1) (-1) 0,
    e8r (-1) (-1) (-2) (-2) (-1) (-1) 0 0,
    e8r (-1) (-1) (-2) (-2) (-1) 0 0 0,
    e8r (-1) (-1) (-1) (-2) (-2) (-2) (-2) (-1),
    e8r (-1) (-1) (-1) (-2) (-2) (-2) (-1) (-1),
    e8r (-1) (-1) (-1) (-2) (-2) (-2) (-1) 0,
    e8r (-1) (-1) (-1) (-2) (-2) (-1) (-1) (-1),
    e8r (-1) (-1) (-1) (-2) (-2) (-1) (-1) 0,
    e8r (-1) (-1) (-1) (-2) (-2) (-1) 0 0,
    e8r (-1) (-1) (-1) (-2) (-1) (-1) (-1) (-1),
    e8r (-1) (-1) (-1) (-2) (-1) (-1) (-1) 0,
    e8r (-1) (-1) (-1) (-2) (-1) (-1) 0 0,
    e8r (-1) (-1) (-1) (-2) (-1) 0 0 0,
    e8r (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1),
    e8r (-1) (-1) (-1) (-1) (-1) (-1) (-1) 0,
    e8r (-1) (-1) (-1) (-1) (-1) (-1) 0 0,
    e8r (-1) (-1) (-1) (-1) (-1) 0 0 0,
    e8r (-1) 0 (-1) (-1) (-1) (-1) (-1) (-1),
    e8r (-1) 0 (-1) (-1) (-1) (-1) (-1) 0,
    e8r (-1) 0 (-1) (-1) (-1) (-1) 0 0,
    e8r (-1) 0 (-1) (-1) (-1) 0 0 0,
    e8r 0 (-1) (-1) (-2) (-2) (-2) (-2) (-1),
    e8r 0 (-1) (-1) (-2) (-2) (-2) (-1) (-1),
    e8r 0 (-1) (-1) (-2) (-2) (-2) (-1) 0,
    e8r 0 (-1) (-1) (-2) (-2) (-1) (-1) (-1),
    e8r 0 (-1) (-1) (-2) (-2) (-1) (-1) 0,
    e8r 0 (-1) (-1) (-2) (-2) (-1) 0 0,
    e8r 0 (-1) (-1) (-2) (-1) (-1) (-1) (-1),
    e8r 0 (-1) (-1) (-2) (-1) (-1) (-1) 0,
    e8r 0 (-1) (-1) (-2) (-1) (-1) 0 0 ]

private def e8Neg4 : List (List ℤ) := e8Neg4a ++ e8Neg4b

private def e8Neg5a : List (List ℤ) :=
  [ e8r (-2) (-3) (-4) (-6) (-5) (-4) (-3) (-2),
    e8r (-2) (-3) (-4) (-6) (-5) (-4) (-3) (-1),
    e8r (-2) (-3) (-4) (-6) (-5) (-4) (-2) (-1),
    e8r (-2) (-3) (-4) (-6) (-5) (-3) (-2) (-1),
    e8r (-2) (-3) (-4) (-6) (-4) (-3) (-2) (-1),
    e8r (-2) (-3) (-4) (-5) (-4) (-3) (-2) (-1),
    e8r (-2) (-3) (-3) (-5) (-4) (-3) (-2) (-1),
    e8r (-2) (-2) (-4) (-5) (-4) (-3) (-2) (-1),
    e8r (-2) (-2) (-3) (-5) (-4) (-3) (-2) (-1),
    e8r (-2) (-2) (-3) (-4) (-4) (-3) (-2) (-1),
    e8r (-2) (-2) (-3) (-4) (-3) (-3) (-2) (-1),
    e8r (-2) (-2) (-3) (-4) (-3) (-2) (-2) (-1),
    e8r (-2) (-2) (-3) (-4) (-3) (-2) (-1) (-1),
    e8r (-2) (-2) (-3) (-4) (-3) (-2) (-1) 0,
    e8r (-1) (-3) (-3) (-5) (-4) (-3) (-2) (-1),
    e8r (-1) (-2) (-3) (-5) (-4) (-3) (-2) (-1),
    e8r (-1) (-2) (-3) (-4) (-4) (-3) (-2) (-1),
    e8r (-1) (-2) (-3) (-4) (-3) (-3) (-2) (-1),
    e8r (-1) (-2) (-3) (-4) (-3) (-2) (-2) (-1),
    e8r (-1) (-2) (-3) (-4) (-3) (-2) (-1) (-1),
    e8r (-1) (-2) (-3) (-4) (-3) (-2) (-1) 0,
    e8r (-1) (-2) (-2) (-4) (-4) (-3) (-2) (-1),
    e8r (-1) (-2) (-2) (-4) (-3) (-3) (-2) (-1),
    e8r (-1) (-2) (-2) (-4) (-3) (-2) (-2) (-1),
    e8r (-1) (-2) (-2) (-4) (-3) (-2) (-1) (-1),
    e8r (-1) (-2) (-2) (-4) (-3) (-2) (-1) 0,
    e8r (-1) (-2) (-2) (-3) (-3) (-3) (-2) (-1),
    e8r (-1) (-2) (-2) (-3) (-3) (-2) (-2) (-1),
    e8r (-1) (-2) (-2) (-3) (-3) (-2) (-1) (-1),
    e8r (-1) (-2) (-2) (-3) (-3) (-2) (-1) 0,
    e8r (-1) (-2) (-2) (-3) (-2) (-2) (-2) (-1),
    e8r (-1) (-2) (-2) (-3) (-2) (-2) (-1) (-1),
    e8r (-1) (-2) (-2) (-3) (-2) (-2) (-1) 0,
    e8r (-1) (-2) (-2) (-3) (-2) (-1) (-1) (-1),
    e8r (-1) (-2) (-2) (-3) (-2) (-1) (-1) 0,
    e8r (-1) (-2) (-2) (-3) (-2) (-1) 0 0,
    e8r (-1) (-1) (-2) (-3) (-3) (-3) (-2) (-1),
    e8r (-1) (-1) (-2) (-3) (-3) (-2) (-2) (-1),
    e8r (-1) (-1) (-2) (-3) (-3) (-2) (-1) (-1),
    e8r (-1) (-1) (-2) (-3) (-3) (-2) (-1) 0,
    e8r (-1) (-1) (-2) (-3) (-2) (-2) (-2) (-1),
    e8r (-1) (-1) (-2) (-3) (-2) (-2) (-1) (-1) ]

private def e8Neg5b : List (List ℤ) :=
  [ e8r (-1) (-1) (-2) (-3) (-2) (-2) (-1) 0,
    e8r (-1) (-1) (-2) (-3) (-2) (-1) (-1) (-1),
    e8r (-1) (-1) (-2) (-3) (-2) (-1) (-1) 0,
    e8r (-1) (-1) (-2) (-3) (-2) (-1) 0 0,
    e8r (-1) (-1) (-2) (-2) (-2) (-2) (-2) (-1),
    e8r (-1) (-1) (-2) (-2) (-2) (-2) (-1) (-1),
    e8r (-1) (-1) (-2) (-2) (-2) (-2) (-1) 0,
    e8r (-1) (-1) (-2) (-2) (-2) (-1) (-1) (-1),
    e8r (-1) (-1) (-2) (-2) (-2) (-1) (-1) 0,
    e8r (-1) (-1) (-2) (-2) (-2) (-1) 0 0,
    e8r (-1) (-1) (-2) (-2) (-1) (-1) (-1) (-1),
    e8r (-1) (-1) (-2) (-2) (-1) (-1) (-1) 0,
    e8r (-1) (-1) (-2) (-2) (-1) (-1) 0 0,
    e8r (-1) (-1) (-1) (-2) (-2) (-2) (-2) (-1),
    e8r (-1) (-1) (-1) (-2) (-2) (-2) (-1) (-1),
    e8r (-1) (-1) (-1) (-2) (-2) (-2) (-1) 0,
    e8r (-1) (-1) (-1) (-2) (-2) (-1) (-1) (-1),
    e8r (-1) (-1) (-1) (-2) (-2) (-1) (-1) 0,
    e8r (-1) (-1) (-1) (-2) (-2) (-1) 0 0,
    e8r (-1) (-1) (-1) (-2) (-1) (-1) (-1) (-1),
    e8r (-1) (-1) (-1) (-2) (-1) (-1) (-1) 0,
    e8r (-1) (-1) (-1) (-2) (-1) (-1) 0 0,
    e8r (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1),
    e8r (-1) (-1) (-1) (-1) (-1) (-1) (-1) 0,
    e8r (-1) (-1) (-1) (-1) (-1) (-1) 0 0,
    e8r (-1) 0 (-1) (-1) (-1) (-1) (-1) (-1),
    e8r (-1) 0 (-1) (-1) (-1) (-1) (-1) 0,
    e8r (-1) 0 (-1) (-1) (-1) (-1) 0 0,
    e8r 0 (-1) (-1) (-2) (-2) (-2) (-2) (-1),
    e8r 0 (-1) (-1) (-2) (-2) (-2) (-1) (-1),
    e8r 0 (-1) (-1) (-2) (-2) (-2) (-1) 0,
    e8r 0 (-1) (-1) (-2) (-2) (-1) (-1) (-1),
    e8r 0 (-1) (-1) (-2) (-2) (-1) (-1) 0,
    e8r 0 (-1) (-1) (-2) (-2) (-1) 0 0,
    e8r 0 (-1) (-1) (-2) (-1) (-1) (-1) (-1),
    e8r 0 (-1) (-1) (-2) (-1) (-1) (-1) 0,
    e8r 0 (-1) (-1) (-2) (-1) (-1) 0 0,
    e8r 0 (-1) (-1) (-1) (-1) (-1) (-1) (-1),
    e8r 0 (-1) (-1) (-1) (-1) (-1) (-1) 0,
    e8r 0 (-1) (-1) (-1) (-1) (-1) 0 0,
    e8r 0 (-1) 0 (-1) (-1) (-1) (-1) (-1) ]

private def e8Neg5 : List (List ℤ) := e8Neg5a ++ e8Neg5b

private def e8Neg6a : List (List ℤ) :=
  [ e8r (-2) (-3) (-4) (-6) (-5) (-4) (-3) (-2),
    e8r (-2) (-3) (-4) (-6) (-5) (-4) (-3) (-1),
    e8r (-2) (-3) (-4) (-6) (-5) (-4) (-2) (-1),
    e8r (-2) (-3) (-4) (-6) (-5) (-3) (-2) (-1),
    e8r (-2) (-3) (-4) (-6) (-4) (-3) (-2) (-1),
    e8r (-2) (-3) (-4) (-5) (-4) (-3) (-2) (-1),
    e8r (-2) (-3) (-3) (-5) (-4) (-3) (-2) (-1),
    e8r (-2) (-2) (-4) (-5) (-4) (-3) (-2) (-1),
    e8r (-2) (-2) (-3) (-5) (-4) (-3) (-2) (-1),
    e8r (-2) (-2) (-3) (-4) (-4) (-3) (-2) (-1),
    e8r (-2) (-2) (-3) (-4) (-3) (-3) (-2) (-1),
    e8r (-2) (-2) (-3) (-4) (-3) (-2) (-2) (-1),
    e8r (-2) (-2) (-3) (-4) (-3) (-2) (-1) (-1),
    e8r (-2) (-2) (-3) (-4) (-3) (-2) (-1) 0,
    e8r (-1) (-3) (-3) (-5) (-4) (-3) (-2) (-1),
    e8r (-1) (-2) (-3) (-5) (-4) (-3) (-2) (-1),
    e8r (-1) (-2) (-3) (-4) (-4) (-3) (-2) (-1),
    e8r (-1) (-2) (-3) (-4) (-3) (-3) (-2) (-1),
    e8r (-1) (-2) (-3) (-4) (-3) (-2) (-2) (-1),
    e8r (-1) (-2) (-3) (-4) (-3) (-2) (-1) (-1),
    e8r (-1) (-2) (-3) (-4) (-3) (-2) (-1) 0,
    e8r (-1) (-2) (-2) (-4) (-4) (-3) (-2) (-1),
    e8r (-1) (-2) (-2) (-4) (-3) (-3) (-2) (-1),
    e8r (-1) (-2) (-2) (-4) (-3) (-2) (-2) (-1),
    e8r (-1) (-2) (-2) (-4) (-3) (-2) (-1) (-1),
    e8r (-1) (-2) (-2) (-4) (-3) (-2) (-1) 0,
    e8r (-1) (-2) (-2) (-3) (-3) (-3) (-2) (-1),
    e8r (-1) (-2) (-2) (-3) (-3) (-2) (-2) (-1),
    e8r (-1) (-2) (-2) (-3) (-3) (-2) (-1) (-1),
    e8r (-1) (-2) (-2) (-3) (-3) (-2) (-1) 0,
    e8r (-1) (-2) (-2) (-3) (-2) (-2) (-2) (-1),
    e8r (-1) (-2) (-2) (-3) (-2) (-2) (-1) (-1),
    e8r (-1) (-2) (-2) (-3) (-2) (-2) (-1) 0,
    e8r (-1) (-2) (-2) (-3) (-2) (-1) (-1) (-1),
    e8r (-1) (-2) (-2) (-3) (-2) (-1) (-1) 0,
    e8r (-1) (-1) (-2) (-3) (-3) (-3) (-2) (-1),
    e8r (-1) (-1) (-2) (-3) (-3) (-2) (-2) (-1),
    e8r (-1) (-1) (-2) (-3) (-3) (-2) (-1) (-1),
    e8r (-1) (-1) (-2) (-3) (-3) (-2) (-1) 0,
    e8r (-1) (-1) (-2) (-3) (-2) (-2) (-2) (-1),
    e8r (-1) (-1) (-2) (-3) (-2) (-2) (-1) (-1),
    e8r (-1) (-1) (-2) (-3) (-2) (-2) (-1) 0 ]

private def e8Neg6b : List (List ℤ) :=
  [ e8r (-1) (-1) (-2) (-3) (-2) (-1) (-1) (-1),
    e8r (-1) (-1) (-2) (-3) (-2) (-1) (-1) 0,
    e8r (-1) (-1) (-2) (-2) (-2) (-2) (-2) (-1),
    e8r (-1) (-1) (-2) (-2) (-2) (-2) (-1) (-1),
    e8r (-1) (-1) (-2) (-2) (-2) (-2) (-1) 0,
    e8r (-1) (-1) (-2) (-2) (-2) (-1) (-1) (-1),
    e8r (-1) (-1) (-2) (-2) (-2) (-1) (-1) 0,
    e8r (-1) (-1) (-2) (-2) (-1) (-1) (-1) (-1),
    e8r (-1) (-1) (-2) (-2) (-1) (-1) (-1) 0,
    e8r (-1) (-1) (-1) (-2) (-2) (-2) (-2) (-1),
    e8r (-1) (-1) (-1) (-2) (-2) (-2) (-1) (-1),
    e8r (-1) (-1) (-1) (-2) (-2) (-2) (-1) 0,
    e8r (-1) (-1) (-1) (-2) (-2) (-1) (-1) (-1),
    e8r (-1) (-1) (-1) (-2) (-2) (-1) (-1) 0,
    e8r (-1) (-1) (-1) (-2) (-1) (-1) (-1) (-1),
    e8r (-1) (-1) (-1) (-2) (-1) (-1) (-1) 0,
    e8r (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1),
    e8r (-1) (-1) (-1) (-1) (-1) (-1) (-1) 0,
    e8r (-1) 0 (-1) (-1) (-1) (-1) (-1) (-1),
    e8r (-1) 0 (-1) (-1) (-1) (-1) (-1) 0,
    e8r 0 (-1) (-1) (-2) (-2) (-2) (-2) (-1),
    e8r 0 (-1) (-1) (-2) (-2) (-2) (-1) (-1),
    e8r 0 (-1) (-1) (-2) (-2) (-2) (-1) 0,
    e8r 0 (-1) (-1) (-2) (-2) (-1) (-1) (-1),
    e8r 0 (-1) (-1) (-2) (-2) (-1) (-1) 0,
    e8r 0 (-1) (-1) (-2) (-1) (-1) (-1) (-1),
    e8r 0 (-1) (-1) (-2) (-1) (-1) (-1) 0,
    e8r 0 (-1) (-1) (-1) (-1) (-1) (-1) (-1),
    e8r 0 (-1) (-1) (-1) (-1) (-1) (-1) 0,
    e8r 0 (-1) 0 (-1) (-1) (-1) (-1) (-1),
    e8r 0 (-1) 0 (-1) (-1) (-1) (-1) 0,
    e8r 0 0 (-1) (-1) (-1) (-1) (-1) (-1),
    e8r 0 0 (-1) (-1) (-1) (-1) (-1) 0,
    e8r 0 0 0 (-1) (-1) (-1) (-1) (-1),
    e8r 0 0 0 (-1) (-1) (-1) (-1) 0,
    e8r 0 0 0 0 (-1) (-1) (-1) (-1),
    e8r 0 0 0 0 (-1) (-1) (-1) 0,
    e8r 0 0 0 0 0 (-1) (-1) (-1),
    e8r 0 0 0 0 0 (-1) (-1) 0,
    e8r 0 0 0 0 0 0 (-1) (-1),
    e8r 0 0 0 0 0 0 (-1) 0 ]

private def e8Neg6 : List (List ℤ) := e8Neg6a ++ e8Neg6b

private theorem e8_neg1_check : checkNegRootsList 8 1 e8Neg1 = true := by decide

private theorem e8_neg2_check : checkNegRootsList 8 2 e8Neg2 = true := by decide

private theorem e8_neg3_check : checkNegRootsList 8 3 e8Neg3 = true := by decide

private theorem e8_neg4_check : checkNegRootsList 8 4 e8Neg4 = true := by decide

private theorem e8_neg5_check : checkNegRootsList 8 5 e8Neg5 = true := by decide

private theorem e8_neg6_check : checkNegRootsList 8 6 e8Neg6 = true := by decide

/-! ### Section 3: Node 7 (5-Grading with 1D `𝔤_2`) -/

private def e8HighestRoot : List ℤ := [2, 3, 4, 6, 5, 4, 3, 2]

private def e8NegHighestRoot : List ℤ := [-2, -3, -4, -6, -5, -4, -3, -2]

private def e8Node7W1 : List (List ℤ) :=
  [ [-2,-3,-4,-6,-5,-4,-3,-1], [0,0,0,0,0,0,0,-1] ]

private def e8Node7Y2 : List (List ℤ) :=
  [ [-2,-3,-4,-6,-5,-4,-3,-2] ]

private theorem e8_node7_check :
    eIsRoot 8 e8HighestRoot && eIsRoot 8 e8NegHighestRoot &&
    e8Node7W1.all (fun r ↦ eIsRoot 8 r && decide (r.getD 7 0 = -1)) &&
    e8Node7Y2.all (fun r ↦ eIsRoot 8 r && decide (r.getD 7 0 = -2)) &&
    decide (rootCoeffSpec (iterBracketSpec 8 4 (e8SumSpec e8Node7W1)
      (rootSpec 8 e8HighestRoot)) e8NegHighestRoot ≠ 0) &&
    decide (rootCoeffSpec (iterBracketSpec 8 2 (e8SumSpec e8Node7Y2)
      (rootSpec 8 e8HighestRoot)) e8NegHighestRoot ≠ 0) = true := by decide

private theorem e8_dual_i7 :
    CartanMatrix.E 8 *ᵥ ![2, 3, 4, 6, 5, 4, 3, 2] = (1 : ℤ) • Pi.single (7 : Fin 8) 1 := by
  ext j; fin_cases j <;> decide

private theorem e8_highestRoot_B :
    CartanMatrix.E 8 *ᵥ vecOfList 8 e8HighestRoot = Pi.single (7 : Fin 8) 1 := by
  ext j; fin_cases j <;> decide

private theorem e8_dual_i0 :
    CartanMatrix.E 8 *ᵥ ![4, 5, 7, 10, 8, 6, 4, 2] = (1 : ℤ) • Pi.single (0 : Fin 8) 1 := by
  ext j; fin_cases j <;> decide

private theorem e8_highestRoot_isRoot : eIsRoot 8 e8HighestRoot = true := by decide

private theorem e8_node7_not_three {ht : DynkinType.E8.Valid}
    (D : DynkinType.ChevalleyDatum .E8 ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    ¬ IsGenericallyTransitiveOnFlag D K ({e8I7}ᶜ) 3 := by
  let φ := e8Phi K ht
  let sb := shellBasis (CartanMatrix.E 8) K
  have hchk := e8_node7_check
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hθ_isRoot : eIsRoot 8 e8HighestRoot = true := hchk.1.1.1.1.1
  have hnθ_isRoot : eIsRoot 8 e8NegHighestRoot = true := hchk.1.1.1.1.2
  have hW1_grd : e8Node7W1.all (fun r ↦ eIsRoot 8 r && decide (r.getD 7 0 = -1)) = true :=
    hchk.1.1.1.2
  have hY2_grd : e8Node7Y2.all (fun r ↦ eIsRoot 8 r && decide (r.getD 7 0 = -2)) = true :=
    hchk.1.1.2
  have hW1_r : e8Node7W1.all (eIsRoot 8) = true :=
    List.all_eq_true.mpr fun r hr ↦
      (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hW1_grd r hr)).1
  have hY2_r : e8Node7Y2.all (eIsRoot 8) = true :=
    List.all_eq_true.mpr fun r hr ↦
      (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hY2_grd r hr)).1
  let aθ : (CartanMatrix.E 8).normTwoShell :=
    ⟨vecOfList 8 e8HighestRoot, ((eIsRoot_eq_true_iff 8 e8HighestRoot).mp hθ_isRoot).2⟩
  let anθ : (CartanMatrix.E 8).normTwoShell :=
    ⟨vecOfList 8 e8NegHighestRoot, ((eIsRoot_eq_true_iff 8 e8NegHighestRoot).mp hnθ_isRoot).2⟩
  have h5 : ∀ γ : Fin DynkinType.E8.numRoots, |rootCoord .E8 ht γ e8I7| ≤ 2 := by
    refine shell_abs_rootCoord_le (ht := ht) K (CartanMatrix.E 8) (hB := instFactPosDefE8)
      (hev := instFactEvenDiagE 8) (CartanMatrix.E_diag 8) (CartanMatrix.E_off_diag_nonpos 8)
      e8_hCM e8I7 (by omega) fun a ↦ ?_
    have hsq := abs_coord_le_of_dualVec (B := CartanMatrix.E 8) instFactPosDefE8.out
      (i := e8I7) (w := ![2, 3, 4, 6, 5, 4, 3, 2]) (d := 1) (by omega) e8_dual_i7 a
    have h4 : a.1 e8I7 ^ 2 ≤ 4 := by change 1 * a.1 e8I7 ^ 2 ≤ 2 * 2 at hsq; omega
    rw [abs_le]; constructor <;> nlinarith
  have h2_nonempty : ∃ γ : Fin DynkinType.E8.numRoots, rootCoord .E8 ht γ e8I7 = 2 :=
    shell_exists_rootCoord_eq (ht := ht) K (CartanMatrix.E 8) (hB := instFactPosDefE8)
      (hev := instFactEvenDiagE 8) (CartanMatrix.E_diag 8) (CartanMatrix.E_off_diag_nonpos 8)
      e8_hCM e8I7 (by decide) aθ rfl
  let yθ : gradeSubmodule .E8 ht e8I7 2 K :=
    ⟨φ.symm (shellRoot (CartanMatrix.E 8) K aθ), e8_shellRoot_mem_grade K ht e8I7 2 aθ rfl⟩
  have hspan_y : ∀ y : gradeSubmodule .E8 ht e8I7 2 K, ∃ c : K, y = c • yθ := by
    intro y
    refine ⟨sb.repr (φ y.1) (.inr aθ), Subtype.ext (φ.injective ?_)⟩
    obtain ⟨hcart, hroot⟩ := (shell_mem_gradeSubmodule_iff (ht := ht) K (CartanMatrix.E 8)
      (hB := instFactPosDefE8) (hev := instFactEvenDiagE 8) (CartanMatrix.E_diag 8)
      (CartanMatrix.E_off_diag_nonpos 8) e8_hCM e8I7 2 y.1).mp y.2
    rw [SetLike.val_smul, map_smul]
    change φ y.1 = sb.repr (φ y.1) (.inr aθ) • φ yθ.1
    rw [show φ yθ.1 = shellRoot (CartanMatrix.E 8) K aθ from LieEquiv.apply_symm_apply φ _]
    apply sb.repr.injective; ext (q | a)
    · have hcq : sb.repr (φ y.1) (.inl q) = 0 := hcart (by decide) q
      rw [hcq, map_smul, Finsupp.smul_apply, smul_eq_mul,
        shellBasis_repr_shellRoot_inl, mul_zero]
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, shellBasis_repr_shellRoot_inr]
      by_cases ha : a.1 e8I7 = 2
      · have haeq : a = aθ := Subtype.ext (eq_highestRoot_of_coord_eq_two instFactPosDefE8.out
          (i := e8I7) (θ := vecOfList 8 e8HighestRoot) aθ.2 e8_highestRoot_B ha)
        subst haeq; simp
      · have hne : aθ ≠ a := fun heq ↦ ha (by rw [← heq]; rfl)
        have hra : sb.repr (φ y.1) (.inr a) = 0 := hroot a ha
        rw [hra]; simp [hne]
  have h1d_inj : ∀ (m : ℕ) (rs : List (List ℤ)) (hvr : rs.all (eIsRoot 8) = true)
      (hrc : rootCoeffSpec (iterBracketSpec 8 m (e8SumSpec rs) (rootSpec 8 e8HighestRoot))
        e8NegHighestRoot ≠ 0)
      (W : K ⊗[ℚ] DynkinType.E8.lieAlgebra ht)
      (hW : φ W = evalShellK K (CartanMatrix.E 8) (e8SumSpec rs))
      (y : gradeSubmodule .E8 ht e8I7 2 K),
      (LieAlgebra.ad K _ W ^ m) y.1 = 0 → y = 0 := by
    intro m rs hvr hrc W hW y hy
    obtain ⟨c, rfl⟩ := hspan_y y
    have hy0 : φ yθ.1 = evalShellK K (CartanMatrix.E 8) (rootSpec 8 e8HighestRoot) := by
      rw [evalShellK_rootSpec K hθ_isRoot]; exact LieEquiv.apply_symm_apply φ _
    have h0 : c • evalShellK K (CartanMatrix.E 8)
        (iterBracketSpec 8 m (e8SumSpec rs) (rootSpec 8 e8HighestRoot)) = 0 := by
      rw [evalShellK_iterBracketSpec K m (e8SumSpec_valid hvr) (rootSpec_valid hθ_isRoot),
        ← hW, ← hy0]
      have hmap := congrArg φ hy
      rw [e8_ad_pow_apply, SetLike.val_smul, map_smul, map_smul, map_zero] at hmap
      exact hmap
    have hval := congrArg (fun z ↦ sb.repr z (.inr anθ)) h0
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply,
      shellBasis_repr_evalShellK_inr K (iterBracketSpec_valid m (e8SumSpec_valid hvr)
        (rootSpec_valid hθ_isRoot)) hnθ_isRoot] at hval
    rw [(mul_eq_zero.mp hval).resolve_right (Int.cast_ne_zero.mpr hrc), zero_smul]
  let W₁ : gradeSubmodule .E8 ht e8I7 (-1) K :=
    ⟨φ.symm (evalShellK K (CartanMatrix.E 8) (e8SumSpec e8Node7W1)),
      e8SumSpec_mem_grade K ht e8I7 (-1) hW1_grd⟩
  let Y₂ : gradeSubmodule .E8 ht e8I7 (-2) K :=
    ⟨φ.symm (evalShellK K (CartanMatrix.E 8) (e8SumSpec e8Node7Y2)),
      e8SumSpec_mem_grade K ht e8I7 (-2) hY2_grd⟩
  refine not_isGenericallyTransitiveOnFlag_three_of_fiveGrading_injective K D h5
    (e8_hself ht e8I7) h2_nonempty W₁
    (fun y hy ↦ h1d_inj 4 e8Node7W1 hW1_r hchk.1.2 W₁.1 (LieEquiv.apply_symm_apply φ _) y
      (by rw [e8_ad_pow_four_apply]; exact hy))
    Y₂ (fun y hy ↦ h1d_inj 2 e8Node7Y2 hY2_r hchk.2 Y₂.1 (LieEquiv.apply_symm_apply φ _) y
      (by rw [e8_ad_pow_two_apply]; exact hy))

/-! ### Section 4: Node 0 (5-Grading with 14D `𝔤_2`) -/

private def e8Node0G2 : List (List ℤ) :=
  [ [2,2,3,4,3,2,1,0], [2,2,3,4,3,2,1,1], [2,2,3,4,3,2,2,1],
    [2,2,3,4,3,3,2,1], [2,2,3,4,4,3,2,1], [2,2,3,5,4,3,2,1],
    [2,2,4,5,4,3,2,1], [2,3,3,5,4,3,2,1], [2,3,4,5,4,3,2,1],
    [2,3,4,6,4,3,2,1], [2,3,4,6,5,3,2,1], [2,3,4,6,5,4,2,1],
    [2,3,4,6,5,4,3,1], [2,3,4,6,5,4,3,2] ]

private def e8Node0W1 : List (List ℤ) :=
  [ [-1,-2,-2,-4,-3,-2,-1,0], [-1,-2,-2,-3,-3,-2,-1,-1],
    [-1,-1,-2,-3,-2,-2,-2,-1], [-1,-1,-1,-1,0,0,0,0],
    [-1,0,-1,0,0,0,0,0] ]

private def e8Node0W1Ord : List (List ℤ) :=
  [ [2,3,4,6,5,4,3,2], [2,2,3,4,3,2,1,1], [2,2,3,4,3,2,2,1],
    [2,2,3,4,3,3,2,1], [2,2,3,5,4,3,2,1], [2,3,3,5,4,3,2,1],
    [2,2,3,4,4,3,2,1], [2,3,4,5,4,3,2,1], [2,3,4,6,4,3,2,1],
    [2,2,4,5,4,3,2,1], [2,3,4,6,5,3,2,1], [2,3,4,6,5,4,2,1],
    [2,3,4,6,5,4,3,1], [2,2,3,4,3,2,1,0] ]

private def e8Node0W1Targets : List (List ℤ) :=
  [ [-2,-3,-4,-6,-5,-4,-3,-2], [-2,-3,-4,-6,-5,-4,-3,-1], [-2,-3,-4,-6,-5,-4,-2,-1],
    [-2,-3,-4,-6,-5,-3,-2,-1], [-2,-3,-4,-5,-4,-3,-2,-1], [-2,-2,-4,-5,-4,-3,-2,-1],
    [-2,-3,-4,-6,-4,-3,-2,-1], [-2,-2,-3,-5,-4,-3,-2,-1], [-2,-2,-3,-4,-4,-3,-2,-1],
    [-2,-3,-3,-5,-4,-3,-2,-1], [-2,-2,-3,-4,-3,-3,-2,-1], [-2,-2,-3,-4,-3,-2,-2,-1],
    [-2,-2,-3,-4,-3,-2,-1,-1], [-2,-2,-3,-4,-3,-2,-1,0] ]

private def e8Node0Y2 : List (List ℤ) :=
  [ [-2,-3,-4,-6,-5,-4,-3,-2], [-2,-2,-3,-4,-3,-2,-1,0] ]

private def e8Node0Y2Ord : List (List ℤ) :=
  [ [2,3,4,6,5,4,3,2], [2,2,3,4,3,2,1,1], [2,2,3,4,3,2,2,1],
    [2,2,3,4,3,3,2,1], [2,2,3,4,4,3,2,1], [2,2,3,5,4,3,2,1],
    [2,2,4,5,4,3,2,1], [2,3,3,5,4,3,2,1], [2,3,4,5,4,3,2,1],
    [2,3,4,6,4,3,2,1], [2,3,4,6,5,3,2,1], [2,3,4,6,5,4,2,1],
    [2,3,4,6,5,4,3,1], [2,2,3,4,3,2,1,0] ]

private def e8Node0Y2Targets : List (List ℤ) :=
  [ [-2,-3,-4,-6,-5,-4,-3,-2], [-2,-3,-4,-6,-5,-4,-3,-1], [-2,-3,-4,-6,-5,-4,-2,-1],
    [-2,-3,-4,-6,-5,-3,-2,-1], [-2,-3,-4,-6,-4,-3,-2,-1], [-2,-3,-4,-5,-4,-3,-2,-1],
    [-2,-3,-3,-5,-4,-3,-2,-1], [-2,-2,-4,-5,-4,-3,-2,-1], [-2,-2,-3,-5,-4,-3,-2,-1],
    [-2,-2,-3,-4,-4,-3,-2,-1], [-2,-2,-3,-4,-3,-3,-2,-1], [-2,-2,-3,-4,-3,-2,-2,-1],
    [-2,-2,-3,-4,-3,-2,-1,-1], [-2,-2,-3,-4,-3,-2,-1,0] ]

private def e8Node0Imgs (m : ℕ) (wRoots ord : List (List ℤ)) : List ShellSpec :=
  ord.map fun r ↦ iterBracketSpec 8 m (e8SumSpec wRoots) (rootSpec 8 r)

private theorem e8_node0_W1_check :
    e8Node0W1.all (fun r ↦ eIsRoot 8 r && decide (r.getD 0 0 = -1)) &&
    e8Node0W1Ord.all (fun r ↦ eIsRoot 8 r && decide (r.getD 0 0 = 2)) &&
    e8Node0G2.all (fun r ↦ decide (r ∈ e8Node0W1Ord)) &&
    (e8Node0Imgs 4 e8Node0W1 e8Node0W1Ord).all (ShellSpec.Valid 8) &&
    checkValidRoots 8 e8Node0W1Targets &&
    checkTriangular (e8Node0Imgs 4 e8Node0W1 e8Node0W1Ord) e8Node0W1Targets = true := by decide

private theorem e8_node0_Y2_check :
    e8Node0Y2.all (fun r ↦ eIsRoot 8 r && decide (r.getD 0 0 = -2)) &&
    e8Node0Y2Ord.all (fun r ↦ eIsRoot 8 r && decide (r.getD 0 0 = 2)) &&
    e8Node0G2.all (fun r ↦ decide (r ∈ e8Node0Y2Ord)) &&
    (e8Node0Imgs 2 e8Node0Y2 e8Node0Y2Ord).all (ShellSpec.Valid 8) &&
    checkValidRoots 8 e8Node0Y2Targets &&
    checkTriangular (e8Node0Imgs 2 e8Node0Y2 e8Node0Y2Ord) e8Node0Y2Targets = true := by decide

private theorem e8_node0_W1Ord_nodup : e8Node0W1Ord.Nodup := by decide

private theorem e8_node0_Y2Ord_nodup : e8Node0Y2Ord.Nodup := by decide

private theorem int_sq_le_one_cases {z : ℤ} (hz : z ^ 2 ≤ 1) : z = -1 ∨ z = 0 ∨ z = 1 := by
  rcases le_or_gt z (-2) with h | h
  · nlinarith
  · rcases le_or_gt 2 z with h2 | h2
    · nlinarith
    · omega

private theorem int_sq_eq_one_of_ne_zero {z : ℤ} (hz : z ^ 2 ≤ 1) (hne : z ≠ 0) : z ^ 2 = 1 := by
  rcases int_sq_le_one_cases hz with rfl | rfl | rfl
  · norm_num
  · exact absurd rfl hne
  · norm_num

private theorem int_sq_eq_zero_of_le_zero {z : ℤ} (hz : z ^ 2 ≤ 0) : z = 0 :=
  sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg z))

private theorem sum_seven_sq_eq_one {u0 u1 u2 u3 u4 u5 u6 : ℤ}
    (hsos : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 + u5 ^ 2 + u6 ^ 2 = 1) :
    (u0 = -1 ∧ u1 = 0 ∧ u2 = 0 ∧ u3 = 0 ∧ u4 = 0 ∧ u5 = 0 ∧ u6 = 0) ∨
    (u0 = 1 ∧ u1 = 0 ∧ u2 = 0 ∧ u3 = 0 ∧ u4 = 0 ∧ u5 = 0 ∧ u6 = 0) ∨
    (u0 = 0 ∧ u1 = -1 ∧ u2 = 0 ∧ u3 = 0 ∧ u4 = 0 ∧ u5 = 0 ∧ u6 = 0) ∨
    (u0 = 0 ∧ u1 = 1 ∧ u2 = 0 ∧ u3 = 0 ∧ u4 = 0 ∧ u5 = 0 ∧ u6 = 0) ∨
    (u0 = 0 ∧ u1 = 0 ∧ u2 = -1 ∧ u3 = 0 ∧ u4 = 0 ∧ u5 = 0 ∧ u6 = 0) ∨
    (u0 = 0 ∧ u1 = 0 ∧ u2 = 1 ∧ u3 = 0 ∧ u4 = 0 ∧ u5 = 0 ∧ u6 = 0) ∨
    (u0 = 0 ∧ u1 = 0 ∧ u2 = 0 ∧ u3 = -1 ∧ u4 = 0 ∧ u5 = 0 ∧ u6 = 0) ∨
    (u0 = 0 ∧ u1 = 0 ∧ u2 = 0 ∧ u3 = 1 ∧ u4 = 0 ∧ u5 = 0 ∧ u6 = 0) ∨
    (u0 = 0 ∧ u1 = 0 ∧ u2 = 0 ∧ u3 = 0 ∧ u4 = -1 ∧ u5 = 0 ∧ u6 = 0) ∨
    (u0 = 0 ∧ u1 = 0 ∧ u2 = 0 ∧ u3 = 0 ∧ u4 = 1 ∧ u5 = 0 ∧ u6 = 0) ∨
    (u0 = 0 ∧ u1 = 0 ∧ u2 = 0 ∧ u3 = 0 ∧ u4 = 0 ∧ u5 = -1 ∧ u6 = 0) ∨
    (u0 = 0 ∧ u1 = 0 ∧ u2 = 0 ∧ u3 = 0 ∧ u4 = 0 ∧ u5 = 1 ∧ u6 = 0) ∨
    (u0 = 0 ∧ u1 = 0 ∧ u2 = 0 ∧ u3 = 0 ∧ u4 = 0 ∧ u5 = 0 ∧ u6 = -1) ∨
    (u0 = 0 ∧ u1 = 0 ∧ u2 = 0 ∧ u3 = 0 ∧ u4 = 0 ∧ u5 = 0 ∧ u6 = 1) := by
  have hnn : 0 ≤ u0 ^ 2 ∧ 0 ≤ u1 ^ 2 ∧ 0 ≤ u2 ^ 2 ∧ 0 ≤ u3 ^ 2 ∧
      0 ≤ u4 ^ 2 ∧ 0 ≤ u5 ^ 2 ∧ 0 ≤ u6 ^ 2 :=
    ⟨sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _⟩
  have hnz : u0 ≠ 0 ∨ u1 ≠ 0 ∨ u2 ≠ 0 ∨ u3 ≠ 0 ∨ u4 ≠ 0 ∨ u5 ≠ 0 ∨ u6 ≠ 0 := by
    by_contra hall; push Not at hall
    rcases hall with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; norm_num at hsos
  rcases hnz with h | h | h | h | h | h | h
  · have h1 := int_sq_eq_one_of_ne_zero (by linarith) h
    have z1 := int_sq_eq_zero_of_le_zero (z := u1) (by linarith)
    have z2 := int_sq_eq_zero_of_le_zero (z := u2) (by linarith)
    have z3 := int_sq_eq_zero_of_le_zero (z := u3) (by linarith)
    have z4 := int_sq_eq_zero_of_le_zero (z := u4) (by linarith)
    have z5 := int_sq_eq_zero_of_le_zero (z := u5) (by linarith)
    have z6 := int_sq_eq_zero_of_le_zero (z := u6) (by linarith)
    rcases int_sq_le_one_cases (by omega : u0 ^ 2 ≤ 1) with rfl | rfl | rfl
    · exact Or.inl ⟨rfl, z1, z2, z3, z4, z5, z6⟩
    · exact absurd rfl h
    · exact Or.inr (Or.inl ⟨rfl, z1, z2, z3, z4, z5, z6⟩)
  · have h1 := int_sq_eq_one_of_ne_zero (by linarith) h
    have z0 := int_sq_eq_zero_of_le_zero (z := u0) (by linarith)
    have z2 := int_sq_eq_zero_of_le_zero (z := u2) (by linarith)
    have z3 := int_sq_eq_zero_of_le_zero (z := u3) (by linarith)
    have z4 := int_sq_eq_zero_of_le_zero (z := u4) (by linarith)
    have z5 := int_sq_eq_zero_of_le_zero (z := u5) (by linarith)
    have z6 := int_sq_eq_zero_of_le_zero (z := u6) (by linarith)
    rcases int_sq_le_one_cases (by omega : u1 ^ 2 ≤ 1) with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨z0, rfl, z2, z3, z4, z5, z6⟩))
    · exact absurd rfl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨z0, rfl, z2, z3, z4, z5, z6⟩)))
  · have h1 := int_sq_eq_one_of_ne_zero (by linarith) h
    have z0 := int_sq_eq_zero_of_le_zero (z := u0) (by linarith)
    have z1 := int_sq_eq_zero_of_le_zero (z := u1) (by linarith)
    have z3 := int_sq_eq_zero_of_le_zero (z := u3) (by linarith)
    have z4 := int_sq_eq_zero_of_le_zero (z := u4) (by linarith)
    have z5 := int_sq_eq_zero_of_le_zero (z := u5) (by linarith)
    have z6 := int_sq_eq_zero_of_le_zero (z := u6) (by linarith)
    rcases int_sq_le_one_cases (by omega : u2 ^ 2 ≤ 1) with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z0, z1, rfl, z3, z4, z5, z6⟩))))
    · exact absurd rfl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z0, z1, rfl, z3, z4, z5, z6⟩)))))
  · have h1 := int_sq_eq_one_of_ne_zero (by linarith) h
    have z0 := int_sq_eq_zero_of_le_zero (z := u0) (by linarith)
    have z1 := int_sq_eq_zero_of_le_zero (z := u1) (by linarith)
    have z2 := int_sq_eq_zero_of_le_zero (z := u2) (by linarith)
    have z4 := int_sq_eq_zero_of_le_zero (z := u4) (by linarith)
    have z5 := int_sq_eq_zero_of_le_zero (z := u5) (by linarith)
    have z6 := int_sq_eq_zero_of_le_zero (z := u6) (by linarith)
    rcases int_sq_le_one_cases (by omega : u3 ^ 2 ≤ 1) with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨z0, z1, z2, rfl, z4, z5, z6⟩))))))
    · exact absurd rfl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨z0, z1, z2, rfl, z4, z5, z6⟩)))))))
  · have h1 := int_sq_eq_one_of_ne_zero (by linarith) h
    have z0 := int_sq_eq_zero_of_le_zero (z := u0) (by linarith)
    have z1 := int_sq_eq_zero_of_le_zero (z := u1) (by linarith)
    have z2 := int_sq_eq_zero_of_le_zero (z := u2) (by linarith)
    have z3 := int_sq_eq_zero_of_le_zero (z := u3) (by linarith)
    have z5 := int_sq_eq_zero_of_le_zero (z := u5) (by linarith)
    have z6 := int_sq_eq_zero_of_le_zero (z := u6) (by linarith)
    rcases int_sq_le_one_cases (by omega : u4 ^ 2 ≤ 1) with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨z0, z1, z2, z3, rfl, z5, z6⟩))))))))
    · exact absurd rfl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨z0, z1, z2, z3, rfl, z5, z6⟩)))))))))
  · have h1 := int_sq_eq_one_of_ne_zero (by linarith) h
    have z0 := int_sq_eq_zero_of_le_zero (z := u0) (by linarith)
    have z1 := int_sq_eq_zero_of_le_zero (z := u1) (by linarith)
    have z2 := int_sq_eq_zero_of_le_zero (z := u2) (by linarith)
    have z3 := int_sq_eq_zero_of_le_zero (z := u3) (by linarith)
    have z4 := int_sq_eq_zero_of_le_zero (z := u4) (by linarith)
    have z6 := int_sq_eq_zero_of_le_zero (z := u6) (by linarith)
    rcases int_sq_le_one_cases (by omega : u5 ^ 2 ≤ 1) with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨z0, z1, z2, z3, z4, rfl, z6⟩))))))))))
    · exact absurd rfl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨z0, z1, z2, z3, z4, rfl, z6⟩)))))))))))
  · have h1 := int_sq_eq_one_of_ne_zero (by linarith) h
    have z0 := int_sq_eq_zero_of_le_zero (z := u0) (by linarith)
    have z1 := int_sq_eq_zero_of_le_zero (z := u1) (by linarith)
    have z2 := int_sq_eq_zero_of_le_zero (z := u2) (by linarith)
    have z3 := int_sq_eq_zero_of_le_zero (z := u3) (by linarith)
    have z4 := int_sq_eq_zero_of_le_zero (z := u4) (by linarith)
    have z5 := int_sq_eq_zero_of_le_zero (z := u5) (by linarith)
    rcases int_sq_le_one_cases (by omega : u6 ^ 2 ≤ 1) with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl ⟨z0, z1, z2, z3, z4, z5, rfl⟩))))))))))))
    · exact absurd rfl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr ⟨z0, z1, z2, z3, z4, z5, rfl⟩))))))))))))

private theorem e8_quad_sos_a0_two {a : (CartanMatrix.E 8).normTwoShell} (h0 : a.1 0 = 2) :
    (a.1 7 - 1) ^ 2 + (a.1 6 - a.1 7 - 1) ^ 2 + (a.1 5 - a.1 6 - 1) ^ 2 +
      (a.1 4 - a.1 5 - 1) ^ 2 + (a.1 3 - a.1 4 - 1) ^ 2 +
      (a.1 1 + a.1 2 - a.1 3 - 1) ^ 2 + (a.1 1 - a.1 2 + 1) ^ 2 = 1 := by
  have h := _root_.Matrix.mem_normTwoShell.mp a.2; rw [e8_quad_eq, h0] at h; linarith

private theorem e8_node0_g2_classify {a : (CartanMatrix.E 8).normTwoShell} (h0 : a.1 0 = 2) :
    a.1 ∈ e8Node0G2.map (vecOfList 8) := by
  have hmem : ∀ (x1 x2 x3 x4 x5 x6 x7 : ℤ),
      [2, x1, x2, x3, x4, x5, x6, x7] ∈ e8Node0G2 →
      a.1 1 = x1 → a.1 2 = x2 → a.1 3 = x3 → a.1 4 = x4 →
      a.1 5 = x5 → a.1 6 = x6 → a.1 7 = x7 →
      a.1 ∈ e8Node0G2.map (vecOfList 8) := fun x1 x2 x3 x4 x5 x6 x7 hL c1 c2 c3 c4 c5 c6 c7 ↦
    List.mem_map.mpr ⟨[2, x1, x2, x3, x4, x5, x6, x7], hL, by
      ext i; fin_cases i <;> simp [vecOfList_length_getD, h0, c1, c2, c3, c4, c5, c6, c7]⟩
  rcases sum_seven_sq_eq_one (e8_quad_sos_a0_two h0) with
    ⟨h1, h2, h3, h4, h5, h6, h7⟩ | ⟨h1, h2, h3, h4, h5, h6, h7⟩ |
    ⟨h1, h2, h3, h4, h5, h6, h7⟩ | ⟨h1, h2, h3, h4, h5, h6, h7⟩ |
    ⟨h1, h2, h3, h4, h5, h6, h7⟩ | ⟨h1, h2, h3, h4, h5, h6, h7⟩ |
    ⟨h1, h2, h3, h4, h5, h6, h7⟩ | ⟨h1, h2, h3, h4, h5, h6, h7⟩ |
    ⟨h1, h2, h3, h4, h5, h6, h7⟩ | ⟨h1, h2, h3, h4, h5, h6, h7⟩ |
    ⟨h1, h2, h3, h4, h5, h6, h7⟩ | ⟨h1, h2, h3, h4, h5, h6, h7⟩ |
    ⟨h1, h2, h3, h4, h5, h6, h7⟩ | ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · refine hmem 2 3 4 3 2 1 0 (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  · refine hmem 3 4 6 5 4 3 2 (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  · refine hmem 2 3 4 3 2 1 1 (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  · refine hmem 3 4 6 5 4 3 1 (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  · refine hmem 2 3 4 3 2 2 1 (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  · refine hmem 3 4 6 5 4 2 1 (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  · refine hmem 2 3 4 3 3 2 1 (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  · refine hmem 3 4 6 5 3 2 1 (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  · refine hmem 2 3 4 4 3 2 1 (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  · refine hmem 3 4 6 4 3 2 1 (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  · refine hmem 2 3 5 4 3 2 1 (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  · refine hmem 3 4 5 4 3 2 1 (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  · refine hmem 2 4 5 4 3 2 1 (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  · refine hmem 3 3 5 4 3 2 1 (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega

private theorem e8_node0_inj_iter {ht : DynkinType.E8.Valid}
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (m : ℕ) (wRoots ord targets : List (List ℤ))
    (hwr : wRoots.all (eIsRoot 8) = true)
    (hord : ord.all (fun r ↦ eIsRoot 8 r && decide (r.getD 0 0 = 2)) = true)
    (hcov : e8Node0G2.all (fun r ↦ decide (r ∈ ord)) = true)
    (hnodup : ord.Nodup)
    (hlen_ot : ord.length = targets.length)
    (hvi : (e8Node0Imgs m wRoots ord).all (ShellSpec.Valid 8) = true)
    (hvt : checkValidRoots 8 targets = true)
    (htri : checkTriangular (e8Node0Imgs m wRoots ord) targets = true)
    (W : K ⊗[ℚ] DynkinType.E8.lieAlgebra ht)
    (hW : e8Phi K ht W = evalShellK K (CartanMatrix.E 8) (e8SumSpec wRoots))
    (y : gradeSubmodule .E8 ht e8I0 2 K)
    (hy : (LieAlgebra.ad K _ W ^ m) y.1 = 0) : y = 0 := by
  let φ := e8Phi K ht
  let sb := shellBasis (CartanMatrix.E 8) K
  let rootOf : Fin ord.length → (CartanMatrix.E 8).normTwoShell := fun k ↦
    have hk := Bool.and_eq_true _ _ |>.mp
      (List.all_eq_true.mp hord (ord.get k) (List.get_mem _ k))
    ⟨vecOfList 8 (ord.get k), ((eIsRoot_eq_true_iff 8 _).mp hk.1).2⟩
  let mkG2 : Fin ord.length → gradeSubmodule .E8 ht e8I0 2 K := fun k ↦
    have hk := Bool.and_eq_true _ _ |>.mp
      (List.all_eq_true.mp hord (ord.get k) (List.get_mem _ k))
    ⟨φ.symm (shellRoot (CartanMatrix.E 8) K (rootOf k)),
      e8_shellRoot_mem_grade K ht e8I0 2 (rootOf k) (of_decide_eq_true hk.2)⟩
  let c : Fin ord.length → K := fun k ↦ sb.repr (φ y.1) (.inr (rootOf k))
  have hy_eq : y = ∑ k : Fin ord.length, c k • mkG2 k := by
    apply Subtype.ext; apply φ.injective
    obtain ⟨hcart, hroot⟩ := (shell_mem_gradeSubmodule_iff (ht := ht) K (CartanMatrix.E 8)
      (hB := instFactPosDefE8) (hev := instFactEvenDiagE 8) (CartanMatrix.E_diag 8)
      (CartanMatrix.E_off_diag_nonpos 8) e8_hCM e8I0 2 y.1).mp y.2
    rw [Submodule.coe_sum, map_sum]
    change φ y.1 = ∑ k : Fin ord.length, φ (c k • mkG2 k).1
    have hsum_val : ∑ k : Fin ord.length, φ (c k • mkG2 k).1 =
        ∑ k : Fin ord.length, c k • shellRoot (CartanMatrix.E 8) K (rootOf k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [SetLike.val_smul, map_smul]; exact congrArg (c k • ·) (LieEquiv.apply_symm_apply φ _)
    rw [hsum_val]; apply sb.repr.injective; ext (q | a)
    · have hcq : sb.repr (φ y.1) (.inl q) = 0 := hcart (by decide) q
      rw [hcq, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, shellBasis_repr_shellRoot_inl, mul_zero]
    · rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      by_cases ha : a.1 e8I0 = 2
      · obtain ⟨r, hr_g2, hr_eq⟩ := List.mem_map.mp (e8_node0_g2_classify ha)
        have hr_ord : r ∈ ord := of_decide_eq_true (List.all_eq_true.mp hcov r hr_g2)
        obtain ⟨j, hj⟩ := List.mem_iff_get.mp hr_ord
        have ha_eq : a = rootOf j := Subtype.ext (by rw [← hr_eq, ← hj])
        rw [ha_eq]
        have hterm : ∀ k : Fin ord.length,
            sb.repr (c k • shellRoot (CartanMatrix.E 8) K (rootOf k)) (.inr (rootOf j)) =
              if k = j then c j else 0 := by
          intro k
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul, shellBasis_repr_shellRoot_inr]
          have hk_r := (Bool.and_eq_true _ _ |>.mp
            (List.all_eq_true.mp hord (ord.get k) (List.get_mem _ k))).1
          have hj_r := (Bool.and_eq_true _ _ |>.mp
            (List.all_eq_true.mp hord (ord.get j) (List.get_mem _ j))).1
          have hiff : rootOf k = rootOf j ↔ k = j := by
            rw [Subtype.ext_iff, vecOfList_eq_iff ((eIsRoot_eq_true_iff 8 _).mp hk_r).1
              ((eIsRoot_eq_true_iff 8 _).mp hj_r).1, List.Nodup.get_inj_iff hnodup]
          by_cases hkj : k = j
          · subst hkj; simp
          · have hne := mt hiff.mp hkj; simp [hne, hkj]
        simp_rw [hterm]; simp [c]
      · have hra : sb.repr (φ y.1) (.inr a) = 0 := hroot a ha
        rw [hra]; symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, shellBasis_repr_shellRoot_inr]
        have hk := Bool.and_eq_true _ _ |>.mp
          (List.all_eq_true.mp hord (ord.get k) (List.get_mem _ k))
        have hne : rootOf k ≠ a := fun heq ↦ ha (by rw [← heq]; exact of_decide_eq_true hk.2)
        simp [hne]
  let xs : List (gradeSubmodule .E8 ht e8I0 2 K) := (List.finRange ord.length).map mkG2
  let f : gradeSubmodule .E8 ht e8I0 2 K →ₗ[K]
      (K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra (CartanMatrix.E 8)) :=
    φ.toLinearMap.comp ((LieAlgebra.ad K _ W ^ m).comp (Submodule.subtype _))
  have hlen_xs : xs.length = targets.length := by
    simp only [xs, List.length_map, List.length_finRange, hlen_ot]
  have hf0 : f (∑ k : Fin targets.length,
      c ⟨k.1, by omega⟩ • xs.get ⟨k.1, by omega⟩) = 0 := by
    have hsum_eq : (∑ k : Fin targets.length,
          c ⟨k.1, by omega⟩ • xs.get ⟨k.1, by omega⟩) =
        ∑ k : Fin ord.length, c k • mkG2 k :=
      Finset.sum_equiv (finCongr hlen_ot.symm) (fun _ ↦ by simp) fun k _ ↦ by
        simp only [xs, List.get_eq_getElem, List.getElem_map, List.getElem_finRange]; rfl
    rw [hsum_eq, ← hy_eq]
    change φ ((LieAlgebra.ad K _ W ^ m) y.1) = 0
    rw [hy, map_zero]
  have h0 := injective_on_span_of_checkTriangular K f xs (e8Node0Imgs m wRoots ord) targets
    hlen_xs hvi hvt htri (fun k ↦ by
      have hk_ord : k.1 < ord.length := by omega
      have hkm : k.1 < (e8Node0Imgs m wRoots ord).length := by
        simp only [e8Node0Imgs, List.length_map]; exact hk_ord
      have hkr : eIsRoot 8 (ord.get ⟨k.1, hk_ord⟩) = true :=
        (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hord _ (List.get_mem _ _))).1
      have hyk : φ (mkG2 ⟨k.1, hk_ord⟩).1 =
          evalShellK K (CartanMatrix.E 8) (rootSpec 8 (ord.get ⟨k.1, hk_ord⟩)) := by
        rw [evalShellK_rootSpec K hkr]; exact LieEquiv.apply_symm_apply φ _
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkm, Option.getD_some]
      simp only [xs, e8Node0Imgs, List.get_eq_getElem, List.getElem_map, List.getElem_finRange]
      change φ ((LieAlgebra.ad K _ W ^ m) (mkG2 ⟨k.1, hk_ord⟩).1) = _
      rw [e8_ad_pow_apply, hW, hyk, ← evalShellK_iterBracketSpec K m (e8SumSpec_valid hwr)
        (rootSpec_valid hkr)]
      congr 1) (fun k ↦ c ⟨k.1, by omega⟩) hf0
  rw [hy_eq]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [h0 ⟨k.1, by omega⟩, zero_smul]

private theorem e8_node0_not_three {ht : DynkinType.E8.Valid}
    (D : DynkinType.ChevalleyDatum .E8 ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    ¬ IsGenericallyTransitiveOnFlag D K ({e8I0}ᶜ) 3 := by
  let φ := e8Phi K ht
  have h5 : ∀ γ : Fin DynkinType.E8.numRoots, |rootCoord .E8 ht γ e8I0| ≤ 2 := by
    refine shell_abs_rootCoord_le (ht := ht) K (CartanMatrix.E 8) (hB := instFactPosDefE8)
      (hev := instFactEvenDiagE 8) (CartanMatrix.E_diag 8) (CartanMatrix.E_off_diag_nonpos 8)
      e8_hCM e8I0 (by omega) fun a ↦ ?_
    have hsq := abs_coord_le_of_dualVec (B := CartanMatrix.E 8) instFactPosDefE8.out
      (i := e8I0) (w := ![4, 5, 7, 10, 8, 6, 4, 2]) (d := 1) (by omega) e8_dual_i0 a
    have h8 : a.1 e8I0 ^ 2 ≤ 8 := by change 1 * a.1 e8I0 ^ 2 ≤ 2 * 4 at hsq; omega
    rw [abs_le]; constructor <;> nlinarith
  have h2_nonempty : ∃ γ : Fin DynkinType.E8.numRoots, rootCoord .E8 ht γ e8I0 = 2 := by
    let aθ : (CartanMatrix.E 8).normTwoShell :=
      ⟨vecOfList 8 e8HighestRoot,
        ((eIsRoot_eq_true_iff 8 e8HighestRoot).mp e8_highestRoot_isRoot).2⟩
    exact shell_exists_rootCoord_eq (ht := ht) K (CartanMatrix.E 8) (hB := instFactPosDefE8)
      (hev := instFactEvenDiagE 8) (CartanMatrix.E_diag 8) (CartanMatrix.E_off_diag_nonpos 8)
      e8_hCM e8I0 (by decide) aθ rfl
  have hW1_c := e8_node0_W1_check
  simp only [Bool.and_eq_true] at hW1_c
  have hW1_r : e8Node0W1.all (eIsRoot 8) = true :=
    List.all_eq_true.mpr fun r hr ↦
      (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hW1_c.1.1.1.1.1 r hr)).1
  let W₁ : gradeSubmodule .E8 ht e8I0 (-1) K :=
    ⟨φ.symm (evalShellK K (CartanMatrix.E 8) (e8SumSpec e8Node0W1)),
      e8SumSpec_mem_grade K ht e8I0 (-1) hW1_c.1.1.1.1.1⟩
  have hY2_c := e8_node0_Y2_check
  simp only [Bool.and_eq_true] at hY2_c
  have hY2_r : e8Node0Y2.all (eIsRoot 8) = true :=
    List.all_eq_true.mpr fun r hr ↦
      (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hY2_c.1.1.1.1.1 r hr)).1
  let Y₂ : gradeSubmodule .E8 ht e8I0 (-2) K :=
    ⟨φ.symm (evalShellK K (CartanMatrix.E 8) (e8SumSpec e8Node0Y2)),
      e8SumSpec_mem_grade K ht e8I0 (-2) hY2_c.1.1.1.1.1⟩
  refine not_isGenericallyTransitiveOnFlag_three_of_fiveGrading_injective K D h5
    (e8_hself ht e8I0) h2_nonempty W₁
    (fun y hy ↦ e8_node0_inj_iter K 4 e8Node0W1 e8Node0W1Ord e8Node0W1Targets hW1_r
      hW1_c.1.1.1.1.2 hW1_c.1.1.1.2 e8_node0_W1Ord_nodup rfl hW1_c.1.1.2 hW1_c.1.2 hW1_c.2 W₁.1
      (LieEquiv.apply_symm_apply φ _) y (by rw [e8_ad_pow_four_apply]; exact hy))
    Y₂ (fun y hy ↦ e8_node0_inj_iter K 2 e8Node0Y2 e8Node0Y2Ord e8Node0Y2Targets hY2_r
      hY2_c.1.1.1.1.2 hY2_c.1.1.1.2 e8_node0_Y2Ord_nodup rfl hY2_c.1.1.2 hY2_c.1.2 hY2_c.2 Y₂.1
      (LieEquiv.apply_symm_apply φ _) y (by rw [e8_ad_pow_two_apply]; exact hy))

/-! ### Section 5: Main Type $E_8$ Classification Theorem -/

/-- **Type $E_8$ Popov classification**: over an algebraically closed field $K$ of characteristic
zero, a Chevalley group of type $E_8$ satisfies
`IsGenericallyTransitiveOnFlag D K ({i}ᶜ) n ↔`
`n ≤ 2 ∨ DynkinType.E8.InPopovMaximalParabolicTable n (i.1 + 1)` on the maximal-parabolic flag
variety $E_8 / P_{\{i\}^c}$ (omitting Bourbaki simple root $i + 1$), which is equivalent to
$n \le 2$ since the Popov table is empty for type $E_8$. -/
theorem popov_typeE8_iff {ht : DynkinType.E8.Valid} (D : DynkinType.ChevalleyDatum .E8 ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (i : Fin DynkinType.E8.rank) (n : ℕ) :
    IsGenericallyTransitiveOnFlag D K ({i}ᶜ) n ↔
      n ≤ 2 ∨ DynkinType.E8.InPopovMaximalParabolicTable n (i.1 + 1) := by
  simp only [not_inPopovMaximalParabolicTable_E8, or_false]
  constructor
  · intro hgen
    by_contra hgt
    have hn3 : 3 ≤ n := by omega
    have h3 : IsGenericallyTransitiveOnFlag D K ({i}ᶜ) 3 :=
      isGenericallyTransitiveOnFlag_mono_nat D hn3 hgen
    have hdim83 : ∀ (j : Fin DynkinType.E8.rank) (rs : List (List ℤ)),
        rs.length = 83 → checkNegRootsList 8 j.1 rs = true →
        ¬ IsGenericallyTransitiveOnFlag D K ({j}ᶜ) 3 := fun j rs hlen hchk h3j ↦ by
      have hdim := dim_bound_of_isGenericallyTransitiveOnFlag D K ({j}ᶜ) 3 h3j
      have hcard := shell_card_negRoots_ge_of_checkNegRootsList (ht := ht) K (CartanMatrix.E 8)
        (hB := instFactPosDefE8) (hev := instFactEvenDiagE 8) (CartanMatrix.E_diag 8)
        (CartanMatrix.E_off_diag_nonpos 8) e8_hCM rfl j rs hchk
      rw [hlen] at hcard
      simp only [DynkinType.rank_E8, DynkinType.numRoots_E8] at hdim
      have hle : 3 * 83 ≤ 8 + 240 := (Nat.mul_le_mul_left 3 hcard).trans hdim
      omega
    fin_cases i
    · exact e8_node0_not_three D K h3
    · exact hdim83 e8I1 e8Neg1 rfl e8_neg1_check h3
    · exact hdim83 e8I2 e8Neg2 rfl e8_neg2_check h3
    · exact hdim83 e8I3 e8Neg3 rfl e8_neg3_check h3
    · exact hdim83 e8I4 e8Neg4 rfl e8_neg4_check h3
    · exact hdim83 e8I5 e8Neg5 rfl e8_neg5_check h3
    · exact hdim83 e8I6 e8Neg6 rfl e8_neg6_check h3
    · exact e8_node7_not_three D K h3
  · intro hn
    exact isGenericallyTransitiveOnFlag_le_two D K ({i}ᶜ) hn

end TypeE8

end TauCeti.PopovProof
