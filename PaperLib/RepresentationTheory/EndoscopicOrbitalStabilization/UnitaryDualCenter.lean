/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Langlands.DualGroup
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
public import TauCeti.NumberTheory.NumberField.LocalGlobal.AbsoluteGaloisGroup
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality

import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.FieldTheory.KrullTopology
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unitary Dual Centers, Connected Components, and Vanishing of Tate–Shafarevich Kernels

Constructs the pinned Langlands dual group $({}^L U(n))$-involution on $\mathrm{GL}_n(\mathbb{C})$,
computes $|\pi_0(Z(\widehat{G})^\Gamma)|$ for $G = U_{E/F}(n)$, $U_{E/F}(n_1) \times U_{E/F}(n_2)$,
and $\mathrm{Res}_{E/F}\mathrm{GL}_n$ ($2$, $4$, and $1$ respectively), and proves Kottwitz's
vanishing theorem $\ker^1(F, Z(\widehat{G})) = 0$ via Chebotarev density unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `AutomorphicForm.unitaryDualAntiDiag`, `AutomorphicForm.unitaryDualPinnedInvolution`,
  `AutomorphicForm.center_gl_eq_range_scalar`, `AutomorphicForm.dualCenterFixed`,
  `AutomorphicForm.natCard_connectedComponents_dualCenterFixed`,
  `AutomorphicForm.natCard_connectedComponents_prodDualCenterFixed`,
  `AutomorphicForm.natCard_connectedComponents_resGLDualCenterFixed`.
* `AutomorphicForm.quadGalSign`, `AutomorphicForm.UnitaryDualCenterPoint`,
  `AutomorphicForm.ker1UnitaryDualCenter_eq_bot`,
  `AutomorphicForm.ker1ProdUnitaryDualCenter_eq_bot`,
  `AutomorphicForm.ResGLDualCenterPoint`, `AutomorphicForm.ker1ResGLDualCenter_eq_bot`.
-/

public section

open scoped BigOperators Matrix MatrixGroups

namespace AutomorphicForm

/-! ### 1. Pinned Dual Group `GL_n(ℂ)` for `U(n)`, Center, and `π₀(Z(Ĝ)^Γ)` -/

section DualCenterAndPi0

/-- Anti-diagonal alternating sign matrix $J_n$ on $\mathrm{Fin}\,n$ with
$(J_n)_{i, j} = (-1)^i$ when $i + j + 1 = n$ and $0$ otherwise. -/
@[expose] noncomputable def unitaryDualAntiDiagMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if i.1 + j.1 + 1 = n then (-1 : ℂ) ^ i.1 else 0

theorem unitaryDualAntiDiagMatrix_def (n : ℕ) :
    unitaryDualAntiDiagMatrix n =
      Matrix.of fun i j ↦ if i.1 + j.1 + 1 = n then (-1 : ℂ) ^ i.1 else 0 := rfl

@[simp, grind =]
theorem unitaryDualAntiDiagMatrix_apply (n : ℕ) (i j : Fin n) :
    unitaryDualAntiDiagMatrix n i j = if i.1 + j.1 + 1 = n then (-1 : ℂ) ^ i.1 else 0 := rfl

private lemma antiDiag_mul_rev_sign (n : ℕ) :
    unitaryDualAntiDiagMatrix n *
      Matrix.of (fun i j : Fin n ↦ if i.1 + j.1 + 1 = n then (-1 : ℂ) ^ j.1 else 0) = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    have hk0 : n - 1 - i.1 < n := by omega
    let k₀ : Fin n := ⟨n - 1 - i.1, hk0⟩
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single k₀]
    · have hik : i.1 + k₀.1 + 1 = n := by dsimp [k₀]; omega
      have hki : k₀.1 + i.1 + 1 = n := by dsimp [k₀]; omega
      simp only [unitaryDualAntiDiagMatrix_apply, Matrix.of_apply, hik, hki, ↓reduceIte]
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    · intro k _ hk
      have hne : ¬(i.1 + k.1 + 1 = n) := fun h ↦ hk (Fin.ext (by dsimp [k₀]; omega))
      simp [unitaryDualAntiDiagMatrix_apply, hne]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  · simp only [hij, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by
      by_cases h1 : i.1 + k.1 + 1 = n
      · have h2 : ¬(k.1 + j.1 + 1 = n) := fun h ↦ hij (Fin.ext (by omega))
        simp [unitaryDualAntiDiagMatrix_apply, h1, h2]
      · simp [unitaryDualAntiDiagMatrix_apply, h1]

private lemma rev_sign_mul_antiDiag (n : ℕ) :
    Matrix.of (fun i j : Fin n ↦ if i.1 + j.1 + 1 = n then (-1 : ℂ) ^ j.1 else 0) *
      unitaryDualAntiDiagMatrix n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    have hk0 : n - 1 - i.1 < n := by omega
    let k₀ : Fin n := ⟨n - 1 - i.1, hk0⟩
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single k₀]
    · have hik : i.1 + k₀.1 + 1 = n := by dsimp [k₀]; omega
      have hki : k₀.1 + i.1 + 1 = n := by dsimp [k₀]; omega
      simp only [unitaryDualAntiDiagMatrix_apply, Matrix.of_apply, hik, hki, ↓reduceIte]
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    · intro k _ hk
      have hne : ¬(i.1 + k.1 + 1 = n) := fun h ↦ hk (Fin.ext (by dsimp [k₀]; omega))
      simp [unitaryDualAntiDiagMatrix_apply, hne]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  · simp only [hij, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by
      by_cases h1 : i.1 + k.1 + 1 = n
      · have h2 : ¬(k.1 + j.1 + 1 = n) := fun h ↦ hij (Fin.ext (by omega))
        simp [unitaryDualAntiDiagMatrix_apply, h1, h2]
      · simp [unitaryDualAntiDiagMatrix_apply, h1]

/-- Invertible anti-diagonal pinning matrix $J_n \in \mathrm{GL}_n(\mathbb{C})$. -/
noncomputable def unitaryDualAntiDiag (n : ℕ) : GL (Fin n) ℂ where
  val := unitaryDualAntiDiagMatrix n
  inv := Matrix.of fun i j ↦ if i.1 + j.1 + 1 = n then (-1 : ℂ) ^ j.1 else 0
  val_inv := antiDiag_mul_rev_sign n
  inv_val := rev_sign_mul_antiDiag n

@[simp, grind =]
theorem coe_unitaryDualAntiDiag (n : ℕ) :
    (unitaryDualAntiDiag n : Matrix (Fin n) (Fin n) ℂ) = unitaryDualAntiDiagMatrix n := (rfl)

/-- $J_n^2 = (-1)^{n-1} I_n$ in $\mathrm{GL}_n(\mathbb{C})$. -/
theorem unitaryDualAntiDiag_sq_eq_scalar (n : ℕ) :
    (unitaryDualAntiDiag n : GL (Fin n) ℂ) * unitaryDualAntiDiag n =
      Matrix.GeneralLinearGroup.scalar (Fin n) ((-1 : ℂˣ) ^ (n - 1)) := by
  apply Units.ext; ext i j
  rw [Matrix.GeneralLinearGroup.coe_mul, coe_unitaryDualAntiDiag,
    Matrix.GeneralLinearGroup.coe_scalar]
  simp only [Matrix.mul_apply, unitaryDualAntiDiagMatrix_apply, Matrix.scalar_apply,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  by_cases hij : i = j
  · subst hij
    have hk0 : n - 1 - i.1 < n := by omega
    let k₀ : Fin n := ⟨n - 1 - i.1, hk0⟩
    rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single k₀]
    · have hik : i.1 + k₀.1 + 1 = n := by dsimp [k₀]; omega
      have hki : k₀.1 + i.1 + 1 = n := by dsimp [k₀]; omega
      simp only [hik, hki, ↓reduceIte]
      rw [← pow_add]
      congr 1; dsimp [k₀]; omega
    · intro k _ hk
      have hne : ¬(i.1 + k.1 + 1 = n) := fun h ↦ hk (Fin.ext (by dsimp [k₀]; omega))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  · rw [Matrix.diagonal_apply_ne _ hij]
    exact Finset.sum_eq_zero fun k _ ↦ by
      by_cases h1 : i.1 + k.1 + 1 = n
      · have h2 : ¬(k.1 + j.1 + 1 = n) := fun h ↦ hij (Fin.ext (by omega))
        simp [h1, h2]
      · simp [h1]

/-- Inverse-transpose of the pinning matrix $J_n$ equals $J_n$ itself (since $J_n^\top = J_n^{-1}$).
-/
theorem transpose_inv_unitaryDualAntiDiag (n : ℕ) :
    (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n)
      (unitaryDualAntiDiag n)⁻¹).unop = unitaryDualAntiDiag n := by
  apply Units.ext; ext i j
  change (unitaryDualAntiDiag n)⁻¹.1 j i = (unitaryDualAntiDiag n).1 i j
  simp only [unitaryDualAntiDiag, unitaryDualAntiDiagMatrix_apply]
  change (if j.1 + i.1 + 1 = n then (-1 : ℂ) ^ i.1 else 0) =
    if i.1 + j.1 + 1 = n then (-1 : ℂ) ^ i.1 else 0
  rw [add_comm j.1 i.1]

/-- Inverse-transpose automorphism $g \mapsto (g^\top)^{-1}$ on $\mathrm{GL}_n(\mathbb{C})$. -/
noncomputable def glInvTransposeAut (n : ℕ) : MulAut (GL (Fin n) ℂ) where
  toFun g := ((Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n) g).unop)⁻¹
  invFun g := ((Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n) g).unop)⁻¹
  left_inv g := by
    have h2 : (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n)
        (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n) g).unop).unop = g :=
      Units.ext (by ext i j; rfl)
    have h1 : (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n)
        ((Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n) g).unop)⁻¹).unop = g⁻¹ := by
      have h3 : (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n)
          ((Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n) g).unop)⁻¹).unop =
          ((Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n)
            (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n) g).unop).unop)⁻¹ := by
        rw [map_inv]; rfl
      rw [h3, h2]
    change ((Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n)
      ((Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n) g).unop)⁻¹).unop)⁻¹ = g
    rw [h1, inv_inv]
  right_inv g := by
    have h2 : (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n)
        (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n) g).unop).unop = g :=
      Units.ext (by ext i j; rfl)
    have h1 : (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n)
        ((Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n) g).unop)⁻¹).unop = g⁻¹ := by
      have h3 : (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n)
          ((Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n) g).unop)⁻¹).unop =
          ((Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n)
            (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n) g).unop).unop)⁻¹ := by
        rw [map_inv]; rfl
      rw [h3, h2]
    change ((Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n)
      ((Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n) g).unop)⁻¹).unop)⁻¹ = g
    rw [h1, inv_inv]
  map_mul' a b := by
    rw [map_mul]
    exact mul_inv_rev _ _

@[simp, grind =]
theorem coe_glInvTransposeAut_apply (n : ℕ) (g : GL (Fin n) ℂ) :
    (glInvTransposeAut n g : Matrix (Fin n) (Fin n) ℂ) =
      ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᵀ := by
  have hm : ((Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n) g).unop)⁻¹ =
      (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n) g⁻¹).unop := by
    rw [map_inv]; rfl
  have hg : glInvTransposeAut n g =
      ((Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n) g).unop)⁻¹ := (rfl)
  rw [hg, hm]
  rfl

@[simp]
theorem glInvTransposeAut_involutive (n : ℕ) (g : GL (Fin n) ℂ) :
    glInvTransposeAut n (glInvTransposeAut n g) = g :=
  (glInvTransposeAut n).left_inv g

/-- Pinned Galois involution $\theta_n(g) = J_n (g^\top)^{-1} J_n^{-1}$ on the dual group
$\widehat{U(n)} = \mathrm{GL}_n(\mathbb{C})$. -/
noncomputable def unitaryDualPinnedInvolution (n : ℕ) : MulAut (GL (Fin n) ℂ) :=
  (glInvTransposeAut n).trans (MulAut.conj (unitaryDualAntiDiag n))

theorem unitaryDualPinnedInvolution_def (n : ℕ) :
    unitaryDualPinnedInvolution n =
      (glInvTransposeAut n).trans (MulAut.conj (unitaryDualAntiDiag n)) := (rfl)

theorem unitaryDualPinnedInvolution_apply (n : ℕ) (g : GL (Fin n) ℂ) :
    unitaryDualPinnedInvolution n g =
      unitaryDualAntiDiag n * glInvTransposeAut n g * (unitaryDualAntiDiag n)⁻¹ := (rfl)

@[simp]
theorem unitaryDualPinnedInvolution_apply_apply (n : ℕ) (g : GL (Fin n) ℂ) :
    unitaryDualPinnedInvolution n (unitaryDualPinnedInvolution n g) = g := by
  simp only [unitaryDualPinnedInvolution_apply]
  rw [map_mul, map_mul, map_inv, glInvTransposeAut_involutive]
  have hJ : glInvTransposeAut n (unitaryDualAntiDiag n) = unitaryDualAntiDiag n := by
    have hm : glInvTransposeAut n (unitaryDualAntiDiag n) =
        (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n) (unitaryDualAntiDiag n)⁻¹).unop := by
      have hg : glInvTransposeAut n (unitaryDualAntiDiag n) =
          ((Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n)
            (unitaryDualAntiDiag n)).unop)⁻¹ := (rfl)
      rw [hg, map_inv]; rfl
    rw [hm, transpose_inv_unitaryDualAntiDiag]
  rw [hJ]
  have hsq := unitaryDualAntiDiag_sq_eq_scalar n
  have hcomm : (unitaryDualAntiDiag n * unitaryDualAntiDiag n : GL (Fin n) ℂ) * g =
      g * (unitaryDualAntiDiag n * unitaryDualAntiDiag n) := by
    rw [hsq]
    apply Units.ext
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
      Matrix.GeneralLinearGroup.coe_scalar]
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  calc
    unitaryDualAntiDiag n * (unitaryDualAntiDiag n * g * (unitaryDualAntiDiag n)⁻¹) *
        (unitaryDualAntiDiag n)⁻¹ =
      (unitaryDualAntiDiag n * unitaryDualAntiDiag n) * g *
        (unitaryDualAntiDiag n * unitaryDualAntiDiag n)⁻¹ := by group
    _ = g * (unitaryDualAntiDiag n * unitaryDualAntiDiag n) *
        (unitaryDualAntiDiag n * unitaryDualAntiDiag n)⁻¹ := by rw [hcomm]
    _ = g := by group

/-- Scalar matrices lie in the center of $\mathrm{GL}_n(\mathbb{C})$. -/
theorem scalar_mem_center_gl (n : ℕ) (c : ℂˣ) :
    Matrix.GeneralLinearGroup.scalar (Fin n) c ∈ Subgroup.center (GL (Fin n) ℂ) := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
    Matrix.GeneralLinearGroup.coe_scalar]
  ext i j
  simp [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

/-- For $n \ge 1$, the center $Z(\mathrm{GL}_n(\mathbb{C}))$ consists precisely of scalar matrices
`c • I_n` ($c \in \mathbb{C}^\times$). -/
theorem mem_center_gl_iff {n : ℕ} (hn : 1 ≤ n) (g : GL (Fin n) ℂ) :
    g ∈ Subgroup.center (GL (Fin n) ℂ) ↔
      ∃ c : ℂˣ, g = Matrix.GeneralLinearGroup.scalar (Fin n) c := by
  refine ⟨fun hg ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ scalar_mem_center_gl n c⟩
  let i₀ : Fin n := ⟨0, hn⟩
  have hsingle_sq (i j : Fin n) (hij : i ≠ j) :
      Matrix.single i j (1 : ℂ) * Matrix.single i j (1 : ℂ) = 0 := by
    ext a b
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [Matrix.single_apply, Matrix.single_apply]
      split_ifs with h1 h2
      · exact absurd (h2.1.trans h1.2.symm) hij
      · simp
      · simp
      · simp
  have htrans (i j : Fin n) (hij : i ≠ j) :
      Matrix.single i j (1 : ℂ) * g.1 = g.1 * Matrix.single i j (1 : ℂ) := by
    let E : GL (Fin n) ℂ :=
      ⟨1 + Matrix.single i j 1, 1 - Matrix.single i j 1,
        by simp [Matrix.add_mul, Matrix.mul_sub, hsingle_sq i j hij],
        by simp [Matrix.sub_mul, Matrix.mul_add, hsingle_sq i j hij]⟩
    have hcomm := congrArg Units.val ((Subgroup.mem_center_iff.mp hg) E)
    change (1 + Matrix.single i j (1 : ℂ)) * g.1 = g.1 * (1 + Matrix.single i j (1 : ℂ)) at hcomm
    simpa [Matrix.add_mul, Matrix.mul_add] using hcomm
  have heq (i j : Fin n) (hij : i ≠ j) : g.1 i j = 0 := by
    have h := congrFun (congrFun (htrans j i hij.symm) j) j
    have hL : (Matrix.single j i (1 : ℂ) * g.1) j j = g.1 i j := by
      simp [Matrix.mul_apply, Matrix.single_apply]
    have hR : (g.1 * Matrix.single j i (1 : ℂ)) j j = 0 := by
      simp [Matrix.mul_apply, hij]
    rw [hL, hR] at h
    exact h
  have hdiag (i : Fin n) : g.1 i i = g.1 i₀ i₀ := by
    by_cases hi : i = i₀
    · rw [hi]
    · have h := congrFun (congrFun (htrans i i₀ hi) i) i₀
      have hL : (Matrix.single i i₀ (1 : ℂ) * g.1) i i₀ = g.1 i₀ i₀ := by
        simp [Matrix.mul_apply, Matrix.single_apply]
      have hR : (g.1 * Matrix.single i i₀ (1 : ℂ)) i i₀ = g.1 i i := by
        simp [Matrix.mul_apply, Matrix.single_apply]
      rw [hL, hR] at h
      exact h.symm
  have hunit : g.1 i₀ i₀ ≠ 0 := by
    intro hz
    have hmul : (g.1 * g⁻¹.1) i₀ i₀ = 1 :=
      congrArg (fun x : GL (Fin n) ℂ ↦ x.1 i₀ i₀) (mul_inv_cancel g)
    rw [Matrix.mul_apply] at hmul
    have h0' : ∑ k : Fin n, g.1 i₀ k * g⁻¹.1 k i₀ = 0 := Finset.sum_eq_zero fun k _ ↦ by
      by_cases hk : k = i₀
      · subst hk; rw [hz, zero_mul]
      · rw [heq i₀ k (Ne.symm hk), zero_mul]
    rw [h0'] at hmul
    exact zero_ne_one hmul
  refine ⟨Units.mk0 (g.1 i₀ i₀) hunit, Units.ext ?_⟩
  ext i j
  rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Units.val_mk0]
  by_cases hij : i = j
  · subst hij; rw [Matrix.diagonal_apply_eq, hdiag i]
  · rw [Matrix.diagonal_apply_ne _ hij, heq i j hij]

/-- Characterization of $Z(\mathrm{GL}_n(\mathbb{C}))$ as the range of `scalar` for $n \ge 1$. -/
theorem center_gl_eq_range_scalar {n : ℕ} (hn : 1 ≤ n) :
    Subgroup.center (GL (Fin n) ℂ) =
      (Matrix.GeneralLinearGroup.scalar (Fin n) : ℂˣ →* GL (Fin n) ℂ).range := by
  ext g
  simp only [mem_center_gl_iff hn, MonoidHom.mem_range, eq_comm]

/-- Isomorphism $Z(\mathrm{GL}_n(\mathbb{C})) \simeq^* \mathbb{C}^\times$ for $n \ge 1$. -/
noncomputable def centerGLMulEquivUnits {n : ℕ} (hn : 1 ≤ n) :
    Subgroup.center (GL (Fin n) ℂ) ≃* ℂˣ :=
  MulEquiv.symm <|
    { toFun := fun c ↦ ⟨Matrix.GeneralLinearGroup.scalar (Fin n) c, scalar_mem_center_gl n c⟩
      invFun := fun z ↦ (mem_center_gl_iff hn z.1).mp z.2 |>.choose
      left_inv := fun c ↦ by
        have hspec := ((mem_center_gl_iff hn (Matrix.GeneralLinearGroup.scalar (Fin n) c)).mp
          (scalar_mem_center_gl n c)).choose_spec
        have hmat := congrArg (fun x : GL (Fin n) ℂ ↦ x.1 ⟨0, hn⟩ ⟨0, hn⟩) hspec
        simpa [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] using Units.ext hmat.symm
      right_inv := fun z ↦ Subtype.ext (((mem_center_gl_iff hn z.1).mp z.2).choose_spec).symm
      map_mul' := fun a b ↦ Subtype.ext (map_mul _ a b) }

/-- The pinned Galois involution acts on the center $Z(\mathrm{GL}_n(\mathbb{C}))$ by inversion:
$\theta_n(c \cdot I_n) = c^{-1} \cdot I_n$. -/
@[simp]
theorem unitaryDualPinnedInvolution_scalar (n : ℕ) (c : ℂˣ) :
    unitaryDualPinnedInvolution n (Matrix.GeneralLinearGroup.scalar (Fin n) c) =
      Matrix.GeneralLinearGroup.scalar (Fin n) c⁻¹ := by
  have hinv : glInvTransposeAut n (Matrix.GeneralLinearGroup.scalar (Fin n) c) =
      Matrix.GeneralLinearGroup.scalar (Fin n) c⁻¹ := by
    apply Units.ext; ext i j
    rw [coe_glInvTransposeAut_apply, Matrix.transpose_apply, ← map_inv,
      Matrix.GeneralLinearGroup.coe_scalar]
    simp only [Matrix.scalar_apply]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, Ne.symm hji]
  rw [unitaryDualPinnedInvolution_apply, hinv]
  have hcomm := (Subgroup.mem_center_iff.mp (scalar_mem_center_gl n c⁻¹) (unitaryDualAntiDiag n))
  rw [hcomm, mul_inv_cancel_right]

/-- Fixed-point subgroup $Z(\widehat{U(n)})^\Gamma = \{z \in Z(\mathrm{GL}_n(\mathbb{C})) \mid
\theta_n(z) = z\}$. -/
def dualCenterFixed (n : ℕ) : Subgroup (GL (Fin n) ℂ) where
  carrier := { z ∈ Subgroup.center (GL (Fin n) ℂ) | unitaryDualPinnedInvolution n z = z }
  one_mem' := ⟨Subgroup.one_mem _, map_one _⟩
  mul_mem' ha hb := ⟨Subgroup.mul_mem _ ha.1 hb.1, by rw [map_mul, ha.2, hb.2]⟩
  inv_mem' ha := ⟨Subgroup.inv_mem _ ha.1, by rw [map_inv, ha.2]⟩

@[simp, grind =]
theorem mem_dualCenterFixed_iff {n : ℕ} {z : GL (Fin n) ℂ} :
    z ∈ dualCenterFixed n ↔
      z ∈ Subgroup.center (GL (Fin n) ℂ) ∧ unitaryDualPinnedInvolution n z = z := Iff.rfl

/-- For $n \ge 1$, $Z(\widehat{U(n)})^\Gamma = \{\pm I_n\}$. -/
theorem mem_dualCenterFixed_iff_eq_one_or_neg_one {n : ℕ} (hn : 1 ≤ n) (z : GL (Fin n) ℂ) :
    z ∈ dualCenterFixed n ↔
      z = 1 ∨ z = Matrix.GeneralLinearGroup.scalar (Fin n) (-1) := by
  refine ⟨fun ⟨hzC, hzθ⟩ ↦ ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := (mem_center_gl_iff hn z).mp hzC
    rw [unitaryDualPinnedInvolution_scalar] at hzθ
    have hc : (c⁻¹ : ℂ) = c := by
      have h0 := congrArg (fun x : GL (Fin n) ℂ ↦ x.1 ⟨0, hn⟩ ⟨0, hn⟩) hzθ
      rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.scalar_apply] at h0
      simpa using h0
    have hc2 : (c : ℂ) ^ 2 = 1 := by
      calc (c : ℂ) ^ 2 = (c : ℂ) * (c : ℂ) := sq _
        _ = (c : ℂ) * (c⁻¹ : ℂ) := by rw [hc]
        _ = 1 := by simp
    rcases sq_eq_one_iff.mp hc2 with h1 | hm1
    · left; exact Units.ext (by ext i j; simp [Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.scalar_apply, h1, Matrix.diagonal_apply, Matrix.one_apply])
    · right; congr 1; exact Units.ext hm1
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · refine ⟨scalar_mem_center_gl n (-1), ?_⟩
      rw [unitaryDualPinnedInvolution_scalar, inv_neg, inv_one]

/-- The element $-I_n \in Z(\widehat{U(n)})^\Gamma$ is distinct from $I_n$ when $n \ge 1$. -/
theorem scalar_neg_one_ne_one {n : ℕ} (hn : 1 ≤ n) :
    Matrix.GeneralLinearGroup.scalar (Fin n) (-1 : ℂˣ) ≠ 1 := by
  intro h
  have h0 := congrArg (fun x : GL (Fin n) ℂ ↦ x.1 ⟨0, hn⟩ ⟨0, hn⟩) h
  simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] at h0
  norm_num at h0

/-- Equivalence $Z(\widehat{U(n)})^\Gamma \simeq \mathrm{Bool}$ for $n \ge 1$. -/
noncomputable def dualCenterFixedEquivBool {n : ℕ} (hn : 1 ≤ n) :
    dualCenterFixed n ≃ Bool where
  toFun z := by classical exact if z.1 = 1 then true else false
  invFun b := if b then 1 else ⟨Matrix.GeneralLinearGroup.scalar (Fin n) (-1),
    (mem_dualCenterFixed_iff_eq_one_or_neg_one hn _).mpr (Or.inr rfl)⟩
  left_inv z := by
    classical
    rcases (mem_dualCenterFixed_iff_eq_one_or_neg_one hn z.1).mp z.2 with hz | hz
    · apply Subtype.ext; simp [hz]
    · apply Subtype.ext
      dsimp only
      simp [hz, scalar_neg_one_ne_one hn]
  right_inv b := by
    classical
    cases b
    · simp [scalar_neg_one_ne_one hn]
    · simp

private lemma discreteTopology_of_finite_t1 {α : Type*} [TopologicalSpace α] [T1Space α]
    [Finite α] : DiscreteTopology α := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
  have hclosed : IsClosed ({x}ᶜ : Set α) := by
    rw [← Set.biUnion_of_singleton {x}ᶜ]
    exact Set.toFinite ({x}ᶜ : Set α) |>.isClosed_biUnion fun y _ ↦ isClosed_singleton
  have hopen := hclosed.isOpen_compl
  simp only [compl_compl] at hopen
  exact hopen

private lemma t1Space_gl (n : ℕ) : T1Space (GL (Fin n) ℂ) :=
  t1Space_of_injective_of_continuous Units.val_injective Units.continuous_val

/-- Exact component count $|\pi_0(Z(\widehat{U(n)})^\Gamma)| = 2$ for every $n \ge 1$. -/
theorem natCard_connectedComponents_dualCenterFixed {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (ConnectedComponents (dualCenterFixed n)) = 2 := by
  have : T1Space (GL (Fin n) ℂ) := t1Space_gl n
  have : Finite (dualCenterFixed n) := Finite.of_equiv Bool (dualCenterFixedEquivBool hn).symm
  have : DiscreteTopology (dualCenterFixed n) := discreteTopology_of_finite_t1
  have hbij : Function.Bijective (ConnectedComponents.mk :
      dualCenterFixed n → ConnectedComponents (dualCenterFixed n)) :=
    ⟨fun a b hab ↦ by
      have ha : b ∈ connectedComponent a :=
        (Quotient.exact hab : connectedComponent a = connectedComponent b) ▸
          mem_connectedComponent
      rw [connectedComponent_eq_singleton] at ha
      exact (Set.mem_singleton_iff.mp ha).symm,
     ConnectedComponents.surjective_coe⟩
  rw [Nat.card_congr (Equiv.ofBijective _ hbij).symm,
    Nat.card_congr (dualCenterFixedEquivBool hn), Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Fixed-point center $Z(\widehat{U(n_1) \times U(n_2)})^\Gamma =
Z(\widehat{U(n_1)})^\Gamma \times Z(\widehat{U(n_2)})^\Gamma$. -/
def prodDualCenterFixed (n₁ n₂ : ℕ) : Subgroup (GL (Fin n₁) ℂ × GL (Fin n₂) ℂ) :=
  (dualCenterFixed n₁).prod (dualCenterFixed n₂)

/-- Exact component count $|\pi_0(Z(\widehat{U(n_1) \times U(n_2)})^\Gamma)| = 4$ for
$n_1, n_2 \ge 1$. -/
theorem natCard_connectedComponents_prodDualCenterFixed {n₁ n₂ : ℕ}
    (h₁ : 1 ≤ n₁) (h₂ : 1 ≤ n₂) :
    Nat.card (ConnectedComponents (prodDualCenterFixed n₁ n₂)) = 4 := by
  have : T1Space (GL (Fin n₁) ℂ) := t1Space_gl n₁
  have : T1Space (GL (Fin n₂) ℂ) := t1Space_gl n₂
  have : Finite (dualCenterFixed n₁) := Finite.of_equiv Bool (dualCenterFixedEquivBool h₁).symm
  have : Finite (dualCenterFixed n₂) := Finite.of_equiv Bool (dualCenterFixedEquivBool h₂).symm
  have : DiscreteTopology (dualCenterFixed n₁) := discreteTopology_of_finite_t1
  have : DiscreteTopology (dualCenterFixed n₂) := discreteTopology_of_finite_t1
  let e : prodDualCenterFixed n₁ n₂ ≃ₜ dualCenterFixed n₁ × dualCenterFixed n₂ :=
    { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun y ↦ ⟨(y.1.1, y.2.1), ⟨y.1.2, y.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := Continuous.prodMk
        (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _)
        (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)
      continuous_invFun := Continuous.subtype_mk
        (Continuous.prodMk (continuous_subtype_val.comp continuous_fst)
          (continuous_subtype_val.comp continuous_snd)) _ }
  have : Finite (prodDualCenterFixed n₁ n₂) := Finite.of_equiv _ e.toEquiv.symm
  have : DiscreteTopology (prodDualCenterFixed n₁ n₂) := discreteTopology_of_finite_t1
  have hbij : Function.Bijective (ConnectedComponents.mk :
      prodDualCenterFixed n₁ n₂ → ConnectedComponents (prodDualCenterFixed n₁ n₂)) :=
    ⟨fun a b hab ↦ by
      have ha : b ∈ connectedComponent a :=
        (Quotient.exact hab : connectedComponent a = connectedComponent b) ▸
          mem_connectedComponent
      rw [connectedComponent_eq_singleton] at ha
      exact (Set.mem_singleton_iff.mp ha).symm,
     ConnectedComponents.surjective_coe⟩
  rw [Nat.card_congr (Equiv.ofBijective _ hbij).symm, Nat.card_congr e.toEquiv, Nat.card_prod,
    Nat.card_congr (dualCenterFixedEquivBool h₁), Nat.card_congr (dualCenterFixedEquivBool h₂),
    Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Fixed-point center $Z(\widehat{\mathrm{Res}_{E/F}\mathrm{GL}_n})^\Gamma =
\{(c I_n, c I_n) \mid c \in \mathbb{C}^\times\}$ under the Galois factor swap
$(g_1, g_2) \mapsto (g_2, g_1)$. -/
def resGLDualCenterFixed (n : ℕ) : Subgroup (GL (Fin n) ℂ × GL (Fin n) ℂ) where
  carrier := { p | p.1 ∈ Subgroup.center (GL (Fin n) ℂ) ∧ p.2 = p.1 }
  one_mem' := ⟨Subgroup.one_mem _, rfl⟩
  mul_mem' ha hb := ⟨Subgroup.mul_mem _ ha.1 hb.1, by simp [ha.2, hb.2]⟩
  inv_mem' ha := ⟨Subgroup.inv_mem _ ha.1, by simp [ha.2]⟩

@[simp, grind =]
theorem mem_resGLDualCenterFixed_iff {n : ℕ} {p : GL (Fin n) ℂ × GL (Fin n) ℂ} :
    p ∈ resGLDualCenterFixed n ↔ p.1 ∈ Subgroup.center (GL (Fin n) ℂ) ∧ p.2 = p.1 := Iff.rfl

private lemma connectedSpace_units_complex : ConnectedSpace ℂˣ := by
  let f : ℂ → ℂˣ := fun w ↦ Units.mk0 (Complex.exp w) (Complex.exp_ne_zero w)
  have hf_surj : Function.Surjective f := fun c ↦
    ⟨Complex.log (c : ℂ), Units.ext (Complex.exp_log c.ne_zero)⟩
  have hf_cont : Continuous f := by
    rw [Units.continuous_iff]
    refine ⟨Complex.continuous_exp, ?_⟩
    convert Complex.continuous_exp.comp continuous_neg using 1
    ext w
    simp [f, Complex.exp_neg]
  exact hf_surj.connectedSpace hf_cont

/-- Exact component count $|\pi_0(Z(\widehat{\mathrm{Res}_{E/F}\mathrm{GL}_n})^\Gamma)| = 1$
for every $n \ge 1$. -/
theorem natCard_connectedComponents_resGLDualCenterFixed {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (ConnectedComponents (resGLDualCenterFixed n)) = 1 := by
  let φ : ℂˣ → resGLDualCenterFixed n := fun c ↦
    ⟨(Matrix.GeneralLinearGroup.scalar (Fin n) c, Matrix.GeneralLinearGroup.scalar (Fin n) c),
      scalar_mem_center_gl n c, rfl⟩
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨⟨g₁, g₂⟩, hg₁, h21⟩
    obtain ⟨c, rfl⟩ := (mem_center_gl_iff hn g₁).mp hg₁
    exact ⟨c, Subtype.ext (Prod.ext rfl h21.symm)⟩
  have hcont_scalar :
      Continuous (Matrix.GeneralLinearGroup.scalar (Fin n) : ℂˣ → GL (Fin n) ℂ) := by
    rw [Units.continuous_iff]
    refine ⟨continuous_pi fun i ↦ continuous_pi fun j ↦ ?_,
      continuous_pi fun i ↦ continuous_pi fun j ↦ ?_⟩
    · by_cases hij : i = j
      · subst hij
        simpa [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] using Units.continuous_val
      · simpa [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, hij] using
          (continuous_const : Continuous fun _ : ℂˣ ↦ (0 : ℂ))
    · by_cases hij : i = j
      · subst hij
        have h : Continuous (fun u : ℂˣ ↦ (u : ℂ)⁻¹) :=
          Units.continuous_val.inv₀ fun u ↦ u.ne_zero
        simpa [← map_inv, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] using h
      · simpa [← map_inv, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, hij] using
          (continuous_const : Continuous fun _ : ℂˣ ↦ (0 : ℂ))
  have hφ_cont : Continuous φ :=
    Continuous.subtype_mk (Continuous.prodMk hcont_scalar hcont_scalar) _
  have : ConnectedSpace ℂˣ := connectedSpace_units_complex
  have : ConnectedSpace (resGLDualCenterFixed n) := hφ_surj.connectedSpace hφ_cont
  have : Subsingleton (ConnectedComponents (resGLDualCenterFixed n)) := inferInstance
  have : Nonempty (ConnectedComponents (resGLDualCenterFixed n)) := ⟨ConnectedComponents.mk 1⟩
  exact Nat.card_unique

end DualCenterAndPi0

/-! ### 2. Vanishing of `ker¹(F, Z(Ĝ))` via Chebotarev Density -/

section Ker1Vanishing

open TauCeti IsDedekindDomain
open scoped NumberField

private lemma eq_of_ne_one_of_card_two {G : Type*} [Group G] [Fintype G]
    (hc : Fintype.card G = 2) {a b : G} (ha : a ≠ 1) (hb : b ≠ 1) : a = b := by
  classical
  by_contra hne
  have h3 : ({1, a, b} : Finset G).card ≤ Fintype.card G := Finset.card_le_univ _
  have hc3 : ({1, a, b} : Finset G).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
    simp [Ne.symm ha, Ne.symm hb]
  omega

/-- The quadratic Galois character $\epsilon_{E/F} : \Gamma_F \to \{\pm 1\}$ attached to a
quadratic Galois extension $E/F$ and an $F$-embedding $\iota_E : E \hookrightarrow F^s$. -/
noncomputable def quadGalSign {F : Type*} {E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) : AbsoluteGaloisGroup F →* ℤˣ where
  toFun σ := @ite _ (ιE.restrictNormalHom σ = 1) (Classical.propDecidable _) 1 (-1)
  map_one' := by simp
  map_mul' σ τ := by
    have hcard : Fintype.card (E ≃ₐ[F] E) = 2 := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdeg]
    rw [map_mul]
    classical
    by_cases ha : ιE.restrictNormalHom σ = 1 <;> by_cases hb : ιE.restrictNormalHom τ = 1
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
    · have hab := eq_of_ne_one_of_card_two hcard ha hb
      have ha2 : ιE.restrictNormalHom σ * ιE.restrictNormalHom σ = 1 := by
        by_contra haa
        have h := eq_of_ne_one_of_card_two hcard haa ha
        exact ha (mul_right_cancel (h.trans (one_mul _).symm))
      simp [ha, ← hab, ha2]

theorem quadGalSign_apply {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) (σ : AbsoluteGaloisGroup F) :
    quadGalSign hdeg ιE σ =
      @ite _ (ιE.restrictNormalHom σ = 1) (Classical.propDecidable _) 1 (-1) := (rfl)

@[simp]
theorem quadGalSign_eq_one_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {σ : AbsoluteGaloisGroup F} :
    quadGalSign hdeg ιE σ = 1 ↔ ιE.restrictNormalHom σ = 1 := by
  classical
  rw [quadGalSign_apply]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem exists_quadGalSign_eq_neg_one {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) :
    ∃ σ : AbsoluteGaloisGroup F, quadGalSign hdeg ιE σ = -1 := by
  have hcard : Nat.card (E ≃ₐ[F] E) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, hdeg]
  have hnt : Nontrivial (E ≃ₐ[F] E) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card, hcard]
    norm_num
  obtain ⟨g, hg⟩ := exists_ne (1 : E ≃ₐ[F] E)
  obtain ⟨σ, hσ⟩ := ιE.restrictNormalHom_surjective g
  refine ⟨σ, ?_⟩
  classical
  rw [quadGalSign_apply, hσ]
  simp [hg]

private lemma ker_restrictNormalHom_eq_fixingSubgroup {F E : Type*} [Field F] [Field E]
    [Algebra F E] [IsGalois F E] (ιE : E →ₐ[F] SeparableClosure F) :
    (ιE.restrictNormalHom : AbsoluteGaloisGroup F →* (E ≃ₐ[F] E)).ker =
      ιE.fieldRange.fixingSubgroup := by
  ext σ
  simp only [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff,
    AlgEquiv.ext_iff, AlgEquiv.one_apply]
  constructor
  · intro h x hx
    obtain ⟨y, rfl⟩ := hx
    exact (AlgHom.restrictNormalHom_commutes ιE σ y).symm.trans (congrArg ιE (h y))
  · intro h y
    exact ιE.injective ((AlgHom.restrictNormalHom_commutes ιE σ y).trans (h (ιE y) ⟨y, rfl⟩))

private lemma isOpen_ker_restrictNormalHom {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] (ιE : E →ₐ[F] SeparableClosure F) :
    IsOpen ((ιE.restrictNormalHom : AbsoluteGaloisGroup F →* (E ≃ₐ[F] E)).ker :
      Set (AbsoluteGaloisGroup F)) := by
  rw [ker_restrictNormalHom_eq_fixingSubgroup]
  have hfin : FiniteDimensional F ιE.fieldRange :=
    (ιE.equivFieldRange.toLinearEquiv).finiteDimensional
  have hnorm : Normal F ιE.fieldRange := Normal.of_algEquiv ιE.equivFieldRange
  have hnhd : (ιE.fieldRange.fixingSubgroup : Set (AbsoluteGaloisGroup F)) ∈ nhds 1 :=
    (krullTopology_mem_nhds_one_iff_of_normal F (SeparableClosure F) _).mpr
      ⟨ιE.fieldRange, hfin, hnorm, Set.Subset.rfl⟩
  exact Subgroup.isOpen_of_mem_nhds _ hnhd

private lemma continuousSMul_of_factor {F E M : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] (ιE : E →ₐ[F] SeparableClosure F)
    [TopologicalSpace M] [DiscreteTopology M] [SMul (AbsoluteGaloisGroup F) M]
    (hact : ∀ (σ τ : AbsoluteGaloisGroup F) (x : M),
      ιE.restrictNormalHom (σ⁻¹ * τ) = 1 → τ • x = σ • x) :
    ContinuousSMul (AbsoluteGaloisGroup F) M where
  continuous_smul := by
    rw [continuous_def]
    intro S _
    let K : Subgroup (AbsoluteGaloisGroup F) :=
      (ιE.restrictNormalHom : AbsoluteGaloisGroup F →* (E ≃ₐ[F] E)).ker
    have hK_open : IsOpen (K : Set (AbsoluteGaloisGroup F)) := isOpen_ker_restrictNormalHom ιE
    refine isOpen_iff_mem_nhds.mpr fun ⟨σ, x⟩ hσx ↦ ?_
    have hcoset : IsOpen ((fun τ : AbsoluteGaloisGroup F ↦ σ⁻¹ * τ) ⁻¹' (K : Set _)) :=
      hK_open.preimage (continuous_const.mul continuous_id)
    refine Filter.mem_of_superset
      ((hcoset.prod (isOpen_discrete {x})).mem_nhds ⟨?_, Set.mem_singleton x⟩) ?_
    · change σ⁻¹ * σ ∈ K; simp [K]
    · rintro ⟨τ, y⟩ ⟨hτ, rfl⟩
      simpa [hact σ τ y hτ] using hσx

private lemma cocycle_eq_zero_of_tower {F E' L' M : Type*} [Field F] [NumberField F]
    [Field E'] [NumberField E'] [Field L'] [NumberField L'] [Algebra F E'] [Algebra F L']
    [Algebra E' L'] [IsScalarTower F E' L'] [IsGalois E' L']
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction (AbsoluteGaloisGroup F) M] [ContinuousSMul (AbsoluteGaloisGroup F) M]
    (ιE' : E' →ₐ[F] SeparableClosure F) (ιL : L' →ₐ[F] SeparableClosure F)
    (hact : ∀ (σ : AbsoluteGaloisGroup F) (m : M),
      (∀ z : E', σ (ιE' z) = ιE' z) → σ • m = m)
    (c : TauCeti.ContCohomology.Z1 (AbsoluteGaloisGroup F) M)
    (hx : ∀ (v : HeightOneSpectrum (𝓞 F))
      (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)),
      TauCeti.ContCohomology.explicitRes1 (AbsoluteGaloisGroup F) M
        (absoluteGaloisGroupMap τ :
          AbsoluteGaloisGroup (v.adicCompletion F) →* AbsoluteGaloisGroup F).range
        (QuotientAddGroup.mk c) = 0)
    (σ : AbsoluteGaloisGroup F) (σEL : L' ≃ₐ[E'] L')
    (hιL_E' : ∀ y : E', ιL (algebraMap E' L' y) = ιE' y)
    (hc_fix : ∀ g_glob : AbsoluteGaloisGroup F,
      (∀ z : L', g_glob (ιL z) = ιL (σEL z)) →
      (c : AbsoluteGaloisGroup F → M) σ = (c : AbsoluteGaloisGroup F → M) g_glob) :
    (c : AbsoluteGaloisGroup F → M) σ = 0 := by
  have hinf := NumberField.Chebotarev.infinite_frobeniusPrimeSet E' L' (ConjClasses.mk σEL)
  obtain ⟨u, hu⟩ := hinf.nonempty
  obtain ⟨Q, hQ⟩ := NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hu
  let v : HeightOneSpectrum (𝓞 F) := u.under (𝓞 F)
  have : u.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let w : HeightOneSpectrum (𝓞 L') :=
    ⟨Q.1, Q.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot u.ne_bot Q.1⟩
  have : w.asIdeal.LiesOver u.asIdeal := Q.2.2
  have : Q.1.IsPrime := Q.2.1
  obtain ⟨τ, hτ⟩ := AlgHom.exists_absoluteGaloisGroupMap_apply_eq_of_mem_stabilizer ιL
    (v := v) (u := u) w
  obtain ⟨g, hg⟩ := hτ σEL hQ.mem_stabilizer
  let g_glob := (absoluteGaloisGroupMap τ :
    AbsoluteGaloisGroup (v.adicCompletion F) →* AbsoluteGaloisGroup F) g
  have hg_σ : ∀ z : L', g_glob (ιL z) = ιL (σEL z) := fun z ↦ hg z
  have hloc := hx v τ
  rw [TauCeti.ContCohomology.explicitRes1_mk, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_addSubgroupOf, TauCeti.ContCohomology.mem_B1_iff,
    groupCohomology.IsCoboundary₁] at hloc
  obtain ⟨m, hm⟩ := hloc
  have hm_g := hm ⟨g_glob, ⟨g, rfl⟩⟩
  simp only [TauCeti.ContCohomology.cocyclesMap1_apply,
    TauCeti.ContinuousMonoidHom.subgroupSubtype_apply, AddMonoidHom.id_apply] at hm_g
  have hg_E : ∀ z : E', g_glob (ιE' z) = ιE' z := fun z ↦ by
    rw [← hιL_E' z, hg_σ (algebraMap E' L' z), AlgEquiv.commutes]
  rw [hc_fix g_glob hg_σ, ← hm_g]
  change g_glob • m - m = 0
  rw [hact g_glob m hg_E, sub_self]

private lemma cocycle_eq_zero_on_ker_of_ker1 {F E M : Type*} [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (ιE : E →ₐ[F] SeparableClosure F)
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [IsTopologicalAddGroup M]
    [DistribMulAction (AbsoluteGaloisGroup F) M] [ContinuousSMul (AbsoluteGaloisGroup F) M]
    (hact : ∀ (σ : AbsoluteGaloisGroup F) (m : M), ιE.restrictNormalHom σ = 1 → σ • m = m)
    (c : TauCeti.ContCohomology.Z1 (AbsoluteGaloisGroup F) M)
    (hx : ∀ (v : HeightOneSpectrum (𝓞 F))
      (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)),
      TauCeti.ContCohomology.explicitRes1 (AbsoluteGaloisGroup F) M
        (absoluteGaloisGroupMap τ :
          AbsoluteGaloisGroup (v.adicCompletion F) →* AbsoluteGaloisGroup F).range
        (QuotientAddGroup.mk c) = 0)
    {σ : AbsoluteGaloisGroup F} (hσE : ιE.restrictNormalHom σ = 1) :
    (c : AbsoluteGaloisGroup F → M) σ = 0 := by
  have hc_mem := TauCeti.ContCohomology.mem_Z1_iff.mp c.2
  have hopen : IsOpen (((c : AbsoluteGaloisGroup F → M) ⁻¹' {0}) ∩
      ((ιE.restrictNormalHom : AbsoluteGaloisGroup F →* (E ≃ₐ[F] E)).ker : Set _)) :=
    ((isOpen_discrete {0}).preimage hc_mem.1).inter (isOpen_ker_restrictNormalHom ιE)
  have hmem1 : (1 : AbsoluteGaloisGroup F) ∈ ((c : AbsoluteGaloisGroup F → M) ⁻¹' {0}) ∩
      ((ιE.restrictNormalHom : AbsoluteGaloisGroup F →* (E ≃ₐ[F] E)).ker : Set _) :=
    ⟨TauCeti.ContCohomology.map_one_of_mem_Z1 c.2,
      (ιE.restrictNormalHom : AbsoluteGaloisGroup F →* (E ≃ₐ[F] E)).ker.one_mem⟩
  obtain ⟨L, hLfin, hLnorm, hLU⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal F (SeparableClosure F) _).mp (hopen.mem_nhds hmem1)
  have hLE : ιE.fieldRange ≤ L := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L]
    refine (IntermediateField.le_fixedField_iff_le_fixingSubgroup L.fixingSubgroup
      ιE.fieldRange).mpr fun _ hσ ↦ ?_
    rw [← ker_restrictNormalHom_eq_fixingSubgroup ιE]
    exact (hLU hσ).2
  let _ : Algebra.IsSeparable F L :=
    Algebra.isSeparable_tower_bot_of_isSeparable F L (SeparableClosure F)
  have : IsGalois F L := ⟨⟩
  have : FiniteDimensional ℚ L := Module.Finite.trans F L
  have : NumberField L := ⟨⟩
  let _ : Algebra E L := ((IntermediateField.inclusion hLE).comp
    ιE.equivFieldRange.toAlgHom).toRingHom.toAlgebra
  have : IsScalarTower F E L :=
    IsScalarTower.of_algebraMap_eq fun x ↦ Subtype.ext (AlgHom.commutes ιE x).symm
  have : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
  let σL : L ≃ₐ[F] L := AlgEquiv.restrictNormalHom L σ
  have hσL_E : ∀ y : E, σL (algebraMap E L y) = algebraMap E L y := by
    intro y
    apply Subtype.ext
    have h1 := AlgEquiv.restrictNormal_commutes σ L (algebraMap E L y)
    have hval : ((algebraMap E L y : L) : SeparableClosure F) = ιE y := rfl
    have h2 : σ (ιE y) = ιE y := by
      rw [← AlgHom.restrictNormalHom_commutes ιE σ y, hσE, AlgEquiv.one_apply]
    exact h1.trans (by change σ ((algebraMap E L y : L) : SeparableClosure F) = _; rw [hval, h2])
  let σEL : L ≃ₐ[E] L := { toRingEquiv := σL.toRingEquiv, commutes' := hσL_E }
  have hact' : ∀ (τ : AbsoluteGaloisGroup F) (m : M),
      (∀ z : E, τ (ιE z) = ιE z) → τ • m = m := fun τ m hτ ↦ by
    apply hact τ m
    ext z
    exact ιE.injective ((AlgHom.restrictNormalHom_commutes ιE τ z).trans (hτ z))
  refine cocycle_eq_zero_of_tower ιE L.val hact' c hx σ σEL (fun _ ↦ rfl)
    fun g_glob hg ↦ ?_
  have hg_mem : g_glob⁻¹ * σ ∈ L.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    have h1 : g_glob z = σ z := (hg (⟨z, hz⟩ : L)).trans
      (AlgEquiv.restrictNormal_commutes σ L (⟨z, hz⟩ : L))
    change g_glob⁻¹ (σ z) = z
    rw [← h1]
    exact g_glob.symm_apply_apply z
  rw [show σ = g_glob * (g_glob⁻¹ * σ) by group, hc_mem.2 g_glob (g_glob⁻¹ * σ),
    (hLU hg_mem).1, smul_zero, zero_add]

/-- The Galois module $Z(\widehat{U(n)}) = Z(\mathrm{GL}_n(\mathbb{C}))$ equipped with the
discrete topology and the quadratic Galois action $\sigma \cdot z = z^{\epsilon_{E/F}(\sigma)}$.
-/
@[ext]
structure UnitaryDualCenterPoint {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) (n : ℕ) where
  /-- Underlying central matrix in $Z(\mathrm{GL}_n(\mathbb{C}))$. -/
  val : Subgroup.center (GL (Fin n) ℂ)

namespace UnitaryDualCenterPoint

section Instances
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
  (hdeg : Module.finrank F E = 2) (ιE : E →ₐ[F] SeparableClosure F) (n : ℕ)

instance : AddCommGroup (UnitaryDualCenterPoint hdeg ιE n) where
  add a b := ⟨a.val * b.val⟩
  add_assoc a b c := by apply UnitaryDualCenterPoint.ext; exact mul_assoc _ _ _
  zero := ⟨1⟩
  zero_add a := by apply UnitaryDualCenterPoint.ext; exact one_mul _
  add_zero a := by apply UnitaryDualCenterPoint.ext; exact mul_one _
  neg a := ⟨a.val⁻¹⟩
  neg_add_cancel a := by apply UnitaryDualCenterPoint.ext; exact inv_mul_cancel _
  add_comm a b := by
    apply UnitaryDualCenterPoint.ext; apply Subtype.ext
    exact Subgroup.mem_center_iff.mp b.val.2 a.val.1
  nsmul k a := ⟨a.val ^ k⟩
  nsmul_zero a := by apply UnitaryDualCenterPoint.ext; change a.val ^ 0 = 1; simp
  nsmul_succ k a := by apply UnitaryDualCenterPoint.ext; exact pow_succ _ _
  zsmul k a := ⟨a.val ^ k⟩
  zsmul_zero' a := by apply UnitaryDualCenterPoint.ext; change a.val ^ (0 : ℤ) = 1; simp
  zsmul_succ' k a := by
    apply UnitaryDualCenterPoint.ext
    change a.val ^ (↑(k + 1) : ℤ) = a.val ^ (k : ℤ) * a.val
    rw [zpow_natCast, zpow_natCast, pow_succ]
  zsmul_neg' k a := by
    apply UnitaryDualCenterPoint.ext
    change a.val ^ Int.negSucc k = (a.val ^ (k + 1))⁻¹
    rw [zpow_negSucc]

instance : TopologicalSpace (UnitaryDualCenterPoint hdeg ιE n) := ⊥

instance : DiscreteTopology (UnitaryDualCenterPoint hdeg ιE n) := ⟨rfl⟩

instance : IsTopologicalAddGroup (UnitaryDualCenterPoint hdeg ιE n) where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

noncomputable instance :
    DistribMulAction (AbsoluteGaloisGroup F) (UnitaryDualCenterPoint hdeg ιE n) where
  smul σ x := if quadGalSign hdeg ιE σ = 1 then x else -x
  one_smul x := by dsimp only [HSMul.hSMul, SMul.smul]; simp
  mul_smul σ τ x := by
    dsimp only [HSMul.hSMul, SMul.smul]
    rw [map_mul]
    rcases Int.units_eq_one_or (quadGalSign hdeg ιE σ) with hσ | hσ <;>
      rcases Int.units_eq_one_or (quadGalSign hdeg ιE τ) with hτ | hτ <;>
      simp [hσ, hτ, neg_neg]
  smul_zero σ := by dsimp only [HSMul.hSMul, SMul.smul]; split_ifs <;> simp
  smul_add σ x y := by dsimp only [HSMul.hSMul, SMul.smul]; split_ifs <;> simp [add_comm]

instance : ContinuousSMul (AbsoluteGaloisGroup F) (UnitaryDualCenterPoint hdeg ιE n) :=
  continuousSMul_of_factor ιE fun σ τ x hστ ↦ by
    have hsign : quadGalSign hdeg ιE τ = quadGalSign hdeg ιE σ := by
      rw [show τ = σ * (σ⁻¹ * τ) by group, map_mul, (quadGalSign_eq_one_iff hdeg ιE).mpr hστ,
        mul_one]
    change (if quadGalSign hdeg ιE τ = 1 then x else -x) =
      if quadGalSign hdeg ιE σ = 1 then x else -x
    rw [hsign]

end Instances

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
  {hdeg : Module.finrank F E = 2} {ιE : E →ₐ[F] SeparableClosure F} {n : ℕ}

@[simp, grind =]
theorem val_zero : (0 : UnitaryDualCenterPoint hdeg ιE n).val = 1 := (rfl)

@[simp, grind =]
theorem val_add (a b : UnitaryDualCenterPoint hdeg ιE n) : (a + b).val = a.val * b.val := (rfl)

@[simp, grind =]
theorem val_neg (a : UnitaryDualCenterPoint hdeg ιE n) : (-a).val = a.val⁻¹ := (rfl)

theorem smul_def (σ : AbsoluteGaloisGroup F) (x : UnitaryDualCenterPoint hdeg ιE n) :
    σ • x = if quadGalSign hdeg ιE σ = 1 then x else -x := (rfl)

@[simp]
theorem smul_eq_self_of_restrict_eq_one {σ : AbsoluteGaloisGroup F}
    (hσ : ιE.restrictNormalHom σ = 1) (x : UnitaryDualCenterPoint hdeg ιE n) : σ • x = x := by
  simp [smul_def, hσ]

theorem smul_eq_neg_of_eq_neg_one {σ : AbsoluteGaloisGroup F}
    (hσ : quadGalSign hdeg ιE σ = -1) (x : UnitaryDualCenterPoint hdeg ιE n) : σ • x = -x := by
  rw [smul_def, hσ]; simp

theorem exists_neg_two_smul_eq (hn : 1 ≤ n) (y : UnitaryDualCenterPoint hdeg ιE n) :
    ∃ x : UnitaryDualCenterPoint hdeg ιE n, (-x) - x = y := by
  obtain ⟨c, hc⟩ := (mem_center_gl_iff hn y.val.1).mp y.val.2
  let w : ℂˣ := Units.mk0 (Complex.exp (-Complex.log (c : ℂ) / 2)) (Complex.exp_ne_zero _)
  refine ⟨⟨⟨Matrix.GeneralLinearGroup.scalar (Fin n) w, scalar_mem_center_gl n w⟩⟩, ?_⟩
  apply UnitaryDualCenterPoint.ext; apply Subtype.ext
  have hw2 : w⁻¹ * w⁻¹ = c := by
    apply Units.ext
    have hw : (w : ℂ) = Complex.exp (-Complex.log (c : ℂ) / 2) := rfl
    change (w : ℂ)⁻¹ * (w : ℂ)⁻¹ = (c : ℂ)
    rw [hw, ← Complex.exp_neg, ← Complex.exp_add]
    have harg :
        -(-Complex.log (c : ℂ) / 2) + -(-Complex.log (c : ℂ) / 2) = Complex.log (c : ℂ) := by
      ring
    rw [harg, Complex.exp_log c.ne_zero]
  change Matrix.GeneralLinearGroup.scalar (Fin n) w⁻¹ *
      Matrix.GeneralLinearGroup.scalar (Fin n) w⁻¹ = y.val.1
  rw [← map_mul, hw2, hc]

end UnitaryDualCenterPoint

/-- The Tate–Shafarevich kernel $\ker^1(F, Z(\widehat{U(n)})) \le H^1(\Gamma_F, Z(\widehat{U(n)}))$
of continuous classes vanishing locally at every finite place $v$ of $F$. -/
noncomputable def ker1UnitaryDualCenter (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) (n : ℕ) :
    AddSubgroup (TauCeti.ContCohomology.H1 (AbsoluteGaloisGroup F)
      (UnitaryDualCenterPoint hdeg ιE n)) :=
  ⨅ (v : HeightOneSpectrum (𝓞 F))
    (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)),
    (TauCeti.ContCohomology.explicitRes1 (AbsoluteGaloisGroup F)
      (UnitaryDualCenterPoint hdeg ιE n)
      (absoluteGaloisGroupMap τ :
        AbsoluteGaloisGroup (v.adicCompletion F) →* AbsoluteGaloisGroup F).range).ker

@[simp, grind =]
theorem mem_ker1UnitaryDualCenter_iff {F E : Type*} [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] {hdeg : Module.finrank F E = 2}
    {ιE : E →ₐ[F] SeparableClosure F} {n : ℕ}
    {x : TauCeti.ContCohomology.H1 (AbsoluteGaloisGroup F) (UnitaryDualCenterPoint hdeg ιE n)} :
    x ∈ ker1UnitaryDualCenter F E hdeg ιE n ↔
      ∀ (v : HeightOneSpectrum (𝓞 F))
        (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)),
        TauCeti.ContCohomology.explicitRes1 (AbsoluteGaloisGroup F)
          (UnitaryDualCenterPoint hdeg ιE n)
          (absoluteGaloisGroupMap τ :
            AbsoluteGaloisGroup (v.adicCompletion F) →* AbsoluteGaloisGroup F).range x = 0 := by
  simp [ker1UnitaryDualCenter]

/-- **Kottwitz vanishing theorem for unitary dual centers**:
$\ker^1(F, Z(\widehat{U(n)})) = 0$ via Chebotarev density on $L/E$ and 2-divisibility of
$\mathbb{C}^\times$. -/
theorem ker1UnitaryDualCenter_eq_bot (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {n : ℕ} (hn : 1 ≤ n) :
    ker1UnitaryDualCenter F E hdeg ιE n = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [AddSubgroup.mem_bot]
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective x
  let M := UnitaryDualCenterPoint hdeg ιE n
  have hcoc := (TauCeti.ContCohomology.mem_Z1_iff.mp c.2).2
  have hc_kerE : ∀ σ : AbsoluteGaloisGroup F,
      ιE.restrictNormalHom σ = 1 → (c : AbsoluteGaloisGroup F → M) σ = 0 :=
    fun σ hσE ↦ cocycle_eq_zero_on_ker_of_ker1 ιE
      (fun _ m h ↦ UnitaryDualCenterPoint.smul_eq_self_of_restrict_eq_one h m)
      c ((mem_ker1UnitaryDualCenter_iff).mp hx) hσE
  obtain ⟨σ₀, hσ₀⟩ := exists_quadGalSign_eq_neg_one hdeg ιE
  obtain ⟨m, hm⟩ := UnitaryDualCenterPoint.exists_neg_two_smul_eq hn
    ((c : AbsoluteGaloisGroup F → M) σ₀)
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
    TauCeti.ContCohomology.mem_B1_iff, groupCohomology.IsCoboundary₁]
  refine ⟨m, fun σ ↦ ?_⟩
  by_cases hσ : ιE.restrictNormalHom σ = 1
  · rw [UnitaryDualCenterPoint.smul_eq_self_of_restrict_eq_one hσ, sub_self, hc_kerE σ hσ]
  · have hσ₀_ne : ιE.restrictNormalHom σ₀ ≠ 1 := by
      intro h; rw [← quadGalSign_eq_one_iff hdeg ιE, hσ₀] at h; exact absurd h (by decide)
    have hcard : Fintype.card (E ≃ₐ[F] E) = 2 := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdeg]
    have hsame : ιE.restrictNormalHom σ = ιE.restrictNormalHom σ₀ := by
      classical
      exact eq_of_ne_one_of_card_two hcard hσ hσ₀_ne
    have hk : ιE.restrictNormalHom (σ₀⁻¹ * σ) = 1 := by
      rw [map_mul, map_inv, hsame, inv_mul_cancel]
    have hσsign : quadGalSign hdeg ιE σ = -1 := by
      classical
      rw [quadGalSign_apply hdeg ιE σ, hsame, ← quadGalSign_apply hdeg ιE σ₀, hσ₀]
    rw [UnitaryDualCenterPoint.smul_eq_neg_of_eq_neg_one hσsign, hm,
      show σ = σ₀ * (σ₀⁻¹ * σ) by group, hcoc σ₀ (σ₀⁻¹ * σ), hc_kerE _ hk, smul_zero, zero_add]

/-- Exact vanishing count $|\ker^1(F, Z(\widehat{U(n)}))| = 1$ for every $n \ge 1$. -/
theorem natCard_ker1_unitaryDualCenter (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (ker1UnitaryDualCenter F E hdeg ιE n) = 1 := by
  rw [ker1UnitaryDualCenter_eq_bot F E hdeg ιE hn]
  exact Nat.card_unique

/-- Product Galois module $Z(\widehat{U(n_1) \times U(n_2)})$ with discrete topology. -/
abbrev ProdUnitaryDualCenterPoint {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) (n₁ n₂ : ℕ) :=
  UnitaryDualCenterPoint hdeg ιE n₁ × UnitaryDualCenterPoint hdeg ιE n₂

/-- The Tate–Shafarevich kernel $\ker^1(F, Z(\widehat{U(n_1) \times U(n_2)}))$. -/
noncomputable def ker1ProdUnitaryDualCenter (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) (n₁ n₂ : ℕ) :
    AddSubgroup (TauCeti.ContCohomology.H1 (AbsoluteGaloisGroup F)
      (ProdUnitaryDualCenterPoint hdeg ιE n₁ n₂)) :=
  ⨅ (v : HeightOneSpectrum (𝓞 F))
    (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)),
    (TauCeti.ContCohomology.explicitRes1 (AbsoluteGaloisGroup F)
      (ProdUnitaryDualCenterPoint hdeg ιE n₁ n₂)
      (absoluteGaloisGroupMap τ :
        AbsoluteGaloisGroup (v.adicCompletion F) →* AbsoluteGaloisGroup F).range).ker

/-- Vanishing $\ker^1(F, Z(\widehat{U(n_1) \times U(n_2)})) = 0$ by projecting onto each factor. -/
theorem ker1ProdUnitaryDualCenter_eq_bot (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {n₁ n₂ : ℕ} (h₁ : 1 ≤ n₁) (h₂ : 1 ≤ n₂) :
    ker1ProdUnitaryDualCenter F E hdeg ιE n₁ n₂ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [AddSubgroup.mem_bot]
  let p₁ : ProdUnitaryDualCenterPoint hdeg ιE n₁ n₂ →+ UnitaryDualCenterPoint hdeg ιE n₁ :=
    AddMonoidHom.fst _ _
  let p₂ : ProdUnitaryDualCenterPoint hdeg ιE n₁ n₂ →+ UnitaryDualCenterPoint hdeg ιE n₂ :=
    AddMonoidHom.snd _ _
  have hp₁_eq : ∀ (σ : AbsoluteGaloisGroup F) (m : ProdUnitaryDualCenterPoint hdeg ιE n₁ n₂),
      p₁ ((ContinuousMonoidHom.id _) σ • m) = σ • p₁ m := fun _ _ ↦ rfl
  have hp₂_eq : ∀ (σ : AbsoluteGaloisGroup F) (m : ProdUnitaryDualCenterPoint hdeg ιE n₁ n₂),
      p₂ ((ContinuousMonoidHom.id _) σ • m) = σ • p₂ m := fun _ _ ↦ rfl
  let F₁ := TauCeti.ContCohomology.explicitMap1 (AbsoluteGaloisGroup F)
    (ProdUnitaryDualCenterPoint hdeg ιE n₁ n₂) (AbsoluteGaloisGroup F)
    (UnitaryDualCenterPoint hdeg ιE n₁) (ContinuousMonoidHom.id _) p₁ continuous_of_discreteTopology
    hp₁_eq
  let F₂ := TauCeti.ContCohomology.explicitMap1 (AbsoluteGaloisGroup F)
    (ProdUnitaryDualCenterPoint hdeg ιE n₁ n₂) (AbsoluteGaloisGroup F)
    (UnitaryDualCenterPoint hdeg ιE n₂) (ContinuousMonoidHom.id _) p₂ continuous_of_discreteTopology
    hp₂_eq
  have hx₁ : F₁ x ∈ ker1UnitaryDualCenter F E hdeg ιE n₁ := by
    rw [mem_ker1UnitaryDualCenter_iff]
    intro v τ
    exact ContinuousMonoidHom.explicitRes1_explicitMap1_eq_zero_of_map_le
      (ContinuousMonoidHom.id _) p₁ continuous_of_discreteTopology hp₁_eq
      (by change Subgroup.map (MonoidHom.id _) _ ≤ _; rw [Subgroup.map_id])
      (AddSubgroup.mem_iInf.mp (AddSubgroup.mem_iInf.mp hx v) τ)
  have hx₂ : F₂ x ∈ ker1UnitaryDualCenter F E hdeg ιE n₂ := by
    rw [mem_ker1UnitaryDualCenter_iff]
    intro v τ
    exact ContinuousMonoidHom.explicitRes1_explicitMap1_eq_zero_of_map_le
      (ContinuousMonoidHom.id _) p₂ continuous_of_discreteTopology hp₂_eq
      (by change Subgroup.map (MonoidHom.id _) _ ≤ _; rw [Subgroup.map_id])
      (AddSubgroup.mem_iInf.mp (AddSubgroup.mem_iInf.mp hx v) τ)
  rw [ker1UnitaryDualCenter_eq_bot F E hdeg ιE h₁, AddSubgroup.mem_bot] at hx₁
  rw [ker1UnitaryDualCenter_eq_bot F E hdeg ιE h₂, AddSubgroup.mem_bot] at hx₂
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective x
  dsimp only [F₁, F₂] at hx₁ hx₂
  rw [TauCeti.ContCohomology.explicitMap1_mk, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_addSubgroupOf, TauCeti.ContCohomology.mem_B1_iff,
    groupCohomology.IsCoboundary₁] at hx₁ hx₂
  obtain ⟨m₁, hm₁⟩ := hx₁
  obtain ⟨m₂, hm₂⟩ := hx₂
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
    TauCeti.ContCohomology.mem_B1_iff, groupCohomology.IsCoboundary₁]
  refine ⟨(m₁, m₂), fun σ ↦ ?_⟩
  have h1 := hm₁ σ
  have h2 := hm₂ σ
  simp only [TauCeti.ContCohomology.cocyclesMap1_apply, ContinuousMonoidHom.coe_id,
    id_eq] at h1 h2
  exact Prod.ext h1 h2

/-- Exact vanishing count $|\ker^1(F, Z(\widehat{U(n_1) \times U(n_2)}))| = 1$ for
$n_1, n_2 \ge 1$. -/
theorem natCard_ker1_prodUnitaryDualCenter (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {n₁ n₂ : ℕ} (h₁ : 1 ≤ n₁) (h₂ : 1 ≤ n₂) :
    Nat.card (ker1ProdUnitaryDualCenter F E hdeg ιE n₁ n₂) = 1 := by
  rw [ker1ProdUnitaryDualCenter_eq_bot F E hdeg ιE h₁ h₂]
  exact Nat.card_unique

/-- Galois module $Z(\widehat{\mathrm{Res}_{E/F}\mathrm{GL}_n}) = Z(\mathrm{GL}_n(\mathbb{C}))
\times Z(\mathrm{GL}_n(\mathbb{C}))$ with $\Gamma_F$ acting via factor swap on the quadratic
quotient $\mathrm{Gal}(E/F)$. -/
@[ext]
structure ResGLDualCenterPoint {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) (n : ℕ) where
  /-- First dual center factor. -/
  fst : Subgroup.center (GL (Fin n) ℂ)
  /-- Second dual center factor. -/
  snd : Subgroup.center (GL (Fin n) ℂ)

namespace ResGLDualCenterPoint

section Instances
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
  (hdeg : Module.finrank F E = 2) (ιE : E →ₐ[F] SeparableClosure F) (n : ℕ)

instance : AddCommGroup (ResGLDualCenterPoint hdeg ιE n) where
  add a b := ⟨a.fst * b.fst, a.snd * b.snd⟩
  add_assoc a b c := by apply ResGLDualCenterPoint.ext <;> exact mul_assoc _ _ _
  zero := ⟨1, 1⟩
  zero_add a := by apply ResGLDualCenterPoint.ext <;> exact one_mul _
  add_zero a := by apply ResGLDualCenterPoint.ext <;> exact mul_one _
  neg a := ⟨a.fst⁻¹, a.snd⁻¹⟩
  neg_add_cancel a := by apply ResGLDualCenterPoint.ext <;> exact inv_mul_cancel _
  add_comm a b := by
    apply ResGLDualCenterPoint.ext <;> apply Subtype.ext
    · exact Subgroup.mem_center_iff.mp b.fst.2 a.fst.1
    · exact Subgroup.mem_center_iff.mp b.snd.2 a.snd.1
  nsmul k a := ⟨a.fst ^ k, a.snd ^ k⟩
  nsmul_zero a := by apply ResGLDualCenterPoint.ext <;> (change _ ^ 0 = 1; simp)
  nsmul_succ k a := by apply ResGLDualCenterPoint.ext <;> exact pow_succ _ _
  zsmul k a := ⟨a.fst ^ k, a.snd ^ k⟩
  zsmul_zero' a := by apply ResGLDualCenterPoint.ext <;> (change _ ^ (0 : ℤ) = 1; simp)
  zsmul_succ' k a := by
    apply ResGLDualCenterPoint.ext <;>
      · change _ ^ (↑(k + 1) : ℤ) = _ ^ (k : ℤ) * _
        rw [zpow_natCast, zpow_natCast, pow_succ]
  zsmul_neg' k a := by
    apply ResGLDualCenterPoint.ext
    · change a.fst ^ Int.negSucc k = (a.fst ^ (k + 1))⁻¹; rw [zpow_negSucc]
    · change a.snd ^ Int.negSucc k = (a.snd ^ (k + 1))⁻¹; rw [zpow_negSucc]

instance : TopologicalSpace (ResGLDualCenterPoint hdeg ιE n) := ⊥

instance : DiscreteTopology (ResGLDualCenterPoint hdeg ιE n) := ⟨rfl⟩

instance : IsTopologicalAddGroup (ResGLDualCenterPoint hdeg ιE n) where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

noncomputable instance :
    DistribMulAction (AbsoluteGaloisGroup F) (ResGLDualCenterPoint hdeg ιE n) where
  smul σ x := if quadGalSign hdeg ιE σ = 1 then x else ⟨x.snd, x.fst⟩
  one_smul x := by dsimp only [HSMul.hSMul, SMul.smul]; simp
  mul_smul σ τ x := by
    dsimp only [HSMul.hSMul, SMul.smul]
    rw [map_mul]
    rcases Int.units_eq_one_or (quadGalSign hdeg ιE σ) with hσ | hσ <;>
      rcases Int.units_eq_one_or (quadGalSign hdeg ιE τ) with hτ | hτ <;>
      simp [hσ, hτ]
  smul_zero σ := by dsimp only [HSMul.hSMul, SMul.smul]; split_ifs <;> rfl
  smul_add σ x y := by dsimp only [HSMul.hSMul, SMul.smul]; split_ifs <;> rfl

instance : ContinuousSMul (AbsoluteGaloisGroup F) (ResGLDualCenterPoint hdeg ιE n) :=
  continuousSMul_of_factor ιE fun σ τ x hστ ↦ by
    have hsign : quadGalSign hdeg ιE τ = quadGalSign hdeg ιE σ := by
      rw [show τ = σ * (σ⁻¹ * τ) by group, map_mul, (quadGalSign_eq_one_iff hdeg ιE).mpr hστ,
        mul_one]
    change (if quadGalSign hdeg ιE τ = 1 then x else ⟨x.snd, x.fst⟩) =
      if quadGalSign hdeg ιE σ = 1 then x else ⟨x.snd, x.fst⟩
    rw [hsign]

end Instances

end ResGLDualCenterPoint

/-- The Tate–Shafarevich kernel $\ker^1(F, Z(\widehat{\mathrm{Res}_{E/F}\mathrm{GL}_n}))$. -/
noncomputable def ker1ResGLDualCenter (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) (n : ℕ) :
    AddSubgroup (TauCeti.ContCohomology.H1 (AbsoluteGaloisGroup F)
      (ResGLDualCenterPoint hdeg ιE n)) :=
  ⨅ (v : HeightOneSpectrum (𝓞 F))
    (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)),
    (TauCeti.ContCohomology.explicitRes1 (AbsoluteGaloisGroup F)
      (ResGLDualCenterPoint hdeg ιE n)
      (absoluteGaloisGroupMap τ :
        AbsoluteGaloisGroup (v.adicCompletion F) →* AbsoluteGaloisGroup F).range).ker

/-- Vanishing $\ker^1(F, Z(\widehat{\mathrm{Res}_{E/F}\mathrm{GL}_n})) = 0$ via Chebotarev
density and Shapiro/Hilbert 90 on the factor-swap module. -/
theorem ker1ResGLDualCenter_eq_bot (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) (n : ℕ) :
    ker1ResGLDualCenter F E hdeg ιE n = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [AddSubgroup.mem_bot]
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective x
  let M := ResGLDualCenterPoint hdeg ιE n
  have hcoc := (TauCeti.ContCohomology.mem_Z1_iff.mp c.2).2
  have hact : ∀ (σ : AbsoluteGaloisGroup F) (m : M), ιE.restrictNormalHom σ = 1 → σ • m = m :=
    fun σ m hσ ↦ by
      have hq : quadGalSign hdeg ιE σ = 1 := (quadGalSign_eq_one_iff hdeg ιE).mpr hσ
      change (if quadGalSign hdeg ιE σ = 1 then m else ⟨m.snd, m.fst⟩) = m
      simp [hq]
  have hx' : ∀ (v : HeightOneSpectrum (𝓞 F))
      (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)),
      TauCeti.ContCohomology.explicitRes1 (AbsoluteGaloisGroup F) M
        (absoluteGaloisGroupMap τ :
          AbsoluteGaloisGroup (v.adicCompletion F) →* AbsoluteGaloisGroup F).range
        (QuotientAddGroup.mk c) = 0 :=
    fun v τ ↦ AddSubgroup.mem_iInf.mp (AddSubgroup.mem_iInf.mp hx v) τ
  have hc_kerE : ∀ σ : AbsoluteGaloisGroup F,
      ιE.restrictNormalHom σ = 1 → (c : AbsoluteGaloisGroup F → M) σ = 0 :=
    fun _ hσE ↦ cocycle_eq_zero_on_ker_of_ker1 ιE hact c hx' hσE
  obtain ⟨σ₀, hσ₀⟩ := exists_quadGalSign_eq_neg_one hdeg ιE
  have hσ₀_ne : ιE.restrictNormalHom σ₀ ≠ 1 := by
    intro h; rw [← quadGalSign_eq_one_iff hdeg ιE, hσ₀] at h; exact absurd h (by decide)
  have hσ₀_sq : ιE.restrictNormalHom (σ₀ * σ₀) = 1 := by
    have hq : quadGalSign hdeg ιE (σ₀ * σ₀) = 1 := by rw [map_mul, hσ₀]; decide
    exact (quadGalSign_eq_one_iff hdeg ιE).mp hq
  have hcoc_sq := hcoc σ₀ σ₀
  rw [hc_kerE (σ₀ * σ₀) hσ₀_sq] at hcoc_sq
  let a := (c : AbsoluteGaloisGroup F → M) σ₀
  have ha_snd : a.snd = a.fst⁻¹ := by
    have hsnd := congrArg ResGLDualCenterPoint.snd hcoc_sq
    rw [show σ₀ • a = ⟨a.snd, a.fst⟩ by
      change (if quadGalSign hdeg ιE σ₀ = 1 then a else ⟨a.snd, a.fst⟩) = _
      simp [hσ₀]] at hsnd
    change 1 = a.fst * a.snd at hsnd
    exact eq_inv_of_mul_eq_one_right hsnd.symm
  let m : M := ⟨a.fst⁻¹, 1⟩
  have hm_eq : (if quadGalSign hdeg ιE σ₀ = 1 then m else ⟨m.snd, m.fst⟩) - m = a := by
    rw [hσ₀]
    apply ResGLDualCenterPoint.ext
    · change 1 * (a.fst⁻¹)⁻¹ = a.fst; simp
    · change a.fst⁻¹ * 1⁻¹ = a.snd; simp [ha_snd]
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
    TauCeti.ContCohomology.mem_B1_iff, groupCohomology.IsCoboundary₁]
  refine ⟨m, fun σ ↦ ?_⟩
  by_cases hσ : ιE.restrictNormalHom σ = 1
  · have hq : quadGalSign hdeg ιE σ = 1 := (quadGalSign_eq_one_iff hdeg ιE).mpr hσ
    change (if quadGalSign hdeg ιE σ = 1 then m else ⟨m.snd, m.fst⟩) - m =
      (c : AbsoluteGaloisGroup F → M) σ
    simp [hq, hc_kerE σ hσ]
  · have hcard : Fintype.card (E ≃ₐ[F] E) = 2 := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdeg]
    have hsame : ιE.restrictNormalHom σ = ιE.restrictNormalHom σ₀ := by
      classical
      exact eq_of_ne_one_of_card_two hcard hσ hσ₀_ne
    have hk : ιE.restrictNormalHom (σ₀⁻¹ * σ) = 1 := by
      rw [map_mul, map_inv, hsame, inv_mul_cancel]
    have hσsign : quadGalSign hdeg ιE σ = -1 := by
      classical
      rw [quadGalSign_apply hdeg ιE σ, hsame, ← quadGalSign_apply hdeg ιE σ₀, hσ₀]
    change (if quadGalSign hdeg ιE σ = 1 then m else ⟨m.snd, m.fst⟩) - m =
      (c : AbsoluteGaloisGroup F → M) σ
    rw [hσsign, show (if (-1 : ℤˣ) = 1 then m else ⟨m.snd, m.fst⟩) - m = a by
      simpa [hσ₀] using hm_eq]
    rw [show σ = σ₀ * (σ₀⁻¹ * σ) by group, hcoc σ₀ (σ₀⁻¹ * σ), hc_kerE _ hk, smul_zero, zero_add]

theorem natCard_ker1_resGLDualCenter (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) (n : ℕ) :
    Nat.card (ker1ResGLDualCenter F E hdeg ιE n) = 1 := by
  rw [ker1ResGLDualCenter_eq_bot F E hdeg ιE n]
  exact Nat.card_unique

end Ker1Vanishing

end AutomorphicForm
