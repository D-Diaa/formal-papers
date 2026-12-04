/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.EndoscopicOrbitalStabilization.UnitaryDualCenter
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Topology.Connected.Clopen

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kottwitz Tamagawa Numbers and Endoscopic Coefficients for Unitary Groups

Computes Kottwitz's Tamagawa number invariant
$\tau(G) = \frac{|\pi_0(Z(\widehat{G})^\Gamma)|}{|\ker^1(F, Z(\widehat{G}))|}$,
endoscopic centralizers and outer automorphism groups $\mathrm{Out}_G(H)$, and endoscopic
stabilization coefficients $\iota(G, H) = \tau(G)\,\tau(H)^{-1}\,|\mathrm{Out}_G(H)|^{-1}$ for
unitary groups $U_{E/F}(n)$, $U_{E/F}(n_1) \times U_{E/F}(n_2)$, and twisted base change
$(\mathrm{Res}_{E/F}\mathrm{GL}_n, \theta)$ unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `AutomorphicForm.endoscopicDualEmbed`, `AutomorphicForm.endoscopicSignMatrix`,
  `AutomorphicForm.centralizer_endoscopicSignMatrix_eq_range`,
  `AutomorphicForm.EndoscopicDualAut`, `AutomorphicForm.EndoscopicOutGroup`,
  `AutomorphicForm.subsingleton_endoscopicOutGroup_of_ne`,
  `AutomorphicForm.natCard_endoscopicOutGroup_eq_two`.
* `AutomorphicForm.kottwitzTamagawaFromDual`, `AutomorphicForm.unitaryTamagawa`,
  `AutomorphicForm.prodUnitaryTamagawa`, `AutomorphicForm.twistedResGLTamagawa`,
  `AutomorphicForm.kottwitzEndoscopicCoeff`, `AutomorphicForm.unitaryEndoscopicCoeff`,
  `AutomorphicForm.twistedResGLEndoscopicCoeff`, and witnesses for $U(1)$–$U(4)$.

## References

* R. E. Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986), 365–399.
* R. E. Kottwitz, *Tamagawa numbers*, Ann. of Math. (2) 127 (1988), 629–646.
* R. E. Kottwitz and D. Shelstad, *Foundations of Twisted Endoscopy*, Astérisque 255 (1999).
-/

public section

open scoped BigOperators Matrix MatrixGroups

namespace AutomorphicForm

/-! ### 3. Endoscopic Centralizers and Outer Automorphism Groups `Out_G(H)` -/

section EndoscopicOutGroup

private noncomputable def blockDiagGL (n₁ n₂ : ℕ) :
    GL (Fin n₁) ℂ × GL (Fin n₂) ℂ →* GL (Fin n₁ ⊕ Fin n₂) ℂ where
  toFun p :=
    { val := Matrix.fromBlocks p.1.1 0 0 p.2.1
      inv := Matrix.fromBlocks p.1⁻¹.1 0 0 p.2⁻¹.1
      val_inv := by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
      inv_val := by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one] }
  map_one' := Units.ext (by simp [Matrix.fromBlocks_one])
  map_mul' p q := Units.ext (by simp [Matrix.fromBlocks_multiply])

private lemma finSumFinEquiv_symm_castAdd_eq (n₁ n₂ : ℕ) (i : Fin n₁) :
    finSumFinEquiv.symm (Fin.castAdd n₂ i) = Sum.inl i :=
  finSumFinEquiv.symm_apply_eq.mpr (finSumFinEquiv_apply_left i).symm

private lemma finSumFinEquiv_symm_natAdd_eq (n₁ n₂ : ℕ) (j : Fin n₂) :
    finSumFinEquiv.symm (Fin.natAdd n₁ j) = Sum.inr j :=
  finSumFinEquiv.symm_apply_eq.mpr (finSumFinEquiv_apply_right j).symm

/-- Block-diagonal embedding $\widehat{H} = \mathrm{GL}_{n_1}(\mathbb{C}) \times
\mathrm{GL}_{n_2}(\mathbb{C}) \hookrightarrow \widehat{G} = \mathrm{GL}_{n_1 + n_2}(\mathbb{C})$.
-/
noncomputable def endoscopicDualEmbed (n₁ n₂ : ℕ) :
    GL (Fin n₁) ℂ × GL (Fin n₂) ℂ →* GL (Fin (n₁ + n₂)) ℂ :=
  (Matrix.GeneralLinearGroup.reindex ℂ finSumFinEquiv).toMonoidHom.comp (blockDiagGL n₁ n₂)

@[simp, grind =]
theorem endoscopicDualEmbed_apply (n₁ n₂ : ℕ) (p : GL (Fin n₁) ℂ × GL (Fin n₂) ℂ) :
    (endoscopicDualEmbed n₁ n₂ p : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks p.1.1 0 0 p.2.1) := (rfl)

theorem endoscopicDualEmbed_injective (n₁ n₂ : ℕ) :
    Function.Injective (endoscopicDualEmbed n₁ n₂) := by
  intro p q hpq
  have hblk := (Matrix.GeneralLinearGroup.reindex ℂ finSumFinEquiv).injective hpq
  have hm := congrArg Units.val hblk
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · ext i j; exact congrFun (congrFun hm (Sum.inl i)) (Sum.inl j)
  · ext i j; exact congrFun (congrFun hm (Sum.inr i)) (Sum.inr j)

private noncomputable def blockSign (n₁ n₂ : ℕ) : GL (Fin n₁ ⊕ Fin n₂) ℂ :=
  blockDiagGL n₁ n₂ (1, Matrix.GeneralLinearGroup.scalar (Fin n₂) (-1))

/-- Endoscopic sign matrix
$s = \mathrm{diag}(I_{n_1}, -I_{n_2}) \in \mathrm{GL}_{n_1+n_2}(\mathbb{C})$
cutting out $\widehat{H} = \mathrm{GL}_{n_1}(\mathbb{C}) \times \mathrm{GL}_{n_2}(\mathbb{C})$. -/
noncomputable def endoscopicSignMatrix (n₁ n₂ : ℕ) : GL (Fin (n₁ + n₂)) ℂ :=
  endoscopicDualEmbed n₁ n₂ (1, Matrix.GeneralLinearGroup.scalar (Fin n₂) (-1))

theorem endoscopicSignMatrix_def (n₁ n₂ : ℕ) :
    endoscopicSignMatrix n₁ n₂ =
      endoscopicDualEmbed n₁ n₂ (1, Matrix.GeneralLinearGroup.scalar (Fin n₂) (-1)) := (rfl)

@[simp]
theorem endoscopicSignMatrix_sq (n₁ n₂ : ℕ) :
    endoscopicSignMatrix n₁ n₂ * endoscopicSignMatrix n₁ n₂ = 1 := by
  rw [endoscopicSignMatrix_def, ← map_mul]
  have h2 : (Matrix.GeneralLinearGroup.scalar (Fin n₂) (-1 : ℂˣ)) *
      Matrix.GeneralLinearGroup.scalar (Fin n₂) (-1 : ℂˣ) = 1 := by
    rw [← map_mul, neg_mul_neg, one_mul, map_one]
  change endoscopicDualEmbed n₁ n₂
    (1 * 1, Matrix.GeneralLinearGroup.scalar (Fin n₂) (-1) *
      Matrix.GeneralLinearGroup.scalar (Fin n₂) (-1)) = 1
  rw [one_mul, h2, Prod.mk_one_one, map_one]

theorem endoscopicSignMatrix_apply_castAdd (n₁ n₂ : ℕ) (i j : Fin n₁) :
    (endoscopicSignMatrix n₁ n₂ : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ)
      (Fin.castAdd n₂ i) (Fin.castAdd n₂ j) = if i = j then 1 else 0 := by
  rw [endoscopicSignMatrix_def, endoscopicDualEmbed_apply]
  simp [Matrix.reindex_apply, Matrix.one_apply]

theorem endoscopicSignMatrix_apply_natAdd (n₁ n₂ : ℕ) (i j : Fin n₂) :
    (endoscopicSignMatrix n₁ n₂ : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ)
      (Fin.natAdd n₁ i) (Fin.natAdd n₁ j) = if i = j then -1 else 0 := by
  rw [endoscopicSignMatrix_def, endoscopicDualEmbed_apply]
  simp [Matrix.reindex_apply, Matrix.GeneralLinearGroup.coe_scalar, Matrix.diagonal_apply]

theorem endoscopicSignMatrix_apply_castAdd_natAdd (n₁ n₂ : ℕ) (i : Fin n₁) (j : Fin n₂) :
    (endoscopicSignMatrix n₁ n₂ : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ)
      (Fin.castAdd n₂ i) (Fin.natAdd n₁ j) = 0 := by
  rw [endoscopicSignMatrix_def, endoscopicDualEmbed_apply]
  simp [Matrix.reindex_apply]

theorem endoscopicSignMatrix_apply_natAdd_castAdd (n₁ n₂ : ℕ) (i : Fin n₂) (j : Fin n₁) :
    (endoscopicSignMatrix n₁ n₂ : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ)
      (Fin.natAdd n₁ i) (Fin.castAdd n₂ j) = 0 := by
  rw [endoscopicSignMatrix_def, endoscopicDualEmbed_apply]
  simp [Matrix.reindex_apply]

theorem trace_endoscopicSignMatrix (n₁ n₂ : ℕ) :
    Matrix.trace (endoscopicSignMatrix n₁ n₂ : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ) =
      (n₁ : ℂ) - (n₂ : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    endoscopicSignMatrix_apply_castAdd, endoscopicSignMatrix_apply_natAdd, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_neg]
  ring

private lemma blockSign_val (n₁ n₂ : ℕ) :
    (blockSign n₁ n₂ : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℂ) =
      Matrix.diagonal (Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)) := by
  ext a b
  rcases a with i | i <;> rcases b with j | j <;>
    simp [blockSign, blockDiagGL, Matrix.one_apply, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.diagonal_apply, eq_comm]

/-- The centralizer of $s = \mathrm{diag}(I_{n_1}, -I_{n_2})$ in $\mathrm{GL}_{n_1+n_2}(\mathbb{C})$
equals precisely $\widehat{H} = \mathrm{GL}_{n_1}(\mathbb{C}) \times \mathrm{GL}_{n_2}(\mathbb{C})$.
-/
theorem centralizer_endoscopicSignMatrix_eq_range (n₁ n₂ : ℕ) :
    Subgroup.centralizer {endoscopicSignMatrix n₁ n₂} = (endoscopicDualEmbed n₁ n₂).range := by
  ext g
  simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq, MonoidHom.mem_range]
  let e := Matrix.GeneralLinearGroup.reindex ℂ (finSumFinEquiv (m := n₁) (n := n₂))
  have hs : endoscopicSignMatrix n₁ n₂ = e (blockSign n₁ n₂) := rfl
  constructor
  · intro hcomm
    let h : GL (Fin n₁ ⊕ Fin n₂) ℂ := e.symm g
    have hcomm' : blockSign n₁ n₂ * h = h * blockSign n₁ n₂ := by
      apply e.injective
      rw [map_mul, map_mul, ← hs]
      change endoscopicSignMatrix n₁ n₂ * e (e.symm g) = e (e.symm g) * endoscopicSignMatrix n₁ n₂
      rw [e.apply_symm_apply]
      exact hcomm
    have hinv_comm : blockSign n₁ n₂ * h⁻¹ = h⁻¹ * blockSign n₁ n₂ := by
      calc blockSign n₁ n₂ * h⁻¹ = h⁻¹ * (h * blockSign n₁ n₂) * h⁻¹ := by group
        _ = h⁻¹ * (blockSign n₁ n₂ * h) * h⁻¹ := by rw [← hcomm']
        _ = h⁻¹ * blockSign n₁ n₂ := by group
    have off_zero : ∀ u : GL (Fin n₁ ⊕ Fin n₂) ℂ,
        blockSign n₁ n₂ * u = u * blockSign n₁ n₂ →
        (∀ i j, u.1 (Sum.inl i) (Sum.inr j) = 0) ∧
          (∀ i j, u.1 (Sum.inr i) (Sum.inl j) = 0) := by
      intro u hu
      have hm := congrArg Units.val hu
      simp only [Matrix.GeneralLinearGroup.coe_mul, blockSign_val] at hm
      constructor <;> intro i j
      · have hij := congrFun (congrFun hm (Sum.inl i)) (Sum.inr j)
        simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Sum.elim_inl, Sum.elim_inr,
          one_mul, mul_neg, mul_one] at hij
        have h2 : (2 : ℂ) * u.1 (Sum.inl i) (Sum.inr j) = 0 := by linear_combination hij
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      · have hij := congrFun (congrFun hm (Sum.inr i)) (Sum.inl j)
        simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Sum.elim_inr, Sum.elim_inl,
          neg_mul, one_mul, mul_one] at hij
        have h2 : (2 : ℂ) * u.1 (Sum.inr i) (Sum.inl j) = 0 := by linear_combination -hij
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    obtain ⟨h12, h21⟩ := off_zero h hcomm'
    obtain ⟨hi12, hi21⟩ := off_zero h⁻¹ hinv_comm
    have h_blk : h.1 = Matrix.fromBlocks (h.1.toBlocks₁₁) 0 0 (h.1.toBlocks₂₂) := by
      ext a b; rcases a with i | i <;> rcases b with j | j <;>
        simp [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, h12, h21]
    have hi_blk : h⁻¹.1 = Matrix.fromBlocks (h⁻¹.1.toBlocks₁₁) 0 0 (h⁻¹.1.toBlocks₂₂) := by
      ext a b; rcases a with i | i <;> rcases b with j | j <;>
        simp [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, hi12, hi21]
    have hmul1 := congrArg Units.val (mul_inv_cancel h)
    have hmul2 := congrArg Units.val (inv_mul_cancel h)
    rw [Matrix.GeneralLinearGroup.coe_mul, h_blk, hi_blk, Matrix.fromBlocks_multiply,
      Units.val_one, ← Matrix.fromBlocks_one] at hmul1
    rw [Matrix.GeneralLinearGroup.coe_mul, hi_blk, h_blk, Matrix.fromBlocks_multiply,
      Units.val_one, ← Matrix.fromBlocks_one] at hmul2
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at hmul1 hmul2
    let g₁ : GL (Fin n₁) ℂ :=
      ⟨h.1.toBlocks₁₁, h⁻¹.1.toBlocks₁₁,
        by ext i j; exact congrFun (congrFun hmul1 (Sum.inl i)) (Sum.inl j),
        by ext i j; exact congrFun (congrFun hmul2 (Sum.inl i)) (Sum.inl j)⟩
    let g₂ : GL (Fin n₂) ℂ :=
      ⟨h.1.toBlocks₂₂, h⁻¹.1.toBlocks₂₂,
        by ext i j; exact congrFun (congrFun hmul1 (Sum.inr i)) (Sum.inr j),
        by ext i j; exact congrFun (congrFun hmul2 (Sum.inr i)) (Sum.inr j)⟩
    refine ⟨(g₁, g₂), ?_⟩
    apply e.symm.injective
    apply Units.ext
    rw [endoscopicDualEmbed, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.symm_apply_apply]
    change Matrix.fromBlocks h.1.toBlocks₁₁ 0 0 h.1.toBlocks₂₂ = (e.symm g).1
    exact h_blk.symm
  · rintro ⟨⟨g₁, g₂⟩, rfl⟩
    rw [endoscopicSignMatrix_def, ← map_mul, ← map_mul]
    congr 1; ext1
    · simp
    · simp [Subgroup.mem_center_iff.mp (scalar_mem_center_gl n₂ (-1)) g₂]

/-- Dual endoscopic automorphism group $\mathrm{Aut}_G(H) \le \mathrm{GL}_{n_1+n_2}(\mathbb{C})$
consisting of elements conjugating $s$ into $s \cdot Z(\widehat{G})$. -/
def EndoscopicDualAut (n₁ n₂ : ℕ) : Subgroup (GL (Fin (n₁ + n₂)) ℂ) where
  carrier := { g | ∃ z : ℂˣ, g * endoscopicSignMatrix n₁ n₂ * g⁻¹ =
    Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) z * endoscopicSignMatrix n₁ n₂ }
  one_mem' := ⟨1, by simp⟩
  mul_mem' {a b} := by
    rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
    refine ⟨z₁ * z₂, ?_⟩
    have hcomm := Subgroup.mem_center_iff.mp (scalar_mem_center_gl (n₁ + n₂) z₂) a
    calc (a * b) * endoscopicSignMatrix n₁ n₂ * (a * b)⁻¹
        = a * (b * endoscopicSignMatrix n₁ n₂ * b⁻¹) * a⁻¹ := by group
      _ = a * (Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) z₂ *
            endoscopicSignMatrix n₁ n₂) * a⁻¹ := by rw [hz₂]
      _ = Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) z₂ *
            (a * endoscopicSignMatrix n₁ n₂ * a⁻¹) := by rw [← mul_assoc a, hcomm]; group
      _ = Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) z₂ *
            (Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) z₁ *
              endoscopicSignMatrix n₁ n₂) := by rw [hz₁]
      _ = Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) (z₁ * z₂) *
            endoscopicSignMatrix n₁ n₂ := by
            rw [← mul_assoc, ← map_mul, mul_comm z₂ z₁]
  inv_mem' {a} := by
    rintro ⟨z, hz⟩
    refine ⟨z⁻¹, ?_⟩
    have hcomm := Subgroup.mem_center_iff.mp (scalar_mem_center_gl (n₁ + n₂) z) a⁻¹
    calc a⁻¹ * endoscopicSignMatrix n₁ n₂ * (a⁻¹)⁻¹
        = Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) z⁻¹ *
            ((Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) z * a⁻¹) *
              endoscopicSignMatrix n₁ n₂ * a) := by
            simp only [mul_assoc]
            rw [← mul_assoc (Matrix.GeneralLinearGroup.scalar _ z⁻¹), ← map_mul, inv_mul_cancel,
              map_one, one_mul]
            group
      _ = Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) z⁻¹ *
            (a⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) z *
              endoscopicSignMatrix n₁ n₂) * a) := by
            rw [← hcomm]; group
      _ = Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) z⁻¹ *
            endoscopicSignMatrix n₁ n₂ := by rw [← hz]; group

@[simp, grind =]
theorem mem_endoscopicDualAut_iff {n₁ n₂ : ℕ} {g : GL (Fin (n₁ + n₂)) ℂ} :
    g ∈ EndoscopicDualAut n₁ n₂ ↔
      ∃ z : ℂˣ, g * endoscopicSignMatrix n₁ n₂ * g⁻¹ =
        Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) z * endoscopicSignMatrix n₁ n₂ :=
  Iff.rfl

private lemma inv_conj_sign_eq {n₁ n₂ : ℕ} {g : GL (Fin (n₁ + n₂)) ℂ} {z : ℂˣ}
    (hg : g * endoscopicSignMatrix n₁ n₂ * g⁻¹ =
      Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) z * endoscopicSignMatrix n₁ n₂) :
    g⁻¹ * endoscopicSignMatrix n₁ n₂ * g =
      Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) z⁻¹ * endoscopicSignMatrix n₁ n₂ := by
  have hcomm := Subgroup.mem_center_iff.mp (scalar_mem_center_gl (n₁ + n₂) z) g⁻¹
  calc g⁻¹ * endoscopicSignMatrix n₁ n₂ * g
      = Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) z⁻¹ *
          ((Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) z * g⁻¹) *
            endoscopicSignMatrix n₁ n₂ * g) := by
          simp only [mul_assoc]
          rw [← mul_assoc (Matrix.GeneralLinearGroup.scalar _ z⁻¹), ← map_mul, inv_mul_cancel,
            map_one, one_mul]
    _ = Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) z⁻¹ *
          (g⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) z *
            endoscopicSignMatrix n₁ n₂) * g) := by
          rw [← hcomm]; group
    _ = Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) z⁻¹ *
          endoscopicSignMatrix n₁ n₂ := by rw [← hg]; group

private lemma range_endoscopicDualEmbed_le_endoscopicDualAut (n₁ n₂ : ℕ) :
    (endoscopicDualEmbed n₁ n₂).range ≤ EndoscopicDualAut n₁ n₂ := by
  rintro g hg
  rw [← centralizer_endoscopicSignMatrix_eq_range, Subgroup.mem_centralizer_iff] at hg
  exact ⟨1, by simp [(hg (endoscopicSignMatrix n₁ n₂) rfl).symm]⟩

/-- Subgroup $\widehat{H} \le \mathrm{Aut}_G(H)$ inside `EndoscopicDualAut`. -/
noncomputable def endoscopicDualInnerSubgroup (n₁ n₂ : ℕ) : Subgroup (EndoscopicDualAut n₁ n₂) :=
  (endoscopicDualEmbed n₁ n₂).range.subgroupOf (EndoscopicDualAut n₁ n₂)

instance instNormalEndoscopicDualInnerSubgroup (n₁ n₂ : ℕ) :
    (endoscopicDualInnerSubgroup n₁ n₂).Normal where
  conj_mem := by
    rintro ⟨h, hh⟩ hh_mem ⟨g, z, hg⟩
    change g * h * g⁻¹ ∈ (endoscopicDualEmbed n₁ n₂).range
    rw [endoscopicDualInnerSubgroup, Subgroup.mem_subgroupOf,
      ← centralizer_endoscopicSignMatrix_eq_range, Subgroup.mem_centralizer_iff] at hh_mem
    rw [← centralizer_endoscopicSignMatrix_eq_range, Subgroup.mem_centralizer_iff]
    intro s hs
    rw [Set.mem_singleton_iff.mp hs]
    have hs_comm : h * endoscopicSignMatrix n₁ n₂ = endoscopicSignMatrix n₁ n₂ * h :=
      (hh_mem (endoscopicSignMatrix n₁ n₂) rfl).symm
    have hgs := inv_conj_sign_eq hg
    have hzc := Subgroup.mem_center_iff.mp (scalar_mem_center_gl (n₁ + n₂) z⁻¹) h
    calc endoscopicSignMatrix n₁ n₂ * (g * h * g⁻¹)
        = g * (g⁻¹ * endoscopicSignMatrix n₁ n₂ * g) * h * g⁻¹ := by group
      _ = g * (Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) z⁻¹ *
            (endoscopicSignMatrix n₁ n₂ * h)) * g⁻¹ := by rw [hgs]; group
      _ = g * h * (Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) z⁻¹ *
            endoscopicSignMatrix n₁ n₂) * g⁻¹ := by
          rw [← hs_comm, ← mul_assoc (Matrix.GeneralLinearGroup.scalar _ z⁻¹), ← hzc]; group
      _ = g * h * (g⁻¹ * endoscopicSignMatrix n₁ n₂ * g) * g⁻¹ := by rw [← hgs]
      _ = (g * h * g⁻¹) * endoscopicSignMatrix n₁ n₂ := by group

/-- Outer automorphism group $\mathrm{Out}_G(H) = \mathrm{Aut}_G(H) / \widehat{H}$ for an
endoscopic group $H = U(n_1) \times U(n_2)$ of $G = U(n_1 + n_2)$. -/
abbrev EndoscopicOutGroup (n₁ n₂ : ℕ) : Type :=
  EndoscopicDualAut n₁ n₂ ⧸ endoscopicDualInnerSubgroup n₁ n₂

private lemma scalar_eq_one_of_mul_sign {n₁ n₂ : ℕ} (hpos : 1 ≤ n₁ + n₂) {z : ℂˣ}
    (h : Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) z * endoscopicSignMatrix n₁ n₂ =
      endoscopicSignMatrix n₁ n₂) : z = 1 := by
  have hz : Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) z = 1 := by
    simpa [mul_assoc, endoscopicSignMatrix_sq] using congrArg (· * endoscopicSignMatrix n₁ n₂) h
  have h0 := congrArg (fun x : GL (Fin (n₁ + n₂)) ℂ ↦ x.1 ⟨0, hpos⟩ ⟨0, hpos⟩) hz
  simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Units.val_one, Matrix.one_apply_eq] at h0
  exact Units.ext h0

private noncomputable def endoscopicSignChar (n₁ n₂ : ℕ) (hpos : 1 ≤ n₁ + n₂) :
    EndoscopicDualAut n₁ n₂ →* ℂˣ where
  toFun g := g.2.choose
  map_one' := scalar_eq_one_of_mul_sign hpos (by
    simpa using (one_mem (EndoscopicDualAut n₁ n₂)).choose_spec.symm)
  map_mul' a b := by
    let za : ℂˣ := a.2.choose
    let zb : ℂˣ := b.2.choose
    let zab : ℂˣ := (a * b).2.choose
    have ha : a.1 * endoscopicSignMatrix n₁ n₂ * a.1⁻¹ =
        Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) za * endoscopicSignMatrix n₁ n₂ :=
      a.2.choose_spec
    have hb : b.1 * endoscopicSignMatrix n₁ n₂ * b.1⁻¹ =
        Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) zb * endoscopicSignMatrix n₁ n₂ :=
      b.2.choose_spec
    have hab : (a * b : EndoscopicDualAut n₁ n₂).1 * endoscopicSignMatrix n₁ n₂ *
        (a * b : EndoscopicDualAut n₁ n₂).1⁻¹ =
        Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) zab * endoscopicSignMatrix n₁ n₂ :=
      (a * b).2.choose_spec
    have hcomm := Subgroup.mem_center_iff.mp (scalar_mem_center_gl (n₁ + n₂) zb) a.1
    have hcalc : (a * b : EndoscopicDualAut n₁ n₂).1 * endoscopicSignMatrix n₁ n₂ *
        (a * b : EndoscopicDualAut n₁ n₂).1⁻¹ =
        Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) (za * zb) *
          endoscopicSignMatrix n₁ n₂ := by
      change (a.1 * b.1) * endoscopicSignMatrix n₁ n₂ * (a.1 * b.1)⁻¹ = _
      calc (a.1 * b.1) * endoscopicSignMatrix n₁ n₂ * (a.1 * b.1)⁻¹
          = a.1 * (b.1 * endoscopicSignMatrix n₁ n₂ * b.1⁻¹) * a.1⁻¹ := by group
        _ = Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) zb *
              (a.1 * endoscopicSignMatrix n₁ n₂ * a.1⁻¹) := by
            rw [hb, ← mul_assoc a.1, hcomm]; group
        _ = Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) (za * zb) *
              endoscopicSignMatrix n₁ n₂ := by
            rw [ha, map_mul, ← mul_assoc, ← map_mul, mul_comm zb za, map_mul]
    have hdiff : Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) (zab * (za * zb)⁻¹) *
        endoscopicSignMatrix n₁ n₂ = endoscopicSignMatrix n₁ n₂ := by
      calc Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) (zab * (za * zb)⁻¹) *
            endoscopicSignMatrix n₁ n₂
          = Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) (za * zb)⁻¹ *
              (Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) zab *
                endoscopicSignMatrix n₁ n₂) := by
              rw [mul_comm zab, map_mul, mul_assoc]
        _ = Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) (za * zb)⁻¹ *
              (Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) (za * zb) *
                endoscopicSignMatrix n₁ n₂) := by
              rw [← hab, hcalc]
        _ = endoscopicSignMatrix n₁ n₂ := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    exact eq_of_mul_inv_eq_one (scalar_eq_one_of_mul_sign hpos hdiff)

private lemma endoscopicSignChar_sq_eq_one {n₁ n₂ : ℕ} (hpos : 1 ≤ n₁ + n₂)
    (g : EndoscopicDualAut n₁ n₂) :
    endoscopicSignChar n₁ n₂ hpos g ^ 2 = 1 := by
  have hg := g.2.choose_spec
  change g.1 * endoscopicSignMatrix n₁ n₂ * g.1⁻¹ =
    Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) (endoscopicSignChar n₁ n₂ hpos g) *
      endoscopicSignMatrix n₁ n₂ at hg
  have hsq : (g.1 * endoscopicSignMatrix n₁ n₂ * g.1⁻¹) *
      (g.1 * endoscopicSignMatrix n₁ n₂ * g.1⁻¹) = 1 := by
    calc (g.1 * endoscopicSignMatrix n₁ n₂ * g.1⁻¹) *
          (g.1 * endoscopicSignMatrix n₁ n₂ * g.1⁻¹)
        = g.1 * (endoscopicSignMatrix n₁ n₂ * endoscopicSignMatrix n₁ n₂) * g.1⁻¹ := by group
      _ = 1 := by rw [endoscopicSignMatrix_sq, mul_one, mul_inv_cancel]
  have hcomm := Subgroup.mem_center_iff.mp
    (scalar_mem_center_gl (n₁ + n₂) (endoscopicSignChar n₁ n₂ hpos g))
    (endoscopicSignMatrix n₁ n₂)
  have hsc : (Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂))
      (endoscopicSignChar n₁ n₂ hpos g ^ 2)) = 1 := by
    rw [sq, map_mul, ← hsq, hg]
    calc Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) (endoscopicSignChar n₁ n₂ hpos g) *
          Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) (endoscopicSignChar n₁ n₂ hpos g)
        = Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) (endoscopicSignChar n₁ n₂ hpos g) *
            Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) (endoscopicSignChar n₁ n₂ hpos g) *
            (endoscopicSignMatrix n₁ n₂ * endoscopicSignMatrix n₁ n₂) := by
          rw [endoscopicSignMatrix_sq, mul_one]
      _ = Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) (endoscopicSignChar n₁ n₂ hpos g) *
            ((Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) (endoscopicSignChar n₁ n₂ hpos g) *
              endoscopicSignMatrix n₁ n₂) * endoscopicSignMatrix n₁ n₂) := by group
      _ = Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) (endoscopicSignChar n₁ n₂ hpos g) *
            ((endoscopicSignMatrix n₁ n₂ *
              Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) (endoscopicSignChar n₁ n₂ hpos g)) *
              endoscopicSignMatrix n₁ n₂) := by rw [← hcomm]
      _ = (Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) (endoscopicSignChar n₁ n₂ hpos g) *
            endoscopicSignMatrix n₁ n₂) *
            (Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) (endoscopicSignChar n₁ n₂ hpos g) *
              endoscopicSignMatrix n₁ n₂) := by group
  have h0 := congrArg (fun x : GL (Fin (n₁ + n₂)) ℂ ↦ x.1 ⟨0, hpos⟩ ⟨0, hpos⟩) hsc
  simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Units.val_one, Matrix.one_apply_eq] at h0
  exact Units.ext h0

private lemma units_complex_eq_one_or_neg_one {z : ℂˣ} (hz : z ^ 2 = 1) : z = 1 ∨ z = -1 := by
  have hz' : (z : ℂ) ^ 2 = 1 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hz
  rcases sq_eq_one_iff.mp hz' with h1 | hm1
  · exact Or.inl (Units.ext h1)
  · exact Or.inr (Units.ext hm1)

private lemma ker_endoscopicSignChar {n₁ n₂ : ℕ} (hpos : 1 ≤ n₁ + n₂) :
    (endoscopicSignChar n₁ n₂ hpos).ker = endoscopicDualInnerSubgroup n₁ n₂ := by
  ext g
  simp only [MonoidHom.mem_ker, endoscopicDualInnerSubgroup, Subgroup.mem_subgroupOf,
    ← centralizer_endoscopicSignMatrix_eq_range, Subgroup.mem_centralizer_iff,
    Set.mem_singleton_iff, forall_eq]
  have hg := g.2.choose_spec
  change g.1 * endoscopicSignMatrix n₁ n₂ * g.1⁻¹ =
    Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) (endoscopicSignChar n₁ n₂ hpos g) *
      endoscopicSignMatrix n₁ n₂ at hg
  constructor
  · intro hz
    rw [hz, map_one, one_mul] at hg
    calc endoscopicSignMatrix n₁ n₂ * g.1
        = (g.1 * endoscopicSignMatrix n₁ n₂ * g.1⁻¹) * g.1 := by rw [hg]
      _ = g.1 * endoscopicSignMatrix n₁ n₂ := by group
  · intro hcomm
    exact scalar_eq_one_of_mul_sign hpos (by rw [← hg, ← hcomm]; group)

/-- When $n_1 \ne n_2$ (with $n_1, n_2 \ge 1$), $\mathrm{Out}_G(U(n_1) \times U(n_2))$ is trivial
(cardinality $1$). -/
theorem subsingleton_endoscopicOutGroup_of_ne {n₁ n₂ : ℕ} (h₁ : 1 ≤ n₁) (h₂ : 1 ≤ n₂)
    (hne : n₁ ≠ n₂) : Subsingleton (EndoscopicOutGroup n₁ n₂) := by
  have hpos : 1 ≤ n₁ + n₂ := by omega
  have htriv : ∀ g : EndoscopicDualAut n₁ n₂, endoscopicSignChar n₁ n₂ hpos g = 1 := by
    intro g
    rcases units_complex_eq_one_or_neg_one (endoscopicSignChar_sq_eq_one hpos g) with h1 | hm1
    · exact h1
    · exfalso
      have hg := g.2.choose_spec
      change g.1 * endoscopicSignMatrix n₁ n₂ * g.1⁻¹ =
        Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂)) (endoscopicSignChar n₁ n₂ hpos g) *
          endoscopicSignMatrix n₁ n₂ at hg
      have htr1 : Matrix.trace ((g.1 * endoscopicSignMatrix n₁ n₂ * g.1⁻¹ : GL (Fin (n₁ + n₂)) ℂ) :
          Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ) =
          Matrix.trace (endoscopicSignMatrix n₁ n₂ : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ) := by
        rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
          Matrix.trace_mul_cycle]
        simp
      have hsm : (Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂))
          (endoscopicSignChar n₁ n₂ hpos g) : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ) =
          (-1 : ℂ) • (1 : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ) := by
        ext i j
        simp [hm1, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
          Matrix.diagonal_apply, Matrix.one_apply]
      have htr2 : Matrix.trace ((Matrix.GeneralLinearGroup.scalar (Fin (n₁ + n₂))
          (endoscopicSignChar n₁ n₂ hpos g) * endoscopicSignMatrix n₁ n₂ : GL (Fin (n₁ + n₂)) ℂ) :
          Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ) =
          -((n₁ : ℂ) - (n₂ : ℂ)) := by
        rw [Matrix.GeneralLinearGroup.coe_mul, hsm, Matrix.smul_mul, Matrix.one_mul,
          Matrix.trace_smul, trace_endoscopicSignMatrix]
        ring
      have htr_eq := congrArg (fun x : GL (Fin (n₁ + n₂)) ℂ ↦ Matrix.trace x.1) hg
      rw [htr1, trace_endoscopicSignMatrix, htr2] at htr_eq
      have h2 : (2 : ℂ) * ((n₁ : ℂ) - (n₂ : ℂ)) = 0 := by linear_combination htr_eq
      rcases mul_eq_zero.mp h2 with h20 | hd
      · norm_num at h20
      · exact hne (Nat.cast_injective (sub_eq_zero.mp hd))
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨ga, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨gb, rfl⟩ := QuotientGroup.mk_surjective b
  rw [QuotientGroup.eq]
  change ga⁻¹ * gb ∈ endoscopicDualInnerSubgroup n₁ n₂
  rw [← ker_endoscopicSignChar hpos, MonoidHom.mem_ker, map_mul, map_inv,
    htriv ga, htriv gb, inv_one, mul_one]

/-- Exact outer automorphism cardinality $|\mathrm{Out}_G(U(n_1) \times U(n_2))| = 1$ when
$n_1 \ne n_2$. -/
theorem natCard_endoscopicOutGroup_of_ne {n₁ n₂ : ℕ} (h₁ : 1 ≤ n₁) (h₂ : 1 ≤ n₂)
    (hne : n₁ ≠ n₂) : Nat.card (EndoscopicOutGroup n₁ n₂) = 1 := by
  have := subsingleton_endoscopicOutGroup_of_ne h₁ h₂ hne
  exact Nat.card_unique

/-- In the principal case ($n_2 = 0$), $\mathrm{Out}_G(U(n))$ is trivial of cardinality $1$. -/
theorem subsingleton_endoscopicOutGroup_principal (n : ℕ) :
    Subsingleton (EndoscopicOutGroup n 0) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨ga, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨gb, rfl⟩ := QuotientGroup.mk_surjective b
  rw [QuotientGroup.eq]
  change ga⁻¹ * gb ∈ endoscopicDualInnerSubgroup n 0
  rw [endoscopicDualInnerSubgroup, Subgroup.mem_subgroupOf,
    ← centralizer_endoscopicSignMatrix_eq_range]
  simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  have hs1 : endoscopicSignMatrix n 0 = 1 := by
    rw [endoscopicSignMatrix_def]
    have hsc : Matrix.GeneralLinearGroup.scalar (Fin 0) (-1 : ℂˣ) = 1 := Subsingleton.elim _ _
    rw [hsc, Prod.mk_one_one, map_one]
  simp [hs1]

theorem natCard_endoscopicOutGroup_principal (n : ℕ) :
    Nat.card (EndoscopicOutGroup n 0) = 1 := by
  have := subsingleton_endoscopicOutGroup_principal n
  exact Nat.card_unique

private noncomputable def blockSwapGL (m : ℕ) : GL (Fin m ⊕ Fin m) ℂ where
  val := Matrix.fromBlocks 0 1 1 0
  inv := Matrix.fromBlocks 0 1 1 0
  val_inv := by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  inv_val := by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]

/-- Block-swap Weyl element $w = \begin{pmatrix} 0 & I_m \\ I_m & 0 \end{pmatrix} \in
\mathrm{GL}_{2m}(\mathbb{C})$ representing the nontrivial outer automorphism of
$U(m) \times U(m)$ inside $U(2m)$. -/
noncomputable def equalSplitSwapGL (m : ℕ) : GL (Fin (m + m)) ℂ :=
  Matrix.GeneralLinearGroup.reindex ℂ finSumFinEquiv (blockSwapGL m)

theorem equalSplitSwapGL_def (m : ℕ) :
    (equalSplitSwapGL m : Matrix (Fin (m + m)) (Fin (m + m)) ℂ) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 1 1 0) := (rfl)

private lemma equalSplitSwapGL_conj (m : ℕ) :
    equalSplitSwapGL m * endoscopicSignMatrix m m * (equalSplitSwapGL m)⁻¹ =
      Matrix.GeneralLinearGroup.scalar (Fin (m + m)) (-1) * endoscopicSignMatrix m m := by
  let e := Matrix.GeneralLinearGroup.reindex ℂ (finSumFinEquiv (m := m) (n := m))
  have hs : endoscopicSignMatrix m m = e (blockSign m m) := rfl
  have hsc : Matrix.GeneralLinearGroup.scalar (Fin (m + m)) (-1 : ℂˣ) =
      e (blockDiagGL m m (Matrix.GeneralLinearGroup.scalar (Fin m) (-1),
        Matrix.GeneralLinearGroup.scalar (Fin m) (-1))) := by
    apply Units.ext
    ext a b
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective a
    obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective b
    rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂ <;>
      simp [e, blockDiagGL, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        Matrix.reindex_apply, Matrix.diagonal_apply]
  rw [equalSplitSwapGL, hs, hsc, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
  congr 1; apply Units.ext
  change (blockSwapGL m).1 * (blockSign m m).1 * (blockSwapGL m)⁻¹.1 =
    (blockDiagGL m m _).1 * (blockSign m m).1
  have hswap : (blockSwapGL m).1 = Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) 1 1 0 := rfl
  have hswap_inv : (blockSwapGL m)⁻¹.1 =
      Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) 1 1 0 := rfl
  have hsign : (blockSign m m).1 =
      Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0
        (Matrix.diagonal fun _ : Fin m ↦ (-1 : ℂ)) := by
    simp [blockSign, blockDiagGL, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  have hdiag : (blockDiagGL m m (Matrix.GeneralLinearGroup.scalar (Fin m) (-1),
      Matrix.GeneralLinearGroup.scalar (Fin m) (-1))).1 =
      Matrix.fromBlocks (Matrix.diagonal fun _ : Fin m ↦ (-1 : ℂ)) 0 0
        (Matrix.diagonal fun _ : Fin m ↦ (-1 : ℂ)) := by
    simp [blockDiagGL, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  rw [hswap, hswap_inv, hsign, hdiag, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  ext x y; rcases x with i | i <;> rcases y with j | j <;>
    simp [Matrix.diagonal_apply, Matrix.one_apply]

theorem equalSplitSwapGL_mem (m : ℕ) : equalSplitSwapGL m ∈ EndoscopicDualAut m m :=
  ⟨-1, equalSplitSwapGL_conj m⟩

/-- When $n_1 = n_2 = m \ge 1$, the outer automorphism group
$\mathrm{Out}_{U(2m)}(U(m) \times U(m))$ has order $2$ (generated by the factor-swap Weyl element).
-/
theorem natCard_endoscopicOutGroup_eq_two {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (EndoscopicOutGroup m m) = 2 := by
  have hpos : 1 ≤ m + m := by omega
  let w : EndoscopicDualAut m m := ⟨equalSplitSwapGL m, equalSplitSwapGL_mem m⟩
  have hw_spec : w.1 * endoscopicSignMatrix m m * w.1⁻¹ =
      Matrix.GeneralLinearGroup.scalar (Fin (m + m)) (endoscopicSignChar m m hpos w) *
        endoscopicSignMatrix m m := w.2.choose_spec
  have hw_sign : endoscopicSignChar m m hpos w = -1 := by
    have hdiff : Matrix.GeneralLinearGroup.scalar (Fin (m + m))
        (endoscopicSignChar m m hpos w * (-1 : ℂˣ)⁻¹) * endoscopicSignMatrix m m =
        endoscopicSignMatrix m m := by
      calc Matrix.GeneralLinearGroup.scalar (Fin (m + m))
            (endoscopicSignChar m m hpos w * (-1 : ℂˣ)⁻¹) * endoscopicSignMatrix m m
          = Matrix.GeneralLinearGroup.scalar (Fin (m + m)) (-1 : ℂˣ)⁻¹ *
              (Matrix.GeneralLinearGroup.scalar (Fin (m + m)) (endoscopicSignChar m m hpos w) *
                endoscopicSignMatrix m m) := by
              rw [mul_comm (endoscopicSignChar m m hpos w), map_mul, mul_assoc]
        _ = Matrix.GeneralLinearGroup.scalar (Fin (m + m)) (-1 : ℂˣ)⁻¹ *
              (Matrix.GeneralLinearGroup.scalar (Fin (m + m)) (-1 : ℂˣ) *
                endoscopicSignMatrix m m) := by
              rw [← hw_spec, equalSplitSwapGL_conj m]
        _ = endoscopicSignMatrix m m := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    exact eq_of_mul_inv_eq_one (scalar_eq_one_of_mul_sign hpos hdiff)
  let φ : EndoscopicOutGroup m m →* ℂˣ :=
    QuotientGroup.lift (endoscopicDualInnerSubgroup m m) (endoscopicSignChar m m hpos)
      (fun g hg ↦ by rwa [← ker_endoscopicSignChar hpos, MonoidHom.mem_ker] at hg)
  have hφ_mk (g : EndoscopicDualAut m m) :
      φ (QuotientGroup.mk g) = endoscopicSignChar m m hpos g := rfl
  have hφ_sq : ∀ x : EndoscopicOutGroup m m, φ x = 1 ∨ φ x = -1 := fun x ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact units_complex_eq_one_or_neg_one (endoscopicSignChar_sq_eq_one hpos g)
  have hm_ne : (-1 : ℂˣ) ≠ 1 := by
    intro h
    have h0 := congrArg Units.val h
    norm_num at h0
  have e : EndoscopicOutGroup m m ≃ Bool :=
    { toFun := fun x ↦ decide (φ x = 1)
      invFun := fun b ↦ if b then 1 else QuotientGroup.mk w
      left_inv := fun x ↦ by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
        rcases hφ_sq (QuotientGroup.mk g) with h1 | hm1
        · have hg1 : endoscopicSignChar m m hpos g = 1 := by simpa [hφ_mk] using h1
          simp only [h1, decide_true, ↓reduceIte]
          rw [eq_comm, QuotientGroup.eq_one_iff, ← ker_endoscopicSignChar hpos,
            MonoidHom.mem_ker, hg1]
        · have hg1 : endoscopicSignChar m m hpos g = -1 := by simpa [hφ_mk] using hm1
          simp only [hm1, hm_ne, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [QuotientGroup.eq, ← ker_endoscopicSignChar hpos, MonoidHom.mem_ker,
            map_mul, map_inv, hw_sign, hg1]
          norm_num
      right_inv := fun b ↦ by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, hφ_mk, hw_sign, hm_ne, decide_false]
        · simp only [↓reduceIte, map_one, decide_true] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

end EndoscopicOutGroup

/-! ### 4. Kottwitz Tamagawa Numbers, Constants `ι(G, H)`, and `U(1)`–`U(4)` Witnesses -/

section TamagawaAndCoeff

/-- Kottwitz's Tamagawa number formula
$\tau(G) = \frac{|\pi_0(Z(\widehat{G})^\Gamma)|}{|\ker^1(F, Z(\widehat{G}))|}$
(valid whenever $G_{\mathrm{der}}$ is simply connected, as for $U(n)$, $U(n_1) \times U(n_2)$, and
$\mathrm{Res}_{E/F}\mathrm{GL}_n$). -/
def kottwitzTamagawaFromDual (pi0Card ker1Card : ℕ) : ℚ :=
  (pi0Card : ℚ) / (ker1Card : ℚ)

theorem kottwitzTamagawaFromDual_def (pi0Card ker1Card : ℕ) :
    kottwitzTamagawaFromDual pi0Card ker1Card = (pi0Card : ℚ) / (ker1Card : ℚ) := (rfl)

/-- Kottwitz Tamagawa number $\tau(U_{E/F}(n)) = \frac{|\pi_0(Z(\widehat{U(n)})^\Gamma)|}
{|\ker^1(F, Z(\widehat{U(n)}))|}$ of any inner form of $U_{E/F}(n)$. -/
noncomputable def unitaryTamagawa (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) (n : ℕ) : ℚ :=
  kottwitzTamagawaFromDual
    (Nat.card (ConnectedComponents (dualCenterFixed n)))
    (Nat.card (ker1UnitaryDualCenter F E hdeg ιE n))

/-- Exact Tamagawa number $\tau(U_{E/F}(n)) = 2$ for every $n \ge 1$. -/
theorem unitaryTamagawa_eq_two (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {n : ℕ} (hn : 1 ≤ n) :
    unitaryTamagawa F E hdeg ιE n = 2 := by
  rw [unitaryTamagawa, kottwitzTamagawaFromDual_def,
    natCard_connectedComponents_dualCenterFixed hn,
    natCard_ker1_unitaryDualCenter F E hdeg ιE hn]
  norm_num

/-- Kottwitz Tamagawa number $\tau(U_{E/F}(n_1) \times U_{E/F}(n_2))$. -/
noncomputable def prodUnitaryTamagawa (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) (n₁ n₂ : ℕ) : ℚ :=
  kottwitzTamagawaFromDual
    (Nat.card (ConnectedComponents (prodDualCenterFixed n₁ n₂)))
    (Nat.card (ker1ProdUnitaryDualCenter F E hdeg ιE n₁ n₂))

/-- Exact Tamagawa number $\tau(U_{E/F}(n_1) \times U_{E/F}(n_2)) = 4$ for every
$n_1, n_2 \ge 1$. -/
theorem prodUnitaryTamagawa_eq_four (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {n₁ n₂ : ℕ} (h₁ : 1 ≤ n₁) (h₂ : 1 ≤ n₂) :
    prodUnitaryTamagawa F E hdeg ιE n₁ n₂ = 4 := by
  rw [prodUnitaryTamagawa, kottwitzTamagawaFromDual_def,
    natCard_connectedComponents_prodDualCenterFixed h₁ h₂,
    natCard_ker1_prodUnitaryDualCenter F E hdeg ιE h₁ h₂]
  norm_num

/-- Kottwitz Tamagawa number $\tau(\mathrm{Res}_{E/F}\mathrm{GL}_n)$. -/
noncomputable def twistedResGLTamagawa (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) (n : ℕ) : ℚ :=
  kottwitzTamagawaFromDual
    (Nat.card (ConnectedComponents (resGLDualCenterFixed n)))
    (Nat.card (ker1ResGLDualCenter F E hdeg ιE n))

/-- Exact Tamagawa number $\tau(\mathrm{Res}_{E/F}\mathrm{GL}_n) = 1$ for every $n \ge 1$. -/
theorem twistedResGLTamagawa_eq_one (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {n : ℕ} (hn : 1 ≤ n) :
    twistedResGLTamagawa F E hdeg ιE n = 1 := by
  rw [twistedResGLTamagawa, kottwitzTamagawaFromDual_def,
    natCard_connectedComponents_resGLDualCenterFixed hn,
    natCard_ker1_resGLDualCenter F E hdeg ιE n]
  norm_num

/-- Kottwitz–Shelstad endoscopic stabilization coefficient
$\iota(G, H) = \tau(G)\,\tau(H)^{-1}\,|\mathrm{Out}_G(H)|^{-1}$. -/
def kottwitzEndoscopicCoeff (tauG tauH outCard : ℚ) : ℚ :=
  tauG * tauH⁻¹ * outCard⁻¹

theorem kottwitzEndoscopicCoeff_def (tauG tauH outCard : ℚ) :
    kottwitzEndoscopicCoeff tauG tauH outCard = tauG * tauH⁻¹ * outCard⁻¹ := (rfl)

/-- Unitary endoscopic coefficient $\iota(U(n_1 + n_2), H)$ where $H = U(n_1)$ if $n_2 = 0$,
$H = U(n_2)$ if $n_1 = 0$, and $H = U(n_1) \times U(n_2)$ if $n_1, n_2 \ge 1$, computed directly
from `unitaryTamagawa`, `prodUnitaryTamagawa`, and `Nat.card (EndoscopicOutGroup n₁ n₂)`. -/
noncomputable def unitaryEndoscopicCoeff (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) (n₁ n₂ : ℕ) : ℚ :=
  if n₂ = 0 then
    kottwitzEndoscopicCoeff (unitaryTamagawa F E hdeg ιE (n₁ + n₂))
      (unitaryTamagawa F E hdeg ιE n₁) (Nat.card (EndoscopicOutGroup n₁ n₂))
  else if n₁ = 0 then
    kottwitzEndoscopicCoeff (unitaryTamagawa F E hdeg ιE (n₁ + n₂))
      (unitaryTamagawa F E hdeg ιE n₂) (Nat.card (EndoscopicOutGroup n₁ n₂))
  else
    kottwitzEndoscopicCoeff (unitaryTamagawa F E hdeg ιE (n₁ + n₂))
      (prodUnitaryTamagawa F E hdeg ιE n₁ n₂) (Nat.card (EndoscopicOutGroup n₁ n₂))

@[simp]
theorem unitaryEndoscopicCoeff_principal (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {n : ℕ} (hn : 1 ≤ n) :
    unitaryEndoscopicCoeff F E hdeg ιE n 0 = 1 := by
  simp [unitaryEndoscopicCoeff, kottwitzEndoscopicCoeff_def,
    unitaryTamagawa_eq_two F E hdeg ιE hn, natCard_endoscopicOutGroup_principal n]

theorem unitaryEndoscopicCoeff_proper_ne (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {n₁ n₂ : ℕ} (h₁ : 1 ≤ n₁) (h₂ : 1 ≤ n₂)
    (hne : n₁ ≠ n₂) :
    unitaryEndoscopicCoeff F E hdeg ιE n₁ n₂ = 1 / 2 := by
  have h10 : n₁ ≠ 0 := by omega
  have h20 : n₂ ≠ 0 := by omega
  have hsum : 1 ≤ n₁ + n₂ := by omega
  simp only [unitaryEndoscopicCoeff, h20, h10, ↓reduceIte, kottwitzEndoscopicCoeff_def,
    unitaryTamagawa_eq_two F E hdeg ιE hsum, prodUnitaryTamagawa_eq_four F E hdeg ιE h₁ h₂,
    natCard_endoscopicOutGroup_of_ne h₁ h₂ hne]
  norm_num

theorem unitaryEndoscopicCoeff_proper_eq (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {m : ℕ} (hm : 1 ≤ m) :
    unitaryEndoscopicCoeff F E hdeg ιE m m = 1 / 4 := by
  have hm0 : m ≠ 0 := by omega
  have hsum : 1 ≤ m + m := by omega
  simp only [unitaryEndoscopicCoeff, hm0, ↓reduceIte, kottwitzEndoscopicCoeff_def,
    unitaryTamagawa_eq_two F E hdeg ιE hsum, prodUnitaryTamagawa_eq_four F E hdeg ιE hm hm,
    natCard_endoscopicOutGroup_eq_two hm]
  norm_num

/-- Twisted Kottwitz–Shelstad endoscopic coefficient
$\iota((\mathrm{Res}_{E/F}\mathrm{GL}_{n_1 + n_2}, \theta), H) = \tau(\mathrm{Res}\,\mathrm{GL})
\,\tau(H)^{-1}\,|\mathrm{Out}|^{-1}$ (with $|\mathrm{Out}| = 1$ in twisted endoscopy):
$1/2$ for the two principal $U^*(n)$ data ($n_2 = 0$ or $n_1 = 0$) and $1/4$ for each proper split
($n_1, n_2 \ge 1$). -/
noncomputable def twistedResGLEndoscopicCoeff (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) (n₁ n₂ : ℕ) : ℚ :=
  if n₂ = 0 then
    kottwitzEndoscopicCoeff (twistedResGLTamagawa F E hdeg ιE (n₁ + n₂))
      (unitaryTamagawa F E hdeg ιE n₁) 1
  else if n₁ = 0 then
    kottwitzEndoscopicCoeff (twistedResGLTamagawa F E hdeg ιE (n₁ + n₂))
      (unitaryTamagawa F E hdeg ιE n₂) 1
  else
    kottwitzEndoscopicCoeff (twistedResGLTamagawa F E hdeg ιE (n₁ + n₂))
      (prodUnitaryTamagawa F E hdeg ιE n₁ n₂) 1

theorem twistedResGLEndoscopicCoeff_principal_left (F E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {n : ℕ} (hn : 1 ≤ n) :
    twistedResGLEndoscopicCoeff F E hdeg ιE n 0 = 1 / 2 := by
  simp only [twistedResGLEndoscopicCoeff, ↓reduceIte, add_zero, kottwitzEndoscopicCoeff_def,
    twistedResGLTamagawa_eq_one F E hdeg ιE hn, unitaryTamagawa_eq_two F E hdeg ιE hn]
  norm_num

theorem twistedResGLEndoscopicCoeff_principal_right (F E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {n : ℕ} (hn : 1 ≤ n) :
    twistedResGLEndoscopicCoeff F E hdeg ιE 0 n = 1 / 2 := by
  have hn0 : n ≠ 0 := by omega
  simp only [twistedResGLEndoscopicCoeff, hn0, ↓reduceIte, zero_add, kottwitzEndoscopicCoeff_def,
    twistedResGLTamagawa_eq_one F E hdeg ιE hn, unitaryTamagawa_eq_two F E hdeg ιE hn]
  norm_num

theorem twistedResGLEndoscopicCoeff_proper (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {n₁ n₂ : ℕ} (h₁ : 1 ≤ n₁) (h₂ : 1 ≤ n₂) :
    twistedResGLEndoscopicCoeff F E hdeg ιE n₁ n₂ = 1 / 4 := by
  have h10 : n₁ ≠ 0 := by omega
  have h20 : n₂ ≠ 0 := by omega
  have hsum : 1 ≤ n₁ + n₂ := by omega
  simp only [twistedResGLEndoscopicCoeff, h20, h10, ↓reduceIte, kottwitzEndoscopicCoeff_def,
    twistedResGLTamagawa_eq_one F E hdeg ιE hsum, prodUnitaryTamagawa_eq_four F E hdeg ιE h₁ h₂]
  norm_num

/-! #### Mandatory Non-Vacuity and Sanity Witnesses for $U(1)$–$U(4)$ -/

/-- Exact arithmetic verification of all Kottwitz Tamagawa numbers and stabilization constants for
$U(1), U(2), U(3), U(4)$ over any quadratic number field extension $E/F$, together with the
total $\kappa$-weight identity $1 + \frac{2}{4} \cdot 2 = 2^1$ on a 2-component elliptic torus
$E^1 \times E^1$. -/
theorem kottwitz_constants_u1_to_u4_witness (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) :
    (unitaryTamagawa F E hdeg ιE 1 = 2 ∧
      unitaryTamagawa F E hdeg ιE 2 = 2 ∧
      unitaryTamagawa F E hdeg ιE 3 = 2 ∧
      unitaryTamagawa F E hdeg ιE 4 = 2) ∧
    (prodUnitaryTamagawa F E hdeg ιE 1 1 = 4 ∧
      prodUnitaryTamagawa F E hdeg ιE 2 1 = 4 ∧
      prodUnitaryTamagawa F E hdeg ιE 3 1 = 4 ∧
      prodUnitaryTamagawa F E hdeg ιE 2 2 = 4) ∧
    (unitaryEndoscopicCoeff F E hdeg ιE 1 0 = 1 ∧
      unitaryEndoscopicCoeff F E hdeg ιE 2 0 = 1 ∧
      unitaryEndoscopicCoeff F E hdeg ιE 1 1 = 1 / 4 ∧
      unitaryEndoscopicCoeff F E hdeg ιE 3 0 = 1 ∧
      unitaryEndoscopicCoeff F E hdeg ιE 2 1 = 1 / 2 ∧
      unitaryEndoscopicCoeff F E hdeg ιE 4 0 = 1 ∧
      unitaryEndoscopicCoeff F E hdeg ιE 3 1 = 1 / 2 ∧
      unitaryEndoscopicCoeff F E hdeg ιE 2 2 = 1 / 4) ∧
    (1 + (Nat.card (EndoscopicOutGroup 1 1) : ℚ) *
        unitaryEndoscopicCoeff F E hdeg ιE 1 1 *
        (prodUnitaryTamagawa F E hdeg ιE 1 1 / unitaryTamagawa F E hdeg ιE 2) = 2 ^ 1) := by
  refine ⟨⟨unitaryTamagawa_eq_two F E hdeg ιE (by norm_num),
      unitaryTamagawa_eq_two F E hdeg ιE (by norm_num),
      unitaryTamagawa_eq_two F E hdeg ιE (by norm_num),
      unitaryTamagawa_eq_two F E hdeg ιE (by norm_num)⟩,
    ⟨prodUnitaryTamagawa_eq_four F E hdeg ιE (by norm_num) (by norm_num),
      prodUnitaryTamagawa_eq_four F E hdeg ιE (by norm_num) (by norm_num),
      prodUnitaryTamagawa_eq_four F E hdeg ιE (by norm_num) (by norm_num),
      prodUnitaryTamagawa_eq_four F E hdeg ιE (by norm_num) (by norm_num)⟩,
    ⟨unitaryEndoscopicCoeff_principal F E hdeg ιE (by norm_num),
      unitaryEndoscopicCoeff_principal F E hdeg ιE (by norm_num),
      unitaryEndoscopicCoeff_proper_eq F E hdeg ιE (by norm_num),
      unitaryEndoscopicCoeff_principal F E hdeg ιE (by norm_num),
      unitaryEndoscopicCoeff_proper_ne F E hdeg ιE (by norm_num) (by norm_num) (by norm_num),
      unitaryEndoscopicCoeff_principal F E hdeg ιE (by norm_num),
      unitaryEndoscopicCoeff_proper_ne F E hdeg ιE (by norm_num) (by norm_num) (by norm_num),
      unitaryEndoscopicCoeff_proper_eq F E hdeg ιE (by norm_num)⟩, ?_⟩
  rw [natCard_endoscopicOutGroup_eq_two (by norm_num),
    unitaryEndoscopicCoeff_proper_eq F E hdeg ιE (by norm_num),
    prodUnitaryTamagawa_eq_four F E hdeg ιE (by norm_num) (by norm_num),
    unitaryTamagawa_eq_two F E hdeg ιE (by norm_num)]
  norm_num

/-- Negative and nontriviality witnesses for dual center fixed points and endoscopic outer
automomorphisms: `2 • I_2 ∉ dualCenterFixed 2`, the swap matrix in $U(2)$ does not centralize
`endoscopicSignMatrix 1 1`, and `EndoscopicOutGroup 1 1` is nontrivial. -/
theorem dualCenter_and_outGroup_negative_witnesses :
    (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (2 : ℂ) two_ne_zero) ∉
      dualCenterFixed 2) ∧
    (equalSplitSwapGL 1 ∈ EndoscopicDualAut 1 1 ∧
      equalSplitSwapGL 1 ∉ Subgroup.centralizer {endoscopicSignMatrix 1 1}) ∧
    Nontrivial (EndoscopicOutGroup 1 1) := by
  refine ⟨?_, ⟨equalSplitSwapGL_mem 1, ?_⟩, ?_⟩
  · intro h
    rcases (mem_dualCenterFixed_iff_eq_one_or_neg_one (by norm_num) _).mp h with h1 | hm1
    · have h0 := congrArg (fun x : GL (Fin 2) ℂ ↦ x.1 0 0) h1
      simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] at h0
    · have h0 := congrArg (fun x : GL (Fin 2) ℂ ↦ x.1 0 0) hm1
      simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] at h0
      norm_num at h0
  · intro hc
    rw [Subgroup.mem_centralizer_iff] at hc
    have hc' := hc (endoscopicSignMatrix 1 1) (Set.mem_singleton _)
    have h00 := congrArg (fun x : GL (Fin 2) ℂ ↦ x.1 0 1) hc'
    have hs1 : (endoscopicSignMatrix 1 1 : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.of ![![1, 0], ![0, -1]] := by
      have hc00 := endoscopicSignMatrix_apply_castAdd 1 1 0 0
      have hc01 := endoscopicSignMatrix_apply_castAdd_natAdd 1 1 0 0
      have hc10 := endoscopicSignMatrix_apply_natAdd_castAdd 1 1 0 0
      have hc11 := endoscopicSignMatrix_apply_natAdd 1 1 0 0
      ext i j; fin_cases i <;> fin_cases j
      · simpa using hc00
      · simpa using hc01
      · simpa using hc10
      · simpa using hc11
    have hw1 : (equalSplitSwapGL 1 : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.of ![![0, 1], ![1, 0]] := by
      have hf0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 :=
        finSumFinEquiv_symm_castAdd_eq 1 1 0
      have hf1 : finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 :=
        finSumFinEquiv_symm_natAdd_eq 1 1 0
      rw [equalSplitSwapGL_def]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.reindex_apply, hf0, hf1]
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, hs1, hw1] at h00
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
    norm_num at h00
  · refine not_subsingleton_iff_nontrivial.mp fun hsub ↦ ?_
    have : Nonempty (EndoscopicOutGroup 1 1) := ⟨1⟩
    have hle : Nat.card (EndoscopicOutGroup 1 1) = 1 := Nat.card_unique
    rw [natCard_endoscopicOutGroup_eq_two (by norm_num)] at hle
    norm_num at hle

end TamagawaAndCoeff

end AutomorphicForm
