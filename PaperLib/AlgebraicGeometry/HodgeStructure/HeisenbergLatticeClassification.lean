/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.ArithmeticLattice.Cocompact
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact

/-!
# Classification of Uniform Lattices in the Real Heisenberg Group

This module defines the level-`d` discrete Heisenberg groups `HeisenbergLattice d` (for `d : ℕ`)
and proves that every uniform lattice `Γ ≤ U_3(ℝ)` in the three-dimensional real Heisenberg group
is isomorphic to `HeisenbergLattice d` for some positive integer `d ≥ 1`.

## Main declarations

* `PaperLib.HeisenbergRealization.HeisenbergLattice`: model discrete Heisenberg group `H_d` on
  `ℤ³` with multiplication `(x₁, y₁, z₁) * (x₂, y₂, z₂) = (x₁ + x₂, y₁ + y₂, z₁ + z₂ + d y₁ x₂)`.
* `PaperLib.HeisenbergRealization.HeisenbergLattice.opMulEquiv`: anti-automorphism
  `H_d ≃* H_dᵐᵒᵖ` sending `(x, y, z) ↦ (x, y, d x y - z)`.
* `PaperLib.HeisenbergRealization.exists_heisenbergLattice_mulEquiv_of_isUniformLattice`: every
  uniform lattice `Γ ≤ U_3(ℝ)` satisfies `∃ d > 0, Nonempty (HeisenbergLattice d ≃* Γ)`.

*
  (`\label{subsec:ag-hodge-heisenberg-lattice-classification}`):
  - `\label{def:ag-hodge-heisenberg-lattice-model}`:
    `PaperLib.HeisenbergRealization.HeisenbergLattice`,
    `PaperLib.HeisenbergRealization.HeisenbergLattice.opMulEquiv`.
  - `\label{thm:ag-hodge-heisenberg-lattice-classification}`:
    `PaperLib.HeisenbergRealization.exists_heisenbergLattice_mulEquiv_of_isUniformLattice`.

## References

* J. W. Morgan, *The algebraic topology of smooth algebraic varieties*, Publ. Math. IHÉS **48**
  (1978), 137–204, DOI: `10.1007/BF02684316`.
* R. M. Hain and S. Zucker, *Unipotent variations of mixed Hodge structure*, Invent. Math. **88**
  (1987), no. 1, 83–124, DOI: `10.1007/BF01405093`.
* C. A. M. Peters and J. H. M. Steenbrink, *Mixed Hodge Structures*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3), vol. 52, Springer-Verlag, Berlin, 2008,
  DOI: `10.1007/978-3-540-77017-6`.
-/

public section

namespace PaperLib.HeisenbergRealization

/-! ### 1. Model discrete Heisenberg groups `H_d` -/

/-- The level-`d` discrete Heisenberg group `H_d`, with underlying set `ℤ³` and group law
`(x₁, y₁, z₁) * (x₂, y₂, z₂) = (x₁ + x₂, y₁ + y₂, z₁ + z₂ + d * y₁ * x₂)`. -/
@[ext]
structure HeisenbergLattice (d : ℕ) where
  /-- First horizontal coordinate. -/
  x : ℤ
  /-- Second horizontal coordinate. -/
  y : ℤ
  /-- Central coordinate. -/
  z : ℤ
  deriving DecidableEq

namespace HeisenbergLattice

variable {d : ℕ}

instance instGroup : Group (HeisenbergLattice d) where
  mul g h := ⟨g.x + h.x, g.y + h.y, g.z + h.z + (d : ℤ) * g.y * h.x⟩
  one := ⟨0, 0, 0⟩
  inv g := ⟨-g.x, -g.y, (d : ℤ) * g.x * g.y - g.z⟩
  mul_assoc a b c := by
    apply HeisenbergLattice.ext
    · change a.x + b.x + c.x = a.x + (b.x + c.x); ring
    · change a.y + b.y + c.y = a.y + (b.y + c.y); ring
    · change a.z + b.z + (d : ℤ) * a.y * b.x + c.z + (d : ℤ) * (a.y + b.y) * c.x =
        a.z + (b.z + c.z + (d : ℤ) * b.y * c.x) + (d : ℤ) * a.y * (b.x + c.x); ring
  one_mul a := by
    apply HeisenbergLattice.ext
    · change 0 + a.x = a.x; ring
    · change 0 + a.y = a.y; ring
    · change 0 + a.z + (d : ℤ) * 0 * a.x = a.z; ring
  mul_one a := by
    apply HeisenbergLattice.ext
    · change a.x + 0 = a.x; ring
    · change a.y + 0 = a.y; ring
    · change a.z + 0 + (d : ℤ) * a.y * 0 = a.z; ring
  inv_mul_cancel a := by
    apply HeisenbergLattice.ext
    · change -a.x + a.x = 0; ring
    · change -a.y + a.y = 0; ring
    · change (d : ℤ) * a.x * a.y - a.z + a.z + (d : ℤ) * (-a.y) * a.x = 0; ring

@[simp] theorem mul_x (g h : HeisenbergLattice d) : (g * h).x = g.x + h.x := rfl

@[simp] theorem mul_y (g h : HeisenbergLattice d) : (g * h).y = g.y + h.y := rfl

@[simp] theorem mul_z (g h : HeisenbergLattice d) :
    (g * h).z = g.z + h.z + (d : ℤ) * g.y * h.x := rfl

@[simp] theorem one_x : (1 : HeisenbergLattice d).x = 0 := rfl

@[simp] theorem one_y : (1 : HeisenbergLattice d).y = 0 := rfl

@[simp] theorem one_z : (1 : HeisenbergLattice d).z = 0 := rfl

@[simp] theorem inv_x (g : HeisenbergLattice d) : g⁻¹.x = -g.x := rfl

@[simp] theorem inv_y (g : HeisenbergLattice d) : g⁻¹.y = -g.y := rfl

@[simp] theorem inv_z (g : HeisenbergLattice d) : g⁻¹.z = (d : ℤ) * g.x * g.y - g.z := rfl

/-- Anti-automorphism `H_d ≃* H_dᵐᵒᵖ` sending `(x, y, z) ↦ (x, y, d * x * y - z)`. -/
def opMulEquiv (d : ℕ) : HeisenbergLattice d ≃* (HeisenbergLattice d)ᵐᵒᵖ where
  toFun g := .op ⟨g.x, g.y, (d : ℤ) * g.x * g.y - g.z⟩
  invFun g := ⟨g.unop.x, g.unop.y, (d : ℤ) * g.unop.x * g.unop.y - g.unop.z⟩
  left_inv g := by
    apply HeisenbergLattice.ext
    · rfl
    · rfl
    · simp only [MulOpposite.unop_op]; ring
  right_inv g := MulOpposite.unop_injective <| by
    apply HeisenbergLattice.ext
    · rfl
    · rfl
    · simp only [MulOpposite.unop_op]; ring
  map_mul' g h := MulOpposite.unop_injective <| by
    ext <;> simp only [MulOpposite.unop_mul, MulOpposite.unop_op, mul_x, mul_y, mul_z] <;> ring

end HeisenbergLattice

/-! ### 2. Coordinates and group structure on `U_3(ℝ)` -/

section Coordinates

private abbrev U3R := TauCeti.upperUnitriangularGroup (Fin 3) ℝ

private def u3Entry (g : U3R) (i j : Fin 3) : ℝ :=
  ((g : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) i j

private lemma u3Entry_diag (g : U3R) (i : Fin 3) : u3Entry g i i = 1 := by
  have h := TauCeti.UpperUnitriangularGroup.isUpperUnitriangular g
  rw [Matrix.isUpperUnitriangular_def] at h
  exact h.2 i

private lemma u3Entry_below (g : U3R) {i j : Fin 3} (h : j < i) : u3Entry g i j = 0 := by
  have hg := TauCeti.UpperUnitriangularGroup.isUpperUnitriangular g
  rw [Matrix.isUpperUnitriangular_def] at hg
  exact hg.1 h

private lemma u3_ext {g h : U3R}
    (h01 : u3Entry g 0 1 = u3Entry h 0 1)
    (h12 : u3Entry g 1 2 = u3Entry h 1 2)
    (h02 : u3Entry g 0 2 = u3Entry h 0 2) : g = h := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact (u3Entry_diag g 0).trans (u3Entry_diag h 0).symm
  · exact h01
  · exact h02
  · exact (u3Entry_below g (by decide)).trans (u3Entry_below h (by decide)).symm
  · exact (u3Entry_diag g 1).trans (u3Entry_diag h 1).symm
  · exact h12
  · exact (u3Entry_below g (by decide)).trans (u3Entry_below h (by decide)).symm
  · exact (u3Entry_below g (by decide)).trans (u3Entry_below h (by decide)).symm
  · exact (u3Entry_diag g 2).trans (u3Entry_diag h 2).symm

private lemma u3Entry_one (i j : Fin 3) :
    u3Entry 1 i j = if i = j then 1 else 0 := by
  simp [u3Entry, Matrix.one_apply]

private lemma u3Entry_mul_01 (g h : U3R) :
    u3Entry (g * h) 0 1 = u3Entry g 0 1 + u3Entry h 0 1 := by
  have h11 := u3Entry_diag h 1
  have h21 := u3Entry_below h (show (1 : Fin 3) < 2 by decide)
  have g00 := u3Entry_diag g 0
  simp only [u3Entry, Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three]
    at h11 h21 g00 ⊢
  rw [g00, h11, h21]
  ring

private lemma u3Entry_mul_12 (g h : U3R) :
    u3Entry (g * h) 1 2 = u3Entry g 1 2 + u3Entry h 1 2 := by
  have g10 := u3Entry_below g (show (0 : Fin 3) < 1 by decide)
  have g11 := u3Entry_diag g 1
  have h22 := u3Entry_diag h 2
  simp only [u3Entry, Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three]
    at g10 g11 h22 ⊢
  rw [g10, g11, h22]
  ring

private lemma u3Entry_mul_02 (g h : U3R) :
    u3Entry (g * h) 0 2 = u3Entry g 0 2 + u3Entry h 0 2 + u3Entry g 0 1 * u3Entry h 1 2 := by
  have g00 := u3Entry_diag g 0
  have h22 := u3Entry_diag h 2
  simp only [u3Entry, Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three]
    at g00 h22 ⊢
  rw [g00, h22]
  ring

private lemma u3Entry_inv_01 (g : U3R) : u3Entry g⁻¹ 0 1 = -u3Entry g 0 1 := by
  have h := u3Entry_mul_01 g⁻¹ g
  rw [inv_mul_cancel, u3Entry_one] at h
  simp only [Fin.reduceEq, ↓reduceIte] at h
  linarith

private lemma u3Entry_inv_12 (g : U3R) : u3Entry g⁻¹ 1 2 = -u3Entry g 1 2 := by
  have h := u3Entry_mul_12 g⁻¹ g
  rw [inv_mul_cancel, u3Entry_one] at h
  simp only [Fin.reduceEq, ↓reduceIte] at h
  linarith

private lemma u3Entry_inv_02 (g : U3R) :
    u3Entry g⁻¹ 0 2 = u3Entry g 0 1 * u3Entry g 1 2 - u3Entry g 0 2 := by
  have h := u3Entry_mul_02 g⁻¹ g
  rw [inv_mul_cancel, u3Entry_one, u3Entry_inv_01] at h
  simp only [Fin.reduceEq, ↓reduceIte] at h
  linarith

private noncomputable def u3Mk (a b c : ℝ) : U3R :=
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![1, a, c; 0, 1, b; 0, 0, 1]
  have hM : M.IsUpperUnitriangular := by
    rw [Matrix.isUpperUnitriangular_def]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [M] at hij ⊢
    · fin_cases i <;> simp [M]
  ⟨hM.toGL, TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hM⟩

private lemma u3Entry_u3Mk_01 (a b c : ℝ) : u3Entry (u3Mk a b c) 0 1 = a := by
  simp [u3Entry, u3Mk, Matrix.IsUpperUnitriangular.coe_toGL]

private lemma u3Entry_u3Mk_12 (a b c : ℝ) : u3Entry (u3Mk a b c) 1 2 = b := by
  simp [u3Entry, u3Mk, Matrix.IsUpperUnitriangular.coe_toGL]

private lemma u3Entry_u3Mk_02 (a b c : ℝ) : u3Entry (u3Mk a b c) 0 2 = c := by
  simp [u3Entry, u3Mk, Matrix.IsUpperUnitriangular.coe_toGL]

private lemma u3Mk_mul (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    u3Mk a₁ b₁ c₁ * u3Mk a₂ b₂ c₂ = u3Mk (a₁ + a₂) (b₁ + b₂) (c₁ + c₂ + a₁ * b₂) := by
  apply u3_ext
  · rw [u3Entry_mul_01, u3Entry_u3Mk_01, u3Entry_u3Mk_01, u3Entry_u3Mk_01]
  · rw [u3Entry_mul_12, u3Entry_u3Mk_12, u3Entry_u3Mk_12, u3Entry_u3Mk_12]
  · rw [u3Entry_mul_02, u3Entry_u3Mk_02, u3Entry_u3Mk_02, u3Entry_u3Mk_01, u3Entry_u3Mk_12,
      u3Entry_u3Mk_02]

private lemma u3Mk_eq (g : U3R) : u3Mk (u3Entry g 0 1) (u3Entry g 1 2) (u3Entry g 0 2) = g :=
  u3_ext (u3Entry_u3Mk_01 _ _ _) (u3Entry_u3Mk_12 _ _ _) (u3Entry_u3Mk_02 _ _ _)

private lemma continuous_u3Entry (i j : Fin 3) : Continuous (fun g : U3R ↦ u3Entry g i j) := by
  have h1 : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have h2 : Continuous (fun g : GL (Fin 3) ℝ ↦ (g : Matrix (Fin 3) (Fin 3) ℝ)) :=
    Units.continuous_val
  exact h1.comp (h2.comp continuous_subtype_val)

private lemma continuous_u3Mk_center : Continuous (fun z : ℝ ↦ u3Mk 0 0 z) := by
  have hmat : Continuous
      (fun z : ℝ ↦ ((u3Mk 0 0 z : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)) := by
    have hval : (fun z : ℝ ↦ ((u3Mk 0 0 z : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)) =
        fun z ↦ !![1, 0, z; 0, 1, 0; 0, 0, 1] := by
      funext z
      simp [u3Mk, Matrix.IsUpperUnitriangular.coe_toGL]
    rw [hval]
    apply continuous_pi; intro i; apply continuous_pi; intro j
    fin_cases i <;> fin_cases j <;> simp [continuous_const, continuous_id']
  apply Continuous.subtype_mk
  rw [Units.continuous_iff]
  refine ⟨hmat, ?_⟩
  have hinv : (fun z : ℝ ↦ (((u3Mk 0 0 z : GL (Fin 3) ℝ)⁻¹ : GL (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ)) =
      fun z ↦ ((u3Mk 0 0 (-z) : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) := by
    funext z
    have hmul : u3Mk 0 0 z * u3Mk 0 0 (-z) = 1 := by
      rw [u3Mk_mul]
      apply u3_ext
      · simp [u3Entry_u3Mk_01, u3Entry_one]
      · simp [u3Entry_u3Mk_12, u3Entry_one]
      · simp [u3Entry_u3Mk_02, u3Entry_one]
    have hEq : (u3Mk 0 0 z)⁻¹ = u3Mk 0 0 (-z) := inv_eq_of_mul_eq_one_right hmul
    exact congrArg (fun g : U3R ↦ ((g : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)) hEq
  change Continuous (fun z : ℝ ↦ (((u3Mk 0 0 z : GL (Fin 3) ℝ)⁻¹ : GL (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ))
  rw [hinv]
  exact hmat.comp continuous_neg

private lemma u3_commutator (g h : U3R) :
    g * h * g⁻¹ * h⁻¹ =
      u3Mk 0 0 (u3Entry g 0 1 * u3Entry h 1 2 - u3Entry h 0 1 * u3Entry g 1 2) := by
  apply u3_ext
  · rw [u3Entry_mul_01, u3Entry_mul_01, u3Entry_mul_01, u3Entry_inv_01, u3Entry_inv_01,
      u3Entry_u3Mk_01]
    ring
  · rw [u3Entry_mul_12, u3Entry_mul_12, u3Entry_mul_12, u3Entry_inv_12, u3Entry_inv_12,
      u3Entry_u3Mk_12]
    ring
  · rw [u3Entry_mul_02, u3Entry_mul_02, u3Entry_mul_02, u3Entry_mul_01, u3Entry_mul_01,
      u3Entry_mul_01, u3Entry_inv_01, u3Entry_inv_12, u3Entry_inv_12, u3Entry_inv_02,
      u3Entry_inv_02, u3Entry_u3Mk_02]
    ring

private lemma u3Mk_center_comm (z : ℝ) (g : U3R) : u3Mk 0 0 z * g = g * u3Mk 0 0 z := by
  apply u3_ext
  · rw [u3Entry_mul_01, u3Entry_mul_01, u3Entry_u3Mk_01]; ring
  · rw [u3Entry_mul_12, u3Entry_mul_12, u3Entry_u3Mk_12]; ring
  · rw [u3Entry_mul_02, u3Entry_mul_02, u3Entry_u3Mk_01, u3Entry_u3Mk_12, u3Entry_u3Mk_02]; ring

private lemma u3Mk_center_zpow (z : ℝ) (k : ℤ) : (u3Mk 0 0 z) ^ k = u3Mk 0 0 ((k : ℝ) * z) := by
  induction k using Int.induction_on with
  | zero =>
    apply u3_ext <;> simp [u3Entry_u3Mk_01, u3Entry_u3Mk_12, u3Entry_u3Mk_02, u3Entry_one]
  | succ n ih =>
    rw [zpow_add, zpow_one, ih, u3Mk_mul]
    push_cast
    congr 1 <;> ring
  | pred n ih =>
    rw [zpow_sub, zpow_one, ih]
    have hinv : (u3Mk 0 0 z)⁻¹ = u3Mk 0 0 (-z) := by
      apply inv_eq_of_mul_eq_one_right
      rw [u3Mk_mul]
      apply u3_ext <;> simp [u3Entry_u3Mk_01, u3Entry_u3Mk_12, u3Entry_u3Mk_02, u3Entry_one]
    rw [hinv, u3Mk_mul]
    push_cast
    congr 1 <;> ring

private def u3Proj : U3R →* Multiplicative (ℝ × ℝ) where
  toFun g := Multiplicative.ofAdd (u3Entry g 0 1, u3Entry g 1 2)
  map_one' := by
    change Multiplicative.ofAdd (u3Entry 1 0 1, u3Entry 1 1 2) = Multiplicative.ofAdd (0, 0)
    simp [u3Entry_one]
  map_mul' g h := by
    change Multiplicative.ofAdd (u3Entry (g * h) 0 1, u3Entry (g * h) 1 2) =
      Multiplicative.ofAdd (u3Entry g 0 1 + u3Entry h 0 1, u3Entry g 1 2 + u3Entry h 1 2)
    rw [u3Entry_mul_01, u3Entry_mul_12]

end Coordinates

/-! ### 3. Discrete subgroups of `ℝ` and rank-2 subgroups of `ℤ²` -/

section LatticeAlgebra

private lemma discrete_addSubgroup_real_eq_zmultiples (S : AddSubgroup ℝ)
    (hdisc : DiscreteTopology S) (hne : ∃ x ∈ S, x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ S = AddSubgroup.zmultiples c := by
  have hzero_open : IsOpen ({(0 : S)} : Set S) := isOpen_discrete _
  rw [Metric.isOpen_iff] at hzero_open
  obtain ⟨ε, hε, hball⟩ := hzero_open (0 : S) rfl
  have hgap : ∀ x ∈ S, |x| < ε → x = 0 := by
    intro x hx hlt
    have hmem : (⟨x, hx⟩ : S) ∈ Metric.ball (0 : S) ε := by
      simp only [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, ZeroMemClass.coe_zero, sub_zero]
      exact hlt
    exact congrArg Subtype.val (hball hmem)
  let P : Set ℝ := {x : ℝ | x ∈ S ∧ 0 < x}
  have hP_nonempty : P.Nonempty := by
    obtain ⟨x, hxS, hx0⟩ := hne
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · exact ⟨-x, S.neg_mem hxS, neg_pos.mpr hlt⟩
    · exact ⟨x, hxS, hgt⟩
  have hP_bdd : BddBelow P := ⟨0, fun _ hx ↦ le_of_lt hx.2⟩
  let c : ℝ := sInf P
  have hc_ge : ε ≤ c := by
    apply le_csInf hP_nonempty
    intro x hx
    by_contra hlt
    push Not at hlt
    have h0 := hgap x hx.1 (by rwa [abs_of_pos hx.2])
    linarith [hx.2]
  have hc_pos : 0 < c := lt_of_lt_of_le hε hc_ge
  have hc_mem : c ∈ S := by
    by_contra hc_not
    have hlt1 : c < c + ε / 2 := by linarith
    obtain ⟨x, hxP, hx_lt⟩ := exists_lt_of_csInf_lt hP_nonempty hlt1
    have hcx : c < x := lt_of_le_of_ne (csInf_le hP_bdd hxP) (fun h ↦ hc_not (h ▸ hxP.1))
    obtain ⟨y, hyP, hy_lt⟩ := exists_lt_of_csInf_lt hP_nonempty hcx
    have hxy_mem : x - y ∈ S := S.sub_mem hxP.1 hyP.1
    have hxy_pos : 0 < x - y := by linarith
    have hy_ge : c ≤ y := csInf_le hP_bdd hyP
    have hxy_lt : |x - y| < ε := by
      rw [abs_of_pos hxy_pos]
      linarith
    linarith [hgap (x - y) hxy_mem hxy_lt]
  refine ⟨c, hc_pos, ?_⟩
  ext x
  constructor
  · intro hx
    let k : ℤ := ⌊x / c⌋
    have hr_mem : x - k • c ∈ S := S.sub_mem hx (S.zsmul_mem hc_mem k)
    have hr_ge : 0 ≤ x - (k : ℝ) * c := by
      have := Int.floor_le (x / c)
      have hmul := mul_le_mul_of_nonneg_right this (le_of_lt hc_pos)
      rw [div_mul_cancel₀ x (ne_of_gt hc_pos)] at hmul
      linarith
    have hr_lt : x - (k : ℝ) * c < c := by
      have := Int.lt_floor_add_one (x / c)
      have hmul := mul_lt_mul_of_pos_right this hc_pos
      rw [div_mul_cancel₀ x (ne_of_gt hc_pos), add_mul, one_mul] at hmul
      linarith
    have hr_zero : x - (k : ℝ) * c = 0 := by
      by_contra hr_ne
      have hr_pos : 0 < x - (k : ℝ) * c := lt_of_le_of_ne hr_ge (Ne.symm hr_ne)
      have hle : c ≤ x - (k : ℝ) * c :=
        csInf_le hP_bdd ⟨by simpa [zsmul_eq_mul] using hr_mem, hr_pos⟩
      linarith
    refine ⟨k, ?_⟩
    change k • c = x
    rw [zsmul_eq_mul]
    linarith
  · rintro ⟨k, rfl⟩
    exact S.zsmul_mem hc_mem k

private lemma addSubgroup_int_eq_zmultiples (K : AddSubgroup ℤ) (hne : ∃ x ∈ K, x ≠ 0) :
    ∃ a : ℤ, 0 < a ∧ K = AddSubgroup.zmultiples a := by
  have hex : ∃ n : ℕ, 0 < n ∧ (n : ℤ) ∈ K := by
    obtain ⟨x, hxK, hx0⟩ := hne
    refine ⟨x.natAbs, Int.natAbs_pos.mpr hx0, ?_⟩
    rcases Int.natAbs_eq x with h | h
    · exact h ▸ hxK
    · have : (x.natAbs : ℤ) = -x := by omega
      exact this ▸ K.neg_mem hxK
  classical
  let n : ℕ := Nat.find hex
  have hn : 0 < n ∧ (n : ℤ) ∈ K := Nat.find_spec hex
  have hmin : ∀ m : ℕ, 0 < m → (m : ℤ) ∈ K → n ≤ m := fun m hm hmem ↦
    Nat.find_min' hex ⟨hm, hmem⟩
  refine ⟨(n : ℤ), by exact_mod_cast hn.1, ?_⟩
  ext x
  constructor
  · intro hx
    let q : ℤ := x / (n : ℤ)
    let r : ℤ := x % (n : ℤ)
    have hn_ne : (n : ℤ) ≠ 0 := by omega
    have hr_ge : 0 ≤ r := Int.emod_nonneg x hn_ne
    have hr_lt : r < (n : ℤ) := Int.emod_lt_of_pos x (by exact_mod_cast hn.1)
    have hdiv : (n : ℤ) * q + r = x := Int.mul_ediv_add_emod x (n : ℤ)
    have hr_mem : r ∈ K := by
      have : r = x - q • (n : ℤ) := by
        change r = x - q * (n : ℤ)
        linarith
      rw [this]
      exact K.sub_mem hx (K.zsmul_mem hn.2 q)
    have hr_zero : r = 0 := by
      by_contra hr_ne
      have hr_pos : 0 < r := lt_of_le_of_ne hr_ge (Ne.symm hr_ne)
      have hle := hmin r.toNat (by omega) (by simpa [Int.toNat_of_nonneg hr_ge] using hr_mem)
      omega
    refine ⟨q, ?_⟩
    change q * (n : ℤ) = x
    linarith
  · rintro ⟨q, rfl⟩
    exact K.zsmul_mem hn.2 q

private lemma addSubgroup_int_prod_basis (M : AddSubgroup (ℤ × ℤ))
    (w₁ w₂ : ℤ × ℤ) (hw₁ : w₁ ∈ M) (hw₂ : w₂ ∈ M)
    (hdet : w₁.1 * w₂.2 - w₁.2 * w₂.1 ≠ 0) :
    ∃ e₁ e₂ : ℤ × ℤ, e₁ ∈ M ∧ e₂ ∈ M ∧ e₁.1 * e₂.2 - e₁.2 * e₂.1 ≠ 0 ∧
      ∀ v ∈ M, ∃ m n : ℤ, v = m • e₁ + n • e₂ := by
  let M₁ : AddSubgroup ℤ := M.map (AddMonoidHom.fst ℤ ℤ)
  have hM₁_ne : ∃ x ∈ M₁, x ≠ 0 := by
    by_cases h1 : w₁.1 = 0
    · have h2 : w₂.1 ≠ 0 := by
        intro h2
        apply hdet
        rw [h1, h2]; ring
      exact ⟨w₂.1, ⟨w₂, hw₂, rfl⟩, h2⟩
    · exact ⟨w₁.1, ⟨w₁, hw₁, rfl⟩, h1⟩
  obtain ⟨a, ha_pos, hM₁_eq⟩ := addSubgroup_int_eq_zmultiples M₁ hM₁_ne
  have ha_mem : a ∈ M₁ := by rw [hM₁_eq]; exact AddSubgroup.mem_zmultiples a
  obtain ⟨e₁, he₁M, he₁_fst⟩ := ha_mem
  change e₁.1 = a at he₁_fst
  let K : AddSubgroup ℤ :=
    { carrier := {y : ℤ | (0, y) ∈ M}
      add_mem' := fun {y₁ y₂} h₁ h₂ ↦ by simpa using M.add_mem h₁ h₂
      zero_mem' := M.zero_mem
      neg_mem' := fun {y} h ↦ by simpa using M.neg_mem h }
  have hK_ne : ∃ y ∈ K, y ≠ 0 := by
    refine ⟨w₁.1 * w₂.2 - w₂.1 * w₁.2, ?_, by intro h; apply hdet; linarith⟩
    change (0, w₁.1 * w₂.2 - w₂.1 * w₁.2) ∈ M
    have hcomb : w₁.1 • w₂ - w₂.1 • w₁ ∈ M :=
      M.sub_mem (M.zsmul_mem hw₂ w₁.1) (M.zsmul_mem hw₁ w₂.1)
    have heq : (0, w₁.1 * w₂.2 - w₂.1 * w₁.2) = w₁.1 • w₂ - w₂.1 • w₁ := by
      ext
      · change (0 : ℤ) = w₁.1 * w₂.1 - w₂.1 * w₁.1; ring
      · change w₁.1 * w₂.2 - w₂.1 * w₁.2 = w₁.1 * w₂.2 - w₂.1 * w₁.2; rfl
    rw [heq]
    exact hcomb
  obtain ⟨b, hb_pos, hK_eq⟩ := addSubgroup_int_eq_zmultiples K hK_ne
  have he₂M : (0, b) ∈ M := by
    have hbK : b ∈ K := by rw [hK_eq]; exact AddSubgroup.mem_zmultiples b
    exact hbK
  refine ⟨e₁, (0, b), he₁M, he₂M, ?_, ?_⟩
  · dsimp only
    rw [he₁_fst]
    nlinarith
  · intro v hvM
    have hv1 : v.1 ∈ M₁ := ⟨v, hvM, rfl⟩
    rw [hM₁_eq] at hv1
    obtain ⟨m, hm⟩ := hv1
    change m * a = v.1 at hm
    have hremM : v - m • e₁ ∈ M := M.sub_mem hvM (M.zsmul_mem he₁M m)
    have hrem1 : (v - m • e₁).1 = 0 := by
      change v.1 - m * e₁.1 = 0
      rw [he₁_fst]
      linarith
    have hremK : (v - m • e₁).2 ∈ K := by
      change (0, (v - m • e₁).2) ∈ M
      rwa [← hrem1, Prod.mk.eta]
    rw [hK_eq] at hremK
    obtain ⟨n, hn⟩ := hremK
    change n * b = v.2 - m * e₁.2 at hn
    refine ⟨m, n, ?_⟩
    ext
    · change v.1 = m * e₁.1 + n * 0
      rw [he₁_fst]
      linarith
    · change v.2 = m * e₁.2 + n * b
      linarith

end LatticeAlgebra

/-! ### 4. Classification of uniform lattices in `U_3(ℝ)` -/

section Classification

private lemma exists_indep_in_uniformLattice (Γ : Subgroup U3R) [hΓ : Γ.IsUniformLattice] :
    ∃ g₁ g₂ : U3R, g₁ ∈ Γ ∧ g₂ ∈ Γ ∧
      u3Entry g₁ 0 1 * u3Entry g₂ 1 2 - u3Entry g₁ 1 2 * u3Entry g₂ 0 1 ≠ 0 := by
  have : CompactSpace (U3R ⧸ Γ) := ((Subgroup.isUniformLattice_iff (Γ := Γ)).mp hΓ).2
  have hno_vanish : ∀ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) →
      ∃ g ∈ Γ, α * u3Entry g 0 1 + β * u3Entry g 1 2 ≠ 0 := by
    intro α β hαβ
    by_contra hall
    push Not at hall
    let f : U3R → ℝ := fun g ↦ α * u3Entry g 0 1 + β * u3Entry g 1 2
    have hf_cont : Continuous f :=
      (continuous_const.mul (continuous_u3Entry 0 1)).add
        (continuous_const.mul (continuous_u3Entry 1 2))
    have hf_inv : ∀ (g : U3R) (γ : Γ), f (g * γ) = f g := by
      intro g γ
      dsimp only [f]
      rw [u3Entry_mul_01, u3Entry_mul_12]
      have hγ := hall γ.1 γ.2
      linarith
    let fQ : U3R ⧸ Γ → ℝ := Quotient.lift f (fun g₁ g₂ hrel ↦ by
      have hrel' : g₁⁻¹ * g₂ ∈ Γ := (QuotientGroup.leftRel_apply (s := Γ)).mp hrel
      have hmul : g₁ * (g₁⁻¹ * g₂) = g₂ := mul_inv_cancel_left g₁ g₂
      rw [← hmul]
      exact (hf_inv g₁ ⟨g₁⁻¹ * g₂, hrel'⟩).symm)
    have hfQ_cont : Continuous fQ := hf_cont.quotient_lift _
    have hfQ_surj : Function.Surjective fQ := by
      intro r
      rcases hαβ with hα | hβ
      · refine ⟨QuotientGroup.mk (u3Mk (r / α) 0 0), ?_⟩
        change α * u3Entry (u3Mk (r / α) 0 0) 0 1 + β * u3Entry (u3Mk (r / α) 0 0) 1 2 = r
        rw [u3Entry_u3Mk_01, u3Entry_u3Mk_12, mul_zero, add_zero, mul_div_cancel₀ r hα]
      · refine ⟨QuotientGroup.mk (u3Mk 0 (r / β) 0), ?_⟩
        change α * u3Entry (u3Mk 0 (r / β) 0) 0 1 + β * u3Entry (u3Mk 0 (r / β) 0) 1 2 = r
        rw [u3Entry_u3Mk_01, u3Entry_u3Mk_12, mul_zero, zero_add, mul_div_cancel₀ r hβ]
    have hcompact : IsCompact (Set.univ : Set ℝ) := by
      rw [← hfQ_surj.range_eq]
      exact isCompact_range hfQ_cont
    exact not_compactSpace_iff.mpr (by infer_instance) (isCompact_univ_iff.mp hcompact)
  obtain ⟨g₁, hg₁, hne₁⟩ := hno_vanish 1 0 (Or.inl one_ne_zero)
  have hg₁_ne : u3Entry g₁ 0 1 ≠ 0 := fun h ↦ hne₁ (by rw [h]; ring)
  obtain ⟨g₂, hg₂, hne₂⟩ := hno_vanish (-u3Entry g₁ 1 2) (u3Entry g₁ 0 1) (Or.inr hg₁_ne)
  refine ⟨g₁, g₂, hg₁, hg₂, ?_⟩
  intro hzero
  apply hne₂
  linarith

private lemma zpow_comm_mul_center {G : Type*} [Group G] {a b z : G}
    (hza : z * a = a * z) (hzb : z * b = b * z) (hba : b * a = a * b * z) :
    ∀ m n : ℤ, b ^ n * a ^ m = a ^ m * b ^ n * z ^ (n * m) := by
  have hba_m : ∀ m : ℤ, b * a ^ m = a ^ m * b * z ^ m := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih =>
      calc b * a ^ ((k : ℤ) + 1)
          = (b * a ^ (k : ℤ)) * a := by rw [zpow_add, zpow_one, mul_assoc]
        _ = (a ^ (k : ℤ) * b * z ^ (k : ℤ)) * a := by rw [ih]
        _ = a ^ (k : ℤ) * (b * a) * z ^ (k : ℤ) := by
            rw [mul_assoc (a ^ (k : ℤ) * b), (Commute.zpow_left hza k).eq, ← mul_assoc,
              mul_assoc (a ^ (k : ℤ))]
        _ = a ^ (k : ℤ) * (a * b * z) * z ^ (k : ℤ) := by rw [hba]
        _ = a ^ ((k : ℤ) + 1) * b * z ^ ((k : ℤ) + 1) := by
            rw [zpow_add, zpow_one, zpow_add, zpow_one]
            simp only [mul_assoc]
            rw [(Commute.zpow_right (Commute.refl z) (k : ℤ)).eq]
    | pred k ih =>
      have hba_inv : b * a⁻¹ = a⁻¹ * b * z⁻¹ := by
        have h1 : b = a * b * z * a⁻¹ := by rw [← hba, mul_inv_cancel_right]
        have h2 : a⁻¹ * b = b * z * a⁻¹ := by
          calc a⁻¹ * b = a⁻¹ * (a * b * z * a⁻¹) := by rw [← h1]
            _ = b * z * a⁻¹ := by simp only [mul_assoc, inv_mul_cancel_left]
        have h3 : a⁻¹ * b = b * a⁻¹ * z := by
          rw [h2, mul_assoc b z a⁻¹, (Commute.inv_right hza).eq, ← mul_assoc]
        calc b * a⁻¹ = (b * a⁻¹ * z) * z⁻¹ := (mul_inv_cancel_right _ _).symm
          _ = a⁻¹ * b * z⁻¹ := by rw [← h3]
      calc b * a ^ (-(k : ℤ) - 1)
          = (b * a ^ (-(k : ℤ))) * a⁻¹ := by rw [zpow_sub, zpow_one, mul_assoc]
        _ = (a ^ (-(k : ℤ)) * b * z ^ (-(k : ℤ))) * a⁻¹ := by rw [ih]
        _ = a ^ (-(k : ℤ)) * (b * a⁻¹) * z ^ (-(k : ℤ)) := by
            rw [mul_assoc (a ^ (-(k : ℤ)) * b),
              (Commute.zpow_left (Commute.inv_right hza) (-k)).eq, ← mul_assoc,
              mul_assoc (a ^ (-(k : ℤ)))]
        _ = a ^ (-(k : ℤ)) * (a⁻¹ * b * z⁻¹) * z ^ (-(k : ℤ)) := by rw [hba_inv]
        _ = a ^ (-(k : ℤ) - 1) * b * z ^ (-(k : ℤ) - 1) := by
            rw [zpow_sub, zpow_one, zpow_sub, zpow_one]
            simp only [mul_assoc]
            have hzc : z⁻¹ * z ^ (-(k : ℤ)) = z ^ (-(k : ℤ)) * z⁻¹ := by
              rw [← zpow_neg_one, ← zpow_add, ← zpow_add, add_comm]
            rw [hzc]
  intro m n
  have h1 : b * a ^ m = a ^ m * b * z ^ m := hba_m m
  have hinv_b : b⁻¹ * a ^ m = a ^ m * b⁻¹ * (z ^ m)⁻¹ := by
    have h2 : a ^ m = b⁻¹ * (a ^ m * b * z ^ m) := by rw [← h1, inv_mul_cancel_left]
    have h3 : a ^ m * b⁻¹ = b⁻¹ * a ^ m * z ^ m := by
      calc a ^ m * b⁻¹
          = b⁻¹ * (a ^ m * b * z ^ m) * b⁻¹ := by rw [← h2]
        _ = b⁻¹ * a ^ m * (b * (z ^ m * b⁻¹)) := by simp only [mul_assoc]
        _ = b⁻¹ * a ^ m * (b * (b⁻¹ * z ^ m)) := by
            rw [(Commute.zpow_left (Commute.inv_right hzb) m).eq]
        _ = b⁻¹ * a ^ m * z ^ m := by rw [mul_inv_cancel_left]
    calc b⁻¹ * a ^ m = (b⁻¹ * a ^ m * z ^ m) * (z ^ m)⁻¹ := (mul_inv_cancel_right _ _).symm
      _ = a ^ m * b⁻¹ * (z ^ m)⁻¹ := by rw [← h3]
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    calc b ^ ((k : ℤ) + 1) * a ^ m
        = b ^ (k : ℤ) * (b * a ^ m) := by rw [zpow_add, zpow_one, mul_assoc]
      _ = b ^ (k : ℤ) * (a ^ m * b * z ^ m) := by rw [h1]
      _ = (b ^ (k : ℤ) * a ^ m) * b * z ^ m := by simp only [mul_assoc]
      _ = (a ^ m * b ^ (k : ℤ) * z ^ ((k : ℤ) * m)) * b * z ^ m := by rw [ih]
      _ = a ^ m * b ^ ((k : ℤ) + 1) * z ^ (((k : ℤ) + 1) * m) := by
          rw [zpow_add, zpow_one, add_mul, one_mul, zpow_add]
          simp only [mul_assoc]
          rw [← mul_assoc (z ^ ((k : ℤ) * m)) b (z ^ m),
            (Commute.zpow_left hzb ((k : ℤ) * m)).eq, mul_assoc b]
  | pred k ih =>
    calc b ^ (-(k : ℤ) - 1) * a ^ m
        = b ^ (-(k : ℤ)) * (b⁻¹ * a ^ m) := by rw [zpow_sub, zpow_one, mul_assoc]
      _ = b ^ (-(k : ℤ)) * (a ^ m * b⁻¹ * (z ^ m)⁻¹) := by rw [hinv_b]
      _ = (b ^ (-(k : ℤ)) * a ^ m) * b⁻¹ * (z ^ m)⁻¹ := by simp only [mul_assoc]
      _ = (a ^ m * b ^ (-(k : ℤ)) * z ^ (-(k : ℤ) * m)) * b⁻¹ * (z ^ m)⁻¹ := by rw [ih]
      _ = a ^ m * b ^ (-(k : ℤ) - 1) * z ^ ((-(k : ℤ) - 1) * m) := by
          rw [zpow_sub, zpow_one, sub_mul, one_mul, zpow_sub]
          simp only [mul_assoc]
          rw [← mul_assoc (z ^ (-(k : ℤ) * m)) b⁻¹ (z ^ m)⁻¹,
            (Commute.zpow_left (Commute.inv_right hzb) (-(k : ℤ) * m)).eq, mul_assoc b⁻¹]

/-- **Classification of uniform lattices in `U_3(ℝ)`**: every uniform lattice `Γ ≤ U_3(ℝ)` is
isomorphic to the level-`d` discrete Heisenberg group `HeisenbergLattice d` for some `d ≥ 1`. -/
theorem exists_heisenbergLattice_mulEquiv_of_isUniformLattice
    (Γ : Subgroup (TauCeti.upperUnitriangularGroup (Fin 3) ℝ)) [hΓ : Γ.IsUniformLattice] :
    ∃ d : ℕ, 0 < d ∧ Nonempty (HeisenbergLattice d ≃* Γ) := by
  have : DiscreteTopology Γ := hΓ.discreteTopology
  obtain ⟨g₁, g₂, hg₁, hg₂, hdet⟩ := exists_indep_in_uniformLattice Γ
  -- Central subgroup Γ_Z = {z ∈ ℝ | u3Mk 0 0 z ∈ Γ}
  let ΓZ : AddSubgroup ℝ :=
    { carrier := {z : ℝ | u3Mk 0 0 z ∈ Γ}
      add_mem' := fun {z₁ z₂} h₁ h₂ ↦ by
        have hmul := Γ.mul_mem h₁ h₂
        rw [u3Mk_mul] at hmul
        simpa using hmul
      zero_mem' := by
        change u3Mk 0 0 0 ∈ Γ
        have h1 : u3Mk 0 0 0 = 1 := by
          apply u3_ext <;> simp [u3Entry_u3Mk_01, u3Entry_u3Mk_12, u3Entry_u3Mk_02, u3Entry_one]
        rw [h1]
        exact Γ.one_mem
      neg_mem' := fun {z} h ↦ by
        change u3Mk 0 0 (-z) ∈ Γ
        have hinv := Γ.inv_mem h
        have heq : (u3Mk 0 0 z)⁻¹ = u3Mk 0 0 (-z) := by
          apply inv_eq_of_mul_eq_one_right
          rw [u3Mk_mul]
          apply u3_ext <;> simp [u3Entry_u3Mk_01, u3Entry_u3Mk_12, u3Entry_u3Mk_02, u3Entry_one]
        rw [← heq]
        exact hinv }
  have hΓZ_disc : DiscreteTopology ΓZ := by
    let ι : ΓZ → Γ := fun z ↦ ⟨u3Mk 0 0 z.1, z.2⟩
    have hι_cont : Continuous ι :=
      Continuous.subtype_mk (continuous_u3Mk_center.comp continuous_subtype_val) _
    have hι_inj : Function.Injective ι := by
      intro z₁ z₂ h
      apply Subtype.ext
      have h02 := congrArg (fun g : Γ ↦ u3Entry g.1 0 2) h
      simpa [ι, u3Entry_u3Mk_02] using h02
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hpre : ι ⁻¹' {ι x} = {x} := by
      ext y
      simp [hι_inj.eq_iff]
    rw [← hpre]
    exact hι_cont.isOpen_preimage {ι x} (isOpen_discrete _)
  have hΓZ_ne : ∃ z ∈ ΓZ, z ≠ 0 := by
    refine ⟨u3Entry g₁ 0 1 * u3Entry g₂ 1 2 - u3Entry g₂ 0 1 * u3Entry g₁ 1 2, ?_, ?_⟩
    · change u3Mk 0 0 _ ∈ Γ
      rw [← u3_commutator]
      exact Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hg₁ hg₂) (Γ.inv_mem hg₁)) (Γ.inv_mem hg₂)
    · intro h; apply hdet; linarith
  obtain ⟨c, hc_pos, hΓZ_eq⟩ := discrete_addSubgroup_real_eq_zmultiples ΓZ hΓZ_disc hΓZ_ne
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hc_mem : u3Mk 0 0 c ∈ Γ := by
    change c ∈ ΓZ
    rw [hΓZ_eq]
    exact AddSubgroup.mem_zmultiples c
  -- Map π(Γ) into ℤ² via T(v) = (det(v, v₁)/c, det(v, v₂)/c)
  let x₁ := u3Entry g₁ 0 1
  let y₁ := u3Entry g₁ 1 2
  let x₂ := u3Entry g₂ 0 1
  let y₂ := u3Entry g₂ 1 2
  let Δ : ℝ := x₁ * y₂ - y₁ * x₂
  have hΔ : Δ ≠ 0 := hdet
  have hdet_int : ∀ g ∈ Γ, ∃ k₁ k₂ : ℤ,
      u3Entry g 0 1 * y₁ - x₁ * u3Entry g 1 2 = (k₁ : ℝ) * c ∧
      u3Entry g 0 1 * y₂ - x₂ * u3Entry g 1 2 = (k₂ : ℝ) * c := by
    intro g hg
    have h1 : u3Entry g 0 1 * y₁ - x₁ * u3Entry g 1 2 ∈ ΓZ := by
      change u3Mk 0 0 _ ∈ Γ
      rw [← u3_commutator g g₁]
      exact Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hg hg₁) (Γ.inv_mem hg)) (Γ.inv_mem hg₁)
    have h2 : u3Entry g 0 1 * y₂ - x₂ * u3Entry g 1 2 ∈ ΓZ := by
      change u3Mk 0 0 _ ∈ Γ
      rw [← u3_commutator g g₂]
      exact Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hg hg₂) (Γ.inv_mem hg)) (Γ.inv_mem hg₂)
    rw [hΓZ_eq] at h1 h2
    obtain ⟨k₁, hk₁⟩ := h1
    obtain ⟨k₂, hk₂⟩ := h2
    dsimp only at hk₁ hk₂
    rw [zsmul_eq_mul] at hk₁ hk₂
    exact ⟨k₁, k₂, hk₁.symm, hk₂.symm⟩
  let Tinv : ℤ × ℤ → ℝ × ℝ := fun p ↦
    (((p.2 : ℝ) * x₁ - (p.1 : ℝ) * x₂) * c / Δ, ((p.2 : ℝ) * y₁ - (p.1 : ℝ) * y₂) * c / Δ)
  have hTinv_add : ∀ p q : ℤ × ℤ, Tinv (p + q) = Tinv p + Tinv q := by
    intro p q
    ext <;> dsimp only [Tinv, Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring
  have hTinv_neg : ∀ p : ℤ × ℤ, Tinv (-p) = -Tinv p := by
    intro p
    ext <;> dsimp only [Tinv, Prod.fst_neg, Prod.snd_neg] <;> push_cast <;> ring
  have hTinv_zero : Tinv (0, 0) = (0, 0) := by ext <;> simp [Tinv]
  have hTinv_zsmul : ∀ (n : ℤ) (p : ℤ × ℤ), Tinv (n • p) = (n : ℝ) • Tinv p := by
    intro n p
    ext
    · change (((n * p.2 : ℤ) : ℝ) * x₁ - ((n * p.1 : ℤ) : ℝ) * x₂) * c / Δ =
        (n : ℝ) * (((p.2 : ℝ) * x₁ - (p.1 : ℝ) * x₂) * c / Δ)
      push_cast; ring
    · change (((n * p.2 : ℤ) : ℝ) * y₁ - ((n * p.1 : ℤ) : ℝ) * y₂) * c / Δ =
        (n : ℝ) * (((p.2 : ℝ) * y₁ - (p.1 : ℝ) * y₂) * c / Δ)
      push_cast; ring
  have hTinv_eq : ∀ g : U3R, ∀ k₁ k₂ : ℤ,
      u3Entry g 0 1 * y₁ - x₁ * u3Entry g 1 2 = (k₁ : ℝ) * c →
      u3Entry g 0 1 * y₂ - x₂ * u3Entry g 1 2 = (k₂ : ℝ) * c →
      Tinv (k₁, k₂) = (u3Entry g 0 1, u3Entry g 1 2) := by
    intro g k₁ k₂ hk₁ hk₂
    ext
    · dsimp only [Tinv]
      rw [div_eq_iff hΔ]
      have : ((k₂ : ℝ) * x₁ - (k₁ : ℝ) * x₂) * c =
          ((k₂ : ℝ) * c) * x₁ - ((k₁ : ℝ) * c) * x₂ := by ring
      rw [this, ← hk₁, ← hk₂]
      dsimp only [Δ]
      ring
    · dsimp only [Tinv]
      rw [div_eq_iff hΔ]
      have : ((k₂ : ℝ) * y₁ - (k₁ : ℝ) * y₂) * c =
          ((k₂ : ℝ) * c) * y₁ - ((k₁ : ℝ) * c) * y₂ := by ring
      rw [this, ← hk₁, ← hk₂]
      dsimp only [Δ]
      ring
  let M : AddSubgroup (ℤ × ℤ) :=
    { carrier := {p : ℤ × ℤ | ∃ g ∈ Γ, (u3Entry g 0 1, u3Entry g 1 2) = Tinv p}
      add_mem' := fun {p q} ⟨g, hg, hgp⟩ ⟨h, hh, hhq⟩ ↦ by
        refine ⟨g * h, Γ.mul_mem hg hh, ?_⟩
        rw [hTinv_add, ← hgp, ← hhq]
        ext
        · exact u3Entry_mul_01 g h
        · exact u3Entry_mul_12 g h
      zero_mem' := by
        refine ⟨1, Γ.one_mem, ?_⟩
        change (u3Entry 1 0 1, u3Entry 1 1 2) = Tinv (0, 0)
        rw [hTinv_zero]
        ext <;> simp [u3Entry_one]
      neg_mem' := fun {p} ⟨g, hg, hgp⟩ ↦ by
        refine ⟨g⁻¹, Γ.inv_mem hg, ?_⟩
        rw [hTinv_neg, ← hgp]
        ext
        · exact u3Entry_inv_01 g
        · exact u3Entry_inv_12 g }
  obtain ⟨k₁₁, k₁₂, hk₁₁, hk₁₂⟩ := hdet_int g₁ hg₁
  obtain ⟨k₂₁, k₂₂, hk₂₁, hk₂₂⟩ := hdet_int g₂ hg₂
  have hw₁M : (k₁₁, k₁₂) ∈ M := ⟨g₁, hg₁, (hTinv_eq g₁ k₁₁ k₁₂ hk₁₁ hk₁₂).symm⟩
  have hw₂M : (k₂₁, k₂₂) ∈ M := ⟨g₂, hg₂, (hTinv_eq g₂ k₂₁ k₂₂ hk₂₁ hk₂₂).symm⟩
  have hw_det : k₁₁ * k₂₂ - k₁₂ * k₂₁ ≠ 0 := by
    have hk₁₁_0 : (k₁₁ : ℝ) * c = 0 := by rw [← hk₁₁]; ring
    have hk₁₂_val : (k₁₂ : ℝ) * c = Δ := by rw [← hk₁₂]; dsimp only [Δ]; ring
    have hk₂₁_val : (k₂₁ : ℝ) * c = -Δ := by rw [← hk₂₁]; dsimp only [Δ]; ring
    have hk₂₂_0 : (k₂₂ : ℝ) * c = 0 := by rw [← hk₂₂]; ring
    intro hzero
    have hR : ((k₁₁ * k₂₂ - k₁₂ * k₂₁ : ℤ) : ℝ) * c ^ 2 = 0 := by
      rw [hzero, Int.cast_zero, zero_mul]
    have hR' : ((k₁₁ * k₂₂ - k₁₂ * k₂₁ : ℤ) : ℝ) * c ^ 2 = Δ ^ 2 := by
      push_cast
      calc ((k₁₁ : ℝ) * k₂₂ - (k₁₂ : ℝ) * k₂₁) * c ^ 2
          = ((k₁₁ : ℝ) * c) * ((k₂₂ : ℝ) * c) - ((k₁₂ : ℝ) * c) * ((k₂₁ : ℝ) * c) := by ring
        _ = 0 * 0 - Δ * (-Δ) := by rw [hk₁₁_0, hk₂₂_0, hk₁₂_val, hk₂₁_val]
        _ = Δ ^ 2 := by ring
    exact pow_ne_zero 2 hΔ (hR'.symm.trans hR)
  obtain ⟨e₁, e₂, he₁M, he₂M, he_det, he_span⟩ :=
    addSubgroup_int_prod_basis M (k₁₁, k₁₂) (k₂₁, k₂₂) hw₁M hw₂M hw_det
  obtain ⟨A₀, hA₀, hA₀_proj⟩ := he₁M
  obtain ⟨B₀, hB₀, hB₀_proj⟩ := he₂M
  -- Compute det(π(B₀), π(A₀)) ≠ 0
  have hAB₀_det : u3Entry B₀ 0 1 * u3Entry A₀ 1 2 - u3Entry A₀ 0 1 * u3Entry B₀ 1 2 ≠ 0 := by
    have hA01 : u3Entry A₀ 0 1 = (Tinv e₁).1 := congrArg Prod.fst hA₀_proj
    have hA12 : u3Entry A₀ 1 2 = (Tinv e₁).2 := congrArg Prod.snd hA₀_proj
    have hB01 : u3Entry B₀ 0 1 = (Tinv e₂).1 := congrArg Prod.fst hB₀_proj
    have hB12 : u3Entry B₀ 1 2 = (Tinv e₂).2 := congrArg Prod.snd hB₀_proj
    rw [hA01, hA12, hB01, hB12]
    dsimp only [Tinv]
    have hfact :
        ((e₂.2 : ℝ) * x₁ - (e₂.1 : ℝ) * x₂) * c / Δ *
          (((e₁.2 : ℝ) * y₁ - (e₁.1 : ℝ) * y₂) * c / Δ) -
        ((e₁.2 : ℝ) * x₁ - (e₁.1 : ℝ) * x₂) * c / Δ *
          (((e₂.2 : ℝ) * y₁ - (e₂.1 : ℝ) * y₂) * c / Δ) =
        -(((e₁.1 * e₂.2 - e₁.2 * e₂.1 : ℤ) : ℝ) * c ^ 2 / Δ) := by
      push_cast
      field_simp [hΔ]
      dsimp only [Δ]
      ring
    rw [hfact]
    have hcast : ((e₁.1 * e₂.2 - e₁.2 * e₂.1 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast he_det
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hcast (pow_ne_zero 2 hc_ne)) hΔ)
  -- Choose orientation (A, B) so det(π(B), π(A)) > 0
  have hAB_exists : ∃ A B : Γ,
      0 < u3Entry B.1 0 1 * u3Entry A.1 1 2 - u3Entry A.1 0 1 * u3Entry B.1 1 2 ∧
      ∀ g : Γ, ∃ m n : ℤ,
        u3Entry g.1 0 1 = (m : ℝ) * u3Entry A.1 0 1 + (n : ℝ) * u3Entry B.1 0 1 ∧
        u3Entry g.1 1 2 = (m : ℝ) * u3Entry A.1 1 2 + (n : ℝ) * u3Entry B.1 1 2 := by
    have hspan0 : ∀ g : Γ, ∃ m n : ℤ,
        u3Entry g.1 0 1 = (m : ℝ) * u3Entry A₀ 0 1 + (n : ℝ) * u3Entry B₀ 0 1 ∧
        u3Entry g.1 1 2 = (m : ℝ) * u3Entry A₀ 1 2 + (n : ℝ) * u3Entry B₀ 1 2 := by
      intro g
      obtain ⟨r₁, r₂, hr₁, hr₂⟩ := hdet_int g.1 g.2
      have hmemM : (r₁, r₂) ∈ M := ⟨g.1, g.2, (hTinv_eq g.1 r₁ r₂ hr₁ hr₂).symm⟩
      obtain ⟨m, n, hmn⟩ := he_span (r₁, r₂) hmemM
      refine ⟨m, n, ?_⟩
      have hpair : (u3Entry g.1 0 1, u3Entry g.1 1 2) =
          (m : ℝ) • (u3Entry A₀ 0 1, u3Entry A₀ 1 2) +
            (n : ℝ) • (u3Entry B₀ 0 1, u3Entry B₀ 1 2) := by
        rw [← hTinv_eq g.1 r₁ r₂ hr₁ hr₂, hmn, hTinv_add, hTinv_zsmul, hTinv_zsmul,
          hA₀_proj, hB₀_proj]
      exact ⟨by simpa [smul_eq_mul] using congrArg Prod.fst hpair,
        by simpa [smul_eq_mul] using congrArg Prod.snd hpair⟩
    rcases lt_or_gt_of_ne hAB₀_det with hlt | hgt
    · refine ⟨⟨B₀, hB₀⟩, ⟨A₀, hA₀⟩, by linarith, fun g ↦ ?_⟩
      obtain ⟨m, n, h1, h2⟩ := hspan0 g
      exact ⟨n, m, by linarith, by linarith⟩
    · exact ⟨⟨A₀, hA₀⟩, ⟨B₀, hB₀⟩, hgt, hspan0⟩
  obtain ⟨A, B, hdet_pos, hAB_span⟩ := hAB_exists
  -- [B, A] = Z^d for some d : ℕ with 0 < d
  have hcomm_mem : u3Entry B.1 0 1 * u3Entry A.1 1 2 - u3Entry A.1 0 1 * u3Entry B.1 1 2 ∈ ΓZ := by
    change u3Mk 0 0 _ ∈ Γ
    rw [← u3_commutator B.1 A.1]
    exact Γ.mul_mem (Γ.mul_mem (Γ.mul_mem B.2 A.2) (Γ.inv_mem B.2)) (Γ.inv_mem A.2)
  rw [hΓZ_eq] at hcomm_mem
  obtain ⟨dZ, hdZ⟩ := hcomm_mem
  dsimp only at hdZ
  rw [zsmul_eq_mul] at hdZ
  have hdZ_pos : 0 < dZ := by
    have hR : (0 : ℝ) < (dZ : ℝ) := by nlinarith
    exact_mod_cast hR
  let d : ℕ := dZ.toNat
  have hd_pos : 0 < d := by omega
  have hd_cast : (d : ℝ) * c =
      u3Entry B.1 0 1 * u3Entry A.1 1 2 - u3Entry A.1 0 1 * u3Entry B.1 1 2 := by
    have : (d : ℤ) = dZ := Int.toNat_of_nonneg (le_of_lt hdZ_pos)
    rw [← hdZ]
    exact_mod_cast congrArg (fun t : ℤ ↦ (t : ℝ) * c) this
  let Z : Γ := ⟨u3Mk 0 0 c, hc_mem⟩
  have hZA : Z * A = A * Z := Subtype.ext (u3Mk_center_comm c A.1)
  have hZB : Z * B = B * Z := Subtype.ext (u3Mk_center_comm c B.1)
  have hBA : B * A = A * B * Z ^ (d : ℤ) := by
    apply Subtype.ext
    have hcomm : B.1 * A.1 * B.1⁻¹ * A.1⁻¹ = (Z.1) ^ (d : ℤ) := by
      rw [u3_commutator, ← hd_cast, u3Mk_center_zpow]
      simp
    have h1 : B.1 * A.1 = (Z.1) ^ (d : ℤ) * A.1 * B.1 := by
      calc B.1 * A.1
          = (B.1 * A.1 * B.1⁻¹ * A.1⁻¹) * A.1 * B.1 := by group
        _ = (Z.1) ^ (d : ℤ) * A.1 * B.1 := by rw [hcomm]
    have h2 : (Z.1) ^ (d : ℤ) * A.1 = A.1 * (Z.1) ^ (d : ℤ) :=
      (Commute.zpow_left (u3Mk_center_comm c A.1) (d : ℤ)).eq
    have h3 : (Z.1) ^ (d : ℤ) * B.1 = B.1 * (Z.1) ^ (d : ℤ) :=
      (Commute.zpow_left (u3Mk_center_comm c B.1) (d : ℤ)).eq
    change B.1 * A.1 = A.1 * B.1 * Z.1 ^ (d : ℤ)
    rw [h1, h2, mul_assoc, h3, ← mul_assoc]
  -- Define homomorphism φ : H_d →* Γ by (m, n, k) ↦ A^m * B^n * Z^k
  let φ : HeisenbergLattice d →* Γ :=
    { toFun := fun g ↦ A ^ g.x * B ^ g.y * Z ^ g.z
      map_one' := by simp
      map_mul' := fun g h ↦ by
        have hswap := zpow_comm_mul_center
          (Commute.zpow_left hZA (d : ℤ))
          (Commute.zpow_left hZB (d : ℤ)) hBA h.x g.y
        have hzk_A : Z ^ g.z * A ^ h.x = A ^ h.x * Z ^ g.z :=
          (Commute.zpow_right (Commute.zpow_left hZA g.z) h.x).eq
        have hzk_B : Z ^ g.z * B ^ h.y = B ^ h.y * Z ^ g.z :=
          (Commute.zpow_right (Commute.zpow_left hZB g.z) h.y).eq
        have hzd_B : (Z ^ (d : ℤ)) ^ (g.y * h.x) * B ^ h.y =
            B ^ h.y * (Z ^ (d : ℤ)) ^ (g.y * h.x) :=
          (Commute.zpow_right
            (Commute.zpow_left (Commute.zpow_left hZB (d : ℤ)) (g.y * h.x)) h.y).eq
        simp only [HeisenbergLattice.mul_x, HeisenbergLattice.mul_y, HeisenbergLattice.mul_z]
        calc A ^ (g.x + h.x) * B ^ (g.y + h.y) * Z ^ (g.z + h.z + (d : ℤ) * g.y * h.x)
            = A ^ g.x * A ^ h.x * (B ^ g.y * B ^ h.y) *
                (Z ^ g.z * Z ^ h.z * Z ^ ((d : ℤ) * (g.y * h.x))) := by
              rw [zpow_add, zpow_add, zpow_add, zpow_add, mul_assoc (d : ℤ)]
          _ = A ^ g.x * (A ^ h.x * B ^ g.y * (Z ^ (d : ℤ)) ^ (g.y * h.x)) * B ^ h.y *
                (Z ^ g.z * Z ^ h.z) := by
              have hcommZ : (Z ^ (d : ℤ)) ^ (g.y * h.x) * (Z ^ g.z * Z ^ h.z) =
                  Z ^ g.z * Z ^ h.z * (Z ^ (d : ℤ)) ^ (g.y * h.x) := by
                rw [← zpow_mul, ← zpow_add, ← zpow_add, ← zpow_add, add_comm]
              rw [zpow_mul Z (d : ℤ) (g.y * h.x)]
              calc A ^ g.x * A ^ h.x * (B ^ g.y * B ^ h.y) *
                    (Z ^ g.z * Z ^ h.z * (Z ^ (d : ℤ)) ^ (g.y * h.x))
                  = A ^ g.x * A ^ h.x * B ^ g.y *
                      (B ^ h.y * ((Z ^ (d : ℤ)) ^ (g.y * h.x) * (Z ^ g.z * Z ^ h.z))) := by
                    rw [← hcommZ]; simp only [mul_assoc]
                _ = A ^ g.x * (A ^ h.x * B ^ g.y * (Z ^ (d : ℤ)) ^ (g.y * h.x)) * B ^ h.y *
                      (Z ^ g.z * Z ^ h.z) := by
                    rw [← mul_assoc (B ^ h.y), ← hzd_B]; simp only [mul_assoc]
          _ = A ^ g.x * (B ^ g.y * A ^ h.x) * B ^ h.y * (Z ^ g.z * Z ^ h.z) := by rw [← hswap]
          _ = A ^ g.x * B ^ g.y * Z ^ g.z * (A ^ h.x * B ^ h.y * Z ^ h.z) := by
              calc A ^ g.x * (B ^ g.y * A ^ h.x) * B ^ h.y * (Z ^ g.z * Z ^ h.z)
                  = A ^ g.x * B ^ g.y * (A ^ h.x * ((B ^ h.y * Z ^ g.z) * Z ^ h.z)) := by
                    simp only [mul_assoc]
                _ = A ^ g.x * B ^ g.y * ((A ^ h.x * Z ^ g.z) * (B ^ h.y * Z ^ h.z)) := by
                    rw [← hzk_B]; simp only [mul_assoc]
                _ = A ^ g.x * B ^ g.y * Z ^ g.z * (A ^ h.x * B ^ h.y * Z ^ h.z) := by
                    rw [← hzk_A]; simp only [mul_assoc] }
  have hproj_pow : ∀ (X : U3R) (m : ℤ),
      u3Entry (X ^ m) 0 1 = (m : ℝ) * u3Entry X 0 1 ∧
      u3Entry (X ^ m) 1 2 = (m : ℝ) * u3Entry X 1 2 := by
    intro X m
    induction m using Int.induction_on with
    | zero => simp [u3Entry_one]
    | succ k ih =>
      rw [zpow_add, zpow_one, u3Entry_mul_01, u3Entry_mul_12, ih.1, ih.2]
      push_cast
      exact ⟨by ring, by ring⟩
    | pred k ih =>
      rw [zpow_sub, zpow_one, u3Entry_mul_01, u3Entry_mul_12, u3Entry_inv_01, u3Entry_inv_12,
        ih.1, ih.2]
      push_cast
      exact ⟨by ring, by ring⟩
  have hφ_proj : ∀ g : HeisenbergLattice d,
      u3Entry (φ g).1 0 1 = (g.x : ℝ) * u3Entry A.1 0 1 + (g.y : ℝ) * u3Entry B.1 0 1 ∧
      u3Entry (φ g).1 1 2 = (g.x : ℝ) * u3Entry A.1 1 2 + (g.y : ℝ) * u3Entry B.1 1 2 := by
    intro g
    have hZ01 : u3Entry (Z.1 ^ g.z) 0 1 = 0 := by
      rw [u3Mk_center_zpow, u3Entry_u3Mk_01]
    have hZ12 : u3Entry (Z.1 ^ g.z) 1 2 = 0 := by
      rw [u3Mk_center_zpow, u3Entry_u3Mk_12]
    change u3Entry (A.1 ^ g.x * B.1 ^ g.y * Z.1 ^ g.z) 0 1 = _ ∧
      u3Entry (A.1 ^ g.x * B.1 ^ g.y * Z.1 ^ g.z) 1 2 = _
    rw [u3Entry_mul_01, u3Entry_mul_01, u3Entry_mul_12, u3Entry_mul_12,
      (hproj_pow A.1 g.x).1, (hproj_pow A.1 g.x).2,
      (hproj_pow B.1 g.y).1, (hproj_pow B.1 g.y).2, hZ01, hZ12, add_zero, add_zero]
    exact ⟨rfl, rfl⟩
  have hφ_bij : Function.Bijective φ := by
    constructor
    · -- Injectivity via kernel
      rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      intro g hg
      rw [MonoidHom.mem_ker] at hg
      have hp := hφ_proj g
      rw [hg] at hp
      have h01 : (g.x : ℝ) * u3Entry A.1 0 1 + (g.y : ℝ) * u3Entry B.1 0 1 = 0 := by
        simpa [u3Entry_one] using hp.1.symm
      have h12 : (g.x : ℝ) * u3Entry A.1 1 2 + (g.y : ℝ) * u3Entry B.1 1 2 = 0 := by
        simpa [u3Entry_one] using hp.2.symm
      have hgx_R : (g.x : ℝ) = 0 := by
        have : (g.x : ℝ) * (u3Entry B.1 0 1 * u3Entry A.1 1 2 -
            u3Entry A.1 0 1 * u3Entry B.1 1 2) = 0 := by
          linear_combination -u3Entry B.1 1 2 * h01 + u3Entry B.1 0 1 * h12
        exact (mul_eq_zero.mp this).resolve_right (ne_of_gt hdet_pos)
      have hgy_R : (g.y : ℝ) = 0 := by
        have : (g.y : ℝ) * (u3Entry B.1 0 1 * u3Entry A.1 1 2 -
            u3Entry A.1 0 1 * u3Entry B.1 1 2) = 0 := by
          linear_combination u3Entry A.1 1 2 * h01 - u3Entry A.1 0 1 * h12
        exact (mul_eq_zero.mp this).resolve_right (ne_of_gt hdet_pos)
      have hgx : g.x = 0 := by exact_mod_cast hgx_R
      have hgy : g.y = 0 := by exact_mod_cast hgy_R
      have hgz1 : Z ^ g.z = 1 := by
        simpa [φ, hgx, hgy] using hg
      have hgz_R : (g.z : ℝ) * c = 0 := by
        have h02 := congrArg (fun x : Γ ↦ u3Entry x.1 0 2) hgz1
        change u3Entry (Z.1 ^ g.z) 0 2 = u3Entry 1 0 2 at h02
        rw [u3Mk_center_zpow, u3Entry_u3Mk_02, u3Entry_one] at h02
        simpa using h02
      have hgz : g.z = 0 := by
        exact_mod_cast (mul_eq_zero.mp hgz_R).resolve_right hc_ne
      ext <;> assumption
    · -- Surjectivity
      intro γ
      obtain ⟨m, n, hm, hn⟩ := hAB_span γ
      let δ : Γ := (A ^ m * B ^ n)⁻¹ * γ
      have hδ01 : u3Entry δ.1 0 1 = 0 := by
        change u3Entry ((A.1 ^ m * B.1 ^ n)⁻¹ * γ.1) 0 1 = 0
        rw [u3Entry_mul_01, u3Entry_inv_01, u3Entry_mul_01,
          (hproj_pow A.1 m).1, (hproj_pow B.1 n).1, hm]
        ring
      have hδ12 : u3Entry δ.1 1 2 = 0 := by
        change u3Entry ((A.1 ^ m * B.1 ^ n)⁻¹ * γ.1) 1 2 = 0
        rw [u3Entry_mul_12, u3Entry_inv_12, u3Entry_mul_12,
          (hproj_pow A.1 m).2, (hproj_pow B.1 n).2, hn]
        ring
      have hδ_eq : δ.1 = u3Mk 0 0 (u3Entry δ.1 0 2) := by
        calc δ.1 = u3Mk (u3Entry δ.1 0 1) (u3Entry δ.1 1 2) (u3Entry δ.1 0 2) := (u3Mk_eq δ.1).symm
          _ = u3Mk 0 0 (u3Entry δ.1 0 2) := by rw [hδ01, hδ12]
      have hδ_mem : u3Entry δ.1 0 2 ∈ ΓZ := by
        change u3Mk 0 0 (u3Entry δ.1 0 2) ∈ Γ
        exact hδ_eq ▸ δ.2
      rw [hΓZ_eq] at hδ_mem
      obtain ⟨k, hk⟩ := hδ_mem
      dsimp only at hk
      rw [zsmul_eq_mul] at hk
      refine ⟨⟨m, n, k⟩, ?_⟩
      have hδ_Z : δ = Z ^ k := by
        apply Subtype.ext
        change δ.1 = Z.1 ^ k
        rw [hδ_eq, ← hk, u3Mk_center_zpow]
      change A ^ m * B ^ n * Z ^ k = γ
      rw [← hδ_Z]
      exact mul_inv_cancel_left (A ^ m * B ^ n) γ
  exact ⟨d, hd_pos, ⟨MulEquiv.ofBijective φ hφ_bij⟩⟩

end Classification

end PaperLib.HeisenbergRealization
