/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import PaperLib.LinearAlgebra.Determinant.LaplaceExpansion
import TauCeti.LinearAlgebra.ExteriorPower.Decomposable
import TauCeti.LinearAlgebra.Matrix.Determinant.Jacobi

/-!
# Coordinate Hodge Duality, Jacobi Complementary Minors, and Exterior-Power Isometries

For a commutative ring `R`, a rank `d : ℕ`, and a degree `i ≤ d`, this module constructs the
coordinate Hodge dual linear equivalence
`PaperLib.exteriorPower.hodgeDual R hi : ⋀[R]^i (Fin d → R) ≃ₗ[R] ⋀[R]^(d - i) (Fin d → R)` and
develops its algebraic, group-equivariant, geometric, and nonarchimedean metric properties:

1. **One-based shuffle-sign formula**
   (`PaperLib.Set.powersetCard.sign_eq_neg_one_pow_oneBased_sum`):
   relates `Set.powersetCard.sign s` for `s : Set.powersetCard (Fin d) i` to the textbook
   `1`-based exponent formula `(-1 : ℤˣ) ^ (i * (i + 1) / 2 + ∑ a ∈ s.val, ((a : ℕ) + 1))`.
2. **Coordinate Hodge dual operator** (`PaperLib.exteriorPower.hodgeDual`):
   sends the `s`-th exterior power basis vector `(Pi.basisFun R (Fin d)).exteriorPower i s` to
   `Set.powersetCard.sign s • (Pi.basisFun R (Fin d)).exteriorPower (d - i) sᶜ`, satisfies the
   signed involution law `hodgeDual R (Nat.sub_le d i) (hodgeDual R hi v) =
   (-1 : ℤ) ^ (i * (d - i)) • transport v`, and mediates the complementary-degree wedge product
   against the top exterior basis vector (`PaperLib.exteriorPower.wedge_hodgeDual_eq`).
3. **Jacobi complementary minor identity**
   (`PaperLib.Matrix.SpecialLinearGroup.det_submatrix_eq_sign_smul`):
   over any commutative ring `R`, relates every `i × i` minor of `A ∈ SL(d, R)` to the
   complementary `(d - i) × (d - i)` minor of `(A⁻¹)ᵀ`, weighted by
   `(Set.powersetCard.sign I * Set.powersetCard.sign J : ℤ)`.
4. **`SL_d(R)`-equivariance** (`PaperLib.exteriorPower.hodgeDual_map_specialLinearGroup`):
   shows that `hodgeDual R hi` intertwines the exterior-power representation `⋀^i g` of
   `g ∈ SL(d, R)` with the contragredient exterior-power representation `⋀^(d - i) (g⁻¹)ᵀ`.
5. **Decomposability preservation over a field**
   (`PaperLib.exteriorPower.hodgeDual_mem_range_ιMulti`):
   over any field `K`, proves that for `i < d`, `hodgeDual K (Nat.le_of_lt hi)` maps every
   decomposable `i`-vector in `Set.range (exteriorPower.ιMulti K i)` to a decomposable
   `(d - i)`-vector in `Set.range (exteriorPower.ιMulti K (d - i))`, and for arbitrary `i ≤ d`
   maps every decomposable `i`-vector to a scalar multiple of a pure `(d - i)`-wedge
   (`PaperLib.exteriorPower.hodgeDual_exists_smul_ιMulti`).
6. **Coordinate sup-norm and ultrametric Hodge isometry**
   (`PaperLib.exteriorPower.coordSupNorm`):
   defines the exterior-power coordinate supremum seminorm on `⋀[R]^i (Fin d → R)` for any
   `SeminormedCommRing R`, establishes nonnegativity, triangle and ultrametric inequalities,
   scalar submultiplicativity and homogeneity, exact isometry of `hodgeDual`
   (`PaperLib.exteriorPower.hodgeDual_coordSupNorm`), and submultiplicativity of the exterior
   wedge product under `[IsUltrametricDist R]` (`PaperLib.exteriorPower.coordSupNorm_wedge_le`).
7. **Concrete evaluations and sharpness**: verifies explicit evaluations on `⋀^2 (Fin 4 → ℤ)`
   (the signed involution and basis evaluation) and proves that `hodgeDual` is not directly
   `SL₂(ℤ)`-equivariant (without passing to `(g⁻¹)ᵀ`) via the unipotent shear `![![1, 1], ![0, 1]]`.

## Main declarations

* `PaperLib.Set.powersetCard.sign_eq_neg_one_pow_oneBased_sum`
* `PaperLib.exteriorPower.hodgeDual`, `PaperLib.exteriorPower.hodgeDual_def`,
  `PaperLib.exteriorPower.hodgeDual_apply_basis`, `PaperLib.exteriorPower.hodgeDual_basis_repr`,
  `PaperLib.exteriorPower.hodgeDual_symm_apply_basis`, `PaperLib.exteriorPower.hodgeDual_hodgeDual`,
  `PaperLib.exteriorPower.wedge_hodgeDual_eq`
* `PaperLib.Matrix.SpecialLinearGroup.det_submatrix_eq_sign_smul`
* `PaperLib.exteriorPower.hodgeDual_map_specialLinearGroup`
* `PaperLib.exteriorPower.hodgeDual_exists_smul_ιMulti`,
  `PaperLib.exteriorPower.hodgeDual_mem_range_ιMulti`
* `PaperLib.exteriorPower.coordSupNorm`, `PaperLib.exteriorPower.coordSupNorm_def`,
  `PaperLib.exteriorPower.coordSupNorm_nonneg`, `PaperLib.exteriorPower.coordSupNorm_zero`,
  `PaperLib.exteriorPower.coordSupNorm_neg`, `PaperLib.exteriorPower.coordSupNorm_add_le`,
  `PaperLib.exteriorPower.coordSupNorm_add_le_max`, `PaperLib.exteriorPower.coordSupNorm_smul_le`,
  `PaperLib.exteriorPower.coordSupNorm_smul`, `PaperLib.exteriorPower.hodgeDual_coordSupNorm`,
  `PaperLib.exteriorPower.coordSupNorm_wedge_le`
* `PaperLib.exteriorPower.sl2Shear`, `PaperLib.exteriorPower.sl2Shear_def`,
  `PaperLib.exteriorPower.sl2Shear_apply`, `PaperLib.exteriorPower.hodgeDual_sl2Shear_ne_direct_map`
-/

public section

open Finset
open scoped Matrix

/-! ### 1. One-based shuffle-sign compatibility -/

namespace PaperLib.Set.powersetCard

open _root_.Set.powersetCard

private theorem sum_fin_val_add_tri (i : ℕ) :
    ∑ a : Fin i, (a : ℕ) + i = i * (i + 1) / 2 := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hmul : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by omega)]
    omega

/-- **One-based shuffle-sign formula.** For any `i`-element subset `s` of `Fin d`, the unshuffle
sign `Set.powersetCard.sign s` equals
`(-1 : ℤˣ) ^ (i * (i + 1) / 2 + ∑ a ∈ s.val, ((a : ℕ) + 1))`, matching the classical `1`-based
index sum convention. -/
theorem sign_eq_neg_one_pow_oneBased_sum {d i : ℕ} (s : _root_.Set.powersetCard (Fin d) i) :
    _root_.Set.powersetCard.sign s =
      (-1 : ℤˣ) ^ (i * (i + 1) / 2 + ∑ a ∈ s.val, ((a : ℕ) + 1)) := by
  rw [sign_eq_neg_one_pow_sum]
  have hsum_add : ∑ a ∈ s.val, ((a : ℕ) + 1) = ∑ a ∈ s.val, (a : ℕ) + i := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      _root_.Set.powersetCard.card_eq]
  have htri := sum_fin_val_add_tri i
  have hexp :
      i * (i + 1) / 2 + ∑ a ∈ s.val, ((a : ℕ) + 1) =
        (∑ a ∈ s.val, (a : ℕ) + ∑ a : Fin i, (a : ℕ)) + 2 * i := by
    omega
  rw [hexp, pow_add _ _ (2 * i), pow_mul]
  norm_num

end PaperLib.Set.powersetCard

/-! ### 2. Coordinate Hodge dual operator on exterior powers -/

namespace PaperLib.exteriorPower

open _root_.exteriorPower

section HodgeDual

variable (R : Type*) [CommRing R]

/-- **Coordinate Hodge dual operator** on the `i`-th exterior power of `Fin d → R`.
For `hi : i ≤ d`, it is the `R`-linear equivalence
`⋀[R]^i (Fin d → R) ≃ₗ[R] ⋀[R]^(d - i) (Fin d → R)` sending the `s`-th standard exterior basis
vector `(Pi.basisFun R (Fin d)).exteriorPower i s` to
`Set.powersetCard.sign s • (Pi.basisFun R (Fin d)).exteriorPower (d - i) sᶜ`. -/
@[expose]
noncomputable def hodgeDual {d i : ℕ} (hi : i ≤ d) :
    ⋀[R]^i (Fin d → R) ≃ₗ[R] ⋀[R]^(d - i) (Fin d → R) :=
  let b := Pi.basisFun R (Fin d)
  let hcard : (d - i) + i = Fintype.card (Fin d) := by rw [Fintype.card_fin]; omega
  (b.exteriorPower i).equiv
    (((b.exteriorPower (d - i)).reindex (Set.powersetCard.compl hcard).symm).groupSMul
      Set.powersetCard.sign)
    (Equiv.refl _)

/-- Defining characterization of `PaperLib.exteriorPower.hodgeDual` via `Module.Basis.equiv`. -/
theorem hodgeDual_def {d i : ℕ} (hi : i ≤ d) :
    hodgeDual R hi =
      ((Pi.basisFun R (Fin d)).exteriorPower i).equiv
        ((((Pi.basisFun R (Fin d)).exteriorPower (d - i)).reindex
            (Set.powersetCard.compl (m := d - i) (n := i)
              (by rw [Fintype.card_fin]; omega)).symm).groupSMul
          Set.powersetCard.sign)
        (Equiv.refl _) :=
  rfl

variable {R}

/-- Evaluation of `PaperLib.exteriorPower.hodgeDual` on a standard exterior basis vector:
`hodgeDual R hi (e_s) = sign s • e_{sᶜ}`. -/
@[grind =]
theorem hodgeDual_apply_basis {d i : ℕ} (hi : i ≤ d) (s : Set.powersetCard (Fin d) i) :
    hodgeDual R hi ((Pi.basisFun R (Fin d)).exteriorPower i s) =
      Set.powersetCard.sign s •
        (Pi.basisFun R (Fin d)).exteriorPower (d - i)
          (Set.powersetCard.compl (m := d - i) (n := i) (by rw [Fintype.card_fin]; omega) s) := by
  rw [hodgeDual_def, Module.Basis.equiv_apply]
  simp [Module.Basis.groupSMul_apply]

/-- Evaluation of `(PaperLib.exteriorPower.hodgeDual R hi).symm` on a standard exterior basis
vector: `hodgeDual.symm (e_t) = sign (tᶜ) • e_{tᶜ}`. -/
@[grind =]
theorem hodgeDual_symm_apply_basis {d i : ℕ} (hi : i ≤ d)
    (t : Set.powersetCard (Fin d) (d - i)) :
    (hodgeDual R hi).symm ((Pi.basisFun R (Fin d)).exteriorPower (d - i) t) =
      Set.powersetCard.sign
          ((Set.powersetCard.compl (m := d - i) (n := i)
            (by rw [Fintype.card_fin]; omega)).symm t) •
        (Pi.basisFun R (Fin d)).exteriorPower i
          ((Set.powersetCard.compl (m := d - i) (n := i)
            (by rw [Fintype.card_fin]; omega)).symm t) := by
  set s := (Set.powersetCard.compl (m := d - i) (n := i) (by rw [Fintype.card_fin]; omega)).symm t
  apply (hodgeDual R hi).injective
  rw [LinearEquiv.apply_symm_apply, map_zsmul_unit, hodgeDual_apply_basis, smul_smul,
    Int.units_mul_self, one_smul]
  simp [s]

/-- Coordinate formula for `PaperLib.exteriorPower.hodgeDual` in the standard exterior-power basis:
the `t`-th coordinate of `hodgeDual R hi v` is `sign (tᶜ)` times the `tᶜ`-th coordinate of `v`. -/
@[simp, grind =]
theorem hodgeDual_basis_repr {d i : ℕ} (hi : i ≤ d) (v : ⋀[R]^i (Fin d → R))
    (t : Set.powersetCard (Fin d) (d - i)) :
    ((Pi.basisFun R (Fin d)).exteriorPower (d - i)).repr (hodgeDual R hi v) t =
      Set.powersetCard.sign
          ((Set.powersetCard.compl (m := d - i) (n := i)
            (by rw [Fintype.card_fin]; omega)).symm t) •
        ((Pi.basisFun R (Fin d)).exteriorPower i).repr v
          ((Set.powersetCard.compl (m := d - i) (n := i)
            (by rw [Fintype.card_fin]; omega)).symm t) := by
  let hcard : (d - i) + i = Fintype.card (Fin d) := by rw [Fintype.card_fin]; omega
  let e := Set.powersetCard.compl hcard
  have hlin :
      (((Pi.basisFun R (Fin d)).exteriorPower (d - i)).coord t) ∘ₗ (hodgeDual R hi).toLinearMap =
        Set.powersetCard.sign (e.symm t) •
          (((Pi.basisFun R (Fin d)).exteriorPower i).coord (e.symm t)) := by
    refine ((Pi.basisFun R (Fin d)).exteriorPower i).ext fun s ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply,
      Module.Basis.coord_apply]
    rw [hodgeDual_apply_basis, map_zsmul_unit, Finsupp.smul_apply, Module.Basis.repr_self,
      Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hs : e s = t
    · have hst : s = e.symm t := (Equiv.eq_symm_apply e).mpr hs
      subst hst
      have heeq : Set.powersetCard.compl (m := d - i) (n := i)
          (by rw [Fintype.card_fin]; omega) (e.symm t) = t := hs
      simp [heeq]
    · have hne : s ≠ e.symm t := fun h ↦ hs ((Equiv.eq_symm_apply e).mp h)
      have hne' : Set.powersetCard.compl (m := d - i) (n := i)
          (by rw [Fintype.card_fin]; omega) s ≠ t := hs
      simp [hne', hne]
  exact LinearMap.congr_fun hlin v

/-- **Signed involution law for the coordinate Hodge dual.** Applying `hodgeDual` twice returns
`(-1 : ℤ) ^ (i * (d - i)) • v`, up to the canonical degree transport `d - (d - i) = i`. -/
theorem hodgeDual_hodgeDual {d i : ℕ} (hi : i ≤ d) (v : ⋀[R]^i (Fin d → R)) :
    hodgeDual R (Nat.sub_le d i) (hodgeDual R hi v) =
      (-1 : ℤ) ^ (i * (d - i)) •
        LinearEquiv.ofEq (⋀[R]^i (Fin d → R)) (⋀[R]^(d - (d - i)) (Fin d → R))
          (congrArg (⋀[R]^· (Fin d → R)) (Nat.sub_sub_self hi).symm) v := by
  have hlin :
      (hodgeDual R (Nat.sub_le d i)).toLinearMap ∘ₗ (hodgeDual R hi).toLinearMap =
        (-1 : ℤ) ^ (i * (d - i)) •
          (LinearEquiv.ofEq (⋀[R]^i (Fin d → R)) (⋀[R]^(d - (d - i)) (Fin d → R))
            (congrArg (⋀[R]^· (Fin d → R)) (Nat.sub_sub_self hi).symm)).toLinearMap := by
    refine ((Pi.basisFun R (Fin d)).exteriorPower i).ext fun s ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply]
    rw [hodgeDual_apply_basis, map_zsmul_unit, hodgeDual_apply_basis, smul_smul]
    have hsign :
        Set.powersetCard.sign s *
            Set.powersetCard.sign
              (Set.powersetCard.compl (m := d - i) (n := i)
                (by rw [Fintype.card_fin]; omega) s) =
          (-1 : ℤˣ) ^ (i * (d - i)) :=
      Set.powersetCard.sign_mul_sign_compl (by rw [Fintype.card_fin]; omega) s
    rw [hsign]
    have hcast :
        ((Pi.basisFun R (Fin d)).exteriorPower (d - (d - i)))
            (Set.powersetCard.compl (m := d - (d - i)) (n := d - i)
              (by rw [Fintype.card_fin]; omega)
              (Set.powersetCard.compl (m := d - i) (n := i)
                (by rw [Fintype.card_fin]; omega) s)) =
          LinearEquiv.ofEq (⋀[R]^i (Fin d → R)) (⋀[R]^(d - (d - i)) (Fin d → R))
            (congrArg (⋀[R]^· (Fin d → R)) (Nat.sub_sub_self hi).symm)
            ((Pi.basisFun R (Fin d)).exteriorPower i s) := by
      apply Subtype.ext
      have hval :
          ((Set.powersetCard.compl (m := d - (d - i)) (n := d - i)
              (by rw [Fintype.card_fin]; omega)
              (Set.powersetCard.compl (m := d - i) (n := i)
                (by rw [Fintype.card_fin]; omega) s) :
            Set.powersetCard (Fin d) (d - (d - i))) : Finset (Fin d)) = (s : Finset (Fin d)) := by
        ext x
        simp
      have hcoe_ofEq : ∀ {m n : ℕ} (hmn : m = n) (x : ⋀[R]^m (Fin d → R)),
          ((LinearEquiv.ofEq (⋀[R]^m (Fin d → R)) (⋀[R]^n (Fin d → R))
              (congrArg (⋀[R]^· (Fin d → R)) hmn) x : ⋀[R]^n (Fin d → R)) :
            ExteriorAlgebra R (Fin d → R)) = (x : ExteriorAlgebra R (Fin d → R)) := by
        rintro m _ rfl x; rfl
      rw [hcoe_ofEq (Nat.sub_sub_self hi).symm, ← ExteriorAlgebra.basis_eq_coe_basis,
        ← ExteriorAlgebra.basis_eq_coe_basis, hval]
    rw [hcast, Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  exact LinearMap.congr_fun hlin v

/-- **Wedge product with the Hodge dual.** For `v, w : ⋀[R]^i (Fin d → R)`, wedging `v` with
`hodgeDual R hi w` produces the sum of products of corresponding coordinates of `v` and `w` times
the top exterior basis vector `e_{univ}` in degree `i + (d - i)`. -/
theorem wedge_hodgeDual_eq {d i : ℕ} (hi : i ≤ d) (v w : ⋀[R]^i (Fin d → R)) :
    wedge R (Fin d → R) i (d - i) v (hodgeDual R hi w) =
      (∑ s : Set.powersetCard (Fin d) i,
          ((Pi.basisFun R (Fin d)).exteriorPower i).repr v s *
            ((Pi.basisFun R (Fin d)).exteriorPower i).repr w s) •
        (Pi.basisFun R (Fin d)).exteriorPower (i + (d - i))
          ⟨Finset.univ, by
            rw [Set.powersetCard.mem_iff, Finset.card_univ, Fintype.card_fin]; omega⟩ := by
  let b := Pi.basisFun R (Fin d)
  let top : ⋀[R]^(i + (d - i)) (Fin d → R) :=
    b.exteriorPower (i + (d - i))
      ⟨Finset.univ, by rw [Set.powersetCard.mem_iff, Finset.card_univ, Fintype.card_fin]; omega⟩
  have hbil :
      (wedge R (Fin d → R) i (d - i)).compl₁₂ LinearMap.id (hodgeDual R hi).toLinearMap =
        LinearMap.mk₂ R
          (fun x y ↦
            (∑ s : Set.powersetCard (Fin d) i,
              (b.exteriorPower i).repr x s * (b.exteriorPower i).repr y s) • top)
          (fun x₁ x₂ y ↦ by
            simp only [map_add, Finsupp.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib,
              add_smul])
          (fun c x y ↦ by
            simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
              ← Finset.mul_sum, smul_smul])
          (fun x y₁ y₂ ↦ by
            simp only [map_add, Finsupp.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib,
              add_smul])
          (fun c x y ↦ by
            simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm,
              ← Finset.mul_sum, smul_smul]) := by
    refine (b.exteriorPower i).ext fun s ↦ (b.exteriorPower i).ext fun t ↦ ?_
    simp only [LinearMap.compl₁₂_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
      LinearMap.mk₂_apply]
    change wedge R (Fin d → R) i (d - i) ((Pi.basisFun R (Fin d)).exteriorPower i s)
        (hodgeDual R hi ((Pi.basisFun R (Fin d)).exteriorPower i t)) = _
    rw [hodgeDual_apply_basis, map_zsmul_unit]
    have hsum :
        (∑ u : Set.powersetCard (Fin d) i,
            (b.exteriorPower i).repr (b.exteriorPower i s) u *
              (b.exteriorPower i).repr (b.exteriorPower i t) u) =
          if s = t then 1 else 0 := by
      rw [Module.Basis.repr_self, Module.Basis.repr_self, Finset.sum_eq_single s]
      · simp [Finsupp.single_apply, eq_comm]
      · intro u _ hus
        simp [Finsupp.single_apply, hus.symm]
      · simp
    rw [hsum]
    have hcard : i + (d - i) = Fintype.card (Fin d) := by rw [Fintype.card_fin]; omega
    have hcard' : (d - i) + i = Fintype.card (Fin d) := by rw [Fintype.card_fin]; omega
    let tc := Set.powersetCard.compl hcard' t
    by_cases hst : s = t
    · subst hst
      have hdisj : Disjoint s.val tc.val :=
        (Set.powersetCard.disjoint_iff_eq_compl hcard).2
          ((Set.powersetCard.compl hcard').symm_apply_apply s).symm
      simp only [↓reduceIte, one_smul]
      apply Subtype.ext
      rw [SetLike.val_smul_of_tower, wedge_apply_of_disjoint (Pi.basisFun R (Fin d)) hcard hdisj]
      have hunion : s.val ∪ tc.val = Finset.univ := by
        ext x
        simp [tc]
      rw [hunion, smul_smul, Int.units_mul_self, one_smul]
      exact ExteriorAlgebra.basis_eq_coe_basis (Pi.basisFun R (Fin d))
        (⟨Finset.univ, by
          rw [Set.powersetCard.mem_iff, Finset.card_univ, Fintype.card_fin]; omega⟩ :
          Set.powersetCard (Fin d) (i + (d - i)))
    · have hndisj : ¬ Disjoint s.val tc.val := by
        intro hdisj
        have hcomp := (Set.powersetCard.disjoint_iff_eq_compl hcard).1 hdisj
        have heq : (s : Finset (Fin d)) = (t : Finset (Fin d)) := by
          have := congrArg (fun u : Set.powersetCard (Fin d) i ↦ (u : Finset (Fin d))) hcomp
          simpa [tc] using this
        exact hst (Subtype.ext heq)
      simp only [hst, ↓reduceIte, zero_smul]
      rw [wedge_apply_of_not_disjoint (Pi.basisFun R (Fin d)) hndisj, smul_zero]
  exact LinearMap.congr_fun₂ hbil v w

end HodgeDual

end PaperLib.exteriorPower

/-! ### 3. Jacobi complementary minor identity and `SL_d(R)`-equivariance -/

namespace PaperLib.Matrix.SpecialLinearGroup

open _root_.Matrix

variable {R : Type*} [CommRing R]

/-- **Jacobi complementary minor identity for `SL_d(R)`.** Over any commutative ring `R`, for
`A : Matrix.SpecialLinearGroup (Fin d) R`, `hi : i ≤ d`, and `i`-element index subsets `I, J`, the
`J × I` minor of `A` equals `(sign I * sign J : ℤ)` times the complementary `Jᶜ × Iᶜ` minor of
`(A⁻¹)ᵀ`. -/
theorem det_submatrix_eq_sign_smul {d i : ℕ} (hi : i ≤ d)
    (A : _root_.Matrix.SpecialLinearGroup (Fin d) R)
    (I J : Set.powersetCard (Fin d) i) :
    (A.1.submatrix (Set.powersetCard.ofFinEmbEquiv.symm J)
        (Set.powersetCard.ofFinEmbEquiv.symm I)).det =
      (Set.powersetCard.sign I * Set.powersetCard.sign J : ℤ) •
        (((A⁻¹).1ᵀ).submatrix
          (Set.powersetCard.ofFinEmbEquiv.symm
            (Set.powersetCard.compl (m := d - i) (n := i)
              (by rw [Fintype.card_fin]; omega) J))
          (Set.powersetCard.ofFinEmbEquiv.symm
            (Set.powersetCard.compl (m := d - i) (n := i)
              (by rw [Fintype.card_fin]; omega) I))).det := by
  have hjac := _root_.Matrix.det_mul_det_submatrix_adjugate A.1 J.prop I.prop
  rw [A.det_coe, one_mul, one_pow, mul_one] at hjac
  have hsign_u :
      Set.powersetCard.sign I * Set.powersetCard.sign J =
        (-1 : ℤˣ) ^ (∑ a ∈ J.val, (a : ℕ) + ∑ b ∈ I.val, (b : ℕ)) := by
    rw [Set.powersetCard.sign_eq_neg_one_pow_sum I, Set.powersetCard.sign_eq_neg_one_pow_sum J,
      ← pow_add]
    have hexp :
        (∑ a ∈ I.val, (a : ℕ) + ∑ a : Fin i, (a : ℕ)) +
            (∑ b ∈ J.val, (b : ℕ) + ∑ a : Fin i, (a : ℕ)) =
          (∑ b ∈ J.val, (b : ℕ) + ∑ a ∈ I.val, (a : ℕ)) + 2 * ∑ a : Fin i, (a : ℕ) := by
      ring
    rw [hexp, pow_add _ _ (2 * ∑ a : Fin i, (a : ℕ)), pow_mul]
    norm_num
  have hsign_eq :
      ((Set.powersetCard.sign I * Set.powersetCard.sign J : ℤ) : R) =
        (-1 : R) ^ (∑ a ∈ J.val, (a : ℕ) + ∑ b ∈ I.val, (b : ℕ)) := by
    rw [← Units.val_mul, hsign_u]
    simp
  have hadj :
      ((adjugate A.1).submatrix
          (I.valᶜ.orderEmbOfFin (k := d - i) (by rw [card_compl, Fintype.card_fin, I.prop]))
          (J.valᶜ.orderEmbOfFin (k := d - i) (by rw [card_compl, Fintype.card_fin, J.prop]))).det =
        (((A⁻¹).1ᵀ).submatrix
          (Set.powersetCard.ofFinEmbEquiv.symm
            (Set.powersetCard.compl (m := d - i) (n := i)
              (by rw [Fintype.card_fin]; omega) J))
          (Set.powersetCard.ofFinEmbEquiv.symm
            (Set.powersetCard.compl (m := d - i) (n := i)
              (by rw [Fintype.card_fin]; omega) I))).det := by
    rw [← _root_.Matrix.det_transpose, _root_.Matrix.transpose_submatrix]
    rfl
  rw [hadj] at hjac
  have hsq : ((-1 : R) ^ (∑ a ∈ J.val, (a : ℕ) + ∑ b ∈ I.val, (b : ℕ))) *
      ((-1 : R) ^ (∑ a ∈ J.val, (a : ℕ) + ∑ b ∈ I.val, (b : ℕ))) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hminor :
      (A.1.submatrix (Set.powersetCard.ofFinEmbEquiv.symm J)
          (Set.powersetCard.ofFinEmbEquiv.symm I)).det =
        (A.1.submatrix (J.val.orderEmbOfFin J.prop) (I.val.orderEmbOfFin I.prop)).det :=
    rfl
  rw [hminor, zsmul_eq_mul, hsign_eq, hjac, ← mul_assoc, hsq, one_mul]

end PaperLib.Matrix.SpecialLinearGroup

namespace PaperLib.exteriorPower

open _root_.exteriorPower

section Equivariance

variable {R : Type*} [CommRing R]

private theorem toMatrix_mulVecLin_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) R) :
    LinearMap.toMatrix (Pi.basisFun R (Fin d)) (Pi.basisFun R (Fin d)) M.mulVecLin = M := by
  ext r c
  simp [Matrix.mulVec_single]

private theorem exteriorPower_map_mulVecLin_repr {d i : ℕ} (M : Matrix (Fin d) (Fin d) R)
    (I J : Set.powersetCard (Fin d) i) :
    ((Pi.basisFun R (Fin d)).exteriorPower i).repr
        (exteriorPower.map i M.mulVecLin ((Pi.basisFun R (Fin d)).exteriorPower i I)) J =
      (M.submatrix (Set.powersetCard.ofFinEmbEquiv.symm J)
        (Set.powersetCard.ofFinEmbEquiv.symm I)).det := by
  have h := Module.Basis.toMatrix_exteriorPower_map
    (Pi.basisFun R (Fin d)) (Pi.basisFun R (Fin d)) i M.mulVecLin J I
  rw [LinearMap.toMatrix_apply, toMatrix_mulVecLin_eq] at h
  rw [h, ← Matrix.det_transpose]
  congr 1

/-- **`SL_d(R)`-equivariance of the coordinate Hodge dual.** Over any commutative ring `R`, for
`hi : i ≤ d` and `g : Matrix.SpecialLinearGroup (Fin d) R`, applying `hodgeDual R hi` after
`exteriorPower.map i g.mulVecLin` equals applying `exteriorPower.map (d - i) (g⁻¹)ᵀ.mulVecLin`
after `hodgeDual R hi`. -/
theorem hodgeDual_map_specialLinearGroup {d i : ℕ} (hi : i ≤ d)
    (g : Matrix.SpecialLinearGroup (Fin d) R) (v : ⋀[R]^i (Fin d → R)) :
    hodgeDual R hi (exteriorPower.map i (g : Matrix (Fin d) (Fin d) R).mulVecLin v) =
      exteriorPower.map (d - i)
        (((g⁻¹ : Matrix.SpecialLinearGroup (Fin d) R) : Matrix (Fin d) (Fin d) R)ᵀ).mulVecLin
        (hodgeDual R hi v) := by
  let hcard : (d - i) + i = Fintype.card (Fin d) := by rw [Fintype.card_fin]; omega
  let e := Set.powersetCard.compl hcard
  let gInvT : Matrix (Fin d) (Fin d) R :=
    ((g⁻¹ : Matrix.SpecialLinearGroup (Fin d) R) : Matrix (Fin d) (Fin d) R)ᵀ
  have hlin :
      (hodgeDual R hi).toLinearMap ∘ₗ
          exteriorPower.map i (g : Matrix (Fin d) (Fin d) R).mulVecLin =
        exteriorPower.map (d - i) gInvT.mulVecLin ∘ₗ (hodgeDual R hi).toLinearMap := by
    refine ((Pi.basisFun R (Fin d)).exteriorPower i).ext fun I ↦
      ((Pi.basisFun R (Fin d)).exteriorPower (d - i)).ext_elem fun K ↦ ?_
    set J : Set.powersetCard (Fin d) i := e.symm K
    have hK : K = e J := (e.apply_symm_apply K).symm
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hodgeDual_basis_repr, hodgeDual_apply_basis, map_zsmul_unit, map_zsmul_unit,
      Finsupp.smul_apply, exteriorPower_map_mulVecLin_repr, exteriorPower_map_mulVecLin_repr]
    have hjac := PaperLib.Matrix.SpecialLinearGroup.det_submatrix_eq_sign_smul hi g I J
    rw [show (Set.powersetCard.compl (m := d - i) (n := i)
        (by rw [Fintype.card_fin]; omega)).symm K = J from rfl, hjac, hK, Units.smul_def,
      smul_smul, Units.smul_def]
    congr 1
    rw [mul_left_comm, ← Units.val_mul, Int.units_mul_self, Units.val_one, mul_one]
  exact LinearMap.congr_fun hlin v

end Equivariance

/-! ### 4. Preservation of decomposability over a field -/

section Decomposability

variable {K : Type*} [Field K]

private theorem exists_matrix_det_one_mulVec_basis {d i : ℕ} (hi : i ≤ d)
    {u : Fin i → (Fin d → K)} (hu : LinearIndependent K u) :
    ∃ (c : K) (g : Matrix.SpecialLinearGroup (Fin d) K),
      c ≠ 0 ∧
      ∀ a : Fin i,
        g.1.mulVec ((Pi.basisFun K (Fin d)) (Fin.castLE hi a)) =
          if a.val = 0 then c⁻¹ • u a else u a := by
  classical
  have hinj : Function.Injective u := hu.injective
  have hindOn : LinearIndepOn K id (Set.range u) :=
    (linearIndepOn_id_range_iff hinj).mpr hu
  let e := Module.Basis.extend hindOn
  let sIdx := hindOn.extend (Set.subset_univ (Set.range u))
  have hcard : Fintype.card sIdx = d := by
    have hfin := Module.finrank_eq_card_basis e
    rw [Module.finrank_fin_fun] at hfin
    exact hfin.symm
  let emb : Fin i ↪ sIdx :=
    ⟨fun a ↦ ⟨u a, hindOn.subset_extend _ ⟨a, rfl⟩⟩, fun a₁ a₂ h ↦ hinj (congrArg Subtype.val h)⟩
  let S : Finset sIdx := Finset.univ.map emb
  have hScard : S.card = i := by simp [S]
  have hSc_card : Sᶜ.card = d - i := by
    rw [Finset.card_compl, hcard, hScard]
  let equivC : Fin (d - i) ≃ {x : sIdx // x ∈ Sᶜ} := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, hSc_card])).symm
  let fSum : Fin i ⊕ Fin (d - i) → sIdx := Sum.elim emb (fun b ↦ (equivC b).1)
  have hfSum_inj : Function.Injective fSum := by
    rintro (a₁ | b₁) (a₂ | b₂) h
    · exact congrArg Sum.inl (emb.injective h)
    · exfalso
      dsimp only [fSum, Sum.elim_inl, Sum.elim_inr] at h
      have hmem : emb a₁ ∈ S := Finset.mem_map.mpr ⟨a₁, Finset.mem_univ _, rfl⟩
      have hnot : (equivC b₂).1 ∉ S := Finset.mem_compl.mp (equivC b₂).2
      exact hnot (h ▸ hmem)
    · exfalso
      dsimp only [fSum, Sum.elim_inl, Sum.elim_inr] at h
      have hmem : emb a₂ ∈ S := Finset.mem_map.mpr ⟨a₂, Finset.mem_univ _, rfl⟩
      have hnot : (equivC b₁).1 ∉ S := Finset.mem_compl.mp (equivC b₁).2
      exact hnot (h.symm ▸ hmem)
    · exact congrArg Sum.inr (equivC.injective (Subtype.ext h))
  have hfSum_bij : Function.Bijective fSum := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hfSum_inj, ?_⟩
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hcard]
    omega
  let σ : Fin d ≃ sIdx :=
    (finCongr (by omega : i + (d - i) = d)).symm.trans
      (finSumFinEquiv.symm.trans (Equiv.ofBijective fSum hfSum_bij))
  let B : Module.Basis (Fin d) K (Fin d → K) := e.reindex σ.symm
  have hB_init : ∀ a : Fin i, B (Fin.castLE hi a) = u a := fun a ↦ by
    have hσ : σ (Fin.castLE hi a) = emb a := by
      have h1 : (finCongr (by omega : i + (d - i) = d)).symm (Fin.castLE hi a) =
          Fin.castAdd (d - i) a := Fin.ext rfl
      simp only [σ, Equiv.trans_apply, h1]
      have h2 : finSumFinEquiv.symm (Fin.castAdd (d - i) a) = Sum.inl a :=
        finSumFinEquiv.injective (by simp)
      rw [h2]
      rfl
    simp only [B, Module.Basis.reindex_apply, Equiv.symm_symm, hσ]
    exact Module.Basis.extend_apply_self hindOn ⟨u a, hindOn.subset_extend _ ⟨a, rfl⟩⟩
  let M : Matrix (Fin d) (Fin d) K := Matrix.of fun r c ↦ B c r
  have hM_mulVec : ∀ j : Fin d, M.mulVec (Pi.basisFun K (Fin d) j) = B j := fun j ↦ by
    ext r
    simp [M, Matrix.mulVec_single]
  have hM_det_ne : M.det ≠ 0 := by
    let φ : (Fin d → K) ≃ₗ[K] (Fin d → K) := (Pi.basisFun K (Fin d)).equiv B (Equiv.refl _)
    have hM_eq : M = LinearMap.toMatrix (Pi.basisFun K (Fin d)) (Pi.basisFun K (Fin d))
        φ.toLinearMap := by
      ext r c
      rw [LinearMap.toMatrix_apply, Pi.basisFun_repr]
      exact (congrFun (Module.Basis.equiv_apply (Pi.basisFun K (Fin d)) (b' := B)
        (e := Equiv.refl _) c) r).symm
    rw [hM_eq, LinearMap.det_toMatrix]
    exact (LinearEquiv.isUnit_det' φ).ne_zero
  by_cases hd0 : d = 0
  · subst hd0
    have hi0 : i = 0 := by omega
    subst hi0
    refine ⟨1, 1, one_ne_zero, fun a ↦ Fin.elim0 a⟩
  · let c : K := M.det
    have hc : c ≠ 0 := hM_det_ne
    let j0 : Fin d := ⟨0, Nat.pos_of_ne_zero hd0⟩
    let D : Matrix (Fin d) (Fin d) K :=
      Matrix.diagonal (fun j : Fin d ↦ if j = j0 then c⁻¹ else 1)
    have hD_det : D.det = c⁻¹ := by
      rw [Matrix.det_diagonal, Finset.prod_eq_single j0]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    let G : Matrix (Fin d) (Fin d) K := M * D
    have hG_det : G.det = 1 := by
      rw [Matrix.det_mul, hD_det, mul_inv_cancel₀ hc]
    refine ⟨c, ⟨G, hG_det⟩, hc, fun a ↦ ?_⟩
    have hG_apply : G.mulVec (Pi.basisFun K (Fin d) (Fin.castLE hi a)) =
        (if Fin.castLE hi a = j0 then c⁻¹ else 1) • B (Fin.castLE hi a) := by
      have hD_vec : D.mulVec (Pi.basisFun K (Fin d) (Fin.castLE hi a)) =
          (if Fin.castLE hi a = j0 then c⁻¹ else 1) • Pi.basisFun K (Fin d) (Fin.castLE hi a) := by
        ext r
        by_cases hr : r = Fin.castLE hi a <;>
          simp [D, hr, Matrix.mulVec_diagonal, Pi.basisFun_apply]
      rw [show G = M * D from rfl, ← Matrix.mulVec_mulVec, hD_vec, Matrix.mulVec_smul]
      exact congrArg (_ • ·) (hM_mulVec (Fin.castLE hi a))
    rw [hG_apply, hB_init a]
    have hiff : Fin.castLE hi a = j0 ↔ a.val = 0 := by
      simp [j0, Fin.ext_iff]
    by_cases ha0 : a.val = 0
    · simp [hiff.mpr ha0, ha0]
    · simp [mt hiff.mp ha0, ha0]

/-- **Scalar-multiple decomposability preservation for all `i ≤ d`.** Over any field `K`, if
`v ∈ Set.range (exteriorPower.ιMulti K i)` is a decomposable `i`-vector in `⋀[K]^i (Fin d → K)`,
then `hodgeDual K hi v` is a scalar multiple of a pure `(d - i)`-wedge `ιMulti K (d - i) w`.
(In particular, when `i = d` and `v = 0`, `hodgeDual K hi 0 = 0 = 0 • ιMulti K 0 Fin.elim0`,
whereas `0 ∉ Set.range (ιMulti K 0)` because `ιMulti K 0` is constant `1`.) -/
theorem hodgeDual_exists_smul_ιMulti {d i : ℕ} (hi : i ≤ d) {v : ⋀[K]^i (Fin d → K)}
    (hv : v ∈ Set.range (exteriorPower.ιMulti K i)) :
    ∃ (c : K) (w : Fin (d - i) → (Fin d → K)),
      hodgeDual K hi v = c • exteriorPower.ιMulti K (d - i) w := by
  obtain ⟨u, rfl⟩ := hv
  by_cases hu : LinearIndependent K u
  · obtain ⟨c, g, hc, hg⟩ := exists_matrix_det_one_mulVec_basis hi hu
    let b := Pi.basisFun K (Fin d)
    let s0 : Set.powersetCard (Fin d) i :=
      Set.powersetCard.ofFinEmbEquiv (Fin.castLEOrderEmb hi)
    have hs0_emb : Set.powersetCard.ofFinEmbEquiv.symm s0 = Fin.castLEOrderEmb hi :=
      Set.powersetCard.ofFinEmbEquiv.symm_apply_apply _
    have hs0_mem : ∀ j : Fin d, j ∈ s0 ↔ j.val < i := fun j ↦ by
      rw [← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem, hs0_emb]
      exact ⟨fun ⟨a, ha⟩ ↦ by subst ha; exact a.isLt, fun hj ↦ ⟨⟨j.val, hj⟩, Fin.ext rfl⟩⟩
    have hsign_s0 : Set.powersetCard.sign s0 = 1 :=
      Set.powersetCard.sign_eq_one_of_forall_mem_iff_lt s0 hs0_mem
    have hmap : exteriorPower.map i g.1.mulVecLin (b.exteriorPower i s0) =
        (if i = 0 then 1 else c⁻¹) • exteriorPower.ιMulti K i u := by
      rw [basis_apply, ιMulti_family, hs0_emb, map_apply_ιMulti]
      by_cases hi0 : i = 0
      · subst hi0
        simp only [↓reduceIte, one_smul]
        congr 1
        ext a
        exact Fin.elim0 a
      · simp only [hi0, ↓reduceIte]
        have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
        let a0 : Fin i := ⟨0, hi_pos⟩
        have hfun : g.1.mulVecLin ∘ (⇑b ∘ ⇑(Fin.castLEOrderEmb hi)) =
            Function.update u a0 (c⁻¹ • u a0) := by
          ext a
          simp only [Function.comp_apply, Matrix.mulVecLin_apply, Fin.castLEOrderEmb_apply]
          rw [hg a]
          by_cases ha : a = a0
          · subst ha
            simp [a0]
          · have ha_ne : a.val ≠ 0 := fun h ↦ ha (Fin.ext h)
            simp [ha, ha_ne]
        rw [hfun, AlternatingMap.map_update_smul, Function.update_eq_self]
    have hscale : exteriorPower.ιMulti K i u =
        (if i = 0 then 1 else c) •
          exteriorPower.map i g.1.mulVecLin (b.exteriorPower i s0) := by
      rw [hmap, smul_smul]
      by_cases hi0 : i = 0
      · simp [hi0]
      · simp [hi0, mul_inv_cancel₀ hc]
    rw [hscale, map_smul, hodgeDual_map_specialLinearGroup hi g (b.exteriorPower i s0),
      hodgeDual_apply_basis, hsign_s0, one_smul, basis_apply, ιMulti_family, map_apply_ιMulti]
    exact ⟨if i = 0 then 1 else c, _, rfl⟩
  · have hzero : exteriorPower.ιMulti K i u = 0 :=
      (exteriorPower.ιMulti K i).map_linearDependent u hu
    rw [hzero, map_zero]
    exact ⟨0, 0, by simp⟩

/-- **Decomposability preservation over a field.** Over any field `K` and for any `hi : i < d`,
the coordinate Hodge dual `hodgeDual K (Nat.le_of_lt hi)` maps every decomposable `i`-vector in
`Set.range (exteriorPower.ιMulti K i)` to a decomposable `(d - i)`-vector in
`Set.range (exteriorPower.ιMulti K (d - i))`. (When `i = d`, every `v ∈ Set.range (ιMulti K d)`
maps to a scalar multiple of `ιMulti K 0` via `hodgeDual_exists_smul_ιMulti`.) -/
theorem hodgeDual_mem_range_ιMulti {d i : ℕ} (hi : i < d) {v : ⋀[K]^i (Fin d → K)}
    (hv : v ∈ Set.range (exteriorPower.ιMulti K i)) :
    hodgeDual K (Nat.le_of_lt hi) v ∈ Set.range (exteriorPower.ιMulti K (d - i)) := by
  obtain ⟨c, w, hw⟩ := hodgeDual_exists_smul_ιMulti (Nat.le_of_lt hi) hv
  let j0 : Fin (d - i) := ⟨0, Nat.sub_pos_of_lt hi⟩
  refine ⟨Function.update w j0 (c • w j0), ?_⟩
  rw [hw, AlternatingMap.map_update_smul, Function.update_eq_self]

end Decomposability

/-! ### 5. Coordinate sup-norm, Hodge isometry, and ultrametric wedge submultiplicativity -/

section CoordSupNorm

section Seminormed

variable {R : Type*} [SeminormedCommRing R]

/-- **Exterior-power coordinate sup-seminorm** on `⋀[R]^i (Fin d → R)` for any seminormed
commutative ring `R`: the `ℓ^∞` norm of the coordinate vector of `v` in the standard exterior-power
basis `(Pi.basisFun R (Fin d)).exteriorPower i`. -/
@[expose]
noncomputable def coordSupNorm {d i : ℕ} (v : ⋀[R]^i (Fin d → R)) : ℝ :=
  ‖((Pi.basisFun R (Fin d)).exteriorPower i).equivFun v‖

/-- Defining formula for `PaperLib.exteriorPower.coordSupNorm`. -/
theorem coordSupNorm_def {d i : ℕ} (v : ⋀[R]^i (Fin d → R)) :
    coordSupNorm v = ‖((Pi.basisFun R (Fin d)).exteriorPower i).equivFun v‖ :=
  rfl

/-- Nonnegativity of `PaperLib.exteriorPower.coordSupNorm`. -/
theorem coordSupNorm_nonneg {d i : ℕ} (v : ⋀[R]^i (Fin d → R)) : 0 ≤ coordSupNorm v :=
  norm_nonneg _

/-- `coordSupNorm 0 = 0`. -/
@[simp, grind =]
theorem coordSupNorm_zero {d i : ℕ} : coordSupNorm (0 : ⋀[R]^i (Fin d → R)) = 0 := by
  simp [coordSupNorm_def]

/-- Sign invariance: `coordSupNorm (-v) = coordSupNorm v`. -/
@[simp, grind =]
theorem coordSupNorm_neg {d i : ℕ} (v : ⋀[R]^i (Fin d → R)) :
    coordSupNorm (-v) = coordSupNorm v := by
  simp [coordSupNorm_def]

/-- Triangle inequality for `PaperLib.exteriorPower.coordSupNorm`. -/
theorem coordSupNorm_add_le {d i : ℕ} (v w : ⋀[R]^i (Fin d → R)) :
    coordSupNorm (v + w) ≤ coordSupNorm v + coordSupNorm w := by
  simpa [coordSupNorm_def, map_add] using
    norm_add_le
      (((Pi.basisFun R (Fin d)).exteriorPower i).equivFun v)
      (((Pi.basisFun R (Fin d)).exteriorPower i).equivFun w)

/-- Ultrametric triangle inequality for `PaperLib.exteriorPower.coordSupNorm` when
`[IsUltrametricDist R]`. -/
theorem coordSupNorm_add_le_max [IsUltrametricDist R] {d i : ℕ} (v w : ⋀[R]^i (Fin d → R)) :
    coordSupNorm (v + w) ≤ max (coordSupNorm v) (coordSupNorm w) := by
  rw [coordSupNorm_def, coordSupNorm_def, coordSupNorm_def, map_add]
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).mpr fun s ↦ ?_
  calc ‖(((Pi.basisFun R (Fin d)).exteriorPower i).equivFun v +
          ((Pi.basisFun R (Fin d)).exteriorPower i).equivFun w) s‖
      = ‖((Pi.basisFun R (Fin d)).exteriorPower i).equivFun v s +
          ((Pi.basisFun R (Fin d)).exteriorPower i).equivFun w s‖ := rfl
    _ ≤ max ‖((Pi.basisFun R (Fin d)).exteriorPower i).equivFun v s‖
          ‖((Pi.basisFun R (Fin d)).exteriorPower i).equivFun w s‖ :=
        IsUltrametricDist.norm_add_le_max _ _
    _ ≤ max ‖((Pi.basisFun R (Fin d)).exteriorPower i).equivFun v‖
          ‖((Pi.basisFun R (Fin d)).exteriorPower i).equivFun w‖ :=
        max_le_max (norm_le_pi_norm _ s) (norm_le_pi_norm _ s)

/-- Scalar submultiplicativity: `coordSupNorm (c • v) ≤ ‖c‖ * coordSupNorm v`. -/
theorem coordSupNorm_smul_le {d i : ℕ} (c : R) (v : ⋀[R]^i (Fin d → R)) :
    coordSupNorm (c • v) ≤ ‖c‖ * coordSupNorm v := by
  rw [coordSupNorm_def, coordSupNorm_def, map_smul]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg c) (norm_nonneg _))).mpr fun s ↦ ?_
  calc ‖(c • ((Pi.basisFun R (Fin d)).exteriorPower i).equivFun v) s‖
      = ‖c * ((Pi.basisFun R (Fin d)).exteriorPower i).equivFun v s‖ := rfl
    _ ≤ ‖c‖ * ‖((Pi.basisFun R (Fin d)).exteriorPower i).equivFun v s‖ := norm_mul_le _ _
    _ ≤ ‖c‖ * ‖((Pi.basisFun R (Fin d)).exteriorPower i).equivFun v‖ :=
        mul_le_mul_of_nonneg_left (norm_le_pi_norm _ s) (norm_nonneg c)

/-- **Hodge dual isometry for `coordSupNorm`.** For any seminormed commutative ring `R`,
`hodgeDual R hi` preserves `coordSupNorm` identically (since `sign s = ±1` and `‖-x‖ = ‖x‖`). -/
@[simp, grind =]
theorem hodgeDual_coordSupNorm {d i : ℕ} (hi : i ≤ d) (v : ⋀[R]^i (Fin d → R)) :
    coordSupNorm (hodgeDual R hi v) = coordSupNorm v := by
  let hcard : (d - i) + i = Fintype.card (Fin d) := by rw [Fintype.card_fin]; omega
  let e : Set.powersetCard (Fin d) i ≃ Set.powersetCard (Fin d) (d - i) :=
    Set.powersetCard.compl hcard
  have hnorm_eq : ∀ t : Set.powersetCard (Fin d) (d - i),
      ‖((Pi.basisFun R (Fin d)).exteriorPower (d - i)).equivFun (hodgeDual R hi v) t‖ =
        ‖((Pi.basisFun R (Fin d)).exteriorPower i).equivFun v (e.symm t)‖ := fun t ↦ by
    rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply, hodgeDual_basis_repr]
    rcases Int.units_eq_one_or (Set.powersetCard.sign (e.symm t)) with h1 | hneg
    · rw [show (Set.powersetCard.compl (m := d - i) (n := i)
        (by rw [Fintype.card_fin]; omega)).symm t = e.symm t from rfl, h1, one_smul]
    · rw [show (Set.powersetCard.compl (m := d - i) (n := i)
        (by rw [Fintype.card_fin]; omega)).symm t = e.symm t from rfl, hneg, Units.smul_def,
        Units.val_neg, Units.val_one, neg_smul, one_smul, norm_neg]
  apply le_antisymm
  · rw [coordSupNorm_def, coordSupNorm_def]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun t ↦ ?_
    rw [hnorm_eq t]
    exact norm_le_pi_norm _ (e.symm t)
  · rw [coordSupNorm_def, coordSupNorm_def]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun s ↦ ?_
    have h1 := hnorm_eq (e s)
    rw [e.symm_apply_apply] at h1
    rw [← h1]
    exact norm_le_pi_norm _ (e s)

private theorem basis_repr_wedge_eq_sum {d p q : ℕ}
    (a : ⋀[R]^p (Fin d → R)) (b : ⋀[R]^q (Fin d → R))
    (u : Set.powersetCard (Fin d) (p + q)) :
    ((Pi.basisFun R (Fin d)).exteriorPower (p + q)).repr (wedge R (Fin d → R) p q a b) u =
      ∑ s : Set.powersetCard (Fin d) p, ∑ t : Set.powersetCard (Fin d) q,
        if h : Disjoint s.val t.val ∧ s.val ∪ t.val = u.val then
          (Set.powersetCard.permOfDisjoint h.1).sign •
            (((Pi.basisFun R (Fin d)).exteriorPower p).repr a s *
              ((Pi.basisFun R (Fin d)).exteriorPower q).repr b t)
        else 0 := by
  have ha := ((Pi.basisFun R (Fin d)).exteriorPower p).sum_repr a
  have hb := ((Pi.basisFun R (Fin d)).exteriorPower q).sum_repr b
  rw [← Module.Basis.coord_apply]
  conv_lhs => rw [← ha, ← hb]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Module.Basis.coord_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hdisj : Disjoint s.val t.val
  · have hmul : wedge R (Fin d → R) p q
        ((Pi.basisFun R (Fin d)).exteriorPower p s)
        ((Pi.basisFun R (Fin d)).exteriorPower q t) =
        (Set.powersetCard.permOfDisjoint hdisj).sign •
          (Pi.basisFun R (Fin d)).exteriorPower (p + q) (Set.powersetCard.disjUnion hdisj) :=
      Subtype.ext <| by
        rw [coe_wedge, SetLike.val_smul_of_tower, ← ExteriorAlgebra.basis_eq_coe_basis,
          ← ExteriorAlgebra.basis_eq_coe_basis,
          ExteriorAlgebra.basis_mul_of_disjoint (Pi.basisFun R (Fin d)) s t hdisj,
          ← ExteriorAlgebra.basis_eq_coe_basis]
    rw [hmul, map_zsmul_unit, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hunion : s.val ∪ t.val = u.val
    · have heq : Set.powersetCard.disjUnion hdisj = u :=
        Subtype.ext (by simpa [Finset.disjUnion_eq_union] using hunion)
      have hcond : Disjoint s.val t.val ∧ s.val ∪ t.val = u.val := ⟨hdisj, hunion⟩
      simp only [heq, ↓reduceIte]
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      rcases Int.units_eq_one_or (Set.powersetCard.permOfDisjoint hdisj).sign with h1 | hneg
      · rw [h1, one_smul, one_smul, mul_one, mul_comm]
      · rw [hneg, Units.smul_def, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul,
          neg_smul, one_smul]
        ring
    · have hne : Set.powersetCard.disjUnion hdisj ≠ u := fun h ↦
        hunion (by simpa [Finset.disjUnion_eq_union] using congrArg Subtype.val h)
      have hcond : ¬ (Disjoint s.val t.val ∧ s.val ∪ t.val = u.val) := fun h ↦ hunion h.2
      simp only [hne, ↓reduceIte, smul_zero, mul_zero]
      rw [dite_eq_right_of_eq_false (eq_false hcond)]
  · have hcond : ¬ (Disjoint s.val t.val ∧ s.val ∪ t.val = u.val) := fun h ↦ hdisj h.1
    rw [wedge_apply_of_not_disjoint (Pi.basisFun R (Fin d)) hdisj, map_zero, Finsupp.zero_apply,
      mul_zero, mul_zero, dite_eq_right_of_eq_false (eq_false hcond)]

/-- **Ultrametric submultiplicativity of the exterior wedge product.** Over any seminormed
commutative ring `R` with `[IsUltrametricDist R]`,
`coordSupNorm (wedge R (Fin d → R) p q a b) ≤ coordSupNorm a * coordSupNorm b`. -/
theorem coordSupNorm_wedge_le [IsUltrametricDist R] {d p q : ℕ}
    (a : ⋀[R]^p (Fin d → R)) (b : ⋀[R]^q (Fin d → R)) :
    coordSupNorm (wedge R (Fin d → R) p q a b) ≤ coordSupNorm a * coordSupNorm b := by
  rw [coordSupNorm_def, coordSupNorm_def, coordSupNorm_def]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun u ↦ ?_
  rw [Module.Basis.equivFun_apply, basis_repr_wedge_eq_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun s _ ↦ ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun t _ ↦ ?_
  split_ifs with h
  · have hsign_norm :
        ‖(Set.powersetCard.permOfDisjoint h.1).sign •
            (((Pi.basisFun R (Fin d)).exteriorPower p).repr a s *
              ((Pi.basisFun R (Fin d)).exteriorPower q).repr b t)‖ =
          ‖((Pi.basisFun R (Fin d)).exteriorPower p).repr a s *
            ((Pi.basisFun R (Fin d)).exteriorPower q).repr b t‖ := by
      rcases Int.units_eq_one_or (Set.powersetCard.permOfDisjoint h.1).sign with h1 | hneg
      · rw [h1, one_smul]
      · rw [hneg, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul, norm_neg]
    rw [hsign_norm]
    exact (norm_mul_le _ _).trans
      (mul_le_mul
        (norm_le_pi_norm (((Pi.basisFun R (Fin d)).exteriorPower p).equivFun a) s)
        (norm_le_pi_norm (((Pi.basisFun R (Fin d)).exteriorPower q).equivFun b) t)
        (norm_nonneg _) (norm_nonneg _))
  · rw [norm_zero]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)

end Seminormed

section NormedField

variable {K : Type*} [NormedField K]

/-- Exact scalar homogeneity of `PaperLib.exteriorPower.coordSupNorm` over a normed field:
`coordSupNorm (c • v) = ‖c‖ * coordSupNorm v`. -/
@[simp, grind =]
theorem coordSupNorm_smul {d i : ℕ} (c : K) (v : ⋀[K]^i (Fin d → K)) :
    coordSupNorm (c • v) = ‖c‖ * coordSupNorm v := by
  rw [coordSupNorm_def, coordSupNorm_def, map_smul, norm_smul]

end NormedField

end CoordSupNorm

/-! ### 6. Concrete evaluations on `Fin 4` and `SL₂(ℤ)` -/

section Witnesses

-- Concrete Hodge dual evaluation on `⋀²(ℤ⁴)`: `hodgeDual` sends `e₀ ∧ e₂` to `-(e₁ ∧ e₃)`,
-- and applying `hodgeDual` twice recovers `e₀ ∧ e₂`.
example :
    let s : Set.powersetCard (Fin 4) 2 :=
      ⟨{(0 : Fin 4), 2}, Set.powersetCard.mem_iff.mpr (by decide)⟩
    let t : Set.powersetCard (Fin 4) 2 :=
      ⟨{(1 : Fin 4), 3}, Set.powersetCard.mem_iff.mpr (by decide)⟩
    hodgeDual ℤ (show 2 ≤ 4 by omega) ((Pi.basisFun ℤ (Fin 4)).exteriorPower 2 s) =
      -((Pi.basisFun ℤ (Fin 4)).exteriorPower 2 t) ∧
    hodgeDual ℤ (show 2 ≤ 4 by omega)
        (hodgeDual ℤ (show 2 ≤ 4 by omega) ((Pi.basisFun ℤ (Fin 4)).exteriorPower 2 s)) =
      (Pi.basisFun ℤ (Fin 4)).exteriorPower 2 s := by
  intro s t
  have hcompl :
      Set.powersetCard.compl (m := 4 - 2) (n := 2) (by rw [Fintype.card_fin]) s = t :=
    Subtype.ext (by decide)
  have hcompl_t :
      Set.powersetCard.compl (m := 4 - 2) (n := 2) (by rw [Fintype.card_fin]) t = s :=
    Subtype.ext (by decide)
  have hsign : Set.powersetCard.sign s = -1 := by
    rw [PaperLib.Set.powersetCard.sign_eq_neg_one_pow_oneBased_sum]; decide
  have hsign_t : Set.powersetCard.sign t = -1 := by
    rw [PaperLib.Set.powersetCard.sign_eq_neg_one_pow_oneBased_sum]; decide
  have h1 : hodgeDual ℤ (show 2 ≤ 4 by omega) ((Pi.basisFun ℤ (Fin 4)).exteriorPower 2 s) =
      -((Pi.basisFun ℤ (Fin 4)).exteriorPower 2 t) := by
    rw [hodgeDual_apply_basis, hcompl, hsign, Units.smul_def, Units.val_neg, Units.val_one,
      neg_smul, one_smul]
  refine ⟨h1, ?_⟩
  rw [h1, map_neg, hodgeDual_apply_basis, hcompl_t, hsign_t, Units.smul_def, Units.val_neg,
    Units.val_one, neg_smul, one_smul, neg_neg]

/-- The unipotent upper-triangular shear `[[1, 1], [0, 1]]` in `SL(2, ℤ)`. -/
@[expose]
def sl2Shear : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨Matrix.of fun i j ↦ if i = 0 ∨ j = 1 then 1 else 0, by rw [Matrix.det_fin_two]; decide⟩

/-- Defining matrix formula for `PaperLib.exteriorPower.sl2Shear`. -/
theorem sl2Shear_def :
    (sl2Shear : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of fun i j ↦ if i = 0 ∨ j = 1 then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `PaperLib.exteriorPower.sl2Shear`. -/
@[simp, grind =]
theorem sl2Shear_apply (i j : Fin 2) :
    (sl2Shear : Matrix (Fin 2) (Fin 2) ℤ) i j = if i = 0 ∨ j = 1 then 1 else 0 :=
  rfl

/-- **Non-equivariance under direct (non-contragredient) `SL₂(ℤ)` action.**
For the unipotent shear `g = sl2Shear ∈ SL(2, ℤ)` and the first standard basis vector `e₀` of
`⋀[ℤ]^1 (Fin 2 → ℤ)`, `hodgeDual (⋀¹ g e₀) ≠ ⋀¹ g (hodgeDual e₀)`: the contragredient transpose
inverse `(g⁻¹)ᵀ` in `hodgeDual_map_specialLinearGroup` cannot be replaced by `g`. -/
theorem hodgeDual_sl2Shear_ne_direct_map :
    let e0 : ⋀[ℤ]^1 (Fin 2 → ℤ) :=
      (Pi.basisFun ℤ (Fin 2)).exteriorPower 1 ⟨{(0 : Fin 2)}, Finset.card_singleton 0⟩
    hodgeDual ℤ (show 1 ≤ 2 by omega)
        (exteriorPower.map 1 (sl2Shear : Matrix (Fin 2) (Fin 2) ℤ).mulVecLin e0) ≠
      exteriorPower.map 1 (sl2Shear : Matrix (Fin 2) (Fin 2) ℤ).mulVecLin
        (hodgeDual ℤ (show 1 ≤ 2 by omega) e0) := by
  intro e0 heq
  let s0 : Set.powersetCard (Fin 2) 1 := ⟨{(0 : Fin 2)}, Finset.card_singleton 0⟩
  let s1 : Set.powersetCard (Fin 2) 1 := ⟨{(1 : Fin 2)}, Finset.card_singleton 1⟩
  have hrepr :
      ((Pi.basisFun ℤ (Fin 2)).exteriorPower (2 - 1)).repr
          (hodgeDual ℤ (show 1 ≤ 2 by omega)
            (exteriorPower.map 1 (sl2Shear : Matrix (Fin 2) (Fin 2) ℤ).mulVecLin e0)) s0 =
        ((Pi.basisFun ℤ (Fin 2)).exteriorPower (2 - 1)).repr
          (exteriorPower.map 1 (sl2Shear : Matrix (Fin 2) (Fin 2) ℤ).mulVecLin
            (hodgeDual ℤ (show 1 ≤ 2 by omega) e0)) s0 :=
    congrArg (fun x ↦ ((Pi.basisFun ℤ (Fin 2)).exteriorPower (2 - 1)).repr x s0) heq
  rw [hodgeDual_basis_repr, hodgeDual_apply_basis, map_zsmul_unit, map_zsmul_unit,
    Finsupp.smul_apply] at hrepr
  have hcs0 : Set.powersetCard.compl (m := 2 - 1) (n := 1) (by rw [Fintype.card_fin]) s0 = s1 :=
    Subtype.ext (by decide)
  have hcs0_symm :
      (Set.powersetCard.compl (m := 2 - 1) (n := 1) (by rw [Fintype.card_fin])).symm s0 = s1 :=
    Subtype.ext (by decide)
  have hsigns0 : Set.powersetCard.sign s0 = 1 := by rw [Set.powersetCard.sign_singleton]; decide
  have hsigns1 : Set.powersetCard.sign s1 = -1 := by rw [Set.powersetCard.sign_singleton]; decide
  rw [hcs0, hcs0_symm, hsigns0, hsigns1, one_smul] at hrepr
  change (-1 : ℤˣ) • ((Pi.basisFun ℤ (Fin 2)).exteriorPower 1).repr
      (exteriorPower.map 1 (sl2Shear : Matrix (Fin 2) (Fin 2) ℤ).mulVecLin
        ((Pi.basisFun ℤ (Fin 2)).exteriorPower 1 s0)) s1 =
    ((Pi.basisFun ℤ (Fin 2)).exteriorPower 1).repr
      (exteriorPower.map 1 (sl2Shear : Matrix (Fin 2) (Fin 2) ℤ).mulVecLin
        ((Pi.basisFun ℤ (Fin 2)).exteriorPower 1 s1)) s0 at hrepr
  rw [exteriorPower_map_mulVecLin_repr, exteriorPower_map_mulVecLin_repr, Matrix.det_unique,
    Matrix.det_unique] at hrepr
  have h0 : Set.powersetCard.ofFinEmbEquiv.symm s0 0 = (0 : Fin 2) := by
    simp [s0, Set.powersetCard.ofFinEmbEquiv_symm_apply]
  have h1 : Set.powersetCard.ofFinEmbEquiv.symm s1 0 = (1 : Fin 2) := by
    simp [s1, Set.powersetCard.ofFinEmbEquiv_symm_apply]
  simp [Matrix.submatrix_apply, h0, h1, sl2Shear_apply] at hrepr

end Witnesses

end PaperLib.exteriorPower
