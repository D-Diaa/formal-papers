module

public import TauCeti.LinearAlgebra.Basis.LatticeOfMatrix
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Quadratic
public import TauCeti.LinearAlgebra.IntegralLattice.Gram
public import TauCeti.LinearAlgebra.IntegralLattice.Rationalization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.Splitting
import TauCeti.LinearAlgebra.FreeModule.Int
import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Cardinality
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.UnitNorm

/-!
# Finite Quadratic Discriminant and Polar Colattice Bridge

This module connects the matrix colattice arithmetic of
`((Pi.basisFun ℤ ι).latticeOfMatrix N).toAddSubgroup`
(`TauCeti.LinearAlgebra.Basis.LatticeOfMatrix`) with the discriminant group, discriminant quadratic
module, divisible-norm orthogonal splittings, and Nikulin orthogonal decompositions of integral
lattices in `TauCeti`.

## Main results

1. **Gram colattice ↔ discriminant group canonical bridge**:
   - `PaperLib.LinearAlgebra.IntegralLattice.colAddSubgroup_index_eq_natAbs_det`:
     for any square integer matrix `N`, the index of
     `((Pi.basisFun ℤ ι).latticeOfMatrix N).toAddSubgroup` equals `N.det.natAbs`.
   - `PaperLib.LinearAlgebra.IntegralLattice.colAddSubgroup_index_discriminantCard_eq`:
     for an integral lattice `L` with basis `e`,
     `(((Pi.basisFun ℤ ι).latticeOfMatrix (L.gramMatrix e)).toAddSubgroup).index =
       Nat.card L.DiscriminantGroup`.
   - `PaperLib.LinearAlgebra.IntegralLattice.gramColatticeEquivDiscriminantGroup`:
     canonical additive equivalence
     `((ι → ℤ) ⧸ ((Pi.basisFun ℤ ι).latticeOfMatrix (L.gramMatrix e)).toAddSubgroup) ≃+
       L.DiscriminantGroup`
     mapping the coordinate basis class `Pi.single j 1` to the dual basis class
     `Submodule.Quotient.mk (L.dualCarrierBasis e j)`.
   - `gramColattice_addOrderOf_piSingle_eq_dualBasis`,
     `gramColattice_addOrderOf_piSingle_dvd_discriminantCard`,
     `gramColattice_discriminantCard_dvd_prod_addOrderOf_piSingle`, and
     `colAddSubgroup_diagonal_addOrderOf_piSingle`:
     identifies coordinate generator orders in the Gram colattice quotient with additive orders of
     dual basis classes in `L.DiscriminantGroup` and establishes divisibility bounds with
     `Nat.card L.DiscriminantGroup`.
2. **Divisible-norm orthogonal splitting & index factorization**:
   - `PaperLib.LinearAlgebra.IntegralLattice.divisibleNorm_discriminant_eq_mul_orthogonal`,
     `divisibleNorm_discriminantCard_eq_mul_orthogonal`,
     `divisibleNorm_colAddSubgroup_index_eq_mul_orthogonal`,
     `divisibleNorm_isNondegenerate_orthogonal`, and `divisibleNorm_isEven_orthogonal`.
3. **Nikulin finite quadratic orthogonal splittings & orthogonal projections**:
   - `PaperLib.LinearAlgebra.IntegralLattice.discriminantSplitProj` and
     `PaperLib.LinearAlgebra.IntegralLattice.discriminantSplitOrthProj`: complementary
     idempotent orthogonal projections on any finite quadratic module along a nondegenerate subgroup
     `H`, satisfying the `ℚ/ℤ` Pythagorean law `discriminantSplit_quadratic_eq_add` and cardinality
     factorization `finiteQuadratic_card_eq_mul_orthogonalComplement`.
   - `PaperLib.LinearAlgebra.IntegralLattice.finiteQuadraticOrthogonalSplitIsometry`:
     lattice discriminant specialization of the orthogonal splitting isometry, together with
     Gram colattice index factorization and transport under lattice isometries.

All results are proved under standard Lean axioms.

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, Math. USSR
  Izvestiya 14 (1980), 103–167, doi:10.1070/im1980v014n01abeh001060.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer,
  1999, doi:10.1007/978-1-4757-6568-7.
* J.-P. Serre, *Corps locaux*, Hermann, 1968.
-/

public section

namespace PaperLib.LinearAlgebra.IntegralLattice

open scoped BigOperators
open Module Matrix

universe u v w

/-! ### Section 1: Gram colattice ↔ integral lattice discriminant group bridge -/

section PolarDiscriminantBridge

variable {V : Type u} [AddCommGroup V] [Module ℚ V]
variable {ι : Type v} [Fintype ι]

private theorem latticeOfMatrix_basisFun_eq_range (N : Matrix ι ι ℤ) :
    (Pi.basisFun ℤ ι).latticeOfMatrix N = LinearMap.range N.mulVecLin := by
  ext x
  rw [Module.Basis.mem_latticeOfMatrix, LinearMap.mem_range]
  simp

/-- The index of the column subgroup `((Pi.basisFun ℤ ι).latticeOfMatrix N).toAddSubgroup` in
`ι → ℤ` equals `N.det.natAbs`. -/
theorem colAddSubgroup_index_eq_natAbs_det [DecidableEq ι] (N : Matrix ι ι ℤ) :
    (((Pi.basisFun ℤ ι).latticeOfMatrix N).toAddSubgroup).index = N.det.natAbs := by
  rw [latticeOfMatrix_basisFun_eq_range,
    LinearMap.index_range_eq_natAbs_det_toMatrix (Pi.basisFun ℤ ι) (Pi.basisFun ℤ ι) N.mulVecLin]
  have hmat : LinearMap.toMatrix (Pi.basisFun ℤ ι) (Pi.basisFun ℤ ι) N.mulVecLin = N := by
    ext i j
    simp [Matrix.mulVec_single]
  rw [hmat]

/-- For a square integer matrix `N` with nonzero determinant, its column subgroup has finite index
in `ι → ℤ`. -/
theorem colAddSubgroup_finiteIndex_of_det_ne_zero [DecidableEq ι] {N : Matrix ι ι ℤ}
    (hdet : N.det ≠ 0) :
    (((Pi.basisFun ℤ ι).latticeOfMatrix N).toAddSubgroup).FiniteIndex := by
  refine ⟨?_⟩
  rw [colAddSubgroup_index_eq_natAbs_det]
  exact Int.natAbs_ne_zero.mpr hdet

/-- For a nondegenerate integral lattice `L` and basis `e`, the column subgroup of `L.gramMatrix e`
has finite index in `ι → ℤ`. -/
theorem colAddSubgroup_finiteIndex_of_nondegenerate
    (L : TauCeti.IntegralLattice V) [L.IsNondegenerate] (e : Basis ι ℤ L) :
    (((Pi.basisFun ℤ ι).latticeOfMatrix (L.gramMatrix e)).toAddSubgroup).FiniteIndex := by
  classical
  apply colAddSubgroup_finiteIndex_of_det_ne_zero
  rw [← L.gramDet_def e]
  exact (L.gramDet_ne_zero_iff e).mpr L.form_nondegenerate

/-- For any integral lattice `L` with basis `e`, the index of the column subgroup of
`L.gramMatrix e` equals the cardinality of the discriminant group `L.DiscriminantGroup`. -/
theorem colAddSubgroup_index_discriminantCard_eq
    (L : TauCeti.IntegralLattice V) (e : Basis ι ℤ L) :
    (((Pi.basisFun ℤ ι).latticeOfMatrix (L.gramMatrix e)).toAddSubgroup).index =
      Nat.card L.DiscriminantGroup := by
  classical
  rw [colAddSubgroup_index_eq_natAbs_det, ← L.gramDet_def e,
    L.natCard_discriminantGroup_eq_natAbs_gramDet e]

/-- For a symmetric integer matrix `G`, the index of its column subgroup equals the
discriminant-group cardinality of `ofGramMatrix b G hG`. -/
theorem colAddSubgroup_index_discriminantCard_ofGramMatrix_eq
    (b : Basis ι ℚ V) (G : Matrix ι ι ℤ) (hG : G.IsSymm) :
    (((Pi.basisFun ℤ ι).latticeOfMatrix G).toAddSubgroup).index =
      Nat.card (TauCeti.IntegralLattice.ofGramMatrix b G hG).DiscriminantGroup := by
  classical
  rw [colAddSubgroup_index_eq_natAbs_det,
    TauCeti.IntegralLattice.natCard_discriminantGroup_ofGramMatrix b G hG]

private theorem dualCarrierBasis_equivFun_carrierInDualBasis
    (L : TauCeti.IntegralLattice V) [L.IsNondegenerate] {κ : Type v} [Finite κ]
    (e : Basis κ ℤ L) (j i : κ) :
    (L.dualCarrierBasis e).equivFun (L.carrierInDualBasis e j : L.dualCarrier) i =
      L.gramMatrix e i j := by
  rw [Basis.equivFun_apply]
  have hmat := L.dualCarrierBasis_toMatrix_carrierInDualBasis e
  have hij := congrFun (congrFun hmat i) j
  simpa [Basis.toMatrix_apply, Function.comp_apply] using hij

private theorem dualCarrierBasis_equivFun_symm_mulVec
    (L : TauCeti.IntegralLattice V) [L.IsNondegenerate] (e : Basis ι ℤ L) (c : ι → ℤ) :
    (L.dualCarrierBasis e).equivFun.symm (L.gramMatrix e *ᵥ c) =
      ∑ j : ι, c j • (L.carrierInDualBasis e j : L.dualCarrier) := by
  apply (L.dualCarrierBasis e).equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  ext i
  rw [Matrix.mulVec, dotProduct, map_sum]
  simp only [Finset.sum_apply, map_zsmul, Pi.smul_apply, smul_eq_mul,
    dualCarrierBasis_equivFun_carrierInDualBasis L e]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Under the coordinate equivalence `(L.dualCarrierBasis e).equivFun.symm : (ι → ℤ) ≃ₗ[ℤ] Lᵛ`,
the column subgroup of `L.gramMatrix e` maps onto `L.carrierInDual.toAddSubgroup`. -/
theorem colAddSubgroup_gramMatrix_map_dualCarrierBasis
    (L : TauCeti.IntegralLattice V) [L.IsNondegenerate] (e : Basis ι ℤ L) :
    (((Pi.basisFun ℤ ι).latticeOfMatrix (L.gramMatrix e)).toAddSubgroup).map
        (L.dualCarrierBasis e).equivFun.symm.toAddEquiv.toAddMonoidHom =
      L.carrierInDual.toAddSubgroup := by
  ext x
  simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom, LinearEquiv.coe_toAddEquiv,
    Submodule.mem_toAddSubgroup]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [Module.Basis.mem_latticeOfMatrix] at hv
    rcases hv with ⟨c, hc⟩
    have hv' : v = L.gramMatrix e *ᵥ c := by simpa using hc.symm
    change (L.dualCarrierBasis e).equivFun.symm v ∈ L.carrierInDual
    rw [hv', dualCarrierBasis_equivFun_symm_mulVec L e c]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (L.carrierInDualBasis e j).property
  · intro hx
    refine ⟨(L.dualCarrierBasis e).equivFun x, ?_, LinearEquiv.symm_apply_apply _ _⟩
    rw [Module.Basis.mem_latticeOfMatrix]
    let y : L.carrierInDual := ⟨x, hx⟩
    refine ⟨(L.carrierInDualBasis e).equivFun y, ?_⟩
    apply (L.dualCarrierBasis e).equivFun.symm.injective
    rw [dualCarrierBasis_equivFun_symm_mulVec L e, Pi.basisFun_equivFun, LinearEquiv.refl_apply,
      LinearEquiv.symm_apply_apply]
    have hval : (↑(∑ j : ι, (L.carrierInDualBasis e).equivFun y j • L.carrierInDualBasis e j) :
        L.dualCarrier) = x :=
      congrArg Subtype.val ((L.carrierInDualBasis e).sum_repr y)
    simpa only [Submodule.coe_sum, SetLike.val_smul] using hval

/-- Canonical additive equivalence between the Gram colattice quotient
`(ι → ℤ) ⧸ ((Pi.basisFun ℤ ι).latticeOfMatrix (L.gramMatrix e)).toAddSubgroup` and the discriminant
group `L.DiscriminantGroup`, induced by the dual basis `L.dualCarrierBasis e`. -/
noncomputable def gramColatticeEquivDiscriminantGroup
    (L : TauCeti.IntegralLattice V) [L.IsNondegenerate] (e : Basis ι ℤ L) :
    ((ι → ℤ) ⧸ ((Pi.basisFun ℤ ι).latticeOfMatrix (L.gramMatrix e)).toAddSubgroup) ≃+
      L.DiscriminantGroup :=
  QuotientAddGroup.congr
    (((Pi.basisFun ℤ ι).latticeOfMatrix (L.gramMatrix e)).toAddSubgroup)
    L.carrierInDual.toAddSubgroup
    (L.dualCarrierBasis e).equivFun.symm.toAddEquiv
    (colAddSubgroup_gramMatrix_map_dualCarrierBasis L e)

@[simp]
theorem gramColatticeEquivDiscriminantGroup_mk
    (L : TauCeti.IntegralLattice V) [L.IsNondegenerate] (e : Basis ι ℤ L) (v : ι → ℤ) :
    gramColatticeEquivDiscriminantGroup L e (QuotientAddGroup.mk v) =
      Submodule.Quotient.mk ((L.dualCarrierBasis e).equivFun.symm v) := by
  rfl

/-- Image of the `j`-th standard coordinate coset under `gramColatticeEquivDiscriminantGroup`. -/
theorem gramColatticeEquivDiscriminantGroup_mk_piSingle [DecidableEq ι]
    (L : TauCeti.IntegralLattice V) [L.IsNondegenerate] (e : Basis ι ℤ L) (j : ι) :
    gramColatticeEquivDiscriminantGroup L e (QuotientAddGroup.mk (Pi.single j (1 : ℤ))) =
      Submodule.Quotient.mk (L.dualCarrierBasis e j) := by
  rw [gramColatticeEquivDiscriminantGroup_mk]
  congr 1
  apply (L.dualCarrierBasis e).equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  ext i
  rw [Basis.equivFun_apply, Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

@[simp]
theorem gramColatticeEquivDiscriminantGroup_symm_mk
    (L : TauCeti.IntegralLattice V) [L.IsNondegenerate] (e : Basis ι ℤ L) (x : L.dualCarrier) :
    (gramColatticeEquivDiscriminantGroup L e).symm (Submodule.Quotient.mk x) =
      QuotientAddGroup.mk ((L.dualCarrierBasis e).equivFun x) := by
  apply (gramColatticeEquivDiscriminantGroup L e).injective
  rw [AddEquiv.apply_symm_apply, gramColatticeEquivDiscriminantGroup_mk,
    LinearEquiv.symm_apply_apply]

/-- The additive order of the `j`-th coordinate generator in the Gram colattice quotient equals
the additive order of the `j`-th dual basis class in `L.DiscriminantGroup`. -/
theorem gramColattice_addOrderOf_piSingle_eq_dualBasis [DecidableEq ι]
    (L : TauCeti.IntegralLattice V) [L.IsNondegenerate] (e : Basis ι ℤ L) (j : ι) :
    addOrderOf (QuotientAddGroup.mk (Pi.single j (1 : ℤ)) :
        (ι → ℤ) ⧸ ((Pi.basisFun ℤ ι).latticeOfMatrix (L.gramMatrix e)).toAddSubgroup) =
      addOrderOf (Submodule.Quotient.mk (L.dualCarrierBasis e j) : L.DiscriminantGroup) := by
  rw [← gramColatticeEquivDiscriminantGroup_mk_piSingle L e j]
  exact (AddEquiv.addOrderOf_eq (gramColatticeEquivDiscriminantGroup L e) _).symm

/-- Every coordinate generator order in the Gram colattice quotient divides
`Nat.card L.DiscriminantGroup`. -/
theorem gramColattice_addOrderOf_piSingle_dvd_discriminantCard [DecidableEq ι]
    (L : TauCeti.IntegralLattice V) [L.IsNondegenerate] (e : Basis ι ℤ L) (j : ι) :
    addOrderOf (QuotientAddGroup.mk (Pi.single j (1 : ℤ)) :
        (ι → ℤ) ⧸ ((Pi.basisFun ℤ ι).latticeOfMatrix (L.gramMatrix e)).toAddSubgroup) ∣
      Nat.card L.DiscriminantGroup := by
  rw [gramColattice_addOrderOf_piSingle_eq_dualBasis L e j]
  exact addOrderOf_dvd_natCard _

/-- The discriminant-group cardinality divides the product of the coordinate generator orders in the
Gram colattice quotient. -/
theorem gramColattice_discriminantCard_dvd_prod_addOrderOf_piSingle [DecidableEq ι]
    (L : TauCeti.IntegralLattice V) (e : Basis ι ℤ L) :
    Nat.card L.DiscriminantGroup ∣
      ∏ j : ι, addOrderOf (QuotientAddGroup.mk (Pi.single j (1 : ℤ)) :
        (ι → ℤ) ⧸ ((Pi.basisFun ℤ ι).latticeOfMatrix (L.gramMatrix e)).toAddSubgroup) := by
  let H : AddSubgroup (ι → ℤ) :=
    ((Pi.basisFun ℤ ι).latticeOfMatrix (L.gramMatrix e)).toAddSubgroup
  let d : ι → ℕ := fun j ↦
    addOrderOf (QuotientAddGroup.mk (Pi.single j (1 : ℤ)) : (ι → ℤ) ⧸ H)
  let D : Matrix ι ι ℤ := Matrix.diagonal (fun j ↦ (d j : ℤ))
  let K : AddSubgroup (ι → ℤ) := ((Pi.basisFun ℤ ι).latticeOfMatrix D).toAddSubgroup
  have hle : K ≤ H := by
    intro v hv
    rw [Submodule.mem_toAddSubgroup, Module.Basis.mem_latticeOfMatrix] at hv
    rcases hv with ⟨c, hc⟩
    have hv' : v = D *ᵥ c := by simpa using hc.symm
    rw [hv']
    have hsum : D *ᵥ c = ∑ j : ι, c j • (d j • Pi.single j (1 : ℤ)) := by
      ext i
      simp [D, Matrix.mulVec_diagonal, Finset.sum_apply, Pi.single_apply, mul_comm]
    rw [hsum]
    refine AddSubgroup.sum_mem H fun j _ ↦ ?_
    have hmem : d j • Pi.single j (1 : ℤ) ∈ H := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
      exact addOrderOf_nsmul_eq_zero _
    exact H.zsmul_mem hmem (c j)
  have hdvd : H.index ∣ K.index := AddSubgroup.index_dvd_of_le hle
  have hK : K.index = ∏ j : ι, d j := by
    rw [colAddSubgroup_index_eq_natAbs_det]
    simp [D, Matrix.det_diagonal]
  rw [← colAddSubgroup_index_discriminantCard_eq L e]
  simpa [H, d, hK] using hdvd

/-- For a diagonal integer matrix, the `j`-th coordinate generator in the colattice quotient has
additive order `(d j).natAbs` (with `0` indicating infinite order when `d j = 0`). -/
theorem colAddSubgroup_diagonal_addOrderOf_piSingle [DecidableEq ι]
    (d : ι → ℤ) (j : ι) :
    addOrderOf (QuotientAddGroup.mk (Pi.single j (1 : ℤ)) :
        (ι → ℤ) ⧸ ((Pi.basisFun ℤ ι).latticeOfMatrix (Matrix.diagonal d)).toAddSubgroup) =
      (d j).natAbs := by
  apply Nat.dvd_antisymm
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← QuotientAddGroup.mk_nsmul,
      QuotientAddGroup.eq_zero_iff, Submodule.mem_toAddSubgroup, Module.Basis.mem_latticeOfMatrix]
    rcases Int.natAbs_eq (d j) with hpos | hneg
    · refine ⟨Pi.single j (1 : ℤ), ?_⟩
      ext i
      rw [Matrix.mulVec_diagonal, Pi.basisFun_equivFun, LinearEquiv.refl_apply, Pi.smul_apply]
      by_cases hij : i = j
      · subst hij
        simp only [Pi.single_eq_same, mul_one, nsmul_eq_mul]
        exact hpos
      · simp [Pi.single_eq_of_ne hij]
    · refine ⟨Pi.single j (-1 : ℤ), ?_⟩
      ext i
      rw [Matrix.mulVec_diagonal, Pi.basisFun_equivFun, LinearEquiv.refl_apply, Pi.smul_apply]
      by_cases hij : i = j
      · subst hij
        simp only [Pi.single_eq_same, mul_neg, mul_one, nsmul_eq_mul]
        linarith
      · simp [Pi.single_eq_of_ne hij]
  · have hmem :
        addOrderOf (QuotientAddGroup.mk (Pi.single j (1 : ℤ)) :
          (ι → ℤ) ⧸ ((Pi.basisFun ℤ ι).latticeOfMatrix (Matrix.diagonal d)).toAddSubgroup) •
          Pi.single j (1 : ℤ) ∈
          ((Pi.basisFun ℤ ι).latticeOfMatrix (Matrix.diagonal d)).toAddSubgroup := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
      exact addOrderOf_nsmul_eq_zero _
    rw [Submodule.mem_toAddSubgroup, Module.Basis.mem_latticeOfMatrix] at hmem
    rcases hmem with ⟨c, hc⟩
    have hcj := congrFun hc j
    rw [Matrix.mulVec_diagonal, Pi.basisFun_equivFun, LinearEquiv.refl_apply, Pi.smul_apply,
      Pi.single_eq_same, nsmul_eq_mul, mul_one] at hcj
    have hdvdZ : (d j : ℤ) ∣ (addOrderOf (QuotientAddGroup.mk (Pi.single j (1 : ℤ)) :
        (ι → ℤ) ⧸ ((Pi.basisFun ℤ ι).latticeOfMatrix (Matrix.diagonal d)).toAddSubgroup) : ℤ) :=
      ⟨c j, hcj.symm⟩
    exact Int.natAbs_dvd_natAbs.mpr hdvdZ

end PolarDiscriminantBridge

/-! ### Section 2: Divisible-norm orthogonal splitting & polar colattice index factorization -/

section DivisibleNormSplitting

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-- If the nonzero norm of `x : L` divides every pairing `L.integralForm x y`, then the
discriminant of `L` factors as `|L.integralForm x x|` times the discriminant of the rationalized
orthogonal complement of `ℤ ∙ x`. -/
theorem divisibleNorm_discriminant_eq_mul_orthogonal
    (L : TauCeti.IntegralLattice V) (x : L)
    (hxx : L.integralForm x x ≠ 0)
    (hdvd : ∀ y, L.integralForm x x ∣ L.integralForm x y) :
    L.discriminant =
      (L.integralForm x x).natAbs *
        (TauCeti.IntegralLattice.ofIntegralForm
          (L.integralForm.restrict (L.integralForm.orthogonal (ℤ ∙ x)))
          (L.isSymm_integralForm.restrict (L.integralForm.orthogonal (ℤ ∙ x)))).discriminant := by
  simp only [TauCeti.IntegralLattice.discriminant_def,
    L.determinant_eq_integralForm_mul_determinant_orthogonal x hxx hdvd, Int.natAbs_mul]

/-- Discriminant-group cardinality factorization along a divisible-norm vector `x : L`. -/
theorem divisibleNorm_discriminantCard_eq_mul_orthogonal
    (L : TauCeti.IntegralLattice V) (x : L)
    (hxx : L.integralForm x x ≠ 0)
    (hdvd : ∀ y, L.integralForm x x ∣ L.integralForm x y) :
    Nat.card L.DiscriminantGroup =
      (L.integralForm x x).natAbs *
        Nat.card (TauCeti.IntegralLattice.ofIntegralForm
          (L.integralForm.restrict (L.integralForm.orthogonal (ℤ ∙ x)))
          (L.isSymm_integralForm.restrict
            (L.integralForm.orthogonal (ℤ ∙ x)))).DiscriminantGroup := by
  rw [TauCeti.IntegralLattice.natCard_discriminantGroup,
    TauCeti.IntegralLattice.natCard_discriminantGroup]
  exact divisibleNorm_discriminant_eq_mul_orthogonal L x hxx hdvd

/-- Gram-colattice index factorization along a divisible-norm vector `x : L`. -/
theorem divisibleNorm_colAddSubgroup_index_eq_mul_orthogonal
    (L : TauCeti.IntegralLattice V)
    {ι : Type v} [Fintype ι] (e : Basis ι ℤ L)
    (x : L) (hxx : L.integralForm x x ≠ 0)
    (hdvd : ∀ y, L.integralForm x x ∣ L.integralForm x y) :
    (((Pi.basisFun ℤ ι).latticeOfMatrix (L.gramMatrix e)).toAddSubgroup).index =
      (L.integralForm x x).natAbs *
        Nat.card (TauCeti.IntegralLattice.ofIntegralForm
          (L.integralForm.restrict (L.integralForm.orthogonal (ℤ ∙ x)))
          (L.isSymm_integralForm.restrict
            (L.integralForm.orthogonal (ℤ ∙ x)))).DiscriminantGroup := by
  rw [colAddSubgroup_index_discriminantCard_eq L e]
  exact divisibleNorm_discriminantCard_eq_mul_orthogonal L x hxx hdvd

/-- The absolute norm of a divisible-norm vector divides the column-subgroup index of any Gram
matrix of `L`. -/
theorem divisibleNorm_norm_dvd_colAddSubgroup_index
    (L : TauCeti.IntegralLattice V)
    {ι : Type v} [Fintype ι] (e : Basis ι ℤ L)
    (x : L) (hxx : L.integralForm x x ≠ 0)
    (hdvd : ∀ y, L.integralForm x x ∣ L.integralForm x y) :
    (L.integralForm x x).natAbs ∣
      (((Pi.basisFun ℤ ι).latticeOfMatrix (L.gramMatrix e)).toAddSubgroup).index := by
  rw [divisibleNorm_colAddSubgroup_index_eq_mul_orthogonal L e x hxx hdvd]
  exact dvd_mul_right _ _

/-- The discriminant cardinality of the orthogonal complement of a divisible-norm vector divides
the column-subgroup index of any Gram matrix of `L`. -/
theorem divisibleNorm_orthogonal_discriminantCard_dvd_colAddSubgroup_index
    (L : TauCeti.IntegralLattice V)
    {ι : Type v} [Fintype ι] (e : Basis ι ℤ L)
    (x : L) (hxx : L.integralForm x x ≠ 0)
    (hdvd : ∀ y, L.integralForm x x ∣ L.integralForm x y) :
    Nat.card (TauCeti.IntegralLattice.ofIntegralForm
      (L.integralForm.restrict (L.integralForm.orthogonal (ℤ ∙ x)))
      (L.isSymm_integralForm.restrict
        (L.integralForm.orthogonal (ℤ ∙ x)))).DiscriminantGroup ∣
      (((Pi.basisFun ℤ ι).latticeOfMatrix (L.gramMatrix e)).toAddSubgroup).index := by
  rw [divisibleNorm_colAddSubgroup_index_eq_mul_orthogonal L e x hxx hdvd]
  exact dvd_mul_left _ _

/-- If `L` is nondegenerate and `x : L` has nonzero norm dividing all pairings with `x`, then the
rationalized orthogonal complement of `ℤ ∙ x` is nondegenerate. -/
theorem divisibleNorm_isNondegenerate_orthogonal
    (L : TauCeti.IntegralLattice V) [L.IsNondegenerate] (x : L)
    (hxx : L.integralForm x x ≠ 0)
    (hdvd : ∀ y, L.integralForm x x ∣ L.integralForm x y) :
    (TauCeti.IntegralLattice.ofIntegralForm
      (L.integralForm.restrict (L.integralForm.orthogonal (ℤ ∙ x)))
      (L.isSymm_integralForm.restrict
        (L.integralForm.orthogonal (ℤ ∙ x)))).IsNondegenerate := by
  refine ⟨?_⟩
  rw [← TauCeti.IntegralLattice.determinant_ne_zero_iff]
  intro h0
  have hdet := L.determinant_eq_integralForm_mul_determinant_orthogonal x hxx hdvd
  rw [h0, mul_zero] at hdet
  exact (L.determinant_ne_zero_iff.mpr L.form_nondegenerate) hdet

/-- If `L` is even, then the rationalized orthogonal complement of `ℤ ∙ x` is even. -/
theorem divisibleNorm_isEven_orthogonal
    (L : TauCeti.IntegralLattice V) (hL : L.IsEven) (x : L) :
    (TauCeti.IntegralLattice.ofIntegralForm
      (L.integralForm.restrict (L.integralForm.orthogonal (ℤ ∙ x)))
      (L.isSymm_integralForm.restrict (L.integralForm.orthogonal (ℤ ∙ x)))).IsEven := by
  let S := L.integralForm.orthogonal (ℤ ∙ x)
  rw [TauCeti.IntegralLattice.isEven_iff_of_integralForm_equiv _
    (L.integralForm.restrict S)
    (TauCeti.IntegralLattice.ofIntegralForm.carrierEquiv
      (L.integralForm.restrict S) (L.isSymm_integralForm.restrict S))
    (fun m ↦ TauCeti.IntegralLattice.ofIntegralForm.integralForm_carrierEquiv
      (L.integralForm.restrict S) (L.isSymm_integralForm.restrict S) m m)]
  intro m
  have hnorm : ∃ z : ℤ, L.norm (m : L) = 2 * z :=
    (TauCeti.IntegralLattice.isEven_iff_forall_norm L).mp hL (m : L)
  rcases hnorm with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  apply Int.cast_injective (α := ℚ)
  calc
    ((L.integralForm.restrict S m m : ℤ) : ℚ) = L.form (m : L) (m : L) :=
      L.integralForm_cast (m : L) (m : L)
    _ = L.norm (m : L) := (L.norm_apply (m : L)).symm
    _ = 2 * (z : ℚ) := hz
    _ = ((z + z : ℤ) : ℚ) := by push_cast; ring

end DivisibleNormSplitting

/-! ### Section 3: Nikulin finite quadratic orthogonal splittings & projections -/

section FiniteQuadraticSplittings

/-- Orthogonal projection of a finite quadratic module `A` onto a nondegenerate subgroup `H`,
defined via the Nikulin orthogonal splitting isometry `H ⊥ H⊥ ≃ A`. -/
noncomputable def discriminantSplitProj
    (A : TauCeti.FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : (A.restrict H).IsNondegenerate) : A →+ A :=
  H.subtype.comp
    ((AddMonoidHom.fst H (A.toFiniteBilinearModule.orthogonalComplement H)).comp
      (A.restrictProdOrthogonalComplementIsometry hH).symm.toAddEquiv.toAddMonoidHom)

/-- Complementary orthogonal projection of a finite quadratic module `A` onto the orthogonal
complement `H⊥` of a nondegenerate subgroup `H`. -/
noncomputable def discriminantSplitOrthProj
    (A : TauCeti.FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : (A.restrict H).IsNondegenerate) : A →+ A :=
  (A.toFiniteBilinearModule.orthogonalComplement H).subtype.comp
    ((AddMonoidHom.snd H (A.toFiniteBilinearModule.orthogonalComplement H)).comp
      (A.restrictProdOrthogonalComplementIsometry hH).symm.toAddEquiv.toAddMonoidHom)

private theorem discriminantSplitProj_apply
    (A : TauCeti.FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : (A.restrict H).IsNondegenerate) (x : A) :
    discriminantSplitProj A hH x =
      Subtype.val (((A.restrictProdOrthogonalComplementIsometry hH).symm x).1 : H) := by
  rfl

private theorem discriminantSplitOrthProj_apply
    (A : TauCeti.FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : (A.restrict H).IsNondegenerate) (x : A) :
    discriminantSplitOrthProj A hH x =
      Subtype.val
        (((A.restrictProdOrthogonalComplementIsometry hH).symm x).2 :
          A.toFiniteBilinearModule.orthogonalComplement H) := by
  rfl

/-- The image of `discriminantSplitProj A hH` lies in `H`. -/
theorem discriminantSplitProj_mem
    (A : TauCeti.FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : (A.restrict H).IsNondegenerate) (x : A) :
    discriminantSplitProj A hH x ∈ H :=
  ((A.restrictProdOrthogonalComplementIsometry hH).symm x).1.property

/-- The image of `discriminantSplitOrthProj A hH` lies in `H⊥`. -/
theorem discriminantSplitOrthProj_mem
    (A : TauCeti.FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : (A.restrict H).IsNondegenerate) (x : A) :
    discriminantSplitOrthProj A hH x ∈ A.toFiniteBilinearModule.orthogonalComplement H :=
  ((A.restrictProdOrthogonalComplementIsometry hH).symm x).2.property

private theorem restrictProdOrthogonalComplementIsometry_symm_of_mem
    (A : TauCeti.FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : (A.restrict H).IsNondegenerate) {x : A} (hx : x ∈ H) :
    (A.restrictProdOrthogonalComplementIsometry hH).symm x = (⟨x, hx⟩, 0) := by
  apply EquivLike.injective (A.restrictProdOrthogonalComplementIsometry hH)
  rw [QuadraticMap.IsometryEquiv.apply_symm_apply]
  have h := A.restrictProdOrthogonalComplementIsometry_apply hH ⟨x, hx⟩ 0
  simp only [ZeroMemClass.coe_zero, add_zero] at h
  exact h.symm

private theorem restrictProdOrthogonalComplementIsometry_symm_of_mem_orth
    (A : TauCeti.FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : (A.restrict H).IsNondegenerate) {x : A}
    (hx : x ∈ A.toFiniteBilinearModule.orthogonalComplement H) :
    (A.restrictProdOrthogonalComplementIsometry hH).symm x = (0, ⟨x, hx⟩) := by
  apply EquivLike.injective (A.restrictProdOrthogonalComplementIsometry hH)
  rw [QuadraticMap.IsometryEquiv.apply_symm_apply]
  have h := A.restrictProdOrthogonalComplementIsometry_apply hH 0 ⟨x, hx⟩
  simp only [ZeroMemClass.coe_zero, zero_add] at h
  exact h.symm

/-- Every `x : A` decomposes as the sum of its orthogonal projections onto `H` and `H⊥`. -/
@[simp]
theorem discriminantSplitProj_add_orthProj
    (A : TauCeti.FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : (A.restrict H).IsNondegenerate) (x : A) :
    discriminantSplitProj A hH x + discriminantSplitOrthProj A hH x = x := by
  rw [discriminantSplitProj_apply, discriminantSplitOrthProj_apply]
  have h := A.restrictProdOrthogonalComplementIsometry_apply hH
    ((A.restrictProdOrthogonalComplementIsometry hH).symm x).1
    ((A.restrictProdOrthogonalComplementIsometry hH).symm x).2
  rw [Prod.mk.eta, QuadraticMap.IsometryEquiv.apply_symm_apply] at h
  exact h.symm

/-- `discriminantSplitProj A hH` fixes elements of `H`. -/
theorem discriminantSplitProj_apply_of_mem
    (A : TauCeti.FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : (A.restrict H).IsNondegenerate) {x : A} (hx : x ∈ H) :
    discriminantSplitProj A hH x = x := by
  rw [discriminantSplitProj_apply,
    restrictProdOrthogonalComplementIsometry_symm_of_mem A hH hx]

/-- `discriminantSplitOrthProj A hH` annihilates elements of `H`. -/
theorem discriminantSplitOrthProj_apply_of_mem
    (A : TauCeti.FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : (A.restrict H).IsNondegenerate) {x : A} (hx : x ∈ H) :
    discriminantSplitOrthProj A hH x = 0 := by
  rw [discriminantSplitOrthProj_apply,
    restrictProdOrthogonalComplementIsometry_symm_of_mem A hH hx]
  rfl

/-- `discriminantSplitProj A hH` annihilates elements of `H⊥`. -/
theorem discriminantSplitProj_apply_of_mem_orth
    (A : TauCeti.FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : (A.restrict H).IsNondegenerate) {x : A}
    (hx : x ∈ A.toFiniteBilinearModule.orthogonalComplement H) :
    discriminantSplitProj A hH x = 0 := by
  rw [discriminantSplitProj_apply,
    restrictProdOrthogonalComplementIsometry_symm_of_mem_orth A hH hx]
  rfl

/-- `discriminantSplitOrthProj A hH` fixes elements of `H⊥`. -/
theorem discriminantSplitOrthProj_apply_of_mem_orth
    (A : TauCeti.FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : (A.restrict H).IsNondegenerate) {x : A}
    (hx : x ∈ A.toFiniteBilinearModule.orthogonalComplement H) :
    discriminantSplitOrthProj A hH x = x := by
  rw [discriminantSplitOrthProj_apply,
    restrictProdOrthogonalComplementIsometry_symm_of_mem_orth A hH hx]

/-- Idempotence of the orthogonal projection onto `H`. -/
@[simp]
theorem discriminantSplitProj_idemp
    (A : TauCeti.FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : (A.restrict H).IsNondegenerate) (x : A) :
    discriminantSplitProj A hH (discriminantSplitProj A hH x) =
      discriminantSplitProj A hH x :=
  discriminantSplitProj_apply_of_mem A hH (discriminantSplitProj_mem A hH x)

/-- Idempotence of the orthogonal projection onto `H⊥`. -/
@[simp]
theorem discriminantSplitOrthProj_idemp
    (A : TauCeti.FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : (A.restrict H).IsNondegenerate) (x : A) :
    discriminantSplitOrthProj A hH (discriminantSplitOrthProj A hH x) =
      discriminantSplitOrthProj A hH x :=
  discriminantSplitOrthProj_apply_of_mem_orth A hH (discriminantSplitOrthProj_mem A hH x)

/-- Mutual annihilation: projecting `H⊥` onto `H` vanishes. -/
@[simp]
theorem discriminantSplitProj_orthProj
    (A : TauCeti.FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : (A.restrict H).IsNondegenerate) (x : A) :
    discriminantSplitProj A hH (discriminantSplitOrthProj A hH x) = 0 :=
  discriminantSplitProj_apply_of_mem_orth A hH (discriminantSplitOrthProj_mem A hH x)

/-- Mutual annihilation: projecting `H` onto `H⊥` vanishes. -/
@[simp]
theorem discriminantSplitOrthProj_proj
    (A : TauCeti.FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : (A.restrict H).IsNondegenerate) (x : A) :
    discriminantSplitOrthProj A hH (discriminantSplitProj A hH x) = 0 :=
  discriminantSplitOrthProj_apply_of_mem A hH (discriminantSplitProj_mem A hH x)

/-- The range of `discriminantSplitProj A hH` is `H`. -/
theorem discriminantSplitProj_range
    (A : TauCeti.FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : (A.restrict H).IsNondegenerate) :
    (discriminantSplitProj A hH).range = H := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact discriminantSplitProj_mem A hH y
  · intro hx
    exact ⟨x, discriminantSplitProj_apply_of_mem A hH hx⟩

/-- The range of `discriminantSplitOrthProj A hH` is `H⊥`. -/
theorem discriminantSplitOrthProj_range
    (A : TauCeti.FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : (A.restrict H).IsNondegenerate) :
    (discriminantSplitOrthProj A hH).range = A.toFiniteBilinearModule.orthogonalComplement H := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact discriminantSplitOrthProj_mem A hH y
  · intro hx
    exact ⟨x, discriminantSplitOrthProj_apply_of_mem_orth A hH hx⟩

/-- The kernel of `discriminantSplitProj A hH` is `H⊥`. -/
theorem discriminantSplitProj_ker
    (A : TauCeti.FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : (A.restrict H).IsNondegenerate) :
    (discriminantSplitProj A hH).ker = A.toFiniteBilinearModule.orthogonalComplement H := by
  ext x
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro hx
    have hsum := discriminantSplitProj_add_orthProj A hH x
    rw [hx, zero_add] at hsum
    rw [← hsum]
    exact discriminantSplitOrthProj_mem A hH x
  · intro hx
    exact discriminantSplitProj_apply_of_mem_orth A hH hx

/-- The kernel of `discriminantSplitOrthProj A hH` is `H`. -/
theorem discriminantSplitOrthProj_ker
    (A : TauCeti.FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : (A.restrict H).IsNondegenerate) :
    (discriminantSplitOrthProj A hH).ker = H := by
  ext x
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro hx
    have hsum := discriminantSplitProj_add_orthProj A hH x
    rw [hx, add_zero] at hsum
    rw [← hsum]
    exact discriminantSplitProj_mem A hH x
  · intro hx
    exact discriminantSplitOrthProj_apply_of_mem A hH hx

/-- Orthogonal projections onto `H` and `H⊥` pair to `0` under the finite bilinear form. -/
theorem discriminantSplit_pairing_proj_orthProj
    (A : TauCeti.FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : (A.restrict H).IsNondegenerate) (x y : A) :
    A.toFiniteBilinearModule.pairing
      (discriminantSplitProj A hH x) (discriminantSplitOrthProj A hH y) = 0 := by
  rw [A.toFiniteBilinearModule.pairing_comm]
  exact (A.toFiniteBilinearModule.mem_orthogonalComplement_iff H _).mp
    (discriminantSplitOrthProj_mem A hH y) _ (discriminantSplitProj_mem A hH x)

/-- Pythagorean law in `ℚ/ℤ`: the finite quadratic form decomposes additively along the
orthogonal projections onto `H` and `H⊥`. -/
theorem discriminantSplit_quadratic_eq_add
    (A : TauCeti.FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : (A.restrict H).IsNondegenerate) (x : A) :
    A.quadratic x =
      A.quadratic (discriminantSplitProj A hH x) +
        A.quadratic (discriminantSplitOrthProj A hH x) := by
  let e := A.restrictProdOrthogonalComplementIsometry hH
  have hq := e.symm.map_app x
  rw [TauCeti.FiniteQuadraticModule.prod_quadratic] at hq
  rw [discriminantSplitProj_apply, discriminantSplitOrthProj_apply]
  exact hq.symm

/-- Cardinality factorization for a finite quadratic module along any nondegenerate subgroup `H`
(not requiring nondegeneracy of the ambient module `A`). -/
theorem finiteQuadratic_card_eq_mul_orthogonalComplement
    (A : TauCeti.FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : (A.restrict H).IsNondegenerate) :
    Nat.card A = Nat.card H * Nat.card (A.toFiniteBilinearModule.orthogonalComplement H) := by
  have heq := Nat.card_congr (A.restrictProdOrthogonalComplementIsometry hH).toEquiv
  rw [Nat.card_prod] at heq
  exact heq.symm

/-- If `A` and `H` are nondegenerate, then the restricted finite quadratic module on `H⊥` is
nondegenerate. -/
theorem finiteQuadratic_isNondegenerate_orthogonalComplement
    (A : TauCeti.FiniteQuadraticModule.{u}) (hA : A.IsNondegenerate)
    {H : AddSubgroup A} (hH : (A.restrict H).IsNondegenerate) :
    (A.restrict (A.toFiniteBilinearModule.orthogonalComplement H)).IsNondegenerate := by
  change (A.restrict (A.toFiniteBilinearModule.orthogonalComplement H)).toFiniteBilinearModule
    |>.IsNondegenerate
  rw [TauCeti.FiniteQuadraticModule.restrict_toFiniteBilinearModule]
  have hH' : (A.toFiniteBilinearModule.restrict H).IsNondegenerate := by
    rwa [← TauCeti.FiniteQuadraticModule.restrict_toFiniteBilinearModule]
  exact hA.isNondegenerate_restrict_orthogonalComplement hH'

/-- Cyclic orthogonal splitting: if `addOrderOf (pairing z z) = addOrderOf z`, then the cyclic
subgroup `ℤ z` splits off as an orthogonal direct summand of `A`. -/
noncomputable def finiteQuadraticCyclicOrthogonalSplitIsometry
    (A : TauCeti.FiniteQuadraticModule.{u}) (z : A)
    (hz : addOrderOf (A.toFiniteBilinearModule.pairing z z) = addOrderOf z) :
    TauCeti.FiniteQuadraticModule.Isometry
      ((A.restrict (AddSubgroup.zmultiples z)).prod
        (A.restrict (A.toFiniteBilinearModule.orthogonalComplement (AddSubgroup.zmultiples z))))
      A := by
  have hnd : (A.restrict (AddSubgroup.zmultiples z)).IsNondegenerate := by
    change (A.restrict (AddSubgroup.zmultiples z)).toFiniteBilinearModule.IsNondegenerate
    rw [TauCeti.FiniteQuadraticModule.restrict_toFiniteBilinearModule]
    exact (A.toFiniteBilinearModule.isNondegenerate_restrict_zmultiples_iff z).mpr hz
  exact A.restrictProdOrthogonalComplementIsometry hnd

/-- Evaluation of `finiteQuadraticCyclicOrthogonalSplitIsometry` on pairs `(h, k)`. -/
@[simp]
theorem finiteQuadraticCyclicOrthogonalSplitIsometry_apply
    (A : TauCeti.FiniteQuadraticModule.{u}) (z : A)
    (hz : addOrderOf (A.toFiniteBilinearModule.pairing z z) = addOrderOf z)
    (h : AddSubgroup.zmultiples z)
    (k : A.toFiniteBilinearModule.orthogonalComplement (AddSubgroup.zmultiples z)) :
    finiteQuadraticCyclicOrthogonalSplitIsometry A z hz (h, k) = (h : A) + (k : A) := by
  have hnd : (A.restrict (AddSubgroup.zmultiples z)).IsNondegenerate := by
    change (A.restrict (AddSubgroup.zmultiples z)).toFiniteBilinearModule.IsNondegenerate
    rw [TauCeti.FiniteQuadraticModule.restrict_toFiniteBilinearModule]
    exact (A.toFiniteBilinearModule.isNondegenerate_restrict_zmultiples_iff z).mpr hz
  exact A.restrictProdOrthogonalComplementIsometry_apply hnd h k

/-- Cardinality factorization for a cyclic nondegenerate summand `ℤ z`. -/
theorem finiteQuadratic_cyclic_card_eq_mul_orthogonalComplement
    (A : TauCeti.FiniteQuadraticModule.{u}) (z : A)
    (hz : addOrderOf (A.toFiniteBilinearModule.pairing z z) = addOrderOf z) :
    Nat.card A =
      addOrderOf z *
        Nat.card (A.toFiniteBilinearModule.orthogonalComplement (AddSubgroup.zmultiples z)) := by
  have hnd : (A.restrict (AddSubgroup.zmultiples z)).IsNondegenerate := by
    change (A.restrict (AddSubgroup.zmultiples z)).toFiniteBilinearModule.IsNondegenerate
    rw [TauCeti.FiniteQuadraticModule.restrict_toFiniteBilinearModule]
    exact (A.toFiniteBilinearModule.isNondegenerate_restrict_zmultiples_iff z).mpr hz
  rw [finiteQuadratic_card_eq_mul_orthogonalComplement A hnd, Nat.card_zmultiples]

/-! #### Lattice discriminant quadratic module specialization -/

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-- Nikulin orthogonal splitting isometry on the discriminant quadratic module of an even
nondegenerate integral lattice `L` along a nondegenerate subgroup `H`. -/
noncomputable def finiteQuadraticOrthogonalSplitIsometry
    (L : TauCeti.IntegralLattice V) [L.IsNondegenerate] (hL : L.IsEven)
    (H : AddSubgroup (L.discriminantQuadraticModule hL))
    (hH : ((L.discriminantQuadraticModule hL).restrict H).IsNondegenerate) :
    TauCeti.FiniteQuadraticModule.Isometry
      (((L.discriminantQuadraticModule hL).restrict H).prod
        ((L.discriminantQuadraticModule hL).restrict
          ((L.discriminantQuadraticModule hL).toFiniteBilinearModule.orthogonalComplement H)))
      (L.discriminantQuadraticModule hL) :=
  (L.discriminantQuadraticModule hL).restrictProdOrthogonalComplementIsometry hH

@[simp]
theorem finiteQuadraticOrthogonalSplitIsometry_apply
    (L : TauCeti.IntegralLattice V) [L.IsNondegenerate] (hL : L.IsEven)
    (H : AddSubgroup (L.discriminantQuadraticModule hL))
    (hH : ((L.discriminantQuadraticModule hL).restrict H).IsNondegenerate)
    (h : H)
    (k : (L.discriminantQuadraticModule hL).toFiniteBilinearModule.orthogonalComplement H) :
    finiteQuadraticOrthogonalSplitIsometry L hL H hH (h, k) =
      (h : L.discriminantQuadraticModule hL) + (k : L.discriminantQuadraticModule hL) :=
  (L.discriminantQuadraticModule hL).restrictProdOrthogonalComplementIsometry_apply hH h k

/-- The splitting isometry preserves the discriminant quadratic map additively across `H` and
`H⊥`. -/
theorem finiteQuadraticOrthogonalSplitIsometry_quadratic
    (L : TauCeti.IntegralLattice V) [L.IsNondegenerate] (hL : L.IsEven)
    (H : AddSubgroup (L.discriminantQuadraticModule hL))
    (hH : ((L.discriminantQuadraticModule hL).restrict H).IsNondegenerate)
    (h : H)
    (k : (L.discriminantQuadraticModule hL).toFiniteBilinearModule.orthogonalComplement H) :
    L.discriminantQuadraticMap hL (finiteQuadraticOrthogonalSplitIsometry L hL H hH (h, k)) =
      L.discriminantQuadraticMap hL h.1 + L.discriminantQuadraticMap hL k.1 := by
  let A := L.discriminantQuadraticModule hL
  have hq := (finiteQuadraticOrthogonalSplitIsometry L hL H hH).map_app (h, k)
  have hprod :
      ((A.restrict H).prod
          (A.restrict (A.toFiniteBilinearModule.orthogonalComplement H))).quadratic (h, k) =
        A.quadratic h.1 + A.quadratic k.1 := by
    rw [TauCeti.FiniteQuadraticModule.prod_quadratic (A.restrict H)
      (A.restrict (A.toFiniteBilinearModule.orthogonalComplement H)) h k,
      TauCeti.FiniteQuadraticModule.restrict_quadratic,
      TauCeti.FiniteQuadraticModule.restrict_quadratic]
  exact hq.trans hprod

/-- Gram-colattice index factorization induced by a nondegenerate subgroup `H` of the discriminant
quadratic module of an even nondegenerate integral lattice `L`. -/
theorem colAddSubgroup_index_eq_mul_discriminantSplit_card
    (L : TauCeti.IntegralLattice V) [L.IsNondegenerate] (hL : L.IsEven)
    {ι : Type v} [Fintype ι] (e : Basis ι ℤ L)
    (H : AddSubgroup (L.discriminantQuadraticModule hL))
    (hH : ((L.discriminantQuadraticModule hL).restrict H).IsNondegenerate) :
    (((Pi.basisFun ℤ ι).latticeOfMatrix (L.gramMatrix e)).toAddSubgroup).index =
      Nat.card H *
        Nat.card ((L.discriminantQuadraticModule hL).toFiniteBilinearModule.orthogonalComplement
          H) := by
  rw [colAddSubgroup_index_discriminantCard_eq L e]
  exact finiteQuadratic_card_eq_mul_orthogonalComplement (L.discriminantQuadraticModule hL) hH

/-- In an even nondegenerate integral lattice, the orthogonal complement of any nondegenerate
subgroup `H` of the discriminant quadratic module is again nondegenerate. -/
theorem discriminantSplit_isNondegenerate_orthogonalComplement
    (L : TauCeti.IntegralLattice V) [L.IsNondegenerate] (hL : L.IsEven)
    (H : AddSubgroup (L.discriminantQuadraticModule hL))
    (hH : ((L.discriminantQuadraticModule hL).restrict H).IsNondegenerate) :
    ((L.discriminantQuadraticModule hL).restrict
      ((L.discriminantQuadraticModule hL).toFiniteBilinearModule.orthogonalComplement
        H)).IsNondegenerate :=
  finiteQuadratic_isNondegenerate_orthogonalComplement
    (L.discriminantQuadraticModule hL) (L.isNondegenerate_discriminantQuadraticModule hL) hH

/-- Nondegeneracy of a subgroup of the discriminant quadratic module transports along any lattice
isometry. -/
theorem finiteQuadratic_orthogonalSplit_transport_isNondegenerate
    {W : Type w} [AddCommGroup W] [Module ℚ W]
    {L : TauCeti.IntegralLattice V} {M : TauCeti.IntegralLattice W}
    [L.IsNondegenerate] [M.IsNondegenerate]
    (f : TauCeti.IntegralLattice.Isometry L M) (hL : L.IsEven)
    (H : AddSubgroup (L.discriminantQuadraticModule hL))
    (hH : ((L.discriminantQuadraticModule hL).restrict H).IsNondegenerate) :
    ((M.discriminantQuadraticModule (f.isEven_iff.mp hL)).restrict
      (H.map (f.discriminantQuadraticIsometry hL).toAddEquiv.toAddMonoidHom)).IsNondegenerate := by
  let A := L.discriminantQuadraticModule hL
  let B := M.discriminantQuadraticModule (f.isEven_iff.mp hL)
  let φ : TauCeti.FiniteQuadraticModule.Isometry A B := f.discriminantQuadraticIsometry hL
  let K : AddSubgroup B := H.map φ.toAddEquiv.toAddMonoidHom
  change (B.restrict K).toFiniteBilinearModule.IsNondegenerate
  rw [TauCeti.FiniteQuadraticModule.restrict_toFiniteBilinearModule,
    TauCeti.FiniteBilinearModule.isNondegenerate_iff_injective]
  intro y₁ y₂ hy
  rcases y₁.property with ⟨x₁, hx₁, hfx₁⟩
  rcases y₂.property with ⟨x₂, hx₂, hfx₂⟩
  have hH' : (A.toFiniteBilinearModule.restrict H).IsNondegenerate := by
    rwa [← TauCeti.FiniteQuadraticModule.restrict_toFiniteBilinearModule]
  have hx_eq : (⟨x₁, hx₁⟩ : H) = ⟨x₂, hx₂⟩ := by
    apply hH'.injective
    ext ⟨z, hz⟩
    have hpair := DFunLike.congr_fun hy ⟨φ z, ⟨z, hz, rfl⟩⟩
    change B.toFiniteBilinearModule.pairing y₁.1 (φ z) =
      B.toFiniteBilinearModule.pairing y₂.1 (φ z) at hpair
    change A.toFiniteBilinearModule.pairing x₁ z = A.toFiniteBilinearModule.pairing x₂ z
    have hy₁ : y₁.1 = φ x₁ := hfx₁.symm
    have hy₂ : y₂.1 = φ x₂ := hfx₂.symm
    rw [hy₁, hy₂] at hpair
    have hp₁ : B.toFiniteBilinearModule.pairing (φ x₁) (φ z) =
        A.toFiniteBilinearModule.pairing x₁ z := by
      simpa only [TauCeti.FiniteQuadraticModule.Isometry.toHom_apply] using
        φ.toHom.map_pairing x₁ z
    have hp₂ : B.toFiniteBilinearModule.pairing (φ x₂) (φ z) =
        A.toFiniteBilinearModule.pairing x₂ z := by
      simpa only [TauCeti.FiniteQuadraticModule.Isometry.toHom_apply] using
        φ.toHom.map_pairing x₂ z
    exact hp₁.symm.trans (hpair.trans hp₂)
  apply Subtype.ext
  have hval : x₁ = x₂ := congrArg Subtype.val hx_eq
  rw [← hfx₁, ← hfx₂, hval]

/-- A lattice isometry preserves the cardinality of the orthogonal complement of any subgroup of
the discriminant quadratic module. -/
theorem finiteQuadratic_orthogonalSplit_transport_card
    {W : Type w} [AddCommGroup W] [Module ℚ W]
    {L : TauCeti.IntegralLattice V} {M : TauCeti.IntegralLattice W}
    [L.IsNondegenerate] [M.IsNondegenerate]
    (f : TauCeti.IntegralLattice.Isometry L M) (hL : L.IsEven)
    (H : AddSubgroup (L.discriminantQuadraticModule hL)) :
    Nat.card ((M.discriminantQuadraticModule (f.isEven_iff.mp hL)).toFiniteBilinearModule
        |>.orthogonalComplement
        (H.map (f.discriminantQuadraticIsometry hL).toAddEquiv.toAddMonoidHom)) =
      Nat.card ((L.discriminantQuadraticModule hL).toFiniteBilinearModule.orthogonalComplement
        H) := by
  let A := L.discriminantQuadraticModule hL
  let φ := (f.discriminantQuadraticIsometry hL).toFiniteBilinearModule
  have hmap :
      H.map φ.toAddEquiv.toAddMonoidHom =
        H.map (f.discriminantQuadraticIsometry hL).toAddEquiv.toAddMonoidHom := by
    rw [TauCeti.FiniteQuadraticModule.Isometry.toFiniteBilinearModule_toAddEquiv]
  have hEq := TauCeti.FiniteBilinearModule.Isometry.orthogonalComplementEquiv
    A.toFiniteBilinearModule φ H
  rw [← hmap]
  exact (Nat.card_congr hEq.toEquiv).symm

end FiniteQuadraticSplittings

end PaperLib.LinearAlgebra.IntegralLattice
