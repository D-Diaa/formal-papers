module

public import PaperLib.RepresentationTheory.QuantumGroup.Quasitriangular
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

import PaperLib.RepresentationTheory.QuantumGroup.Ribbon
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Group.Invertible.Basic
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Invertible
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Quasitriangular Bialgebras, Yang--Baxter Operators, Braid Reps, and Sweedler $H_4$

Universal $R$-matrices on bialgebras and Hopf algebras, the quantum and braided Yang--Baxter
equations, induced Artin braid group representations on tensor powers, the Drinfeld element and
antipode bijectivity, and the complete one-parameter family of triangular universal $R$-matrices
on Sweedler's four-dimensional Hopf algebra $H_4$, verified under standard Lean axioms.

## Main declarations

- `PaperLib.QuasitriangularYangBaxter.QuasitriangularRMatrix`,
  `PaperLib.QuasitriangularYangBaxter.QuasitriangularRMatrix.op`,
  `PaperLib.QuasitriangularYangBaxter.QuasitriangularRMatrix.IsTriangular`, and counit
  normalizations.
- `PaperLib.QuasitriangularYangBaxter.quasitriangular_implies_quantumYangBaxter`,
  `PaperLib.QuasitriangularYangBaxter.IsBraidedYangBaxterOp`,
  `PaperLib.QuasitriangularYangBaxter.QuasitriangularRMatrix.braidingEquiv`,
  `PaperLib.QuasitriangularYangBaxter.QuasitriangularRMatrix.isBraidedYangBaxterOp_braidingEquiv`.
- `PaperLib.QuasitriangularYangBaxter.adjacentBraidAut`,
  `PaperLib.QuasitriangularYangBaxter.braidGroupRep`,
  `PaperLib.QuasitriangularYangBaxter.yangBaxter_induces_braidGroupRep`,
  `PaperLib.QuasitriangularYangBaxter.QuasitriangularRMatrix.braidGroupRep`.
- `PaperLib.QuasitriangularYangBaxter.QuasitriangularRMatrix.drinfeldElem`,
  `PaperLib.QuasitriangularYangBaxter.QuasitriangularRMatrix.drinfeldUnit`,
  `PaperLib.QuasitriangularYangBaxter.QuasitriangularRMatrix.antipode_antipode_eq_drinfeldUnit_conj`
  and `PaperLib.QuasitriangularYangBaxter.QuasitriangularRMatrix.antipode_bijective`.
- `PaperLib.QuasitriangularYangBaxter.sweedlerRMatrixFamily`,
  `PaperLib.QuasitriangularYangBaxter.drinfeldElem_sweedlerRMatrixFamily`,
  `PaperLib.QuasitriangularYangBaxter.sweedlerBraidRep`.
-/

public section

open scoped TensorProduct

namespace PaperLib.QuasitriangularYangBaxter

/-! ### Section 1: Quasitriangular Universal $R$-Matrices -/

section QuasitriangularRMatrix
/-- A Drinfeld--Kassel universal $R$-matrix structure on a $k$-bialgebra $H$: an invertible tensor
$\mathcal{R} \in (H \otimes_k H)^\times$ intertwining $\Delta$ and $\Delta^{\mathrm{op}}$ and
satisfying both coproduct hexagon identities. -/
@[ext]
structure QuasitriangularRMatrix (k H : Type*) [CommSemiring k] [Semiring H]
    [Bialgebra k H] where
  /-- The invertible universal $R$-matrix $\mathcal{R} \in (H \otimes_k H)^\times$. -/
  rMatrix : (H ⊗[k] H)ˣ
  /-- Almost cocommutativity $\Delta^{\mathrm{op}}(h) \mathcal{R} = \mathcal{R} \Delta(h)$. -/
  comulOp_mul : ∀ h : H,
    _root_.TensorProduct.comm k H H (Coalgebra.comul (R := k) h) * (rMatrix : H ⊗[k] H) =
      (rMatrix : H ⊗[k] H) * Coalgebra.comul (R := k) h
  /-- Left coproduct axiom $\alpha((\Delta \otimes \mathrm{id}_H)(\mathcal{R})) =
  \mathcal{R}_{13} \mathcal{R}_{23}$. -/
  comul_rTensor :
    Algebra.TensorProduct.assoc k k k H H H
        ((Coalgebra.comul (R := k)).rTensor H (rMatrix : H ⊗[k] H)) =
      Bialgebra.leg13 (rMatrix : H ⊗[k] H) * Bialgebra.leg23 (rMatrix : H ⊗[k] H)
  /-- Right coproduct axiom $(\mathrm{id}_H \otimes \Delta)(\mathcal{R}) =
  \mathcal{R}_{13} \mathcal{R}_{12}$. -/
  comul_lTensor :
    (Coalgebra.comul (R := k)).lTensor H (rMatrix : H ⊗[k] H) =
      Bialgebra.leg13 (rMatrix : H ⊗[k] H) * Bialgebra.leg12 (rMatrix : H ⊗[k] H)

variable {k H : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]

/-- Extract `Bialgebra.IsQuasitriangular k Q.rMatrix` from a bundled `QuasitriangularRMatrix`. -/
theorem QuasitriangularRMatrix.isQuasitriangular (Q : QuasitriangularRMatrix k H) :
    Bialgebra.IsQuasitriangular k Q.rMatrix where
  comulOp_mul h := Q.comulOp_mul h
  comul_rTensor := Q.comul_rTensor
  comul_lTensor := Q.comul_lTensor
/-- Bundle a unit `R : (H ⊗[k] H)ˣ` satisfying `Bialgebra.IsQuasitriangular k R`. -/
@[expose] def QuasitriangularRMatrix.ofIsQuasitriangular (R : (H ⊗[k] H)ˣ)
    [hR : Bialgebra.IsQuasitriangular k R] : QuasitriangularRMatrix k H where
  rMatrix := R
  comulOp_mul := hR.comulOp_mul
  comul_rTensor := hR.comul_rTensor
  comul_lTensor := hR.comul_lTensor
/-- The underlying $R$-matrix of `QuasitriangularRMatrix.ofIsQuasitriangular R` is `R`. -/
@[simp, grind =] theorem QuasitriangularRMatrix.rMatrix_ofIsQuasitriangular (R : (H ⊗[k] H)ˣ)
    [Bialgebra.IsQuasitriangular k R] :
    (QuasitriangularRMatrix.ofIsQuasitriangular (k := k) R).rMatrix = R := rfl
/-- Roundtrip from `QuasitriangularRMatrix` through `Bialgebra.IsQuasitriangular`. -/
theorem QuasitriangularRMatrix.ofIsQuasitriangular_rMatrix (Q : QuasitriangularRMatrix k H) :
    let _ := Q.isQuasitriangular
    QuasitriangularRMatrix.ofIsQuasitriangular (k := k) Q.rMatrix = Q := by
  let _ := Q.isQuasitriangular; dsimp only; ext; rfl
/-- Triangularity predicate $\tau_{H, H}(\mathcal{R}) \mathcal{R} = 1$. -/
def QuasitriangularRMatrix.IsTriangular (Q : QuasitriangularRMatrix k H) : Prop :=
  Algebra.TensorProduct.comm k H H (Q.rMatrix : H ⊗[k] H) * (Q.rMatrix : H ⊗[k] H) = 1
/-- Definitional characterization of `QuasitriangularRMatrix.IsTriangular`. -/
@[simp] theorem QuasitriangularRMatrix.isTriangular_iff (Q : QuasitriangularRMatrix k H) :
    Q.IsTriangular ↔
      Algebra.TensorProduct.comm k H H (Q.rMatrix : H ⊗[k] H) * (Q.rMatrix : H ⊗[k] H) = 1 :=
  Iff.rfl
/-- Bridge between `QuasitriangularRMatrix.IsTriangular` and `Bialgebra.IsTriangular`. -/
theorem QuasitriangularRMatrix.isTriangular_iff_bialgebra (Q : QuasitriangularRMatrix k H) :
    Q.IsTriangular ↔ Bialgebra.IsTriangular k Q.rMatrix := by
  rw [isTriangular_iff, Bialgebra.isTriangular_iff]
  exact ⟨fun h ↦ ⟨Q.isQuasitriangular, h⟩, fun h ↦ h.2⟩
/-- Opposite universal $R$-matrix $\mathcal{R}^{\mathrm{op}} = \tau_{H, H}(\mathcal{R})^{-1}$. -/
@[expose] noncomputable def QuasitriangularRMatrix.op (Q : QuasitriangularRMatrix k H) :
    QuasitriangularRMatrix k H :=
  let _ := Q.isQuasitriangular
  let _ := Bialgebra.IsQuasitriangular.quasitriangularOp (k := k) Q.rMatrix
  QuasitriangularRMatrix.ofIsQuasitriangular (Bialgebra.quasitriangularOp k Q.rMatrix)
/-- The underlying unit of `Q.op` is `Bialgebra.quasitriangularOp k Q.rMatrix`. -/
@[simp, grind =] theorem QuasitriangularRMatrix.rMatrix_op (Q : QuasitriangularRMatrix k H) :
    Q.op.rMatrix = Bialgebra.quasitriangularOp k Q.rMatrix := rfl
/-- Taking the opposite universal $R$-matrix twice returns `Q`. -/
@[simp, grind =] theorem QuasitriangularRMatrix.op_op (Q : QuasitriangularRMatrix k H) :
    Q.op.op = Q := by
  ext1; exact Bialgebra.quasitriangularOp_quasitriangularOp Q.rMatrix
/-- A universal $R$-matrix is triangular if and only if it equals its opposite. -/
theorem QuasitriangularRMatrix.isTriangular_iff_op_eq (Q : QuasitriangularRMatrix k H) :
    Q.IsTriangular ↔ Q.op = Q := by
  have _ := Q.isQuasitriangular
  rw [isTriangular_iff_bialgebra, Bialgebra.isTriangular_iff_quasitriangularOp_eq,
    QuasitriangularRMatrix.ext_iff, rMatrix_op]
/-- Left counit identity $\lambda_H((\varepsilon \otimes \mathrm{id}_H)(\mathcal{R})) = 1$. -/
@[simp, grind =] theorem QuasitriangularRMatrix.lid_counit_rTensor
    (Q : QuasitriangularRMatrix k H) : _root_.TensorProduct.lid k H
      ((Coalgebra.counit (R := k)).rTensor H (Q.rMatrix : H ⊗[k] H)) = 1 :=
  let _ := Q.isQuasitriangular; Bialgebra.IsQuasitriangular.lid_counit_rTensor (k := k) Q.rMatrix
/-- Right counit identity $\rho_H((\mathrm{id}_H \otimes \varepsilon)(\mathcal{R})) = 1$. -/
@[simp, grind =] theorem QuasitriangularRMatrix.rid_counit_lTensor
    (Q : QuasitriangularRMatrix k H) : _root_.TensorProduct.rid k H
      ((Coalgebra.counit (R := k)).lTensor H (Q.rMatrix : H ⊗[k] H)) = 1 :=
  let _ := Q.isQuasitriangular; Bialgebra.IsQuasitriangular.rid_counit_lTensor (k := k) Q.rMatrix
/-- Left counit identity $\lambda_H((\varepsilon \otimes \mathrm{id}_H)(\mathcal{R}^{-1})) = 1$. -/
@[simp, grind =] theorem QuasitriangularRMatrix.lid_counit_rTensor_inv
    (Q : QuasitriangularRMatrix k H) : _root_.TensorProduct.lid k H
      ((Coalgebra.counit (R := k)).rTensor H (↑Q.rMatrix⁻¹ : H ⊗[k] H)) = 1 :=
  let _ := Q.isQuasitriangular
  Bialgebra.IsQuasitriangular.lid_counit_rTensor_inv (k := k) Q.rMatrix
/-- Right counit identity $\rho_H((\mathrm{id}_H \otimes \varepsilon)(\mathcal{R}^{-1})) = 1$. -/
@[simp, grind =] theorem QuasitriangularRMatrix.rid_counit_lTensor_inv
    (Q : QuasitriangularRMatrix k H) : _root_.TensorProduct.rid k H
      ((Coalgebra.counit (R := k)).lTensor H (↑Q.rMatrix⁻¹ : H ⊗[k] H)) = 1 :=
  let _ := Q.isQuasitriangular
  Bialgebra.IsQuasitriangular.rid_counit_lTensor_inv (k := k) Q.rMatrix
/-- Left coproduct hexagon for $\mathcal{R}^{-1}$. -/
theorem QuasitriangularRMatrix.comul_rTensor_inv (Q : QuasitriangularRMatrix k H) :
    Algebra.TensorProduct.assoc k k k H H H
        ((Coalgebra.comul (R := k)).rTensor H (↑Q.rMatrix⁻¹ : H ⊗[k] H)) =
      Bialgebra.leg23 (↑Q.rMatrix⁻¹ : H ⊗[k] H) * Bialgebra.leg13 (↑Q.rMatrix⁻¹ : H ⊗[k] H) :=
  let _ := Q.isQuasitriangular; Bialgebra.IsQuasitriangular.comul_rTensor_inv (k := k) Q.rMatrix
/-- Right coproduct hexagon for $\mathcal{R}^{-1}$. -/
theorem QuasitriangularRMatrix.comul_lTensor_inv (Q : QuasitriangularRMatrix k H) :
    (Coalgebra.comul (R := k)).lTensor H (↑Q.rMatrix⁻¹ : H ⊗[k] H) =
      Bialgebra.leg12 (↑Q.rMatrix⁻¹ : H ⊗[k] H) * Bialgebra.leg13 (↑Q.rMatrix⁻¹ : H ⊗[k] H) :=
  let _ := Q.isQuasitriangular; Bialgebra.IsQuasitriangular.comul_lTensor_inv (k := k) Q.rMatrix
end QuasitriangularRMatrix

/-! ### Section 2: Quantum Yang--Baxter Equation and Braided Yang--Baxter Operators -/

section YangBaxter
variable {k H : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]

/-- **Quantum Yang--Baxter Equation**: every universal $R$-matrix on a $k$-bialgebra $H$
satisfies $\mathcal{R}_{12} \mathcal{R}_{13} \mathcal{R}_{23} =
\mathcal{R}_{23} \mathcal{R}_{13} \mathcal{R}_{12}$ in $H \otimes_k (H \otimes_k H)$. -/
theorem quasitriangular_implies_quantumYangBaxter (Q : QuasitriangularRMatrix k H) :
    Bialgebra.leg12 (Q.rMatrix : H ⊗[k] H) * Bialgebra.leg13 (Q.rMatrix : H ⊗[k] H) *
        Bialgebra.leg23 (Q.rMatrix : H ⊗[k] H) =
      Bialgebra.leg23 (Q.rMatrix : H ⊗[k] H) * Bialgebra.leg13 (Q.rMatrix : H ⊗[k] H) *
        Bialgebra.leg12 (Q.rMatrix : H ⊗[k] H) :=
  let _ := Q.isQuasitriangular; Bialgebra.IsQuasitriangular.yang_baxter (k := k) Q.rMatrix
/-- The braided Yang--Baxter equation for a $k$-linear automorphism
$c : V \otimes_k V \xrightarrow{\sim} V \otimes_k V$ on $(V \otimes_k V) \otimes_k V$. -/
def IsBraidedYangBaxterOp {V : Type*} [AddCommMonoid V] [Module k V]
    (c : (V ⊗[k] V) ≃ₗ[k] (V ⊗[k] V)) : Prop :=
  (c.rTensor V).trans ((_root_.TensorProduct.assoc k V V V).trans
      ((c.lTensor V).trans ((_root_.TensorProduct.assoc k V V V).symm.trans (c.rTensor V)))) =
    (_root_.TensorProduct.assoc k V V V).trans ((c.lTensor V).trans
      ((_root_.TensorProduct.assoc k V V V).symm.trans ((c.rTensor V).trans
        ((_root_.TensorProduct.assoc k V V V).trans
          ((c.lTensor V).trans (_root_.TensorProduct.assoc k V V V).symm)))))
/-- Definitional unfolding of `IsBraidedYangBaxterOp`. -/
theorem isBraidedYangBaxterOp_def {V : Type*} [AddCommMonoid V] [Module k V]
    (c : (V ⊗[k] V) ≃ₗ[k] (V ⊗[k] V)) :
    IsBraidedYangBaxterOp c ↔
      (c.rTensor V).trans ((_root_.TensorProduct.assoc k V V V).trans
          ((c.lTensor V).trans ((_root_.TensorProduct.assoc k V V V).symm.trans (c.rTensor V)))) =
        (_root_.TensorProduct.assoc k V V V).trans ((c.lTensor V).trans
          ((_root_.TensorProduct.assoc k V V V).symm.trans ((c.rTensor V).trans
            ((_root_.TensorProduct.assoc k V V V).trans
              ((c.lTensor V).trans (_root_.TensorProduct.assoc k V V V).symm))))) :=
  Iff.rfl
/-- Equivalent formulation of `IsBraidedYangBaxterOp` on $V \otimes_k (V \otimes_k V)$. -/
theorem isBraidedYangBaxterOp_iff_rightAssoc {V : Type*} [AddCommMonoid V] [Module k V]
    (c : (V ⊗[k] V) ≃ₗ[k] (V ⊗[k] V)) :
    IsBraidedYangBaxterOp c ↔
      let c12 : (V ⊗[k] (V ⊗[k] V)) ≃ₗ[k] (V ⊗[k] (V ⊗[k] V)) :=
        (_root_.TensorProduct.assoc k V V V).symm.trans
          ((c.rTensor V).trans (_root_.TensorProduct.assoc k V V V))
      let c23 : (V ⊗[k] (V ⊗[k] V)) ≃ₗ[k] (V ⊗[k] (V ⊗[k] V)) := c.lTensor V
      c12 * c23 * c12 = c23 * c12 * c23 := by
  dsimp only; let α := _root_.TensorProduct.assoc k V V V
  constructor
  · intro h; ext z
    simpa [mul_apply_eq_comp, LinearEquiv.trans_apply, α] using
      congrArg α (LinearEquiv.congr_fun h (α.symm z))
  · intro h; ext z
    simpa [mul_apply_eq_comp, LinearEquiv.trans_apply, α] using
      congrArg α.symm (LinearEquiv.congr_fun h (α z))
/-- The tensor flip $\tau_{V, V}$ satisfies the braided Yang--Baxter equation on any $k$-module. -/
theorem isBraidedYangBaxterOp_comm (V : Type*) [AddCommMonoid V] [Module k V] :
    IsBraidedYangBaxterOp (_root_.TensorProduct.comm k V V) := by
  rw [isBraidedYangBaxterOp_def]; apply LinearEquiv.toLinearMap_injective
  refine _root_.TensorProduct.ext' fun z w ↦ ?_
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | tmul u v => simp
/-- The twisted braiding $k$-linear equivalence
$c^{\mathcal{R}}_{V, W} = \tau_{V, W} \circ \mathcal{R}_{V, W} : V \otimes_k W \xrightarrow{\sim}
W \otimes_k V$ on $H$-modules $V, W$. -/
@[expose] noncomputable def QuasitriangularRMatrix.braidingEquiv
    (Q : QuasitriangularRMatrix k H) (V W : Type*)
    [AddCommMonoid V] [Module k V] [Module H V] [IsScalarTower k H V]
    [AddCommMonoid W] [Module k W] [Module H W] [IsScalarTower k H W] :
    (V ⊗[k] W) ≃ₗ[k] (W ⊗[k] V) where
  toFun z := _root_.TensorProduct.comm k V W
    (TauCeti.BialgebraModule.tensorPairAction k V W (Q.rMatrix : H ⊗[k] H) z)
  invFun w := TauCeti.BialgebraModule.tensorPairAction k V W (↑Q.rMatrix⁻¹ : H ⊗[k] H)
    (_root_.TensorProduct.comm k W V w)
  map_add' _ _ := by simp only [map_add]
  map_smul' _ _ := by simp only [map_smul, RingHom.id_apply]
  left_inv z := by
    dsimp only; rw [← _root_.TensorProduct.comm_symm, LinearEquiv.symm_apply_apply]
    change (TauCeti.BialgebraModule.tensorPairAction k V W (↑Q.rMatrix⁻¹ : H ⊗[k] H) *
        TauCeti.BialgebraModule.tensorPairAction k V W (Q.rMatrix : H ⊗[k] H)) z = z
    rw [← map_mul, Units.inv_mul, map_one]; rfl
  right_inv w := by
    dsimp only
    change _root_.TensorProduct.comm k V W
        ((TauCeti.BialgebraModule.tensorPairAction k V W (Q.rMatrix : H ⊗[k] H) *
            TauCeti.BialgebraModule.tensorPairAction k V W (↑Q.rMatrix⁻¹ : H ⊗[k] H))
          (_root_.TensorProduct.comm k W V w)) = w
    rw [← map_mul, Units.mul_inv, map_one]; exact _root_.TensorProduct.comm_comm k V W w
/-- Pointwise evaluation of `QuasitriangularRMatrix.braidingEquiv`. -/
@[simp, grind =] theorem QuasitriangularRMatrix.braidingEquiv_apply
    (Q : QuasitriangularRMatrix k H) (V W : Type*) [AddCommMonoid V] [Module k V] [Module H V]
    [IsScalarTower k H V] [AddCommMonoid W] [Module k W] [Module H W] [IsScalarTower k H W]
    (z : V ⊗[k] W) : Q.braidingEquiv V W z = _root_.TensorProduct.comm k V W
      (TauCeti.BialgebraModule.tensorPairAction k V W (Q.rMatrix : H ⊗[k] H) z) := rfl
/-- Pointwise evaluation of the inverse of `QuasitriangularRMatrix.braidingEquiv`. -/
@[simp, grind =] theorem QuasitriangularRMatrix.braidingEquiv_symm_apply
    (Q : QuasitriangularRMatrix k H) (V W : Type*) [AddCommMonoid V] [Module k V] [Module H V]
    [IsScalarTower k H V] [AddCommMonoid W] [Module k W] [Module H W] [IsScalarTower k H W]
    (w : W ⊗[k] V) : (Q.braidingEquiv V W).symm w =
      TauCeti.BialgebraModule.tensorPairAction k V W (↑Q.rMatrix⁻¹ : H ⊗[k] H)
        (_root_.TensorProduct.comm k W V w) := rfl
/-- Compatibility of `QuasitriangularRMatrix.braidingEquiv` with
`PaperLib.BialgebraModule.quasitriangularBraiding`. -/
theorem QuasitriangularRMatrix.braidingEquiv_eq_quasitriangularBraiding
    (Q : QuasitriangularRMatrix k H) (V W : Type*) [AddCommMonoid V] [Module k V] [Module H V]
    [IsScalarTower k H V] [AddCommMonoid W] [Module k W] [Module H W] [IsScalarTower k H W]
    (z : TauCeti.BialgebraModule.Tensor k H V W) :
    let _ := Q.isQuasitriangular
    TauCeti.BialgebraModule.tensorEquiv k H W V
        (PaperLib.BialgebraModule.quasitriangularBraiding Q.rMatrix V W z) =
      Q.braidingEquiv V W (TauCeti.BialgebraModule.tensorEquiv k H V W z) := by
  let _ := Q.isQuasitriangular; dsimp only
  rw [PaperLib.BialgebraModule.tensorEquiv_quasitriangularBraiding, braidingEquiv_apply]
/-- The twisted braiding `Q.braidingEquiv V W` is $H$-equivariant for the diagonal $H$-action via
$\Delta(h)$. -/
theorem QuasitriangularRMatrix.braidingEquiv_diagonal_smul (Q : QuasitriangularRMatrix k H)
    (V W : Type*) [AddCommMonoid V] [Module k V] [Module H V] [IsScalarTower k H V]
    [AddCommMonoid W] [Module k W] [Module H W] [IsScalarTower k H W] (h : H) (z : V ⊗[k] W) :
    Q.braidingEquiv V W
        (TauCeti.BialgebraModule.tensorPairAction k V W (Coalgebra.comul (R := k) h) z) =
      TauCeti.BialgebraModule.tensorPairAction k W V (Coalgebra.comul (R := k) h)
        (Q.braidingEquiv V W z) := by
  have _ := Q.isQuasitriangular
  let e := TauCeti.BialgebraModule.tensorEquiv k H V W
  have hz := congrArg (TauCeti.BialgebraModule.tensorEquiv k H W V)
    ((PaperLib.BialgebraModule.quasitriangularBraiding Q.rMatrix V W).map_smul h (e.symm z))
  rw [PaperLib.BialgebraModule.tensorEquiv_quasitriangularBraiding,
    TauCeti.BialgebraModule.tensorEquiv_smul, TauCeti.BialgebraModule.tensorAction_apply,
    TauCeti.BialgebraModule.tensorEquiv_smul, TauCeti.BialgebraModule.tensorAction_apply,
    PaperLib.BialgebraModule.tensorEquiv_quasitriangularBraiding,
    LinearEquiv.apply_symm_apply] at hz
  exact hz
/-- If `Q` is triangular, then `Q.braidingEquiv W V ∘ Q.braidingEquiv V W = id`. -/
theorem QuasitriangularRMatrix.braidingEquiv_involutive_of_isTriangular
    (Q : QuasitriangularRMatrix k H) (hT : Q.IsTriangular) (V W : Type*)
    [AddCommMonoid V] [Module k V] [Module H V] [IsScalarTower k H V]
    [AddCommMonoid W] [Module k W] [Module H W] [IsScalarTower k H W] (z : V ⊗[k] W) :
    Q.braidingEquiv W V (Q.braidingEquiv V W z) = z := by
  have _ : Bialgebra.IsTriangular k Q.rMatrix := Q.isTriangular_iff_bialgebra.mp hT
  let e := TauCeti.BialgebraModule.tensorEquiv k H V W
  have h := congrArg e
    (PaperLib.BialgebraModule.quasitriangularBraiding_quasitriangularBraiding_of_isTriangular
      (R := Q.rMatrix) (M := V) (N := W) (e.symm z))
  rw [PaperLib.BialgebraModule.tensorEquiv_quasitriangularBraiding,
    PaperLib.BialgebraModule.tensorEquiv_quasitriangularBraiding,
    LinearEquiv.apply_symm_apply] at h
  exact h

section TripleAction
variable {U V W : Type*}
  [AddCommMonoid U] [Module k U] [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

private noncomputable def swap12 : (U ⊗[k] (V ⊗[k] W)) ≃ₗ[k] (V ⊗[k] (U ⊗[k] W)) :=
  (_root_.TensorProduct.assoc k U V W).symm.trans
    (((_root_.TensorProduct.comm k U V).rTensor W).trans (_root_.TensorProduct.assoc k V U W))
private noncomputable def swap23 : (U ⊗[k] (V ⊗[k] W)) ≃ₗ[k] (U ⊗[k] (W ⊗[k] V)) :=
  (_root_.TensorProduct.comm k V W).lTensor U
private lemma ext_triple {M : Type*} [AddCommMonoid M] [Module k M]
    {f g : (U ⊗[k] (V ⊗[k] W)) →ₗ[k] M}
    (h : ∀ u v w, f (u ⊗ₜ[k] (v ⊗ₜ[k] w)) = g (u ⊗ₜ[k] (v ⊗ₜ[k] w))) : f = g := by
  refine _root_.TensorProduct.ext' fun u y ↦ ?_
  induction y using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul v w => exact h u v w
private lemma swap12_swap23_swap12 (z : U ⊗[k] (V ⊗[k] W)) :
    swap12 (swap23 (swap12 z)) = swap23 (swap12 (swap23 z)) := by
  suffices (swap12 (k := k) (U := V) (V := W) (W := U)).toLinearMap ∘ₗ
      (swap23 (k := k) (U := V) (V := U) (W := W)).toLinearMap ∘ₗ
      (swap12 (k := k) (U := U) (V := V) (W := W)).toLinearMap =
      (swap23 (k := k) (U := W) (V := U) (W := V)).toLinearMap ∘ₗ
      (swap12 (k := k) (U := U) (V := W) (W := V)).toLinearMap ∘ₗ
      (swap23 (k := k) (U := U) (V := V) (W := W)).toLinearMap from
    LinearMap.congr_fun this z
  exact ext_triple fun _ _ _ ↦ rfl

variable [Module H U] [IsScalarTower k H U] [Module H V] [IsScalarTower k H V]
  [Module H W] [IsScalarTower k H W]

private noncomputable def tripleAction :
    H ⊗[k] (H ⊗[k] H) →ₐ[k] Module.End k (U ⊗[k] (V ⊗[k] W)) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    (Algebra.TensorProduct.map (Algebra.lsmul k k U)
      (TauCeti.BialgebraModule.tensorPairAction k V W))
private lemma tripleAction_tmul (a b c : H) (u : U) (v : V) (w : W) :
    tripleAction (k := k) (a ⊗ₜ[k] (b ⊗ₜ[k] c)) (u ⊗ₜ[k] (v ⊗ₜ[k] w)) =
      (a • u) ⊗ₜ[k] ((b • v) ⊗ₜ[k] (c • w)) := by
  rw [tripleAction, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
    Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul,
    Algebra.lsmul_coe, TauCeti.BialgebraModule.tensorPairAction_tmul]
private lemma braiding12_eq_swap12_tripleAction (Q : QuasitriangularRMatrix k H)
    (z : U ⊗[k] (V ⊗[k] W)) :
    _root_.TensorProduct.assoc k V U W
        ((Q.braidingEquiv U V).rTensor W ((_root_.TensorProduct.assoc k U V W).symm z)) =
      swap12 (tripleAction (k := k) (Bialgebra.leg12 (Q.rMatrix : H ⊗[k] H)) z) := by
  suffices (_root_.TensorProduct.assoc k V U W).toLinearMap ∘ₗ
      ((Q.braidingEquiv U V).rTensor W).toLinearMap ∘ₗ
      (_root_.TensorProduct.assoc k U V W).symm.toLinearMap =
      swap12.toLinearMap ∘ₗ tripleAction (k := k) (Bialgebra.leg12 (Q.rMatrix : H ⊗[k] H)) from
    LinearMap.congr_fun this z
  refine ext_triple fun u v w ↦ ?_
  change _root_.TensorProduct.assoc k V U W ((_root_.TensorProduct.comm k U V
    (TauCeti.BialgebraModule.tensorPairAction k U V (Q.rMatrix : H ⊗[k] H) (u ⊗ₜ[k] v))) ⊗ₜ[k] w) =
    swap12 (tripleAction (k := k) (Bialgebra.leg12 (Q.rMatrix : H ⊗[k] H)) (u ⊗ₜ[k] (v ⊗ₜ[k] w)))
  generalize (Q.rMatrix : H ⊗[k] H) = r
  induction r using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, hx, hy]
  | tmul _ _ =>
    simp [TauCeti.BialgebraModule.tensorPairAction_tmul, Bialgebra.leg12_tmul,
      tripleAction_tmul, swap12]
private lemma braiding23_eq_swap23_tripleAction (Q : QuasitriangularRMatrix k H)
    (z : U ⊗[k] (V ⊗[k] W)) :
    (Q.braidingEquiv V W).lTensor U z =
      swap23 (tripleAction (k := k) (Bialgebra.leg23 (Q.rMatrix : H ⊗[k] H)) z) := by
  suffices ((Q.braidingEquiv V W).lTensor U).toLinearMap =
      swap23.toLinearMap ∘ₗ tripleAction (k := k) (Bialgebra.leg23 (Q.rMatrix : H ⊗[k] H)) from
    LinearMap.congr_fun this z
  refine ext_triple fun u v w ↦ ?_
  change u ⊗ₜ[k] _root_.TensorProduct.comm k V W
    (TauCeti.BialgebraModule.tensorPairAction k V W (Q.rMatrix : H ⊗[k] H) (v ⊗ₜ[k] w)) =
    swap23 (tripleAction (k := k) (Bialgebra.leg23 (Q.rMatrix : H ⊗[k] H)) (u ⊗ₜ[k] (v ⊗ₜ[k] w)))
  generalize (Q.rMatrix : H ⊗[k] H) = r
  induction r using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, TensorProduct.tmul_add, hx, hy]
  | tmul _ _ =>
    simp [TauCeti.BialgebraModule.tensorPairAction_tmul, Bialgebra.leg23_tmul,
      tripleAction_tmul, swap23]
private lemma tripleAction_leg12_swap23 (r : H ⊗[k] H) (z : U ⊗[k] (V ⊗[k] W)) :
    tripleAction (k := k) (Bialgebra.leg12 r) (swap23 z) =
      swap23 (tripleAction (k := k) (Bialgebra.leg13 r) z) := by
  suffices tripleAction (k := k) (Bialgebra.leg12 r) ∘ₗ swap23.toLinearMap =
      swap23.toLinearMap ∘ₗ tripleAction (k := k) (Bialgebra.leg13 r) from
    LinearMap.congr_fun this z
  refine ext_triple fun u v w ↦ ?_
  induction r using TensorProduct.inductionOn with
  | add _ _ hx hy =>
    simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply] at hx hy ⊢; rw [hx, hy]
  | tmul _ _ => simp [swap23, Bialgebra.leg12_tmul, Bialgebra.leg13_tmul, tripleAction_tmul]
private lemma tripleAction_leg13_swap12 (r : H ⊗[k] H) (z : U ⊗[k] (V ⊗[k] W)) :
    tripleAction (k := k) (Bialgebra.leg13 r) (swap12 z) =
      swap12 (tripleAction (k := k) (Bialgebra.leg23 r) z) := by
  suffices tripleAction (k := k) (Bialgebra.leg13 r) ∘ₗ swap12.toLinearMap =
      swap12.toLinearMap ∘ₗ tripleAction (k := k) (Bialgebra.leg23 r) from
    LinearMap.congr_fun this z
  refine ext_triple fun u v w ↦ ?_
  induction r using TensorProduct.inductionOn with
  | add _ _ hx hy =>
    simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply] at hx hy ⊢; rw [hx, hy]
  | tmul _ _ => simp [swap12, Bialgebra.leg13_tmul, Bialgebra.leg23_tmul, tripleAction_tmul]
private lemma tripleAction_leg23_swap12 (r : H ⊗[k] H) (z : U ⊗[k] (V ⊗[k] W)) :
    tripleAction (k := k) (Bialgebra.leg23 r) (swap12 z) =
      swap12 (tripleAction (k := k) (Bialgebra.leg13 r) z) := by
  suffices tripleAction (k := k) (Bialgebra.leg23 r) ∘ₗ swap12.toLinearMap =
      swap12.toLinearMap ∘ₗ tripleAction (k := k) (Bialgebra.leg13 r) from
    LinearMap.congr_fun this z
  refine ext_triple fun u v w ↦ ?_
  induction r using TensorProduct.inductionOn with
  | add _ _ hx hy =>
    simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply] at hx hy ⊢; rw [hx, hy]
  | tmul _ _ => simp [swap12, Bialgebra.leg23_tmul, Bialgebra.leg13_tmul, tripleAction_tmul]
private lemma tripleAction_leg13_swap23 (r : H ⊗[k] H) (z : U ⊗[k] (V ⊗[k] W)) :
    tripleAction (k := k) (Bialgebra.leg13 r) (swap23 z) =
      swap23 (tripleAction (k := k) (Bialgebra.leg12 r) z) := by
  suffices tripleAction (k := k) (Bialgebra.leg13 r) ∘ₗ swap23.toLinearMap =
      swap23.toLinearMap ∘ₗ tripleAction (k := k) (Bialgebra.leg12 r) from
    LinearMap.congr_fun this z
  refine ext_triple fun u v w ↦ ?_
  induction r using TensorProduct.inductionOn with
  | add _ _ hx hy =>
    simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply] at hx hy ⊢; rw [hx, hy]
  | tmul _ _ => simp [swap23, Bialgebra.leg13_tmul, Bialgebra.leg12_tmul, tripleAction_tmul]
end TripleAction

/-- Heterogeneous braided Yang--Baxter equation for the twisted braiding operators
$c^{\mathcal{R}}_{-, -}$ on any triple of $H$-modules $U, V, W$. -/
theorem QuasitriangularRMatrix.braidingEquiv_yangBaxter_heterogeneous
    (Q : QuasitriangularRMatrix k H) (U V W : Type*)
    [AddCommMonoid U] [Module k U] [Module H U] [IsScalarTower k H U]
    [AddCommMonoid V] [Module k V] [Module H V] [IsScalarTower k H V]
    [AddCommMonoid W] [Module k W] [Module H W] [IsScalarTower k H W] :
    ((Q.braidingEquiv U V).rTensor W).trans
        ((_root_.TensorProduct.assoc k V U W).trans
          (((Q.braidingEquiv U W).lTensor V).trans
            ((_root_.TensorProduct.assoc k V W U).symm.trans
              ((Q.braidingEquiv V W).rTensor U)))) =
      (_root_.TensorProduct.assoc k U V W).trans
        (((Q.braidingEquiv V W).lTensor U).trans
          ((_root_.TensorProduct.assoc k U W V).symm.trans
            (((Q.braidingEquiv U W).rTensor V).trans
              ((_root_.TensorProduct.assoc k W U V).trans
                (((Q.braidingEquiv U V).lTensor W).trans
                  (_root_.TensorProduct.assoc k W V U).symm))))) := by
  ext z; apply (_root_.TensorProduct.assoc k W V U).injective
  let x : U ⊗[k] (V ⊗[k] W) := _root_.TensorProduct.assoc k U V W z
  have hx : z = (_root_.TensorProduct.assoc k U V W).symm x := by simp [x]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  change _root_.TensorProduct.assoc k W V U ((Q.braidingEquiv V W).rTensor U
      ((_root_.TensorProduct.assoc k V W U).symm ((Q.braidingEquiv U W).lTensor V
        (_root_.TensorProduct.assoc k V U W ((Q.braidingEquiv U V).rTensor W z))))) =
    (Q.braidingEquiv U V).lTensor W (_root_.TensorProduct.assoc k W U V
      ((Q.braidingEquiv U W).rTensor V ((_root_.TensorProduct.assoc k U W V).symm
        ((Q.braidingEquiv V W).lTensor U x))))
  rw [hx, braiding12_eq_swap12_tripleAction, braiding23_eq_swap23_tripleAction,
    braiding12_eq_swap12_tripleAction, braiding23_eq_swap23_tripleAction,
    braiding12_eq_swap12_tripleAction, braiding23_eq_swap23_tripleAction,
    tripleAction_leg12_swap23, tripleAction_leg23_swap12, tripleAction_leg13_swap12,
    tripleAction_leg23_swap12, tripleAction_leg12_swap23, tripleAction_leg13_swap23,
    swap12_swap23_swap12]
  simp only [← mul_apply_eq_comp, ← map_mul, ← mul_assoc,
    quasitriangular_implies_quantumYangBaxter Q]
/-- The twisted braiding operator $c^{\mathcal{R}}_{V, V}$ on any $H$-module $V$ satisfies the
braided Yang--Baxter equation. -/
theorem QuasitriangularRMatrix.isBraidedYangBaxterOp_braidingEquiv
    (Q : QuasitriangularRMatrix k H) (V : Type*) [AddCommMonoid V] [Module k V]
    [Module H V] [IsScalarTower k H V] :
    IsBraidedYangBaxterOp (Q.braidingEquiv V V) :=
  Q.braidingEquiv_yangBaxter_heterogeneous V V V
end YangBaxter

/-! ### Section 3: Artin Braid Group Representations on Tensor Powers -/

section BraidGroupRep
variable {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]

private noncomputable def pairTensorEquiv :
    (⨂[k] (_ : Unit ⊕ Unit), V) ≃ₗ[k] (V ⊗[k] V) :=
  (PiTensorProduct.tmulEquiv k V).symm.trans
    (_root_.TensorProduct.congr (PiTensorProduct.subsingletonEquiv ())
      (PiTensorProduct.subsingletonEquiv ()))
private lemma pairTensorEquiv_tprod (f : Unit ⊕ Unit → V) :
    pairTensorEquiv (k := k) (V :=
      V) (PiTensorProduct.tprod k f) = f (.inl ()) ⊗ₜ[k] f (.inr ()) := by
  simp [pairTensorEquiv]
private lemma pairTensorEquiv_symm_tmul (u v : V) :
    (pairTensorEquiv (k := k) (V := V)).symm (u ⊗ₜ[k] v) =
      PiTensorProduct.tprod k (Sum.elim (fun _ : Unit ↦ u) (fun _ : Unit ↦ v)) := by
  simp [pairTensorEquiv, PiTensorProduct.subsingletonEquiv_symm_apply']
private def slotSplitEquiv {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (Unit ⊕ Unit) ⊕ {j : Fin n // j ≠ a ∧ j ≠ b} ≃ Fin n where
  toFun
    | .inl (.inl ()) => a
    | .inl (.inr ()) => b
    | .inr j => j.1
  invFun j := if h1 : j = a then .inl (.inl ()) else if h2 : j = b then .inl (.inr ())
    else .inr ⟨j, h1, h2⟩
  left_inv
    | .inl (.inl ()) => by simp
    | .inl (.inr ()) => by simp [hab.symm]
    | .inr ⟨_, h1, h2⟩ => by simp [h1, h2]
  right_inv j := by dsimp only; split_ifs <;> simp_all
private noncomputable def splitTwoEquiv {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (⨂[k] (_ : Fin n), V) ≃ₗ[k]
      (V ⊗[k] V) ⊗[k] (⨂[k] (_ : {j : Fin n // j ≠ a ∧ j ≠ b}), V) :=
  ((PiTensorProduct.reindex k (fun _ ↦ V) (slotSplitEquiv a b hab).symm).trans
    (PiTensorProduct.tmulEquiv k V).symm).trans
    (_root_.TensorProduct.congr (pairTensorEquiv (k := k) (V := V)) (LinearEquiv.refl k _))
private lemma splitTwoEquiv_tprod {n : ℕ} (a b : Fin n) (hab : a ≠ b) (f : Fin n → V) :
    splitTwoEquiv (k := k) (V := V) a b hab (PiTensorProduct.tprod k f) =
      (f a ⊗ₜ[k] f b) ⊗ₜ[k]
        PiTensorProduct.tprod k (fun j : {j : Fin n // j ≠ a ∧ j ≠ b} ↦ f j.1) := by
  simp [splitTwoEquiv, PiTensorProduct.reindex_tprod, pairTensorEquiv_tprod, slotSplitEquiv]
private lemma splitTwoEquiv_symm_tmul {n : ℕ} (a b : Fin n) (hab : a ≠ b)
    (u v : V) (g : {j : Fin n // j ≠ a ∧ j ≠ b} → V) :
    (splitTwoEquiv (k := k) (V := V) a b hab).symm ((u ⊗ₜ[k] v) ⊗ₜ[k] PiTensorProduct.tprod k g) =
      PiTensorProduct.tprod k (fun j : Fin n ↦
        if h1 : j = a then u else if h2 : j = b then v else g ⟨j, h1, h2⟩) := by
  simp only [splitTwoEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    _root_.TensorProduct.congr_symm, _root_.TensorProduct.congr_tmul, LinearEquiv.refl_symm,
    LinearEquiv.refl_apply, pairTensorEquiv_symm_tmul, LinearEquiv.symm_symm,
    PiTensorProduct.tmulEquiv_apply, PiTensorProduct.reindex_symm, PiTensorProduct.reindex_tprod]
  congr 1; funext j; dsimp only [slotSplitEquiv]; split_ifs <;> simp_all
private noncomputable def slotBraidAut (c : (V ⊗[k] V) ≃ₗ[k] (V ⊗[k] V)) {n : ℕ}
    (a b : Fin n) (hab : a ≠ b) :
    (⨂[k] (_ : Fin n), V) ≃ₗ[k] (⨂[k] (_ : Fin n), V) :=
  ((splitTwoEquiv (k := k) (V := V) a b hab).trans
    (_root_.TensorProduct.congr c (LinearEquiv.refl k _))).trans
    (splitTwoEquiv (k := k) (V := V) a b hab).symm
private lemma slotBraidAut_tprod (c : (V ⊗[k] V) ≃ₗ[k] (V ⊗[k] V)) {n : ℕ}
    (a b : Fin n) (hab : a ≠ b) (f : Fin n → V) :
    slotBraidAut c a b hab (PiTensorProduct.tprod k f) =
      (splitTwoEquiv (k := k) (V := V) a b hab).symm
        (c (f a ⊗ₜ[k] f b) ⊗ₜ[k]
          PiTensorProduct.tprod k (fun j : {j : Fin n // j ≠ a ∧ j ≠ b} ↦ f j.1)) := by
  simp [slotBraidAut, splitTwoEquiv_tprod]

private lemma slotBraidAut_comm_of_disjoint (c : (V ⊗[k] V) ≃ₗ[k] (V ⊗[k] V)) {n : ℕ}
    (a₁ b₁ a₂ b₂ : Fin n) (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂)
    (h12a : a₁ ≠ a₂) (h12b : a₁ ≠ b₂) (h21a : b₁ ≠ a₂) (h21b : b₁ ≠ b₂) :
    slotBraidAut c a₁ b₁ h₁ * slotBraidAut c a₂ b₂ h₂ =
      slotBraidAut c a₂ b₂ h₂ * slotBraidAut c a₁ b₁ h₁ := by
  let e4 : ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) ⊕
      {j : Fin n // j ≠ a₁ ∧ j ≠ b₁ ∧ j ≠ a₂ ∧ j ≠ b₂} ≃ Fin n :=
    { toFun := fun
        | .inl (.inl (.inl ())) => a₁ | .inl (.inl (.inr ())) => b₁
        | .inl (.inr (.inl ())) => a₂ | .inl (.inr (.inr ())) => b₂ | .inr j => j.1
      invFun := fun j ↦
        if h₁a : j = a₁ then .inl (.inl (.inl ())) else if h₁b : j = b₁ then .inl (.inl (.inr ()))
        else if h₂a : j = a₂ then .inl (.inr (.inl ()))
        else if h₂b : j = b₂ then .inl (.inr (.inr ())) else .inr ⟨j, h₁a, h₁b, h₂a, h₂b⟩
      left_inv := by
        rintro (((⟨⟩ | ⟨⟩) | (⟨⟩ | ⟨⟩)) | ⟨j, h₁a, h₁b, h₂a, h₂b⟩) <;>
          simp [h₁.symm, h₂.symm, h12a.symm, h12b.symm, h21a.symm, h21b.symm, *]
      right_inv := fun j ↦ by dsimp only; split_ifs <;> simp_all }
  let φ : (⨂[k] (_ : Fin n), V) ≃ₗ[k]
      ((V ⊗[k] V) ⊗[k] (V ⊗[k] V)) ⊗[k]
        (⨂[k] (_ : {j : Fin n // j ≠ a₁ ∧ j ≠ b₁ ∧ j ≠ a₂ ∧ j ≠ b₂}), V) :=
    ((PiTensorProduct.reindex k (fun _ ↦ V) e4.symm).trans
      (PiTensorProduct.tmulEquiv k V).symm).trans
      (_root_.TensorProduct.congr
        ((PiTensorProduct.tmulEquiv k V).symm.trans
          (_root_.TensorProduct.congr (pairTensorEquiv (k := k) (V := V))
            (pairTensorEquiv (k := k) (V := V))))
        (LinearEquiv.refl k _))
  have hφ_tprod : ∀ f : Fin n → V, φ (PiTensorProduct.tprod k f) =
      ((f a₁ ⊗ₜ[k] f b₁) ⊗ₜ[k] (f a₂ ⊗ₜ[k] f b₂)) ⊗ₜ[k]
        PiTensorProduct.tprod k
          (fun j : {j : Fin n // j ≠ a₁ ∧ j ≠ b₁ ∧ j ≠ a₂ ∧ j ≠ b₂} ↦ f j.1) := fun f ↦ by
    simp [φ, PiTensorProduct.reindex_tprod, pairTensorEquiv_tprod, e4]
  have hφ_symm : ∀ (u₁ v₁ u₂ v₂ : V)
      (g : {j : Fin n // j ≠ a₁ ∧ j ≠ b₁ ∧ j ≠ a₂ ∧ j ≠ b₂} → V),
      φ.symm (((u₁ ⊗ₜ[k] v₁) ⊗ₜ[k] (u₂ ⊗ₜ[k] v₂)) ⊗ₜ[k] PiTensorProduct.tprod k g) =
        PiTensorProduct.tprod k (fun j : Fin n ↦
          if h₁a : j = a₁ then u₁ else if h₁b : j = b₁ then v₁
          else if h₂a : j = a₂ then u₂ else if h₂b : j = b₂ then v₂
          else g ⟨j, h₁a, h₁b, h₂a, h₂b⟩) := by
    intro u₁ v₁ u₂ v₂ g
    simp only [φ, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
      _root_.TensorProduct.congr_symm, _root_.TensorProduct.congr_tmul, LinearEquiv.refl_symm,
      LinearEquiv.refl_apply, pairTensorEquiv_symm_tmul, LinearEquiv.symm_symm,
      PiTensorProduct.tmulEquiv_apply, PiTensorProduct.reindex_symm, PiTensorProduct.reindex_tprod]
    congr 1; funext j; dsimp only [e4]; split_ifs <;> simp_all
  have hs1 : slotBraidAut c a₁ b₁ h₁ = (φ.trans (_root_.TensorProduct.congr
      (_root_.TensorProduct.congr c (LinearEquiv.refl k _)) (LinearEquiv.refl k _))).trans
      φ.symm := by
    apply LinearEquiv.toLinearMap_injective; apply PiTensorProduct.ext; ext f
    simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_toLinearMap, slotBraidAut_tprod,
      LinearEquiv.trans_apply, hφ_tprod, _root_.TensorProduct.congr_tmul, LinearEquiv.refl_apply]
    generalize c (f a₁ ⊗ₜ[k] f b₁) = w
    induction w using TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul _ _ =>
      rw [splitTwoEquiv_symm_tmul, hφ_symm]; congr 1; funext j; split_ifs <;> subst_vars <;> rfl
  have hs2 : slotBraidAut c a₂ b₂ h₂ = (φ.trans (_root_.TensorProduct.congr
      (_root_.TensorProduct.congr (LinearEquiv.refl k _) c) (LinearEquiv.refl k _))).trans
      φ.symm := by
    apply LinearEquiv.toLinearMap_injective; apply PiTensorProduct.ext; ext f
    simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_toLinearMap, slotBraidAut_tprod,
      LinearEquiv.trans_apply, hφ_tprod, _root_.TensorProduct.congr_tmul, LinearEquiv.refl_apply]
    generalize c (f a₂ ⊗ₜ[k] f b₂) = w
    induction w using TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hx, hy]
    | tmul _ _ =>
      rw [splitTwoEquiv_symm_tmul, hφ_symm]; congr 1; funext j; split_ifs <;> subst_vars <;>
        first | rfl | exact absurd rfl ‹_›
  rw [hs1, hs2]; ext x
  simp only [mul_apply_eq_comp, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]; congr 1
  generalize φ x = w
  induction w using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | tmul y r =>
    simp only [_root_.TensorProduct.congr_tmul, LinearEquiv.refl_apply]; congr 1
    induction y using TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [map_add, hx, hy]
    | tmul _ _ => simp

private noncomputable def tripleTensorEquiv :
    (⨂[k] (_ : (Unit ⊕ Unit) ⊕ Unit), V) ≃ₗ[k] ((V ⊗[k] V) ⊗[k] V) :=
  (PiTensorProduct.tmulEquiv k V).symm.trans
    (_root_.TensorProduct.congr (pairTensorEquiv (k := k) (V := V))
      (PiTensorProduct.subsingletonEquiv ()))
private def slotSplitThreeEquiv {n : ℕ} (a b d : Fin n) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ((Unit ⊕ Unit) ⊕ Unit) ⊕ {j : Fin n // j ≠ a ∧ j ≠ b ∧ j ≠ d} ≃ Fin n where
  toFun
    | .inl (.inl (.inl ())) => a
    | .inl (.inl (.inr ())) => b
    | .inl (.inr ()) => d
    | .inr j => j.1
  invFun j := if h1 : j = a then .inl (.inl (.inl ())) else if h2 : j = b then .inl (.inl (.inr ()))
    else if h3 : j = d then .inl (.inr ()) else .inr ⟨j, h1, h2, h3⟩
  left_inv
    | .inl (.inl (.inl ())) => by simp
    | .inl (.inl (.inr ())) => by simp [hab.symm]
    | .inl (.inr ()) => by simp [had.symm, hbd.symm]
    | .inr ⟨_, h1, h2, h3⟩ => by simp [h1, h2, h3]
  right_inv j := by dsimp only; split_ifs <;> simp_all
private noncomputable def splitThreeEquiv {n : ℕ} (a b d : Fin n)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    (⨂[k] (_ : Fin n), V) ≃ₗ[k]
      ((V ⊗[k] V) ⊗[k] V) ⊗[k] (⨂[k] (_ : {j : Fin n // j ≠ a ∧ j ≠ b ∧ j ≠ d}), V) :=
  ((PiTensorProduct.reindex k (fun _ ↦ V) (slotSplitThreeEquiv a b d hab had hbd).symm).trans
    (PiTensorProduct.tmulEquiv k V).symm).trans
    (_root_.TensorProduct.congr (tripleTensorEquiv (k := k) (V := V)) (LinearEquiv.refl k _))
private lemma splitThreeEquiv_tprod {n : ℕ} (a b d : Fin n) (hab : a ≠ b) (had : a ≠ d)
    (hbd : b ≠ d) (f : Fin n → V) :
    splitThreeEquiv (k := k) (V := V) a b d hab had hbd (PiTensorProduct.tprod k f) =
      ((f a ⊗ₜ[k] f b) ⊗ₜ[k] f d) ⊗ₜ[k]
        PiTensorProduct.tprod k (fun j : {j : Fin n // j ≠ a ∧ j ≠ b ∧ j ≠ d} ↦ f j.1) := by
  simp [splitThreeEquiv, tripleTensorEquiv, PiTensorProduct.reindex_tprod, pairTensorEquiv_tprod,
    slotSplitThreeEquiv]
private lemma splitThreeEquiv_symm_tmul {n : ℕ} (a b d : Fin n) (hab : a ≠ b) (had : a ≠ d)
    (hbd : b ≠ d) (u v w : V) (g : {j : Fin n // j ≠ a ∧ j ≠ b ∧ j ≠ d} → V) :
    (splitThreeEquiv (k := k) (V := V) a b d hab had hbd).symm
        (((u ⊗ₜ[k] v) ⊗ₜ[k] w) ⊗ₜ[k] PiTensorProduct.tprod k g) =
      PiTensorProduct.tprod k (fun j : Fin n ↦
        if h1 : j = a then u else if h2 : j = b then v else if h3 : j = d then w
        else g ⟨j, h1, h2, h3⟩) := by
  simp only [splitThreeEquiv, tripleTensorEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    _root_.TensorProduct.congr_symm, _root_.TensorProduct.congr_tmul, LinearEquiv.refl_symm,
    LinearEquiv.refl_apply, pairTensorEquiv_symm_tmul,
    PiTensorProduct.subsingletonEquiv_symm_apply', LinearEquiv.symm_symm,
    PiTensorProduct.tmulEquiv_apply, PiTensorProduct.reindex_symm, PiTensorProduct.reindex_tprod]
  congr 1; funext j; dsimp only [slotSplitThreeEquiv]; split_ifs <;> simp_all
private lemma slotBraidAut_left_eq_conj (c : (V ⊗[k] V) ≃ₗ[k] (V ⊗[k] V)) {n : ℕ}
    (a b d : Fin n) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    slotBraidAut c a b hab =
      ((splitThreeEquiv (k := k) (V := V) a b d hab had hbd).trans
        (_root_.TensorProduct.congr (c.rTensor V) (LinearEquiv.refl k _))).trans
        (splitThreeEquiv (k := k) (V := V) a b d hab had hbd).symm := by
  apply LinearEquiv.toLinearMap_injective; apply PiTensorProduct.ext; ext f
  simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_toLinearMap, slotBraidAut_tprod,
    LinearEquiv.trans_apply, splitThreeEquiv_tprod, _root_.TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, LinearEquiv.rTensor_tmul]
  generalize c (f a ⊗ₜ[k] f b) = z
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | tmul _ _ =>
    rw [splitTwoEquiv_symm_tmul, splitThreeEquiv_symm_tmul]; congr 1; funext j
    split_ifs <;> subst_vars <;> simp_all
private lemma slotBraidAut_right_eq_conj (c : (V ⊗[k] V) ≃ₗ[k] (V ⊗[k] V)) {n : ℕ}
    (a b d : Fin n) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    let c23 : ((V ⊗[k] V) ⊗[k] V) ≃ₗ[k] ((V ⊗[k] V) ⊗[k] V) :=
      (_root_.TensorProduct.assoc k V V V).trans
        ((c.lTensor V).trans (_root_.TensorProduct.assoc k V V V).symm)
    slotBraidAut c b d hbd =
      ((splitThreeEquiv (k := k) (V := V) a b d hab had hbd).trans
        (_root_.TensorProduct.congr c23 (LinearEquiv.refl k _))).trans
        (splitThreeEquiv (k := k) (V := V) a b d hab had hbd).symm := by
  intro c23; apply LinearEquiv.toLinearMap_injective; apply PiTensorProduct.ext; ext f
  simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_toLinearMap, slotBraidAut_tprod,
    LinearEquiv.trans_apply, splitThreeEquiv_tprod, _root_.TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, c23, _root_.TensorProduct.assoc_tmul, LinearEquiv.lTensor_tmul]
  generalize c (f b ⊗ₜ[k] f d) = z
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hx, hy]
  | tmul _ _ =>
    rw [splitTwoEquiv_symm_tmul, _root_.TensorProduct.assoc_symm_tmul, splitThreeEquiv_symm_tmul]
    congr 1; funext j; split_ifs <;> subst_vars <;> simp_all
private lemma slotBraidAut_braid_of_ybe (c : (V ⊗[k] V) ≃ₗ[k] (V ⊗[k] V))
    (hc : IsBraidedYangBaxterOp c) {n : ℕ}
    (a b d : Fin n) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    slotBraidAut c a b hab * slotBraidAut c b d hbd * slotBraidAut c a b hab =
      slotBraidAut c b d hbd * slotBraidAut c a b hab * slotBraidAut c b d hbd := by
  let φ := splitThreeEquiv (k := k) (V := V) a b d hab had hbd
  let c12 : ((V ⊗[k] V) ⊗[k] V) ≃ₗ[k] ((V ⊗[k] V) ⊗[k] V) := c.rTensor V
  let c23 : ((V ⊗[k] V) ⊗[k] V) ≃ₗ[k] ((V ⊗[k] V) ⊗[k] V) :=
    (_root_.TensorProduct.assoc k V V V).trans
      ((c.lTensor V).trans (_root_.TensorProduct.assoc k V V V).symm)
  have hmul : ∀ e₁ e₂ : ((V ⊗[k] V) ⊗[k] V) ≃ₗ[k] ((V ⊗[k] V) ⊗[k] V),
      ((φ.trans (_root_.TensorProduct.congr e₁ (LinearEquiv.refl k _))).trans φ.symm) *
        ((φ.trans (_root_.TensorProduct.congr e₂ (LinearEquiv.refl k _))).trans φ.symm) =
      (φ.trans (_root_.TensorProduct.congr (e₂.trans e₁) (LinearEquiv.refl k _))).trans φ.symm := by
    intro e₁ e₂; ext x
    simp only [mul_apply_eq_comp, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]; congr 1
    generalize φ x = w
    induction w using TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [map_add, hx, hy]
    | tmul _ _ => simp
  rw [slotBraidAut_left_eq_conj c a b d hab had hbd,
    slotBraidAut_right_eq_conj c a b d hab had hbd, hmul, hmul, hmul, hmul]
  have hybe : c12.trans (c23.trans c12) = c23.trans (c12.trans c23) := by
    ext w; simpa [c12, c23, LinearEquiv.trans_apply] using LinearEquiv.congr_fun hc w
  rw [hybe]

/-- The adjacent-slot braiding automorphism on $\bigotimes_{j : \mathrm{Fin}\, n} V$ acting by `c`
on slots `(i, i + 1)` and by the identity on all other tensor factors. -/
noncomputable def adjacentBraidAut (c : (V ⊗[k] V) ≃ₗ[k] (V ⊗[k] V)) {n : ℕ} (i : Fin (n - 1)) :
    (⨂[k] (_ : Fin n), V) ≃ₗ[k] (⨂[k] (_ : Fin n), V) :=
  slotBraidAut c (TauCeti.BraidGroup.strand i) (TauCeti.BraidGroup.strandSucc i)
    (TauCeti.BraidGroup.strand_ne_strandSucc i)
/-- Action of `adjacentBraidAut c i` on a pure tensor when `c` maps `f i ⊗ₜ f (i + 1)` to a
pure tensor `u ⊗ₜ v`. -/
theorem adjacentBraidAut_tprod_of_tmul (c : (V ⊗[k] V) ≃ₗ[k] (V ⊗[k] V)) {n : ℕ}
    (i : Fin (n - 1)) (f : Fin n → V) {u v : V}
    (h : c (f (TauCeti.BraidGroup.strand i) ⊗ₜ[k] f (TauCeti.BraidGroup.strandSucc i)) =
      u ⊗ₜ[k] v) :
    adjacentBraidAut c i (PiTensorProduct.tprod k f) =
      PiTensorProduct.tprod k (fun j : Fin n ↦
        if j = TauCeti.BraidGroup.strand i then u
        else if j = TauCeti.BraidGroup.strandSucc i then v else f j) := by
  rw [adjacentBraidAut, slotBraidAut_tprod, h, splitTwoEquiv_symm_tmul]; simp only [dite_eq_ite]
/-- Far-commutativity: adjacent braiding automorphisms separated by distance at least `2`
commute. -/
theorem adjacentBraidAut_mul_comm (c : (V ⊗[k] V) ≃ₗ[k] (V ⊗[k] V)) {n : ℕ}
    {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    adjacentBraidAut c i * adjacentBraidAut c j = adjacentBraidAut c j * adjacentBraidAut c i := by
  have hnd := TauCeti.BraidGroup.nodup_strand_strandSucc_strand_strandSucc h
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    and_true] at hnd
  rcases hnd with ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6, -⟩
  exact slotBraidAut_comm_of_disjoint c _ _ _ _ h1 h6 h2 h3 h4 h5
/-- Braid relation: if `c` satisfies `IsBraidedYangBaxterOp c`, then adjacent braiding automorphisms
with `|i - j| = 1` obey the Artin braid relation. -/
theorem adjacentBraidAut_braid (c : (V ⊗[k] V) ≃ₗ[k] (V ⊗[k] V)) (hc : IsBraidedYangBaxterOp c)
    {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    adjacentBraidAut c i * adjacentBraidAut c j * adjacentBraidAut c i =
      adjacentBraidAut c j * adjacentBraidAut c i * adjacentBraidAut c j := by
  rcases h with hij | hji
  · have hEq := TauCeti.BraidGroup.strand_eq_strandSucc_of_succ hij
    have hbd : TauCeti.BraidGroup.strandSucc i ≠ TauCeti.BraidGroup.strandSucc j :=
      hEq ▸ TauCeti.BraidGroup.strand_ne_strandSucc j
    have hcongr : adjacentBraidAut c j =
        slotBraidAut c (TauCeti.BraidGroup.strandSucc i) (TauCeti.BraidGroup.strandSucc j) hbd := by
      unfold adjacentBraidAut; congr 1
    rw [adjacentBraidAut, hcongr]
    exact slotBraidAut_braid_of_ybe c hc _ _ _ (TauCeti.BraidGroup.strand_ne_strandSucc i)
      (TauCeti.BraidGroup.strand_ne_strandSucc_of_succ hij) hbd
  · have hEq := TauCeti.BraidGroup.strand_eq_strandSucc_of_succ hji
    have hbd : TauCeti.BraidGroup.strandSucc j ≠ TauCeti.BraidGroup.strandSucc i :=
      hEq ▸ TauCeti.BraidGroup.strand_ne_strandSucc i
    have hcongr : adjacentBraidAut c i =
        slotBraidAut c (TauCeti.BraidGroup.strandSucc j) (TauCeti.BraidGroup.strandSucc i) hbd := by
      unfold adjacentBraidAut; congr 1
    rw [hcongr, adjacentBraidAut]
    exact (slotBraidAut_braid_of_ybe c hc _ _ _ (TauCeti.BraidGroup.strand_ne_strandSucc j)
      (TauCeti.BraidGroup.strand_ne_strandSucc_of_succ hji) hbd).symm
/-- The Artin braid group $B_n$ representation on $\bigotimes_{j : \mathrm{Fin}\, n} V$ induced
by a braided Yang--Baxter automorphism `c`, sending $\sigma_i \mapsto
\mathrm{adjacentBraidAut}\, c\, i$. -/
noncomputable def braidGroupRep (c : (V ⊗[k] V) ≃ₗ[k] (V ⊗[k] V))
    (hc : IsBraidedYangBaxterOp c) (n : ℕ) :
    TauCeti.BraidGroup n →* ((⨂[k] (_ : Fin n), V) ≃ₗ[k] (⨂[k] (_ : Fin n), V)) :=
  TauCeti.BraidGroup.lift (adjacentBraidAut c)
    (fun h ↦ adjacentBraidAut_mul_comm c h) (fun h ↦ adjacentBraidAut_braid c hc h)
/-- Evaluation of `braidGroupRep` on the Artin generator $\sigma_i$. -/
@[simp, grind =]
theorem braidGroupRep_sigma (c : (V ⊗[k] V) ≃ₗ[k] (V ⊗[k] V)) (hc : IsBraidedYangBaxterOp c)
    (n : ℕ) (i : Fin (n - 1)) :
    braidGroupRep c hc n (TauCeti.BraidGroup.sigma i) = adjacentBraidAut c i :=
  TauCeti.BraidGroup.lift_sigma _ _ _ i
/-- Every braided Yang--Baxter automorphism `c` on $V \otimes_k V$ induces a representation of the
Artin braid group $B_n$ on $\bigotimes_{j : \mathrm{Fin}\, n} V$ sending each Artin generator
$\sigma_i$ to `adjacentBraidAut c i`. -/
theorem yangBaxter_induces_braidGroupRep (c : (V ⊗[k] V) ≃ₗ[k] (V ⊗[k] V))
    (hc : IsBraidedYangBaxterOp c) (n : ℕ) :
    ∃ ρ : TauCeti.BraidGroup n →* ((⨂[k] (_ : Fin n), V) ≃ₗ[k] (⨂[k] (_ : Fin n), V)),
      ∀ i : Fin (n - 1), ρ (TauCeti.BraidGroup.sigma i) = adjacentBraidAut c i :=
  ⟨braidGroupRep c hc n, braidGroupRep_sigma c hc n⟩
end BraidGroupRep

section QuasitriangularBraidRep
variable {k : Type*} [CommSemiring k]

/-- The Artin braid group $B_n$ representation on $\bigotimes_{j : \mathrm{Fin}\, n} V$ induced
by a quasitriangular universal $R$-matrix `Q` on an $H$-module $V$. -/
noncomputable def QuasitriangularRMatrix.braidGroupRep {H : Type*} [Semiring H] [Bialgebra k H]
    (Q : QuasitriangularRMatrix k H) (V : Type*) [AddCommMonoid V] [Module k V]
    [Module H V] [IsScalarTower k H V] (n : ℕ) :
    TauCeti.BraidGroup n →* ((⨂[k] (_ : Fin n), V) ≃ₗ[k] (⨂[k] (_ : Fin n), V)) :=
  PaperLib.QuasitriangularYangBaxter.braidGroupRep (Q.braidingEquiv V V)
    (Q.isBraidedYangBaxterOp_braidingEquiv V) n
/-- Evaluation of `Q.braidGroupRep V n` on the Artin generator $\sigma_i$. -/
@[simp, grind =]
theorem QuasitriangularRMatrix.braidGroupRep_sigma {H : Type*} [Semiring H] [Bialgebra k H]
    (Q : QuasitriangularRMatrix k H) (V : Type*) [AddCommMonoid V] [Module k V]
    [Module H V] [IsScalarTower k H V] (n : ℕ) (i : Fin (n - 1)) :
    Q.braidGroupRep V n (TauCeti.BraidGroup.sigma i) =
      adjacentBraidAut (Q.braidingEquiv V V) i :=
  PaperLib.QuasitriangularYangBaxter.braidGroupRep_sigma _ _ n i
/-- For a triangular universal $R$-matrix, the Artin generators act as involutions on
$\bigotimes_{j : \mathrm{Fin}\, n} V$. -/
theorem QuasitriangularRMatrix.braidGroupRep_sigma_sq_eq_one_of_isTriangular {H : Type*}
    [Semiring H] [Bialgebra k H] (Q : QuasitriangularRMatrix k H) (hT : Q.IsTriangular)
    (V : Type*) [AddCommMonoid V] [Module k V] [Module H V] [IsScalarTower k H V]
    (n : ℕ) (i : Fin (n - 1)) :
    Q.braidGroupRep V n (TauCeti.BraidGroup.sigma i) ^ 2 = 1 := by
  rw [braidGroupRep_sigma, sq]; ext z
  change adjacentBraidAut (Q.braidingEquiv V V) i
      (adjacentBraidAut (Q.braidingEquiv V V) i z) = z
  simp only [adjacentBraidAut, slotBraidAut, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  suffices _root_.TensorProduct.congr (Q.braidingEquiv V V) (LinearEquiv.refl k _)
      (_root_.TensorProduct.congr (Q.braidingEquiv V V) (LinearEquiv.refl k _)
        (splitTwoEquiv (k := k) (V := V) (TauCeti.BraidGroup.strand i)
          (TauCeti.BraidGroup.strandSucc i) (TauCeti.BraidGroup.strand_ne_strandSucc i) z)) =
      splitTwoEquiv (k := k) (V := V) (TauCeti.BraidGroup.strand i)
        (TauCeti.BraidGroup.strandSucc i) (TauCeti.BraidGroup.strand_ne_strandSucc i) z by
    rw [this, LinearEquiv.symm_apply_apply]
  generalize splitTwoEquiv (k := k) (V := V) (TauCeti.BraidGroup.strand i)
    (TauCeti.BraidGroup.strandSucc i) (TauCeti.BraidGroup.strand_ne_strandSucc i) z = w
  induction w using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | tmul _ _ =>
    simp only [_root_.TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      Q.braidingEquiv_involutive_of_isTriangular hT V V]
end QuasitriangularBraidRep

/-! ### Section 4: Drinfeld Element and Invertibility of the Antipode -/

section DrinfeldElement
variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The Drinfeld element $u = \sum S(\mathcal{R}^{(2)}) \mathcal{R}^{(1)} \in H$ associated to a
universal $R$-matrix on a $k$-Hopf algebra $H$. -/
noncomputable def QuasitriangularRMatrix.drinfeldElem (Q : QuasitriangularRMatrix k H) : H :=
  HopfAlgebra.Quasitriangular.drinfeldElem k Q.rMatrix
/-- Explicit formula for `QuasitriangularRMatrix.drinfeldElem`. -/
theorem QuasitriangularRMatrix.drinfeldElem_def (Q : QuasitriangularRMatrix k H) :
    Q.drinfeldElem = LinearMap.mul' k H
      ((HopfAlgebra.antipode k).rTensor H
        (Algebra.TensorProduct.comm k H H (Q.rMatrix : H ⊗[k] H))) :=
  HopfAlgebra.Quasitriangular.drinfeldElem_def (k := k) Q.rMatrix
/-- The Drinfeld unit $u \in H^\times$ of a quasitriangular Hopf algebra. -/
noncomputable def QuasitriangularRMatrix.drinfeldUnit (Q : QuasitriangularRMatrix k H) : Hˣ :=
  let _ := Q.isQuasitriangular; HopfAlgebra.Quasitriangular.drinfeldUnit k Q.rMatrix
/-- The underlying element of `Q.drinfeldUnit` is `Q.drinfeldElem`. -/
@[simp, grind =] theorem QuasitriangularRMatrix.val_drinfeldUnit (Q : QuasitriangularRMatrix k H) :
    (Q.drinfeldUnit : H) = Q.drinfeldElem :=
  let _ := Q.isQuasitriangular; HopfAlgebra.Quasitriangular.val_drinfeldUnit (k := k) Q.rMatrix
/-- The Drinfeld element of a quasitriangular Hopf algebra is invertible in $H$. -/
theorem QuasitriangularRMatrix.isUnit_drinfeldElem (Q : QuasitriangularRMatrix k H) :
    IsUnit Q.drinfeldElem := ⟨Q.drinfeldUnit, Q.val_drinfeldUnit⟩
/-- Counit normalization $\varepsilon(u) = 1$ for the Drinfeld element. -/
@[simp, grind =] theorem QuasitriangularRMatrix.counit_drinfeldElem
    (Q : QuasitriangularRMatrix k H) : Coalgebra.counit (R := k) Q.drinfeldElem = 1 :=
  let _ := Q.isQuasitriangular; HopfAlgebra.Quasitriangular.counit_drinfeldElem (k := k) Q.rMatrix
/-- Intertwining identity $S^2(h) u = u h$ for all $h \in H$. -/
theorem QuasitriangularRMatrix.antipode_antipode_mul_drinfeldElem
    (Q : QuasitriangularRMatrix k H) (h : H) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k h) * Q.drinfeldElem = Q.drinfeldElem * h :=
  let _ := Q.isQuasitriangular
  HopfAlgebra.Quasitriangular.antipode_antipode_mul_drinfeldElem (k := k) Q.rMatrix h
/-- Drinfeld's conjugation theorem: $S^2(h) = u h u^{-1}$ for every $h \in H$. -/
theorem QuasitriangularRMatrix.antipode_antipode_eq_drinfeldUnit_conj
    (Q : QuasitriangularRMatrix k H) (h : H) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k h) =
      (Q.drinfeldUnit : H) * h * ↑Q.drinfeldUnit⁻¹ :=
  let _ := Q.isQuasitriangular
  HopfAlgebra.Quasitriangular.antipode_antipode_eq_drinfeldUnit_conj (k := k) Q.rMatrix h
/-- The antipode $S : H \to H$ of any quasitriangular Hopf algebra is bijective. -/
theorem QuasitriangularRMatrix.antipode_bijective (Q : QuasitriangularRMatrix k H) :
    Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H) :=
  let _ := Q.isQuasitriangular
  HopfAlgebra.Quasitriangular.antipode_bijective_of_quasitriangular (k := k) Q.rMatrix
/-- On a quasitriangular Hopf algebra, $(S \otimes \mathrm{id}_H)(\mathcal{R}) =
\mathcal{R}^{-1}$. -/
@[simp, grind =] theorem QuasitriangularRMatrix.map_antipode_id_rMatrix
    (Q : QuasitriangularRMatrix k H) : _root_.TensorProduct.map (HopfAlgebra.antipode k)
      LinearMap.id (Q.rMatrix : H ⊗[k] H) = (↑Q.rMatrix⁻¹ : H ⊗[k] H) :=
  let _ := Q.isQuasitriangular; HopfAlgebra.map_antipode_id_rMatrix (k := k) Q.rMatrix
/-- On a quasitriangular Hopf algebra, $(\mathrm{id}_H \otimes S)(\mathcal{R}^{-1}) =
\mathcal{R}$. -/
@[simp, grind =] theorem QuasitriangularRMatrix.map_id_antipode_rMatrix_inv
    (Q : QuasitriangularRMatrix k H) : _root_.TensorProduct.map LinearMap.id
      (HopfAlgebra.antipode k) (↑Q.rMatrix⁻¹ : H ⊗[k] H) = (Q.rMatrix : H ⊗[k] H) :=
  let _ := Q.isQuasitriangular; HopfAlgebra.map_id_antipode_rMatrix_inv (k := k) Q.rMatrix
/-- On a quasitriangular Hopf algebra, $(S \otimes S)(\mathcal{R}) = \mathcal{R}$. -/
@[simp, grind =] theorem QuasitriangularRMatrix.map_antipode_antipode_rMatrix
    (Q : QuasitriangularRMatrix k H) : _root_.TensorProduct.map (HopfAlgebra.antipode k)
      (HopfAlgebra.antipode k) (Q.rMatrix : H ⊗[k] H) = (Q.rMatrix : H ⊗[k] H) :=
  let _ := Q.isQuasitriangular; HopfAlgebra.map_antipode_antipode_rMatrix (k := k) Q.rMatrix
end DrinfeldElement

/-! ### Section 5: Complete One-Parameter Family of $R$-Matrices on Sweedler's $H_4$ -/

section SweedlerFamily
open _root_.HopfAlgebra.SweedlerFour PaperLib.HopfAlgebra.SweedlerFour
variable {R : Type*} [CommRing R]

private lemma gx_mul_x_eq_zero : (gx : HopfAlgebra.SweedlerFour R) * x = 0 := by
  rw [← g_mul_x, mul_assoc, x_mul_x, mul_zero]
private lemma x_mul_gx_eq_zero : (x : HopfAlgebra.SweedlerFour R) * gx = 0 := by
  rw [← g_mul_x, ← mul_assoc, x_mul_g, neg_mul, gx_mul_x_eq_zero, neg_zero]
private lemma gx_mul_gx_eq_zero : (gx : HopfAlgebra.SweedlerFour R) * gx = 0 := by
  calc (gx : HopfAlgebra.SweedlerFour R) * gx
    _ = gx * (g * x) := by rw [g_mul_x]
    _ = (gx * g) * x := by rw [mul_assoc]
    _ = 0 := by rw [gx_mul_g, neg_mul, x_mul_x, neg_zero]
private lemma g_mul_gx_eq_x : (g : HopfAlgebra.SweedlerFour R) * gx = x := by
  rw [← g_mul_x, ← mul_assoc, g_mul_g, one_mul]
/-- The quadratic nilpotent perturbation tensor
$P = x \otimes x + gx \otimes x - x \otimes gx + gx \otimes gx \in H_4(R) \otimes_R H_4(R)$
spanning the one-parameter deformation of Sweedler's universal $R$-matrix. -/
@[expose] noncomputable def sweedlerPerturbation :
    HopfAlgebra.SweedlerFour R ⊗[R] HopfAlgebra.SweedlerFour R :=
  x ⊗ₜ[R] x + gx ⊗ₜ[R] x - x ⊗ₜ[R] gx + gx ⊗ₜ[R] gx
/-- Definitional unfolding of `sweedlerPerturbation`. -/
theorem sweedlerPerturbation_def : sweedlerPerturbation (R := R) =
    x ⊗ₜ[R] x + gx ⊗ₜ[R] x - x ⊗ₜ[R] gx + gx ⊗ₜ[R] gx := rfl
private lemma sweedlerPerturbation_mul_comm :
    sweedlerPerturbation (R := R) *
      Algebra.TensorProduct.comm R _ _ (sweedlerPerturbation (R := R)) = 0 := by
  rw [sweedlerPerturbation_def]
  simp only [map_add, map_sub, Algebra.TensorProduct.comm_tmul, add_mul, sub_mul, mul_add, mul_sub,
    Algebra.TensorProduct.tmul_mul_tmul, x_mul_x, x_mul_gx_eq_zero, gx_mul_x_eq_zero,
    gx_mul_gx_eq_zero, TensorProduct.tmul_zero, add_zero, sub_self]
private lemma comm_sweedlerPerturbation_mul :
    Algebra.TensorProduct.comm R _ _ (sweedlerPerturbation (R := R)) *
      sweedlerPerturbation (R := R) = 0 := by
  rw [sweedlerPerturbation_def]
  simp only [map_add, map_sub, Algebra.TensorProduct.comm_tmul, add_mul, sub_mul, mul_add, mul_sub,
    Algebra.TensorProduct.tmul_mul_tmul, x_mul_x, x_mul_gx_eq_zero, gx_mul_x_eq_zero,
    gx_mul_gx_eq_zero, TensorProduct.tmul_zero, add_zero, sub_self]
private lemma comulOp_mul_perturbation (z : HopfAlgebra.SweedlerFour R) :
    _root_.TensorProduct.comm R _ _ (Coalgebra.comul (R := R) z) *
        sweedlerPerturbation (R := R) =
      sweedlerPerturbation (R := R) * Coalgebra.comul (R := R) z := by
  let P := sweedlerPerturbation (R := R)
  have h1 : _root_.TensorProduct.comm R _ _
      (Coalgebra.comul (R := R) (1 : HopfAlgebra.SweedlerFour R)) * P =
      P * Coalgebra.comul (R := R) 1 := by
    rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def, _root_.TensorProduct.comm_tmul,
      ← Algebra.TensorProduct.one_def, one_mul, mul_one]
  have hg : _root_.TensorProduct.comm R _ _
      (Coalgebra.comul (R := R) (g : HopfAlgebra.SweedlerFour R)) * P =
      P * Coalgebra.comul (R := R) g := by
    rw [comul_g, _root_.TensorProduct.comm_tmul]
    simp only [P, sweedlerPerturbation_def, add_mul, sub_mul, mul_add, mul_sub,
      Algebra.TensorProduct.tmul_mul_tmul, g_mul_x, x_mul_g, g_mul_gx_eq_x, gx_mul_g,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
  have hx : _root_.TensorProduct.comm R _ _
      (Coalgebra.comul (R := R) (x : HopfAlgebra.SweedlerFour R)) * P =
      P * Coalgebra.comul (R := R) x := by
    rw [comul_x, map_add, _root_.TensorProduct.comm_tmul, _root_.TensorProduct.comm_tmul]
    simp only [P, sweedlerPerturbation_def, add_mul, sub_mul, mul_add, mul_sub,
      Algebra.TensorProduct.tmul_mul_tmul, x_mul_x, x_mul_gx_eq_zero, gx_mul_x_eq_zero,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, sub_self]
  have hgx : _root_.TensorProduct.comm R _ _
      (Coalgebra.comul (R := R) (gx : HopfAlgebra.SweedlerFour R)) * P =
      P * Coalgebra.comul (R := R) gx := by
    rw [comul_gx, map_add, _root_.TensorProduct.comm_tmul, _root_.TensorProduct.comm_tmul]
    simp only [P, sweedlerPerturbation_def, add_mul, sub_mul, mul_add, mul_sub,
      Algebra.TensorProduct.tmul_mul_tmul, x_mul_gx_eq_zero, gx_mul_x_eq_zero, gx_mul_gx_eq_zero,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, sub_self]
  change _root_.TensorProduct.comm R _ _ (Coalgebra.comul (R := R) z) * P =
    P * Coalgebra.comul (R := R) z
  rw [← basis_decomp z]
  simp only [map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h1, hg, hx, hgx]
private lemma leg13_perturbation_mul_leg23_perturbation :
    Bialgebra.leg13 (sweedlerPerturbation (R := R)) *
      Bialgebra.leg23 (sweedlerPerturbation (R := R)) = 0 := by
  rw [sweedlerPerturbation_def]
  simp only [map_add, map_sub, Bialgebra.leg13_tmul, Bialgebra.leg23_tmul, add_mul, sub_mul,
    mul_add, mul_sub, Algebra.TensorProduct.tmul_mul_tmul, x_mul_x, x_mul_gx_eq_zero,
    gx_mul_x_eq_zero, gx_mul_gx_eq_zero, TensorProduct.tmul_zero, add_zero, sub_self]
private lemma leg13_perturbation_mul_leg12_perturbation :
    Bialgebra.leg13 (sweedlerPerturbation (R := R)) *
      Bialgebra.leg12 (sweedlerPerturbation (R := R)) = 0 := by
  rw [sweedlerPerturbation_def]
  simp only [map_add, map_sub, Bialgebra.leg13_tmul, Bialgebra.leg12_tmul, add_mul, sub_mul,
    mul_add, mul_sub, Algebra.TensorProduct.tmul_mul_tmul, x_mul_x, x_mul_gx_eq_zero,
    gx_mul_x_eq_zero, gx_mul_gx_eq_zero, TensorProduct.zero_tmul, add_zero, sub_self]
private lemma fin3_ne_01 : (0 : Fin 3) ≠ 1 := fun h ↦ Nat.noConfusion (congrArg Fin.val h)
private lemma fin3_ne_02 : (0 : Fin 3) ≠ 2 := fun h ↦ Nat.noConfusion (congrArg Fin.val h)
private lemma fin3_ne_12 : (1 : Fin 3) ≠ 2 := fun h ↦
  Nat.noConfusion (Nat.succ.inj (congrArg Fin.val h))
private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨_ | _ | _ | _, hi⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega
private noncomputable def evalCoord3 (φ₀ φ₁ φ₂ : HopfAlgebra.SweedlerFour R →ₗ[R] R) :
    (⨂[R] (_ : Fin 3), HopfAlgebra.SweedlerFour R) →ₗ[R] R :=
  PiTensorProduct.lift
    { toFun := fun f ↦ φ₀ (f 0) * φ₁ (f 1) * φ₂ (f 2)
      map_update_add' := fun m i a b ↦ by
        rcases fin3_cases i with rfl | rfl | rfl
        · simp only [Function.update_self, Function.update_of_ne fin3_ne_01.symm,
            Function.update_of_ne fin3_ne_02.symm, map_add, add_mul]
        · simp only [Function.update_self, Function.update_of_ne fin3_ne_01,
            Function.update_of_ne fin3_ne_12.symm, map_add, mul_add, add_mul]
        · simp only [Function.update_self, Function.update_of_ne fin3_ne_02,
            Function.update_of_ne fin3_ne_12, map_add, mul_add]
      map_update_smul' := fun m i r a ↦ by
        rcases fin3_cases i with rfl | rfl | rfl
        · simp only [Function.update_self, Function.update_of_ne fin3_ne_01.symm,
            Function.update_of_ne fin3_ne_02.symm, map_smul, smul_eq_mul, RingHom.id_apply,
            mul_assoc]
        · simp only [Function.update_self, Function.update_of_ne fin3_ne_01,
            Function.update_of_ne fin3_ne_12.symm, map_smul, smul_eq_mul, RingHom.id_apply,
            mul_assoc, mul_left_comm]
        · simp only [Function.update_self, Function.update_of_ne fin3_ne_02,
            Function.update_of_ne fin3_ne_12, map_smul, smul_eq_mul, RingHom.id_apply,
            mul_assoc, mul_left_comm] }
private lemma evalCoord3_tprod (φ₀ φ₁ φ₂ : HopfAlgebra.SweedlerFour R →ₗ[R] R)
    (f : Fin 3 → HopfAlgebra.SweedlerFour R) :
    evalCoord3 φ₀ φ₁ φ₂ (PiTensorProduct.tprod R f) = φ₀ (f 0) * φ₁ (f 1) * φ₂ (f 2) :=
  PiTensorProduct.lift.tprod f
private lemma strand3_0 : TauCeti.BraidGroup.strand (n := 3) 0 = (0 : Fin 3) :=
  Fin.ext (TauCeti.BraidGroup.val_strand 0)
private lemma strandSucc3_0 : TauCeti.BraidGroup.strandSucc (n := 3) 0 = (1 : Fin 3) :=
  Fin.ext (TauCeti.BraidGroup.val_strandSucc 0)
private lemma strand3_1 : TauCeti.BraidGroup.strand (n := 3) 1 = (1 : Fin 3) :=
  Fin.ext (TauCeti.BraidGroup.val_strand 1)
private lemma strandSucc3_1 : TauCeti.BraidGroup.strandSucc (n := 3) 1 = (2 : Fin 3) :=
  Fin.ext (TauCeti.BraidGroup.val_strandSucc 1)
private lemma evalCoord3_splitTwo_sigma0 (φ₀ φ₁ φ₂ : HopfAlgebra.SweedlerFour R →ₗ[R] R)
    (z : HopfAlgebra.SweedlerFour R ⊗[R] HopfAlgebra.SweedlerFour R)
    (g2 : {j : Fin 3 // j ≠ TauCeti.BraidGroup.strand (n := 3) 0 ∧
      j ≠ TauCeti.BraidGroup.strandSucc (n := 3) 0} → HopfAlgebra.SweedlerFour R) :
    evalCoord3 φ₀ φ₁ φ₂ ((splitTwoEquiv (k := R) (V := HopfAlgebra.SweedlerFour R)
        (TauCeti.BraidGroup.strand (n := 3) 0) (TauCeti.BraidGroup.strandSucc (n := 3) 0)
        (TauCeti.BraidGroup.strand_ne_strandSucc 0)).symm
          (z ⊗ₜ[R] PiTensorProduct.tprod R g2)) =
      _root_.TensorProduct.lid R R (_root_.TensorProduct.map φ₀ φ₁ z) *
        φ₂ (g2 ⟨2, by rw [strand3_0, strandSucc3_0]; exact ⟨fin3_ne_02.symm,
          fin3_ne_12.symm⟩⟩) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, add_mul, hx, hy]
  | tmul u v =>
    rw [splitTwoEquiv_symm_tmul, evalCoord3_tprod]
    simp [strand3_0, strandSucc3_0]
private lemma evalCoord3_splitTwo_sigma1 (φ₀ φ₁ φ₂ : HopfAlgebra.SweedlerFour R →ₗ[R] R)
    (z : HopfAlgebra.SweedlerFour R ⊗[R] HopfAlgebra.SweedlerFour R)
    (g0 : {j : Fin 3 // j ≠ TauCeti.BraidGroup.strand (n := 3) 1 ∧
      j ≠ TauCeti.BraidGroup.strandSucc (n := 3) 1} → HopfAlgebra.SweedlerFour R) :
    evalCoord3 φ₀ φ₁ φ₂ ((splitTwoEquiv (k := R) (V := HopfAlgebra.SweedlerFour R)
        (TauCeti.BraidGroup.strand (n := 3) 1) (TauCeti.BraidGroup.strandSucc (n := 3) 1)
        (TauCeti.BraidGroup.strand_ne_strandSucc 1)).symm
          (z ⊗ₜ[R] PiTensorProduct.tprod R g0)) =
      φ₀ (g0 ⟨0, by rw [strand3_1, strandSucc3_1]; exact ⟨fin3_ne_01, fin3_ne_02⟩⟩) *
        _root_.TensorProduct.lid R R (_root_.TensorProduct.map φ₁ φ₂ z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, mul_add, hx, hy]
  | tmul u v =>
    rw [splitTwoEquiv_symm_tmul, evalCoord3_tprod]
    simp [strand3_1, strandSucc3_1, fin3_ne_02, mul_assoc]

section InvertibleTwo
variable [Invertible (2 : R)]

/-- The complete one-parameter family of universal $R$-matrix elements
$\mathcal{R}_\lambda = \mathcal{R}_0 + \frac{\lambda}{2}(x \otimes x + gx \otimes x - x \otimes gx
+ gx \otimes gx)$ in $H_4(R) \otimes_R H_4(R)$. -/
@[expose] noncomputable def sweedlerRMatrixElem (lam : R) :
    HopfAlgebra.SweedlerFour R ⊗[R] HopfAlgebra.SweedlerFour R :=
  rMatrixElem (R := R) + (⅟(2 : R) * lam) • sweedlerPerturbation (R := R)
/-- Definitional unfolding of `sweedlerRMatrixElem`. -/
theorem sweedlerRMatrixElem_def (lam : R) :
    sweedlerRMatrixElem lam =
      rMatrixElem (R := R) + (⅟(2 : R) * lam) • sweedlerPerturbation (R := R) := rfl
/-- At $\lambda = 0$, `sweedlerRMatrixElem 0` recovers
`PaperLib.HopfAlgebra.SweedlerFour.rMatrixElem`. -/
@[simp, grind =] theorem sweedlerRMatrixElem_zero :
    sweedlerRMatrixElem (0 : R) = rMatrixElem (R := R) := by simp [sweedlerRMatrixElem_def]
private lemma comm_rMatrixElem :
    Algebra.TensorProduct.comm R _ _ (rMatrixElem (R := R)) = rMatrixElem (R := R) := by
  rw [rMatrixElem_def, map_smul]; congr 1
  simp only [map_add, map_sub, Algebra.TensorProduct.comm_tmul]; abel
private lemma rMatrixElem_mul_perturbation_add_comm :
    rMatrixElem (R := R) * sweedlerPerturbation (R := R) +
      Algebra.TensorProduct.comm R _ _ (sweedlerPerturbation (R := R)) *
        rMatrixElem (R := R) = 0 := by
  rw [rMatrixElem_def, sweedlerPerturbation_def, smul_mul_assoc, mul_smul_comm, ← smul_add]
  have hzero :
      ((1 : HopfAlgebra.SweedlerFour R) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] g + g ⊗ₜ[R] 1 - g ⊗ₜ[R] g) *
          (x ⊗ₜ[R] x + gx ⊗ₜ[R] x - x ⊗ₜ[R] gx + gx ⊗ₜ[R] gx) +
        Algebra.TensorProduct.comm R (HopfAlgebra.SweedlerFour R) (HopfAlgebra.SweedlerFour R)
            (x ⊗ₜ[R] x + gx ⊗ₜ[R] x - x ⊗ₜ[R] gx + gx ⊗ₜ[R] gx) *
          ((1 : HopfAlgebra.SweedlerFour R) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] g + g ⊗ₜ[R] 1 - g ⊗ₜ[R] g) = 0 := by
    simp only [map_add, map_sub, Algebra.TensorProduct.comm_tmul, add_mul, sub_mul, mul_add,
      mul_sub, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, g_mul_x, x_mul_g,
      g_mul_gx_eq_x, gx_mul_g, TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]; abel
  rw [hzero, smul_zero]
private lemma perturbation_mul_rMatrixElem_add_comm :
    sweedlerPerturbation (R := R) * rMatrixElem (R := R) +
      rMatrixElem (R := R) *
        Algebra.TensorProduct.comm R _ _ (sweedlerPerturbation (R := R)) = 0 := by
  let τ := Algebra.TensorProduct.comm R (HopfAlgebra.SweedlerFour R) (HopfAlgebra.SweedlerFour R)
  have h := congrArg τ (rMatrixElem_mul_perturbation_add_comm (R := R))
  simp only [map_add, map_mul, map_zero, comm_rMatrixElem, τ] at h
  have hinv : τ (τ (sweedlerPerturbation (R := R))) = sweedlerPerturbation (R := R) := by
    rw [sweedlerPerturbation_def]; simp only [map_add, map_sub, Algebra.TensorProduct.comm_tmul, τ]
  rw [hinv, add_comm] at h; exact h
/-- Triangular left-inverse identity $\tau(\mathcal{R}_\lambda) \mathcal{R}_\lambda = 1$. -/
theorem comm_sweedlerRMatrixElem_mul_self (lam : R) :
    Algebra.TensorProduct.comm R _ _ (sweedlerRMatrixElem lam) * sweedlerRMatrixElem lam = 1 := by
  rw [sweedlerRMatrixElem_def, map_add, map_smul, comm_rMatrixElem, add_mul, mul_add, mul_add,
    rMatrixElem_mul_self, mul_smul_comm, smul_mul_assoc, smul_mul_smul_comm,
    comm_sweedlerPerturbation_mul, smul_zero, add_zero, add_assoc, ← smul_add,
    rMatrixElem_mul_perturbation_add_comm, smul_zero, add_zero]
/-- Triangular right-inverse identity $\mathcal{R}_\lambda \tau(\mathcal{R}_\lambda) = 1$. -/
theorem sweedlerRMatrixElem_mul_comm_self (lam : R) :
    sweedlerRMatrixElem lam * Algebra.TensorProduct.comm R _ _ (sweedlerRMatrixElem lam) = 1 := by
  rw [sweedlerRMatrixElem_def, map_add, map_smul, comm_rMatrixElem, add_mul, mul_add, mul_add,
    rMatrixElem_mul_self, mul_smul_comm, smul_mul_assoc, smul_mul_smul_comm,
    sweedlerPerturbation_mul_comm, smul_zero, add_zero, add_assoc, ← smul_add,
    add_comm (rMatrixElem * _), perturbation_mul_rMatrixElem_add_comm, smul_zero, add_zero]
/-- The invertible unit $\mathcal{R}_\lambda \in (H_4(R) \otimes_R H_4(R))^\times$ with inverse
$\tau(\mathcal{R}_\lambda)$. -/
@[expose] noncomputable def sweedlerRMatrixUnit (lam : R) :
    (HopfAlgebra.SweedlerFour R ⊗[R] HopfAlgebra.SweedlerFour R)ˣ :=
  ⟨sweedlerRMatrixElem lam, Algebra.TensorProduct.comm R _ _ (sweedlerRMatrixElem lam),
    sweedlerRMatrixElem_mul_comm_self lam, comm_sweedlerRMatrixElem_mul_self lam⟩
/-- Underlying tensor element of `sweedlerRMatrixUnit lam`. -/
@[simp, grind =] theorem val_sweedlerRMatrixUnit (lam : R) :
    (sweedlerRMatrixUnit lam : HopfAlgebra.SweedlerFour R ⊗[R] HopfAlgebra.SweedlerFour R) =
      sweedlerRMatrixElem lam := rfl
/-- Underlying tensor element of `(sweedlerRMatrixUnit lam)⁻¹`. -/
@[simp, grind =] theorem val_inv_sweedlerRMatrixUnit (lam : R) :
    (↑(sweedlerRMatrixUnit lam)⁻¹ : HopfAlgebra.SweedlerFour R ⊗[R] HopfAlgebra.SweedlerFour R) =
      Algebra.TensorProduct.comm R _ _ (sweedlerRMatrixElem lam) := rfl
private lemma perturbation_comul_rTensor :
    Algebra.TensorProduct.assoc R R R _ _ _
        ((Coalgebra.comul (R := R)).rTensor (HopfAlgebra.SweedlerFour R)
          (sweedlerPerturbation (R := R))) =
      Bialgebra.leg13 (rMatrixElem (R := R)) * Bialgebra.leg23 (sweedlerPerturbation (R := R)) +
        Bialgebra.leg13 (sweedlerPerturbation (R := R)) *
          Bialgebra.leg23 (rMatrixElem (R := R)) := by
  rw [rMatrixElem_def, sweedlerPerturbation_def]
  simp only [map_add, map_sub, map_smul, LinearMap.rTensor_tmul, comul_x, comul_gx,
    TensorProduct.add_tmul, Algebra.TensorProduct.assoc_tmul, Bialgebra.leg13_tmul,
    Bialgebra.leg23_tmul, smul_mul_assoc, mul_smul_comm, ← smul_add]
  rw [← invOf_smul_smul (2 : R)
    (((g ⊗ₜ[R] (x ⊗ₜ[R] x) + x ⊗ₜ[R] (1 ⊗ₜ[R] x)) +
      (1 ⊗ₜ[R] (gx ⊗ₜ[R] x) + gx ⊗ₜ[R] (g ⊗ₜ[R] x)) -
      (g ⊗ₜ[R] (x ⊗ₜ[R] gx) + x ⊗ₜ[R] (1 ⊗ₜ[R] gx))) +
      (1 ⊗ₜ[R] (gx ⊗ₜ[R] gx) + gx ⊗ₜ[R] (g ⊗ₜ[R] gx)))]
  congr 1
  simp only [two_smul, add_mul, sub_mul, mul_add, mul_sub, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one, g_mul_x, x_mul_g, g_mul_gx_eq_x, gx_mul_g, TensorProduct.tmul_neg]; abel
private lemma perturbation_comul_lTensor :
    (Coalgebra.comul (R := R)).lTensor (HopfAlgebra.SweedlerFour R)
        (sweedlerPerturbation (R := R)) =
      Bialgebra.leg13 (rMatrixElem (R := R)) * Bialgebra.leg12 (sweedlerPerturbation (R := R)) +
        Bialgebra.leg13 (sweedlerPerturbation (R := R)) *
          Bialgebra.leg12 (rMatrixElem (R := R)) := by
  rw [rMatrixElem_def, sweedlerPerturbation_def]
  simp only [map_add, map_sub, map_smul, LinearMap.lTensor_tmul, comul_x, comul_gx,
    TensorProduct.tmul_add, Bialgebra.leg13_tmul, Bialgebra.leg12_tmul, smul_mul_assoc,
    mul_smul_comm, ← smul_add]
  rw [← invOf_smul_smul (2 : R)
    (((x ⊗ₜ[R] (g ⊗ₜ[R] x) + x ⊗ₜ[R] (x ⊗ₜ[R] 1)) +
      (gx ⊗ₜ[R] (g ⊗ₜ[R] x) + gx ⊗ₜ[R] (x ⊗ₜ[R] 1)) -
      (x ⊗ₜ[R] (1 ⊗ₜ[R] gx) + x ⊗ₜ[R] (gx ⊗ₜ[R] g))) +
      (gx ⊗ₜ[R] (1 ⊗ₜ[R] gx) + gx ⊗ₜ[R] (gx ⊗ₜ[R] g)))]
  congr 1
  simp only [two_smul, add_mul, sub_mul, mul_add, mul_sub, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one, g_mul_x, x_mul_g, g_mul_gx_eq_x, gx_mul_g, TensorProduct.neg_tmul]; abel
/-- The complete one-parameter family of quasitriangular universal $R$-matrices
$\mathcal{R}_\lambda$ on Sweedler's four-dimensional Hopf algebra $H_4(R)$ for any commutative
ring $R$ with $2 \in R^\times$. -/
@[expose] noncomputable def sweedlerRMatrixFamily (lam : R) :
    QuasitriangularRMatrix R (HopfAlgebra.SweedlerFour R) where
  rMatrix := sweedlerRMatrixUnit lam
  comulOp_mul h := by
    rw [val_sweedlerRMatrixUnit, sweedlerRMatrixElem_def, mul_add, add_mul, mul_smul_comm,
      smul_mul_assoc]
    have h0 := Bialgebra.IsQuasitriangular.comulOp_mul (k := R) (R := rMatrixUnit (R := R)) h
    rw [val_rMatrixUnit, Coalgebra.comulOp_apply] at h0; rw [h0, comulOp_mul_perturbation]
  comul_rTensor := by
    rw [val_sweedlerRMatrixUnit, sweedlerRMatrixElem_def, map_add, map_add, map_smul, map_smul,
      map_add, map_smul, map_add, map_smul, add_mul, mul_add, mul_add, mul_smul_comm,
      smul_mul_assoc, smul_mul_smul_comm, leg13_perturbation_mul_leg23_perturbation, smul_zero,
      add_zero]
    have h0 := Bialgebra.IsQuasitriangular.comul_rTensor (k := R) (R := rMatrixUnit (R := R))
    rw [val_rMatrixUnit] at h0; rw [h0, perturbation_comul_rTensor, smul_add, add_assoc]
  comul_lTensor := by
    rw [val_sweedlerRMatrixUnit, sweedlerRMatrixElem_def, map_add, map_smul, map_add, map_smul,
      map_add, map_smul, add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc,
      smul_mul_smul_comm, leg13_perturbation_mul_leg12_perturbation, smul_zero, add_zero]
    have h0 := Bialgebra.IsQuasitriangular.comul_lTensor (k := R) (R := rMatrixUnit (R := R))
    rw [val_rMatrixUnit] at h0; rw [h0, perturbation_comul_lTensor, smul_add, add_assoc]
/-- The underlying $R$-matrix unit of `sweedlerRMatrixFamily lam` is `sweedlerRMatrixUnit lam`. -/
@[simp, grind =] theorem rMatrix_sweedlerRMatrixFamily (lam : R) :
    (sweedlerRMatrixFamily lam).rMatrix = sweedlerRMatrixUnit lam := rfl
/-- Every member of the Sweedler one-parameter family $\mathcal{R}_\lambda$ is triangular. -/
theorem sweedlerRMatrixFamily_isTriangular (lam : R) :
    (sweedlerRMatrixFamily lam).IsTriangular := comm_sweedlerRMatrixElem_mul_self lam
/-- The Sweedler universal $R$-matrix family $\lambda \mapsto \mathcal{R}_\lambda$ is injective. -/
theorem sweedlerRMatrixFamily_injective :
    Function.Injective (sweedlerRMatrixFamily (R := R)) := by
  intro lam₁ lam₂ h
  have hval := congrArg (fun Q : QuasitriangularRMatrix R (HopfAlgebra.SweedlerFour R) ↦
    _root_.TensorProduct.lid R R (_root_.TensorProduct.map cxHom cxHom (Q.rMatrix : _))) h
  simp only [rMatrix_sweedlerRMatrixFamily, val_sweedlerRMatrixUnit, sweedlerRMatrixElem_def,
    rMatrixElem_def, sweedlerPerturbation_def, map_add, map_sub, map_smul,
    _root_.TensorProduct.map_tmul, _root_.TensorProduct.lid_tmul, cxHom_apply, one_cx, g_cx, x_cx,
    gx_cx, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add, sub_zero] at hval
  simpa [← mul_assoc] using congrArg (fun a : R ↦ (2 : R) * a) hval
/-- Over any nontrivial commutative ring $R$ with $2 \in R^\times$, every $\mathcal{R}_\lambda$ is
nontrivial ($\mathcal{R}_\lambda \neq 1$). -/
theorem sweedlerRMatrixFamily_rMatrix_ne_one [Nontrivial R] (lam : R) :
    (sweedlerRMatrixFamily lam).rMatrix ≠ 1 := by
  intro h
  have hφ := congrArg (fun u : (HopfAlgebra.SweedlerFour R ⊗[R] HopfAlgebra.SweedlerFour R)ˣ ↦
    _root_.TensorProduct.lid R R (_root_.TensorProduct.map cgHom cgHom (u : _))) h
  simp only [rMatrix_sweedlerRMatrixFamily, val_sweedlerRMatrixUnit, sweedlerRMatrixElem_def,
    rMatrixElem_def, sweedlerPerturbation_def, Units.val_one, Algebra.TensorProduct.one_def,
    map_add, map_sub, map_smul, _root_.TensorProduct.map_tmul, _root_.TensorProduct.lid_tmul,
    cgHom_apply, one_cg, g_cg, x_cg, gx_cg, smul_eq_mul, mul_zero, mul_one, add_zero,
    zero_sub, sub_zero, mul_neg] at hφ
  exact Invertible.ne_zero (⅟(2 : R)) (by simpa using congrArg Neg.neg hφ)
/-- The Drinfeld element of every $\mathcal{R}_\lambda$ on Sweedler's $H_4(R)$ equals the
grouplike generator $g$. -/
@[simp, grind =] theorem drinfeldElem_sweedlerRMatrixFamily (lam : R) :
    (sweedlerRMatrixFamily lam).drinfeldElem = (g : HopfAlgebra.SweedlerFour R) := by
  rw [QuasitriangularRMatrix.drinfeldElem_def, rMatrix_sweedlerRMatrixFamily,
    val_sweedlerRMatrixUnit, sweedlerRMatrixElem_def, rMatrixElem_def, sweedlerPerturbation_def]
  simp only [map_add, map_sub, map_smul, Algebra.TensorProduct.comm_tmul, LinearMap.rTensor_tmul,
    LinearMap.mul'_apply, HopfAlgebra.antipode_one, antipode_g, antipode_x, antipode_gx,
    one_mul, mul_one, g_mul_g, neg_mul, x_mul_x, gx_mul_x_eq_zero, gx_mul_gx_eq_zero,
    x_mul_gx_eq_zero, neg_zero, add_zero, sub_zero, smul_zero]
  have h1 : (1 : HopfAlgebra.SweedlerFour R) + g + g - 1 = (2 : R) • g := by rw [two_smul]; abel
  rw [h1, invOf_smul_smul]
/-- The underlying element of the Drinfeld unit of `sweedlerRMatrixFamily lam` is `g`. -/
@[grind =] theorem drinfeldUnit_val_sweedlerRMatrixFamily (lam : R) :
    ((sweedlerRMatrixFamily lam).drinfeldUnit : HopfAlgebra.SweedlerFour R) = g := by
  rw [QuasitriangularRMatrix.val_drinfeldUnit, drinfeldElem_sweedlerRMatrixFamily]
/-- Direct verification of $S^2(x) = u_\lambda x u_\lambda^{-1} = -x$ from the Drinfeld element
$u_\lambda = g$ on $H_4(R)$. -/
theorem sweedler_antipode_sq_x_via_drinfeld (lam : R) :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R (x : HopfAlgebra.SweedlerFour R)) = -x := by
  have hconj := (sweedlerRMatrixFamily lam).antipode_antipode_eq_drinfeldUnit_conj x
  have hinv : (↑(sweedlerRMatrixFamily lam).drinfeldUnit⁻¹ : HopfAlgebra.SweedlerFour R) = g := by
    have hmul : (g : HopfAlgebra.SweedlerFour R) *
        (↑(sweedlerRMatrixFamily lam).drinfeldUnit⁻¹ : HopfAlgebra.SweedlerFour R) = 1 := by
      rw [← drinfeldUnit_val_sweedlerRMatrixFamily lam, Units.mul_inv]
    calc (↑(sweedlerRMatrixFamily lam).drinfeldUnit⁻¹ : HopfAlgebra.SweedlerFour R)
      _ = g * (g * ↑(sweedlerRMatrixFamily lam).drinfeldUnit⁻¹) := by
        rw [← mul_assoc, g_mul_g, one_mul]
      _ = g := by rw [hmul, mul_one]
  rw [hconj, drinfeldUnit_val_sweedlerRMatrixFamily, hinv, g_mul_x, gx_mul_g]
/-- The Artin braid group $B_n$ representation on $\bigotimes_{j : \mathrm{Fin}\, n} H_4(R)$
induced by $\mathcal{R}_\lambda$ acting on the regular $H_4(R)$-module. -/
noncomputable def sweedlerBraidRep (lam : R) (n : ℕ) :
    TauCeti.BraidGroup n →*
      ((⨂[R] (_ : Fin n), HopfAlgebra.SweedlerFour R) ≃ₗ[R]
        (⨂[R] (_ : Fin n), HopfAlgebra.SweedlerFour R)) :=
  (sweedlerRMatrixFamily lam).braidGroupRep (HopfAlgebra.SweedlerFour R) n
private lemma sweedler_braiding_one_one (lam : R) :
    (sweedlerRMatrixFamily lam).braidingEquiv (HopfAlgebra.SweedlerFour R)
        (HopfAlgebra.SweedlerFour R) ((1 : HopfAlgebra.SweedlerFour R) ⊗ₜ[R] 1) =
      Algebra.TensorProduct.comm R _ _ (sweedlerRMatrixElem lam) := by
  rw [QuasitriangularRMatrix.braidingEquiv_apply, rMatrix_sweedlerRMatrixFamily,
    val_sweedlerRMatrixUnit]
  generalize sweedlerRMatrixElem lam = z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul a b => simp [TauCeti.BialgebraModule.tensorPairAction_tmul, smul_eq_mul, mul_one]
private lemma sweedler_eval_sigma0_cg_c1_c1 (lam : R) :
    evalCoord3 (R := R) cgHom c1Hom c1Hom (sweedlerBraidRep lam 3 (TauCeti.BraidGroup.sigma 0)
      (PiTensorProduct.tprod R (fun _ ↦ (1 : HopfAlgebra.SweedlerFour R)))) = ⅟(2 : R) := by
  rw [sweedlerBraidRep, QuasitriangularRMatrix.braidGroupRep_sigma, adjacentBraidAut,
    slotBraidAut_tprod, sweedler_braiding_one_one, evalCoord3_splitTwo_sigma0]
  simp only [cgHom_apply, c1Hom_apply, one_cg, one_c1, mul_one, sweedlerRMatrixElem_def,
    rMatrixElem_def, sweedlerPerturbation_def, map_add, map_sub, map_smul,
    Algebra.TensorProduct.comm_tmul, _root_.TensorProduct.map_tmul, _root_.TensorProduct.lid_tmul,
    g_cg, g_c1, x_cg, x_c1, gx_cg, gx_c1, smul_eq_mul, mul_zero, add_zero, zero_add, sub_zero]
/-- In the $B_3$ representation on $H_4(R)^{\otimes 3}$, the Artin generator $\sigma_0$ acts
nontrivially for every parameter $\lambda \in R$. -/
theorem sweedlerBraidRep_three_sigma_zero_ne_one [Nontrivial R] (lam : R) :
    sweedlerBraidRep lam 3 (TauCeti.BraidGroup.sigma 0) ≠ 1 := by
  intro h
  have hv := congrArg (fun e ↦ evalCoord3 (R := R) cgHom c1Hom c1Hom
    (e (PiTensorProduct.tprod R (fun _ ↦ (1 : HopfAlgebra.SweedlerFour R))))) h
  change evalCoord3 (R := R) cgHom c1Hom c1Hom
      (sweedlerBraidRep lam 3 (TauCeti.BraidGroup.sigma 0)
        (PiTensorProduct.tprod R (fun _ ↦ (1 : HopfAlgebra.SweedlerFour R)))) =
    evalCoord3 (R := R) cgHom c1Hom c1Hom
      (PiTensorProduct.tprod R (fun _ ↦ (1 : HopfAlgebra.SweedlerFour R))) at hv
  rw [sweedler_eval_sigma0_cg_c1_c1, evalCoord3_tprod] at hv
  simp only [cgHom_apply, one_cg, zero_mul] at hv
  exact Invertible.ne_zero (⅟(2 : R)) hv
/-- In the $B_3$ representation on $H_4(R)^{\otimes 3}$, the Artin generators $\sigma_0$ and
$\sigma_1$ act distinctly for every parameter $\lambda \in R$. -/
theorem sweedlerBraidRep_three_sigma_zero_ne_sigma_one [Nontrivial R] (lam : R) :
    sweedlerBraidRep lam 3 (TauCeti.BraidGroup.sigma 0) ≠
      sweedlerBraidRep lam 3 (TauCeti.BraidGroup.sigma 1) := by
  intro h
  have hv := congrArg (fun e ↦ evalCoord3 (R := R) cgHom c1Hom c1Hom
    (e (PiTensorProduct.tprod R (fun _ ↦ (1 : HopfAlgebra.SweedlerFour R))))) h
  rw [sweedler_eval_sigma0_cg_c1_c1, sweedlerBraidRep, QuasitriangularRMatrix.braidGroupRep_sigma,
    adjacentBraidAut, slotBraidAut_tprod, sweedler_braiding_one_one,
    evalCoord3_splitTwo_sigma1] at hv
  simp only [cgHom_apply, one_cg, zero_mul] at hv
  exact Invertible.ne_zero (⅟(2 : R)) hv
/-- Distinct parameters $\lambda \in R$ yield distinct $B_3$ representations on
$H_4(R)^{\otimes 3}$. -/
theorem sweedlerBraidRep_three_injective :
    Function.Injective (fun lam : R ↦ sweedlerBraidRep lam 3) := by
  intro lam₁ lam₂ h
  have hv := congrArg (fun ρ ↦ evalCoord3 (R := R) cxHom cxHom c1Hom
    (ρ (TauCeti.BraidGroup.sigma 0)
      (PiTensorProduct.tprod R (fun _ ↦ (1 : HopfAlgebra.SweedlerFour R))))) h
  dsimp only at hv
  rw [sweedlerBraidRep, sweedlerBraidRep, QuasitriangularRMatrix.braidGroupRep_sigma,
    QuasitriangularRMatrix.braidGroupRep_sigma, adjacentBraidAut, adjacentBraidAut,
    slotBraidAut_tprod, slotBraidAut_tprod, sweedler_braiding_one_one,
    sweedler_braiding_one_one, evalCoord3_splitTwo_sigma0, evalCoord3_splitTwo_sigma0] at hv
  simp only [sweedlerRMatrixElem_def, rMatrixElem_def, sweedlerPerturbation_def, map_add, map_sub,
    map_smul, Algebra.TensorProduct.comm_tmul, _root_.TensorProduct.map_tmul,
    _root_.TensorProduct.lid_tmul, cxHom_apply, c1Hom_apply, one_cx, one_c1, g_cx, x_cx, gx_cx,
    smul_eq_mul, mul_zero, mul_one, add_zero, zero_add, sub_zero] at hv
  simpa [← mul_assoc] using congrArg (fun a : R ↦ (2 : R) * a) hv
end InvertibleTwo

/-- Unconditional rational witness: on $H_4(\mathbb{Q})$, the family $\mathcal{R}_\lambda$ yields
distinct nontrivial triangular universal $R$-matrices with Drinfeld element $g$ and a non-degenerate
parameter-injective family of $B_3$ representations on $H_4(\mathbb{Q})^{\otimes 3}$. -/
private theorem sweedlerBraidRep_rat_witness :
    let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
    (sweedlerRMatrixFamily (1 : ℚ)).IsTriangular ∧
      (sweedlerRMatrixFamily (1 : ℚ)).rMatrix ≠ 1 ∧
      sweedlerRMatrixFamily (0 : ℚ) ≠ sweedlerRMatrixFamily (1 : ℚ) ∧
      (sweedlerRMatrixFamily (1 : ℚ)).drinfeldElem = g ∧
      sweedlerBraidRep (1 : ℚ) 3 (TauCeti.BraidGroup.sigma 0) ≠ 1 ∧
      sweedlerBraidRep (1 : ℚ) 3 (TauCeti.BraidGroup.sigma 0) ≠
        sweedlerBraidRep (1 : ℚ) 3 (TauCeti.BraidGroup.sigma 1) ∧
      sweedlerBraidRep (0 : ℚ) 3 ≠ sweedlerBraidRep (1 : ℚ) 3 := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  exact ⟨sweedlerRMatrixFamily_isTriangular (1 : ℚ),
    sweedlerRMatrixFamily_rMatrix_ne_one (1 : ℚ),
    fun h ↦ zero_ne_one (sweedlerRMatrixFamily_injective h),
    drinfeldElem_sweedlerRMatrixFamily (1 : ℚ),
    sweedlerBraidRep_three_sigma_zero_ne_one (1 : ℚ),
    sweedlerBraidRep_three_sigma_zero_ne_sigma_one (1 : ℚ),
    fun h ↦ zero_ne_one (sweedlerBraidRep_three_injective h)⟩
end SweedlerFamily

end PaperLib.QuasitriangularYangBaxter
