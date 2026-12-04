/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlWreathCup

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Homology.LinearYoneda

/-!
# Slice Model and Koszul Leibniz Rule on Wreath Cochains

Building on `GlWreathCup`, this module constructs the explicit slice equivalence
`wreathSliceEquiv : WreathCW G ℓ n ≃ₗ ∀ s : Fin (n + 1), WreathCB G ℓ (n - s)`, the `C_ℓ`-action
`wreathActC`, the cyclic differential `wreathCycOp`, the bicomplex differential formula
`wreathSliceEquiv_dW`, and tensor-power cochains `powCochain` with their Koszul Leibniz rule
`wreathDB_powCochain`.

## References

* K. S. Brown, *Cohomology of Groups*, Grad. Texts in Math. **87**, Springer, 1982, Ch. V.
* M. Nakaoka, *Homology of the infinite symmetric group*, Ann. of Math. (2) **73** (1961),
  229–257.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex
open scoped BigOperators DirectSum

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 1. Cochain Slices, `C_ℓ`-Action, and Tensor-Power Cochains -/

section WreathCochainModel

variable (G : Type) [Group G] (ℓ : ℕ) [Fact ℓ.Prime]

/-- Degree-`d` normalized bar cochain space `Hom_G((P_G)_d, ZMod ℓ)`. -/
abbrev WreathCG (d : ℕ) : Type :=
  (normBarResolution (ZMod ℓ) G).complex.X d ⟶ Rep.trivial (ZMod ℓ) G (ZMod ℓ)

/-- Degree-`m` base tensor-power cochain space `Hom_B((P_B)_m, ZMod ℓ)`. -/
abbrev WreathCB (m : ℕ) : Type :=
  (normBarPowResolution (ZMod ℓ) G ℓ).complex.X m ⟶
    Rep.trivial (ZMod ℓ) (ZMod ℓ → G) (ZMod ℓ)

/-- Degree-`n` wreath cochain space `Hom_W((P_W)_n, ZMod ℓ)`. -/
abbrev WreathCW (n : ℕ) : Type :=
  (wreathResolution (ZMod ℓ) G ℓ).complex.X n ⟶
    Rep.trivial (ZMod ℓ) (CyclicWreath G ℓ) (ZMod ℓ)

private lemma wreathCG_eval_mulLeft {d : ℕ} (f : WreathCG G ℓ d) (g : G) (x : NonDegTuple G d) :
    f.hom (Finsupp.single (x.mulLeft g) (1 : ZMod ℓ)) = f.hom (Finsupp.single x (1 : ZMod ℓ)) := by
  have hc := Rep.hom_comm_apply f g (Finsupp.single x (1 : ZMod ℓ))
  have ha : ((normBarResolution (ZMod ℓ) G).complex.X d).ρ g (Finsupp.single x (1 : ZMod ℓ)) =
      Finsupp.single (x.mulLeft g) (1 : ZMod ℓ) := by
    change (normBarMulLeftHom (ZMod ℓ) G g).toLin d (Finsupp.single x 1) = _
    rw [BasisHom.toLin_single, one_smul]; rfl
  rw [ha] at hc; exact hc

/-- Base-group invariance of `WreathCB` cochains on basis tuples. -/
theorem wreathCB_eval_mulBase {m : ℕ} (f : WreathCB G ℓ m) (b : ZMod ℓ → G)
    (x : PowCell (NonDegTuple G) ℓ m) :
    f.hom (Finsupp.single (x.mulBase b) (1 : ZMod ℓ)) = f.hom (Finsupp.single x (1 : ZMod ℓ)) := by
  have hc := Rep.hom_comm_apply f b (Finsupp.single x (1 : ZMod ℓ))
  have ha : ((normBarPowResolution (ZMod ℓ) G ℓ).complex.X m).ρ b
      (Finsupp.single x (1 : ZMod ℓ)) = Finsupp.single (x.mulBase b) (1 : ZMod ℓ) := by
    change powMulBaseLin (ZMod ℓ) G ℓ b m (Finsupp.single x 1) = _; rw [powMulBaseLin_single]
  rw [ha] at hc; exact hc

/-- Normalize a non-degenerate tuple by left-multiplying by `(x 0)⁻¹` so entry `0` is `1`. -/
def rootOfNonDeg {d : ℕ} (x : NonDegTuple G d) : RootedNonDeg G d :=
  ⟨x.mulLeft (x.1 0)⁻¹, inv_mul_cancel (x.1 0)⟩

theorem mulLeft_rootOfNonDeg {d : ℕ} (x : NonDegTuple G d) :
    (rootOfNonDeg G x).1.mulLeft (x.1 0) = x := by
  apply Subtype.ext; funext i; change x.1 0 * ((x.1 0)⁻¹ * x.1 i) = x.1 i; group

/-- Linear equivalence `WreathCG G ℓ d ≃ₗ[ZMod ℓ] (RootedNonDeg G d → ZMod ℓ)`. -/
def wreathCGEquivFun (d : ℕ) : WreathCG G ℓ d ≃ₗ[ZMod ℓ] (RootedNonDeg G d → ZMod ℓ) where
  toFun f r := f.hom (Finsupp.single r.1 (1 : ZMod ℓ))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun φ := Rep.ofHom
    ⟨Finsupp.linearCombination (ZMod ℓ) (M := ZMod ℓ)
      (fun x : NonDegTuple G d ↦ φ (rootOfNonDeg G x)),
      fun g ↦ by
      refine Finsupp.lhom_ext' fun (x : NonDegTuple G d) ↦ LinearMap.ext_ring ?_
      change Finsupp.linearCombination (ZMod ℓ) (M := ZMod ℓ)
          (fun y : NonDegTuple G d ↦ φ (rootOfNonDeg G y))
          ((normBarMulLeftHom (ZMod ℓ) G g).toLin d (Finsupp.single x (1 : ZMod ℓ))) =
        Finsupp.linearCombination (ZMod ℓ) (M := ZMod ℓ)
          (fun y : NonDegTuple G d ↦ φ (rootOfNonDeg G y)) (Finsupp.single x (1 : ZMod ℓ))
      rw [BasisHom.toLin_single, one_smul]
      change Finsupp.linearCombination (ZMod ℓ) (M := ZMod ℓ)
          (fun y : NonDegTuple G d ↦ φ (rootOfNonDeg G y))
          (Finsupp.single (x.mulLeft g) (1 : ZMod ℓ)) =
        Finsupp.linearCombination (ZMod ℓ) (M := ZMod ℓ)
          (fun y : NonDegTuple G d ↦ φ (rootOfNonDeg G y)) (Finsupp.single x (1 : ZMod ℓ))
      rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul]
      congr 1; apply Subtype.ext; apply Subtype.ext; funext i
      change (g * x.1 0)⁻¹ * (g * x.1 i) = (x.1 0)⁻¹ * x.1 i; group⟩
  left_inv f := by
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
      Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
    change Finsupp.linearCombination (ZMod ℓ) _ (Finsupp.single x 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
    conv_rhs => rw [← mulLeft_rootOfNonDeg G x]
    exact (wreathCG_eval_mulLeft G ℓ f (x.1 0) (rootOfNonDeg G x).1).symm
  right_inv φ := funext fun r ↦ by
    change Finsupp.linearCombination (ZMod ℓ) _ (Finsupp.single r.1 1) = φ r
    rw [Finsupp.linearCombination_single, one_smul]
    congr 1; apply Subtype.ext; apply Subtype.ext; funext i
    change (r.1.1 0)⁻¹ * r.1.1 i = r.1.1 i; rw [r.2, inv_one, one_mul]

theorem wreathCGEquivFun_apply (d : ℕ) (f : WreathCG G ℓ d) (r : RootedNonDeg G d) :
    wreathCGEquivFun G ℓ d f r = f.hom (Finsupp.single r.1 (1 : ZMod ℓ)) := by rfl

instance instFiniteRootedNonDeg [Finite G] (d : ℕ) : Finite (RootedNonDeg G d) :=
  Subtype.finite

/-- `WreathCG G ℓ d` is finite-dimensional over `ZMod ℓ` when `G` is finite. -/
instance instFiniteDimensionalWreathCG [Finite G] (d : ℕ) :
    FiniteDimensional (ZMod ℓ) (WreathCG G ℓ d) :=
  (wreathCGEquivFun G ℓ d).symm.finiteDimensional

/-- Cochain differential `δ_G : WreathCG G ℓ d →ₗ WreathCG G ℓ (d + 1)`. -/
def wreathDG (d : ℕ) : WreathCG G ℓ d →ₗ[ZMod ℓ] WreathCG G ℓ (d + 1) :=
  (((normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ)
    (Rep.trivial (ZMod ℓ) G (ZMod ℓ))).d d (d + 1)).hom

/-- Cochain differential `δ_B : WreathCB G ℓ m →ₗ WreathCB G ℓ (m + 1)`. -/
def wreathDB (m : ℕ) : WreathCB G ℓ m →ₗ[ZMod ℓ] WreathCB G ℓ (m + 1) :=
  (((normBarPowResolution (ZMod ℓ) G ℓ).complex.linearYonedaObj (ZMod ℓ)
    (Rep.trivial (ZMod ℓ) (ZMod ℓ → G) (ZMod ℓ))).d m (m + 1)).hom

/-- Cochain differential `δ_W : WreathCW G ℓ n →ₗ WreathCW G ℓ (n + 1)`. -/
def wreathDW (n : ℕ) : WreathCW G ℓ n →ₗ[ZMod ℓ] WreathCW G ℓ (n + 1) :=
  (((wreathResolution (ZMod ℓ) G ℓ).complex.linearYonedaObj (ZMod ℓ)
    (Rep.trivial (ZMod ℓ) (CyclicWreath G ℓ) (ZMod ℓ))).d n (n + 1)).hom

theorem wreathDG_eq_d (d : ℕ) (f : WreathCG G ℓ d) :
    wreathDG G ℓ d f =
      (((normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ)
        (Rep.trivial (ZMod ℓ) G (ZMod ℓ))).d d (d + 1)) f := by
  rfl

theorem wreathDG_eq_comp (d : ℕ) (f : WreathCG G ℓ d) :
    wreathDG G ℓ d f = (normBarResolution (ZMod ℓ) G).complex.d (d + 1) d ≫ f := by
  rfl

theorem wreathDB_eq_d (m : ℕ) (f : WreathCB G ℓ m) :
    wreathDB G ℓ m f =
      (((normBarPowResolution (ZMod ℓ) G ℓ).complex.linearYonedaObj (ZMod ℓ)
        (Rep.trivial (ZMod ℓ) (ZMod ℓ → G) (ZMod ℓ))).d m (m + 1)) f := by
  rfl

theorem wreathDW_eq_d (n : ℕ) (f : WreathCW G ℓ n) :
    wreathDW G ℓ n f =
      (((wreathResolution (ZMod ℓ) G ℓ).complex.linearYonedaObj (ZMod ℓ)
        (Rep.trivial (ZMod ℓ) (CyclicWreath G ℓ) (ZMod ℓ))).d n (n + 1)) f := by
  rfl

theorem wreathDG_apply_single (d : ℕ) (f : WreathCG G ℓ d) (x : NonDegTuple G (d + 1)) :
    (wreathDG G ℓ d f).hom (Finsupp.single x (1 : ZMod ℓ)) =
      f.hom ((NormBar (ZMod ℓ) G).diff d x) := by
  change f.hom (((normBarResolution (ZMod ℓ) G).complex.d (d + 1) d).hom
    (Finsupp.single x (1 : ZMod ℓ))) = _
  rw [normBarResolution_d]
  change f.hom ((NormBar (ZMod ℓ) G).diffLin d (Finsupp.single x 1)) = _
  rw [BasisComplex.diffLin_single, one_smul]

theorem wreathDB_apply_single (m : ℕ) (f : WreathCB G ℓ m)
    (x : PowCell (NonDegTuple G) ℓ (m + 1)) :
    (wreathDB G ℓ m f).hom (Finsupp.single x (1 : ZMod ℓ)) =
      f.hom (((NormBar (ZMod ℓ) G).pow ℓ).diff m x) := by
  change f.hom (((normBarPowResolution (ZMod ℓ) G ℓ).complex.d (m + 1) m).hom
    (Finsupp.single x (1 : ZMod ℓ))) = _
  rw [normBarPowResolution_d]
  change f.hom (((NormBar (ZMod ℓ) G).pow ℓ).diffLin m (Finsupp.single x 1)) = _
  rw [BasisComplex.diffLin_single, one_smul]

theorem wreathDW_apply_single (n : ℕ) (f : WreathCW G ℓ n)
    (b : CyclicTensorB ((NormBar (ZMod ℓ) G).pow ℓ) ℓ (n + 1)) :
    (wreathDW G ℓ n f).hom (Finsupp.single b (1 : ZMod ℓ)) =
      f.hom ((CyclicTensorBasis ((NormBar (ZMod ℓ) G).pow ℓ) ℓ).diff n b) := by
  change f.hom (((wreathResolution (ZMod ℓ) G ℓ).complex.d (n + 1) n).hom
    (Finsupp.single b (1 : ZMod ℓ))) = _
  rw [wreathResolution_d]
  change f.hom ((CyclicTensorBasis ((NormBar (ZMod ℓ) G).pow ℓ) ℓ).diffLin n
    (Finsupp.single b 1)) = _
  rw [BasisComplex.diffLin_single, one_smul]

theorem wreathDG_comp_wreathDG (d : ℕ) (f : WreathCG G ℓ d) :
    wreathDG G ℓ (d + 1) (wreathDG G ℓ d f) = 0 :=
  congrArg (fun φ ↦ φ f)
    (((normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ)
      (Rep.trivial (ZMod ℓ) G (ZMod ℓ))).d_comp_d d (d + 1) (d + 2))

/-- Left `C_ℓ`-action on `WreathCB G ℓ m` by precomposition with
`powShiftLin ℓ (cyclicShiftPerm q⁻¹)`. -/
def wreathActC {m : ℕ} (q : CyclicGrp ℓ) : WreathCB G ℓ m →ₗ[ZMod ℓ] WreathCB G ℓ m where
  toFun f := Rep.ofHom
    ⟨f.hom.toLinearMap.comp ((NormBar (ZMod ℓ) G).powShiftLin ℓ (cyclicShiftPerm q⁻¹) m),
      fun b ↦ by
        refine Finsupp.lhom_ext' fun (x : PowCell (NonDegTuple G) ℓ m) ↦ LinearMap.ext_ring ?_
        change f.hom ((NormBar (ZMod ℓ) G).powShiftLin ℓ (cyclicShiftPerm q⁻¹) m
          (powMulBaseLin (ZMod ℓ) G ℓ b m (Finsupp.single x (1 : ZMod ℓ)))) =
          f.hom ((NormBar (ZMod ℓ) G).powShiftLin ℓ (cyclicShiftPerm q⁻¹) m
            (Finsupp.single x (1 : ZMod ℓ)))
        rw [powMulBaseLin_single, BasisComplex.powShiftLin_single, BasisComplex.powShiftLin_single,
          one_smul, one_smul, PowCell.mulBase_deg, PowCell.shift_mulBase]
        let fLin : (PowCell (NonDegTuple G) ℓ m →₀ ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ := f.hom.toLinearMap
        change fLin (koszulSign (cyclicShiftPerm q⁻¹) x.deg •
            Finsupp.single ((x.shift (cyclicShiftPerm q⁻¹)).mulBase
              (fun i ↦ b ((cyclicShiftPerm q⁻¹)⁻¹ i))) (1 : ZMod ℓ)) =
          fLin (koszulSign (cyclicShiftPerm q⁻¹) x.deg •
            Finsupp.single (x.shift (cyclicShiftPerm q⁻¹)) (1 : ZMod ℓ))
        rw [map_zsmul, map_zsmul]
        congr 1
        exact wreathCB_eval_mulBase G ℓ f (fun i ↦ b ((cyclicShiftPerm q⁻¹)⁻¹ i)) _⟩
  map_add' _ _ := Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    Finsupp.lhom_ext' fun _ ↦ LinearMap.ext_ring rfl
  map_smul' _ _ := Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    Finsupp.lhom_ext' fun _ ↦ LinearMap.ext_ring rfl

theorem wreathActC_apply_single {m : ℕ} (q : CyclicGrp ℓ) (f : WreathCB G ℓ m)
    (x : PowCell (NonDegTuple G) ℓ m) :
    (wreathActC G ℓ q f).hom (Finsupp.single x (1 : ZMod ℓ)) =
      koszulSign (cyclicShiftPerm q⁻¹) x.deg •
        f.hom (Finsupp.single (x.shift (cyclicShiftPerm q⁻¹)) (1 : ZMod ℓ)) := by
  let fLin : (PowCell (NonDegTuple G) ℓ m →₀ ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ := f.hom.toLinearMap
  change fLin ((NormBar (ZMod ℓ) G).powShiftLin ℓ (cyclicShiftPerm q⁻¹) m
    (Finsupp.single x (1 : ZMod ℓ))) = _
  rw [BasisComplex.powShiftLin_single, one_smul, map_zsmul]
  rfl

theorem wreathActC_one {m : ℕ} (f : WreathCB G ℓ m) : wreathActC G ℓ 1 f = f := by
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    Finsupp.lhom_ext' fun (x : PowCell (NonDegTuple G) ℓ m) ↦ LinearMap.ext_ring ?_
  change (wreathActC G ℓ 1 f).hom (Finsupp.single x (1 : ZMod ℓ)) =
    f.hom (Finsupp.single x (1 : ZMod ℓ))
  rw [wreathActC_apply_single, inv_one, cyclicShiftPerm_one, koszulSign_one, one_zsmul,
    PowCell.shift_one]

theorem wreathActC_mul {m : ℕ} (q₁ q₂ : CyclicGrp ℓ) (f : WreathCB G ℓ m) :
    wreathActC G ℓ (q₁ * q₂) f = wreathActC G ℓ q₁ (wreathActC G ℓ q₂ f) := by
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    Finsupp.lhom_ext' fun (x : PowCell (NonDegTuple G) ℓ m) ↦ LinearMap.ext_ring ?_
  change f.hom ((NormBar (ZMod ℓ) G).powShiftLin ℓ (cyclicShiftPerm (q₁ * q₂)⁻¹) m
      (Finsupp.single x 1)) =
    f.hom ((NormBar (ZMod ℓ) G).powShiftLin ℓ (cyclicShiftPerm q₂⁻¹) m
      ((NormBar (ZMod ℓ) G).powShiftLin ℓ (cyclicShiftPerm q₁⁻¹) m (Finsupp.single x 1)))
  rw [← BasisComplex.powShiftLin_mul, ← cyclicShiftPerm_mul, mul_inv_rev]

theorem wreathActC_comm_dB {m : ℕ} (q : CyclicGrp ℓ) (f : WreathCB G ℓ m) :
    wreathDB G ℓ m (wreathActC G ℓ q f) = wreathActC G ℓ q (wreathDB G ℓ m f) := by
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    Finsupp.lhom_ext' fun (x : PowCell (NonDegTuple G) ℓ (m + 1)) ↦ LinearMap.ext_ring ?_
  change (wreathDB G ℓ m (wreathActC G ℓ q f)).hom (Finsupp.single x (1 : ZMod ℓ)) =
    (wreathActC G ℓ q (wreathDB G ℓ m f)).hom (Finsupp.single x (1 : ZMod ℓ))
  rw [wreathDB_apply_single, wreathActC_apply_single, wreathDB_apply_single]
  let fLin : (PowCell (NonDegTuple G) ℓ m →₀ ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ := f.hom.toLinearMap
  change fLin ((NormBar (ZMod ℓ) G).powShiftLin ℓ (cyclicShiftPerm q⁻¹) m
      (((NormBar (ZMod ℓ) G).pow ℓ).diff m x)) =
    koszulSign (cyclicShiftPerm q⁻¹) x.deg •
      fLin (((NormBar (ZMod ℓ) G).pow ℓ).diff m (x.shift (cyclicShiftPerm q⁻¹)))
  have hd1 : ((NormBar (ZMod ℓ) G).pow ℓ).diff m x =
      ((NormBar (ZMod ℓ) G).pow ℓ).diffLin m (Finsupp.single x (1 : ZMod ℓ)) := by
    rw [BasisComplex.diffLin_single, one_smul]
  have hd2 : ((NormBar (ZMod ℓ) G).pow ℓ).diff m (x.shift (cyclicShiftPerm q⁻¹)) =
      ((NormBar (ZMod ℓ) G).pow ℓ).diffLin m
        (Finsupp.single (x.shift (cyclicShiftPerm q⁻¹)) (1 : ZMod ℓ)) := by
    rw [BasisComplex.diffLin_single, one_smul]
  rw [hd1, hd2, ← BasisComplex.powShiftLin_comm, BasisComplex.powShiftLin_single, one_smul,
    map_zsmul, map_zsmul]

/-- Horizontal `C_ℓ`-cochain differential on `WreathCB G ℓ m` at cyclic degree `s ≥ 1`:
`actC g - id` when `Even (s - 1)` (`Odd s`), and norm `∑_{j < ℓ} actC (g^j)` when `Even s`. -/
def wreathCycOp (s : ℕ) {m : ℕ} : WreathCB G ℓ m →ₗ[ZMod ℓ] WreathCB G ℓ m :=
  if Even (s - 1) then
    wreathActC G ℓ (cyclicGrpGen ℓ) - LinearMap.id
  else
    ∑ j ∈ Finset.range ℓ, wreathActC G ℓ (cyclicGrpGen ℓ ^ j)

theorem wreathCycOp_def (s : ℕ) {m : ℕ} :
    wreathCycOp G ℓ s (m := m) =
      if Even (s - 1) then
        wreathActC G ℓ (cyclicGrpGen ℓ) - LinearMap.id
      else
        ∑ j ∈ Finset.range ℓ, wreathActC G ℓ (cyclicGrpGen ℓ ^ j) := by rfl

theorem wreathCycOp_comm_dB (s m : ℕ) (f : WreathCB G ℓ m) :
    wreathDB G ℓ m (wreathCycOp G ℓ s f) = wreathCycOp G ℓ s (wreathDB G ℓ m f) := by
  unfold wreathCycOp
  split_ifs
  · simp [wreathActC_comm_dB]
  · simp only [LinearMap.coe_sum, Finset.sum_apply, map_sum, wreathActC_comm_dB]

private def wreathSliceToFun (n : ℕ) (F : WreathCW G ℓ n) (s : Fin (n + 1)) :
    WreathCB G ℓ (n - s.val) :=
  Rep.ofHom
    ⟨Finsupp.linearCombination (ZMod ℓ) fun x ↦ F.hom (Finsupp.single ⟨s, (1, x)⟩ (1 : ZMod ℓ)),
      fun b ↦ by
        refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
        change Finsupp.linearCombination (ZMod ℓ) _
            (powMulBaseLin (ZMod ℓ) G ℓ b _ (Finsupp.single x 1)) =
          Finsupp.linearCombination (ZMod ℓ) _ (Finsupp.single x 1)
        rw [powMulBaseLin_single, Finsupp.linearCombination_single,
          Finsupp.linearCombination_single, one_smul, one_smul]
        have hc := Rep.hom_comm_apply F (⟨b, 1⟩ : CyclicWreath G ℓ)
          (Finsupp.single ⟨s, (1, x)⟩ (1 : ZMod ℓ))
        have ha : ((wreathResolution (ZMod ℓ) G ℓ).complex.X n).ρ (⟨b, 1⟩ : CyclicWreath G ℓ)
            (Finsupp.single ⟨s, (1, x)⟩ (1 : ZMod ℓ)) =
            Finsupp.single ⟨s, (1, x.mulBase b)⟩ (1 : ZMod ℓ) := by
          change wreathRep (ZMod ℓ) G ℓ n ⟨b, 1⟩
              (Finsupp.single (⟨s, (1, x)⟩ : CyclicTensorB ((NormBar (ZMod ℓ) G).pow ℓ) ℓ n)
                (1 : ZMod ℓ)) = _
          rw [wreathRep_single, one_mul, cyclicShiftPerm_one, koszulSign_one, one_zsmul,
            PowCell.shift_one, one_smul]
        rw [ha] at hc; exact hc⟩

/-- Slice equivalence `WreathCW G ℓ n ≃ₗ[ZMod ℓ] ∀ s : Fin (n + 1), WreathCB G ℓ (n - s.val)`. -/
def wreathSliceEquiv (n : ℕ) :
    WreathCW G ℓ n ≃ₗ[ZMod ℓ] (∀ s : Fin (n + 1), WreathCB G ℓ (n - s.val)) where
  toFun F s := wreathSliceToFun G ℓ n F s
  map_add' F₁ F₂ := funext fun s ↦ Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring (by
      change (Finsupp.linearCombination (ZMod ℓ) (M := ZMod ℓ)
          fun y ↦ (F₁ + F₂).hom (Finsupp.single ⟨s, (1, y)⟩ (1 : ZMod ℓ))) (Finsupp.single x 1) =
        (Finsupp.linearCombination (ZMod ℓ) (M := ZMod ℓ)
          fun y ↦ F₁.hom (Finsupp.single ⟨s, (1, y)⟩ (1 : ZMod ℓ))) (Finsupp.single x 1) +
        (Finsupp.linearCombination (ZMod ℓ) (M := ZMod ℓ)
          fun y ↦ F₂.hom (Finsupp.single ⟨s, (1, y)⟩ (1 : ZMod ℓ))) (Finsupp.single x 1)
      simp only [Finsupp.linearCombination_single, one_smul]; rfl)
  map_smul' r F := funext fun s ↦ Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring (by
      change (Finsupp.linearCombination (ZMod ℓ) (M := ZMod ℓ)
          fun y ↦ (r • F).hom (Finsupp.single ⟨s, (1, y)⟩ (1 : ZMod ℓ))) (Finsupp.single x 1) =
        r • (Finsupp.linearCombination (ZMod ℓ) (M := ZMod ℓ)
          fun y ↦ F.hom (Finsupp.single ⟨s, (1, y)⟩ (1 : ZMod ℓ))) (Finsupp.single x 1)
      simp only [Finsupp.linearCombination_single, one_smul]; rfl)
  invFun f := Rep.ofHom
    ⟨Finsupp.linearCombination (ZMod ℓ) fun b ↦ (wreathActC G ℓ b.2.1 (f b.1)).hom
        (Finsupp.single b.2.2 (1 : ZMod ℓ)),
      fun w ↦ by
        refine Finsupp.lhom_ext' fun (b : CyclicTensorB ((NormBar (ZMod ℓ) G).pow ℓ) ℓ n) ↦
          LinearMap.ext_ring ?_
        rcases b with ⟨s, q', x⟩
        change Finsupp.linearCombination (ZMod ℓ) _
            (wreathRep (ZMod ℓ) G ℓ n w
              (Finsupp.single (⟨s, (q', x)⟩ : CyclicTensorB ((NormBar (ZMod ℓ) G).pow ℓ) ℓ n)
                (1 : ZMod ℓ))) =
          Finsupp.linearCombination (ZMod ℓ) _
            (Finsupp.single (⟨s, (q', x)⟩ : CyclicTensorB ((NormBar (ZMod ℓ) G).pow ℓ) ℓ n)
              (1 : ZMod ℓ))
        rw [wreathRep_single, one_smul, map_zsmul, Finsupp.linearCombination_single,
          Finsupp.linearCombination_single, one_smul, one_smul]
        dsimp only
        rw [wreathActC_apply_single, wreathActC_apply_single, PowCell.mulBase_deg,
          PowCell.shift_mulBase, wreathCB_eval_mulBase G ℓ (f s) _ _]
        rw [← PowCell.shift_mul, ← cyclicShiftPerm_mul, mul_inv_rev, mul_assoc,
          inv_mul_cancel, mul_one, ← mul_zsmul]
        have hdeg : (x.shift (cyclicShiftPerm w.right)).deg =
            x.deg ∘ (cyclicShiftPerm w.right).symm := rfl
        rw [hdeg, mul_comm (koszulSign (cyclicShiftPerm w.right) x.deg),
          ← koszulSign_mul, ← cyclicShiftPerm_mul, mul_assoc,
          inv_mul_cancel, mul_one]⟩
  left_inv F := by
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
      Finsupp.lhom_ext' fun (b : CyclicTensorB ((NormBar (ZMod ℓ) G).pow ℓ) ℓ n) ↦
        LinearMap.ext_ring ?_
    rcases b with ⟨s, q', x⟩
    change Finsupp.linearCombination (ZMod ℓ) _
        (Finsupp.single (⟨s, (q', x)⟩ : CyclicTensorB ((NormBar (ZMod ℓ) G).pow ℓ) ℓ n)
          (1 : ZMod ℓ)) = _
    rw [Finsupp.linearCombination_single, one_smul]
    dsimp only
    let FLin : (CyclicTensorB ((NormBar (ZMod ℓ) G).pow ℓ) ℓ n →₀ ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ :=
      F.hom.toLinearMap
    change (wreathActC G ℓ q' (wreathSliceToFun G ℓ n F s)).hom
      (Finsupp.single (x : PowCell (NonDegTuple G) ℓ (n - s.val)) (1 : ZMod ℓ)) = _
    rw [wreathActC_apply_single]
    change koszulSign (cyclicShiftPerm q'⁻¹) x.deg •
        (Finsupp.linearCombination (ZMod ℓ) (M := ZMod ℓ) _)
          (Finsupp.single (x.shift (cyclicShiftPerm q'⁻¹)) 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
    have hc := Rep.hom_comm_apply F (⟨1, q'⟩ : CyclicWreath G ℓ)
      (Finsupp.single ⟨s, (1, x.shift (cyclicShiftPerm q'⁻¹))⟩ (1 : ZMod ℓ))
    have ha : ((wreathResolution (ZMod ℓ) G ℓ).complex.X n).ρ (⟨1, q'⟩ : CyclicWreath G ℓ)
        (Finsupp.single ⟨s, (1, x.shift (cyclicShiftPerm q'⁻¹))⟩ (1 : ZMod ℓ)) =
        koszulSign (cyclicShiftPerm q') (x.shift (cyclicShiftPerm q'⁻¹)).deg •
          Finsupp.single ⟨s, (q', x)⟩ (1 : ZMod ℓ) := by
      change wreathRep (ZMod ℓ) G ℓ n ⟨1, q'⟩ _ = _
      rw [wreathRep_single, mul_one, ← PowCell.shift_mul, ← cyclicShiftPerm_mul,
        mul_inv_cancel, cyclicShiftPerm_one, PowCell.shift_one, PowCell.mulBase_one, one_smul]
    change FLin (((wreathResolution (ZMod ℓ) G ℓ).complex.X n).ρ (⟨1, q'⟩ : CyclicWreath G ℓ)
        (Finsupp.single ⟨s, (1, x.shift (cyclicShiftPerm q'⁻¹))⟩ (1 : ZMod ℓ))) =
      FLin (Finsupp.single ⟨s, (1, x.shift (cyclicShiftPerm q'⁻¹))⟩ (1 : ZMod ℓ)) at hc
    rw [ha, map_zsmul] at hc
    change koszulSign (cyclicShiftPerm q'⁻¹) x.deg •
        FLin (Finsupp.single ⟨s, (1, x.shift (cyclicShiftPerm q'⁻¹))⟩ (1 : ZMod ℓ)) =
      FLin (Finsupp.single ⟨s, (q', x)⟩ (1 : ZMod ℓ))
    rw [← hc, ← mul_zsmul]
    have hdeg : (x.shift (cyclicShiftPerm q'⁻¹)).deg =
        x.deg ∘ (cyclicShiftPerm q'⁻¹).symm := rfl
    rw [hdeg, mul_comm (koszulSign (cyclicShiftPerm q'⁻¹) x.deg),
      ← koszulSign_mul, ← cyclicShiftPerm_mul, mul_inv_cancel, cyclicShiftPerm_one,
      koszulSign_one, one_zsmul]
  right_inv f := funext fun s ↦ Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    Finsupp.lhom_ext' fun (x : PowCell (NonDegTuple G) ℓ (n - s.val)) ↦ LinearMap.ext_ring (by
      change (Finsupp.linearCombination (ZMod ℓ) _) (Finsupp.single x (1 : ZMod ℓ)) = _
      rw [Finsupp.linearCombination_single, one_smul]
      change (Finsupp.linearCombination (ZMod ℓ) _)
          (Finsupp.single (⟨s, (1, x)⟩ : CyclicTensorB ((NormBar (ZMod ℓ) G).pow ℓ) ℓ n)
            (1 : ZMod ℓ)) = _
      rw [Finsupp.linearCombination_single, one_smul, wreathActC_one]; rfl)

theorem wreathSliceEquiv_apply_single (n : ℕ) (F : WreathCW G ℓ n) (s : Fin (n + 1))
    (x : PowCell (NonDegTuple G) ℓ (n - s.val)) :
    (wreathSliceEquiv G ℓ n F s).hom (Finsupp.single x (1 : ZMod ℓ)) =
      F.hom (Finsupp.single ⟨s, (1, x)⟩ (1 : ZMod ℓ)) := by
  change (Finsupp.linearCombination (ZMod ℓ) _) (Finsupp.single x 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

theorem wreathSliceEquiv_symm_apply_single (n : ℕ)
    (f : ∀ s : Fin (n + 1), WreathCB G ℓ (n - s.val))
    (b : CyclicTensorB ((NormBar (ZMod ℓ) G).pow ℓ) ℓ n) :
    ((wreathSliceEquiv G ℓ n).symm f).hom (Finsupp.single b (1 : ZMod ℓ)) =
      (wreathActC G ℓ b.2.1 (f b.1)).hom (Finsupp.single b.2.2 (1 : ZMod ℓ)) := by
  change (Finsupp.linearCombination (ZMod ℓ) _) (Finsupp.single b 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- Transport helper on `WreathCB G ℓ` along a degree equality `h : m₁ = m₂`. -/
def castWreathCB {m₁ m₂ : ℕ} (h : m₁ = m₂) : WreathCB G ℓ m₁ ≃ₗ[ZMod ℓ] WreathCB G ℓ m₂ :=
  h ▸ LinearEquiv.refl (ZMod ℓ) (WreathCB G ℓ m₁)

theorem castWreathCB_apply_single {m₁ m₂ : ℕ} (h : m₁ = m₂) (f : WreathCB G ℓ m₁)
    (x : PowCell (NonDegTuple G) ℓ m₂) :
    (castWreathCB G ℓ h f).hom (Finsupp.single x (1 : ZMod ℓ)) =
      f.hom (Finsupp.single (h.symm ▸ x) (1 : ZMod ℓ)) := by
  subst h; rfl

@[simp]
theorem castWreathCB_rfl {m : ℕ} (f : WreathCB G ℓ m) : castWreathCB G ℓ rfl f = f := by rfl

theorem castWreathCB_actC {m₁ m₂ : ℕ} (h : m₁ = m₂) (q : CyclicGrp ℓ) (f : WreathCB G ℓ m₁) :
    castWreathCB G ℓ h (wreathActC G ℓ q f) = wreathActC G ℓ q (castWreathCB G ℓ h f) := by
  subst h; rfl

theorem castWreathCB_cycOp {m₁ m₂ : ℕ} (h : m₁ = m₂) (s : ℕ) (f : WreathCB G ℓ m₁) :
    castWreathCB G ℓ h (wreathCycOp G ℓ s f) = wreathCycOp G ℓ s (castWreathCB G ℓ h f) := by
  subst h; rfl

theorem castWreathCB_dB {m₁ m₂ : ℕ} (h : m₁ = m₂) (f : WreathCB G ℓ m₁) :
    castWreathCB G ℓ (congrArg (· + 1) h) (wreathDB G ℓ m₁ f) =
      wreathDB G ℓ m₂ (castWreathCB G ℓ h f) := by
  subst h; rfl

private lemma rep_hom_add {H : Type} [Group H] {A B : Rep (ZMod ℓ) H} (f g : A ⟶ B) (v : A) :
    (f + g).hom v = f.hom v + g.hom v := by rfl

private lemma rep_hom_smul {H : Type} [Group H] {A B : Rep (ZMod ℓ) H} (c : ZMod ℓ) (f : A ⟶ B)
    (v : A) : (c • f).hom v = c • f.hom v := by rfl

private lemma rep_hom_sub {H : Type} [Group H] {A B : Rep (ZMod ℓ) H} (f g : A ⟶ B) (v : A) :
    (f - g).hom v = f.hom v - g.hom v := rfl

private lemma rep_hom_lin_sum {H : Type} [Group H] {A B : Rep (ZMod ℓ) H}
    {ι : Type*} (s : Finset ι) (L : ι → ((A ⟶ B) →ₗ[ZMod ℓ] (A ⟶ B))) (f : A ⟶ B) (v : A) :
    ((∑ i ∈ s, L i) f).hom v = ∑ i ∈ s, (L i f).hom v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, LinearMap.add_apply]
    exact congrArg ((L a f).hom v + ·) ih

theorem rep_hom_finset_sum {H : Type} [Group H] {A B : Rep (ZMod ℓ) H}
    {ι : Type*} (s : Finset ι) (f : ι → (A ⟶ B)) (v : A) :
    (∑ i ∈ s, f i).hom v = ∑ i ∈ s, (f i).hom v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (f a).hom v + (∑ i ∈ s, f i).hom v = _
    rw [ih]

/-- Exact bicomplex differential formula under `wreathSliceEquiv`. -/
theorem wreathSliceEquiv_dW (n : ℕ) (F : WreathCW G ℓ n) (s : Fin (n + 2)) :
    wreathSliceEquiv G ℓ (n + 1) (wreathDW G ℓ n F) s =
      (if hs : 0 < s.val then
        castWreathCB G ℓ (by have := s.isLt; omega : n - (s.val - 1) = n + 1 - s.val)
          (wreathCycOp G ℓ s.val (wreathSliceEquiv G ℓ n F ⟨s.val - 1, by have := s.isLt; omega⟩))
      else 0) +
      (if hsn : s.val ≤ n then
        ((-1 : ℤ) ^ s.val) •
          castWreathCB G ℓ (by omega : (n - s.val) + 1 = n + 1 - s.val)
            (wreathDB G ℓ (n - s.val) (wreathSliceEquiv G ℓ n F ⟨s.val, by omega⟩))
      else 0) := by
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    Finsupp.lhom_ext' fun (x : PowCell (NonDegTuple G) ℓ (n + 1 - s.val)) ↦ LinearMap.ext_ring ?_
  change (wreathSliceEquiv G ℓ (n + 1) (wreathDW G ℓ n F) s).hom (Finsupp.single x (1 : ZMod ℓ)) = _
  rw [wreathSliceEquiv_apply_single, wreathDW_apply_single]
  let FLin : (CyclicTensorB ((NormBar (ZMod ℓ) G).pow ℓ) ℓ n →₀ ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ :=
    F.hom.toLinearMap
  change FLin (cyclicTensorHoriz ((NormBar (ZMod ℓ) G).pow ℓ) ℓ n ⟨s, (1, x)⟩ +
      cyclicTensorVert ((NormBar (ZMod ℓ) G).pow ℓ) ℓ n ⟨s, (1, x)⟩) = _
  rw [map_add]
  change _ = (if hs : 0 < s.val then _ else (0 : WreathCB G ℓ (n + 1 - s.val))).hom
      (Finsupp.single x 1) +
    (if hsn : s.val ≤ n then _ else (0 : WreathCB G ℓ (n + 1 - s.val))).hom (Finsupp.single x 1)
  congr 1
  · simp_rw [cyclicTensorHoriz_eq]
    by_cases hs : 0 < s.val
    · rw [dite_eq_left hs, dite_eq_left hs, castWreathCB_apply_single]
      have hF : ∀ (q' : CyclicGrp ℓ) (y : PowCell (NonDegTuple G) ℓ (n - (s.val - 1))),
          FLin (Finsupp.single ⟨⟨s.val - 1, by have := s.isLt; omega⟩, (q', y)⟩ (1 : ZMod ℓ)) =
            (wreathActC G ℓ q' (wreathSliceEquiv G ℓ n F ⟨s.val - 1, by have := s.isLt; omega⟩)).hom
              (Finsupp.single y (1 : ZMod ℓ)) := fun q' y ↦ by
        have h := wreathSliceEquiv_symm_apply_single G ℓ n (wreathSliceEquiv G ℓ n F)
          ⟨⟨s.val - 1, by have := s.isLt; omega⟩, (q', y)⟩
        rwa [LinearEquiv.symm_apply_apply] at h
      set x' : PowCell (NonDegTuple G) ℓ (n - (s.val - 1)) :=
        (by have := s.isLt; omega : n - (s.val - 1) = n + 1 - s.val).symm ▸ x
      unfold wreathCycOp
      by_cases hev : Even (s.val - 1)
      · rw [ite_eq_left hev, ite_eq_left hev, map_sub, mul_one, hF, hF, wreathActC_one,
          LinearMap.sub_apply, LinearMap.id_apply]
        let v : ((normBarPowResolution (ZMod ℓ) G ℓ).complex.X (n - (s.val - 1))) :=
          Finsupp.single x' (1 : ZMod ℓ)
        exact (rep_hom_sub ℓ (wreathActC G ℓ (cyclicGrpGen ℓ)
          (wreathSliceEquiv G ℓ n F ⟨s.val - 1, by have := s.isLt; omega⟩))
          (wreathSliceEquiv G ℓ n F ⟨s.val - 1, by have := s.isLt; omega⟩) v).symm
      · rw [ite_eq_right hev, ite_eq_right hev, map_sum]
        simp_rw [mul_one, hF]
        let v : ((normBarPowResolution (ZMod ℓ) G ℓ).complex.X (n - (s.val - 1))) :=
          Finsupp.single x' (1 : ZMod ℓ)
        exact (rep_hom_lin_sum ℓ (Finset.range ℓ) (fun j ↦ wreathActC G ℓ (cyclicGrpGen ℓ ^ j))
          (wreathSliceEquiv G ℓ n F ⟨s.val - 1, by have := s.isLt; omega⟩) v).symm
    · rw [dite_eq_right hs, dite_eq_right hs, map_zero]; rfl
  · simp_rw [cyclicTensorVert_eq]
    by_cases hsn : s.val ≤ n
    · have ht : 0 < n + 1 - s.val := by omega
      rw [dite_eq_left ht, dite_eq_left hsn, map_zsmul]
      change ((-1 : ℤ) ^ s.val) • _ =
        ((-1 : ℤ) ^ s.val) • (castWreathCB G ℓ _ _).hom (Finsupp.single x 1)
      congr 1
      rw [castWreathCB_apply_single, wreathDB_apply_single]
      have hsub : n + 1 - s.val - 1 = n - s.val := by omega
      let gLin : (PowCell (NonDegTuple G) ℓ (n - s.val) →₀ ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ :=
        (wreathSliceEquiv G ℓ n F ⟨s.val, by omega⟩).hom.toLinearMap
      have hL : ∀ (m : ℕ) (hm : m = n - s.val)
          (z : ((NormBar (ZMod ℓ) G).pow ℓ).B m →₀ ZMod ℓ),
          z.sum (fun y c ↦ FLin (Finsupp.single (⟨⟨s.val, by omega⟩, (1, hm ▸ y)⟩ :
              CyclicTensorB ((NormBar (ZMod ℓ) G).pow ℓ) ℓ n) c)) =
          gLin (hm ▸ z) := by
        rintro _ rfl z
        induction z using Finsupp.induction_linear with
        | zero => simp
        | add u v hu hv =>
          rw [Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by rw [Finsupp.single_add, map_add]),
            hu, hv, map_add]
        | single y c =>
          dsimp only
          rw [Finsupp.sum_single_index (by simp), ← Finsupp.smul_single_one, map_smul]
          conv_rhs => rw [← Finsupp.smul_single_one, map_smul]
          exact congrArg (c • ·) (wreathSliceEquiv_apply_single G ℓ n F ⟨s.val, by omega⟩ y).symm
      rw [map_finsuppSum]
      have hdiff_aux : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (h1 : n + 1 - s.val = m₁ + 1)
          (h2 : n + 1 - s.val = m₂ + 1),
          ((NormBar (ZMod ℓ) G).pow ℓ).diff m₁ (h1 ▸ x) =
            hm.symm ▸ ((NormBar (ZMod ℓ) G).pow ℓ).diff m₂ (h2 ▸ x) := by
        rintro _ _ rfl _ _; rfl
      have hdiff := hdiff_aux (n + 1 - s.val - 1) (n - s.val) hsub (by omega) (by omega)
      rw [hL (n + 1 - s.val - 1) hsub _]
      change gLin (hsub ▸ ((NormBar (ZMod ℓ) G).pow ℓ).diff (n + 1 - s.val - 1) _) = _
      rw [hdiff]
      have hcc : ∀ (a b : ℕ) (h : a = b) (z : ((NormBar (ZMod ℓ) G).pow ℓ).B b →₀ ZMod ℓ),
          (h ▸ (h.symm ▸ z) : ((NormBar (ZMod ℓ) G).pow ℓ).B b →₀ ZMod ℓ) = z := by
        rintro _ _ rfl _; rfl
      rw [hcc _ _ hsub]; rfl
    · have ht : ¬ 0 < n + 1 - s.val := by have := s.isLt; omega
      rw [dite_eq_right ht, dite_eq_right hsn, map_zero]; rfl

/-- Tensor-power cochain `f_0 ⊗ … ⊗ f_{ℓ-1} ∈ WreathCB G ℓ m`. -/
def powCochain {m : ℕ} (deg : ZMod ℓ → ℕ) (_hdeg : ∑ i : ZMod ℓ, deg i = m)
    (f : ∀ i : ZMod ℓ, WreathCG G ℓ (deg i)) : WreathCB G ℓ m :=
  Rep.ofHom
    ⟨Finsupp.linearCombination (ZMod ℓ) fun x : PowCell (NonDegTuple G) ℓ m ↦
        if h : ∀ i : ZMod ℓ, (x.val i).1 = deg i then
          ∏ i : ZMod ℓ, (f i).hom (Finsupp.single ((h i) ▸ (x.val i).2) (1 : ZMod ℓ))
        else 0,
      fun b ↦ by
        refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
        change Finsupp.linearCombination (ZMod ℓ) _ (powMulBaseLin (ZMod ℓ) G ℓ b m
            (Finsupp.single x 1)) =
          Finsupp.linearCombination (ZMod ℓ) _ (Finsupp.single x 1)
        rw [powMulBaseLin_single, Finsupp.linearCombination_single,
          Finsupp.linearCombination_single, one_smul, one_smul]
        by_cases h : ∀ i : ZMod ℓ, (x.val i).1 = deg i
        · have h' : ∀ i : ZMod ℓ, ((x.mulBase b).val i).1 = deg i := h
          rw [dite_eq_left h', dite_eq_left h]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hc : ∀ (d : ℕ) (hd : d = deg i) (y : NonDegTuple G d),
              (f i).hom (Finsupp.single (hd ▸ y.mulLeft (b i)) (1 : ZMod ℓ)) =
              (f i).hom (Finsupp.single (hd ▸ y) (1 : ZMod ℓ)) := by
            rintro _ rfl y; exact wreathCG_eval_mulLeft G ℓ (f i) (b i) y
          exact hc (x.val i).1 (h i) (x.val i).2
        · have h' : ¬ ∀ i : ZMod ℓ, ((x.mulBase b).val i).1 = deg i := h
          rw [dite_eq_right h', dite_eq_right h]⟩

theorem powCochain_apply_single {m : ℕ} (deg : ZMod ℓ → ℕ) (hdeg : ∑ i, deg i = m)
    (f : ∀ i : ZMod ℓ, WreathCG G ℓ (deg i)) (x : PowCell (NonDegTuple G) ℓ m) :
    (powCochain G ℓ deg hdeg f).hom (Finsupp.single x (1 : ZMod ℓ)) =
      if h : ∀ i : ZMod ℓ, (x.val i).1 = deg i then
        ∏ i : ZMod ℓ, (f i).hom (Finsupp.single ((h i) ▸ (x.val i).2) (1 : ZMod ℓ))
      else 0 := by
  change (Finsupp.linearCombination (ZMod ℓ) _) (Finsupp.single x 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

theorem powCochain_eq_zero_of_coord_zero {m : ℕ} (deg : ZMod ℓ → ℕ) (hdeg : ∑ i, deg i = m)
    (f : ∀ i : ZMod ℓ, WreathCG G ℓ (deg i)) (r : ZMod ℓ) (hr : f r = 0) :
    powCochain G ℓ deg hdeg f = 0 := by
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    Finsupp.lhom_ext' fun (x : PowCell (NonDegTuple G) ℓ m) ↦ LinearMap.ext_ring ?_
  change (powCochain G ℓ deg hdeg f).hom (Finsupp.single x (1 : ZMod ℓ)) = 0
  rw [powCochain_apply_single]
  split_ifs with h
  · exact Finset.prod_eq_zero (Finset.mem_univ r) (by rw [hr]; rfl)
  · rfl

theorem powCochain_update_add {m : ℕ} (deg : ZMod ℓ → ℕ) (hdeg : ∑ i, deg i = m)
    (f : ∀ i : ZMod ℓ, WreathCG G ℓ (deg i)) (r : ZMod ℓ) (u v : WreathCG G ℓ (deg r)) :
    powCochain G ℓ deg hdeg (Function.update f r (u + v)) =
      powCochain G ℓ deg hdeg (Function.update f r u) +
        powCochain G ℓ deg hdeg (Function.update f r v) := by
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
  change (powCochain G ℓ deg hdeg _).hom (Finsupp.single x 1) =
    (powCochain G ℓ deg hdeg _).hom (Finsupp.single x 1) +
    (powCochain G ℓ deg hdeg _).hom (Finsupp.single x 1)
  rw [powCochain_apply_single, powCochain_apply_single, powCochain_apply_single]
  split_ifs with h
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ r),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ r),
      Function.update_self, Function.update_self, Function.update_self]
    have hrest : ∀ g : WreathCG G ℓ (deg r),
        ∏ i ∈ Finset.univ.erase r,
          (Function.update f r g i).hom (Finsupp.single ((h i) ▸ (x.val i).2) (1 : ZMod ℓ)) =
        ∏ i ∈ Finset.univ.erase r,
          (f i).hom (Finsupp.single ((h i) ▸ (x.val i).2) (1 : ZMod ℓ)) := fun g ↦
      Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hrest, hrest, hrest, ← add_mul]; rfl
  · simp

theorem powCochain_update_sub {m : ℕ} (deg : ZMod ℓ → ℕ) (hdeg : ∑ i, deg i = m)
    (f : ∀ i : ZMod ℓ, WreathCG G ℓ (deg i)) (r : ZMod ℓ) (u v : WreathCG G ℓ (deg r)) :
    powCochain G ℓ deg hdeg (Function.update f r (u - v)) =
      powCochain G ℓ deg hdeg (Function.update f r u) -
        powCochain G ℓ deg hdeg (Function.update f r v) := by
  have h1 := powCochain_update_add G ℓ deg hdeg f r (u - v) v
  rw [sub_add_cancel] at h1
  exact eq_sub_of_add_eq h1.symm

theorem wreathActC_powCochain {m : ℕ} (q : CyclicGrp ℓ) (deg : ZMod ℓ → ℕ)
    (hdeg : ∑ i, deg i = m) (f : ∀ i : ZMod ℓ, WreathCG G ℓ (deg i)) :
    let σ := cyclicShiftPerm q⁻¹
    wreathActC G ℓ q (powCochain G ℓ deg hdeg f) =
      koszulSign σ (deg ∘ σ) •
        powCochain G ℓ (deg ∘ σ) ((Equiv.sum_comp σ deg).trans hdeg) (fun j ↦ f (σ j)) := by
  intro σ
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    Finsupp.lhom_ext' fun (x : PowCell (NonDegTuple G) ℓ m) ↦ LinearMap.ext_ring ?_
  change (wreathActC G ℓ q (powCochain G ℓ deg hdeg f)).hom (Finsupp.single x (1 : ZMod ℓ)) = _
  rw [wreathActC_apply_single, powCochain_apply_single]
  change koszulSign σ x.deg • _ = koszulSign σ (deg ∘ σ) •
    (powCochain G ℓ (deg ∘ σ) _ _).hom (Finsupp.single x 1)
  rw [powCochain_apply_single]
  have hiff : (∀ i : ZMod ℓ, ((x.shift σ).val i).1 = deg i) ↔
      (∀ j : ZMod ℓ, (x.val j).1 = (deg ∘ σ) j) := by
    constructor
    · intro h j; simpa [PowCell.shift_val] using h (σ j)
    · intro h i; simpa [PowCell.shift_val] using h (σ.symm i)
  by_cases h : ∀ j : ZMod ℓ, (x.val j).1 = (deg ∘ σ) j
  · rw [dite_eq_left (hiff.mpr h), dite_eq_left h]
    have hxdeg : x.deg = deg ∘ σ := funext h
    rw [hxdeg]; congr 1
    exact (Equiv.prod_comp σ fun i ↦
      (f i).hom (Finsupp.single (((hiff.mpr h) i) ▸ ((x.shift σ).val i).2) (1 : ZMod ℓ))).symm.trans
      (Finset.prod_congr rfl fun j _ ↦ by
        have hshift : ∀ (k : ZMod ℓ) (_hk : k = j) (ha1 : (x.val k).1 = deg (σ j))
            (ha2 : (x.val j).1 = deg (σ j)),
            (f (σ j)).hom (Finsupp.single (ha1 ▸ (x.val k).2) (1 : ZMod ℓ)) =
            (f (σ j)).hom (Finsupp.single (ha2 ▸ (x.val j).2) (1 : ZMod ℓ)) := by
          rintro _ rfl _ _; rfl
        exact hshift (σ.symm (σ j)) (σ.symm_apply_apply j) ((hiff.mpr h) (σ j)) (h j))
  · rw [dite_eq_right (mt hiff.mp h), dite_eq_right h, smul_zero, smul_zero]

/-- **Koszul Leibniz Rule for `wreathDB` on `powCochain`**. -/
theorem wreathDB_powCochain {m : ℕ} (deg : ZMod ℓ → ℕ) (hdeg : ∑ i, deg i = m)
    (f : ∀ i : ZMod ℓ, WreathCG G ℓ (deg i)) :
    wreathDB G ℓ m (powCochain G ℓ deg hdeg f) =
      ∑ r : ZMod ℓ,
        ((-1 : ℤ) ^ prefixDegSum deg r) •
          powCochain G ℓ (Function.update deg r (deg r + 1))
            (sum_update_nat_add_one deg hdeg r)
            (fun i ↦ if hi : i = r then
                (by rw [hi, Function.update_self] :
                  Function.update deg r (deg r + 1) i = deg r + 1).symm ▸ wreathDG G ℓ (deg r) (f r)
              else
                (by rw [Function.update_of_ne hi] :
                  Function.update deg r (deg r + 1) i = deg i).symm ▸ f i) := by
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    Finsupp.lhom_ext' fun (x : PowCell (NonDegTuple G) ℓ (m + 1)) ↦ LinearMap.ext_ring ?_
  change (wreathDB G ℓ m (powCochain G ℓ deg hdeg f)).hom (Finsupp.single x (1 : ZMod ℓ)) =
    (∑ r : ZMod ℓ, ((-1 : ℤ) ^ prefixDegSum deg r) •
      powCochain G ℓ (Function.update deg r (deg r + 1)) (sum_update_nat_add_one deg hdeg r)
        (fun i ↦ if hi : i = r then
            (by rw [hi, Function.update_self] :
              Function.update deg r (deg r + 1) i = deg r + 1).symm ▸ wreathDG G ℓ (deg r) (f r)
          else
            (by rw [Function.update_of_ne hi] :
              Function.update deg r (deg r + 1) i = deg i).symm ▸ f i)).hom
      (Finsupp.single x (1 : ZMod ℓ))
  rw [wreathDB_apply_single]
  let vx : ((normBarPowResolution (ZMod ℓ) G ℓ).complex.X (m + 1)) :=
    Finsupp.single x (1 : ZMod ℓ)
  change _ = (∑ r : ZMod ℓ, ((-1 : ℤ) ^ prefixDegSum deg r) •
      powCochain G ℓ (Function.update deg r (deg r + 1)) (sum_update_nat_add_one deg hdeg r)
        (fun i ↦ if hi : i = r then
            (by rw [hi, Function.update_self] :
              Function.update deg r (deg r + 1) i = deg r + 1).symm ▸ wreathDG G ℓ (deg r) (f r)
          else
            (by rw [Function.update_of_ne hi] :
              Function.update deg r (deg r + 1) i = deg i).symm ▸ f i)).hom vx
  rw [rep_hom_finset_sum]
  have hterm_rhs : ∀ r : ZMod ℓ,
      ((((-1 : ℤ) ^ prefixDegSum deg r) •
        powCochain G ℓ (Function.update deg r (deg r + 1)) (sum_update_nat_add_one deg hdeg r)
          (fun i ↦ if hi : i = r then
              (by rw [hi, Function.update_self] :
                Function.update deg r (deg r + 1) i = deg r + 1).symm ▸ wreathDG G ℓ (deg r) (f r)
            else
              (by rw [Function.update_of_ne hi] :
                Function.update deg r (deg r + 1) i = deg i).symm ▸ f i))).hom vx =
      ((-1 : ℤ) ^ prefixDegSum deg r) •
        (powCochain G ℓ (Function.update deg r (deg r + 1)) (sum_update_nat_add_one deg hdeg r)
          (fun i ↦ if hi : i = r then
              (by rw [hi, Function.update_self] :
                Function.update deg r (deg r + 1) i = deg r + 1).symm ▸ wreathDG G ℓ (deg r) (f r)
            else
              (by rw [Function.update_of_ne hi] :
                Function.update deg r (deg r + 1) i = deg i).symm ▸ f i)).hom
          (Finsupp.single x (1 : ZMod ℓ)) := fun _ ↦ rfl
  simp_rw [hterm_rhs]
  let pLin : (PowCell (NonDegTuple G) ℓ m →₀ ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ :=
    (powCochain G ℓ deg hdeg f).hom.toLinearMap
  change pLin ((NormBar (ZMod ℓ) G).powDiff ℓ m x) = _
  simp_rw [BasisComplex.powDiff_eq]
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [powCochain_apply_single]
  have hcond_iff : (∀ i : ZMod ℓ, (x.val i).1 = Function.update deg r (deg r + 1) i) ↔
      ((x.val r).1 = deg r + 1 ∧ ∀ i : ZMod ℓ, i ≠ r → (x.val i).1 = deg i) := by
    constructor
    · intro h
      refine ⟨by simpa using h r, fun i hi ↦ by simpa [Function.update_of_ne hi] using h i⟩
    · rintro ⟨hr, hne⟩ i
      by_cases hi : i = r
      · subst hi; simpa using hr
      · simpa [Function.update_of_ne hi] using hne i hi
  by_cases hxr : ∀ i : ZMod ℓ, (x.val i).1 = Function.update deg r (deg r + 1) i
  · rcases hcond_iff.mp hxr with ⟨hr_eq, hne⟩
    have hr_pos : 0 < (x.val r).1 := by omega
    rw [dite_eq_left hr_pos, dite_eq_left hxr, map_zsmul]
    have hpref : prefixDegSum x.deg r = prefixDegSum deg r := by
      simp_rw [prefixDegSum_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hlt
      · exact hne i (fun heq ↦ by subst heq; exact lt_irrefl _ hlt)
      · rfl
    rw [hpref]; congr 1
    simp_rw [powReplace_eq]
    rw [Finsupp.sum, map_sum]
    have hsum_upd : ∀ y : NonDegTuple G ((x.val r).1 - 1),
        ∑ j : ZMod ℓ, (Function.update x.val r ⟨(x.val r).1 - 1, y⟩ j).1 = m := fun y ↦ by
      convert sum_update_deg_sub_one x r hr_pos using 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j = r <;> simp [hj, PowCell.deg_apply]
    have hterm : ∀ y ∈ ((NormBar (ZMod ℓ) G).diff ((x.val r).1 - 1)
        ((Nat.sub_add_cancel hr_pos).symm ▸ (x.val r).2)).support,
        pLin (Finsupp.single (x.update r ⟨(x.val r).1 - 1, y⟩ (hsum_upd y))
            (((NormBar (ZMod ℓ) G).diff ((x.val r).1 - 1)
              ((Nat.sub_add_cancel hr_pos).symm ▸ (x.val r).2)) y)) =
        ((NormBar (ZMod ℓ) G).diff ((x.val r).1 - 1)
            ((Nat.sub_add_cancel hr_pos).symm ▸ (x.val r).2)) y *
          ((f r).hom (Finsupp.single ((by omega : (x.val r).1 - 1 = deg r) ▸ y) (1 : ZMod ℓ)) *
            ∏ i ∈ Finset.univ.erase r,
              if hi : i = r then 1
              else (f i).hom (Finsupp.single ((hne i hi) ▸ (x.val i).2) (1 : ZMod ℓ))) := by
      intro y _
      rw [← Finsupp.smul_single_one, map_smul, smul_eq_mul]
      change _ * (powCochain G ℓ deg hdeg f).hom (Finsupp.single _ (1 : ZMod ℓ)) = _
      rw [powCochain_apply_single]
      have hupd : ∀ i : ZMod ℓ,
          ((x.update r ⟨(x.val r).1 - 1, y⟩ (hsum_upd y)).val i).1 = deg i := fun i ↦ by
        by_cases hi : i = r
        · subst hi; simp [PowCell.update_val]; omega
        · simp [PowCell.update_val, Function.update_of_ne hi, hne i hi]
      rw [dite_eq_left hupd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
      congr 1; congr 1
      · have hc : ∀ (u : Σ d, NonDegTuple G d) (h1 : u.1 = deg r)
            (_hu : u = ⟨(x.val r).1 - 1, y⟩),
            (f r).hom (Finsupp.single (h1 ▸ u.2) (1 : ZMod ℓ)) =
            (f r).hom (Finsupp.single ((by omega : (x.val r).1 - 1 = deg r) ▸ y) (1 : ZMod ℓ)) := by
          rintro _ h1 rfl; rfl
        exact hc _ (hupd r) (Function.update_self r _ x.val)
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne_i : i ≠ r := Finset.ne_of_mem_erase hi
        rw [dite_eq_right hne_i]
        have hc : ∀ (u : Σ d, NonDegTuple G d) (h1 : u.1 = deg i) (_hu : u = x.val i),
            (f i).hom (Finsupp.single (h1 ▸ u.2) (1 : ZMod ℓ)) =
            (f i).hom (Finsupp.single ((hne i hne_i) ▸ (x.val i).2) (1 : ZMod ℓ)) := by
          rintro _ h1 rfl; rfl
        exact hc _ (hupd i) (Function.update_of_ne hne_i _ x.val)
    rw [Finset.sum_congr rfl hterm]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
    congr 1
    · have hfr : ∀ (d : ℕ) (hd : d = deg r + 1) (hd' : d = (d - 1) + 1) (y : NonDegTuple G d)
          (h1 : d = Function.update deg r (deg r + 1) r)
          (h2 : Function.update deg r (deg r + 1) r = deg r + 1),
          (∑ z ∈ ((NormBar (ZMod ℓ) G).diff (d - 1) (hd' ▸ y)).support,
            ((NormBar (ZMod ℓ) G).diff (d - 1) (hd' ▸ y)) z *
              (f r).hom (Finsupp.single ((by omega : d - 1 = deg r) ▸ z) (1 : ZMod ℓ))) =
          ((h2.symm ▸ wreathDG G ℓ (deg r) (f r) :
            WreathCG G ℓ (Function.update deg r (deg r + 1) r))).hom
            (Finsupp.single (h1 ▸ y) (1 : ZMod ℓ)) := by
        rintro _ rfl hd' y h1 h2
        have hcast_f : ∀ (k : ℕ) (hk : k = deg r + 1) (h1' : deg r + 1 = k),
            ((hk.symm ▸ wreathDG G ℓ (deg r) (f r) : WreathCG G ℓ k)).hom
              (Finsupp.single (h1' ▸ y) (1 : ZMod ℓ)) =
            (wreathDG G ℓ (deg r) (f r)).hom (Finsupp.single y (1 : ZMod ℓ)) := by
          rintro _ rfl _; rfl
        rw [hcast_f _ h2 h1, wreathDG_apply_single]
        have hlin : ∀ (u : NonDegTuple G (deg r) →₀ ZMod ℓ),
            ∑ z ∈ u.support, u z * (f r).hom (Finsupp.single z (1 : ZMod ℓ)) =
              (f r).hom u := fun u ↦ by
          let frLin : (NonDegTuple G (deg r) →₀ ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ :=
            (f r).hom.toLinearMap
          change u.sum (fun z c ↦ c * frLin (Finsupp.single z 1)) = frLin u
          induction u using Finsupp.induction_linear with
          | zero => simp
          | add u₁ u₂ hu₁ hu₂ =>
            rw [Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by ring), hu₁, hu₂, map_add]
          | single z c =>
            rw [Finsupp.sum_single_index (by simp)]
            conv_rhs => rw [← Finsupp.smul_single_one, map_smul, smul_eq_mul]
        exact hlin _
      simp only [↓reduceDIte]
      exact hfr (x.val r).1 hr_eq (Nat.sub_add_cancel hr_pos).symm (x.val r).2 (hxr r)
        (Function.update_self r (deg r + 1) deg)
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne_i : i ≠ r := Finset.ne_of_mem_erase hi
      rw [dite_eq_right hne_i]
      simp only [hne_i, ↓reduceDIte]
      have hcast_i : ∀ (k : ℕ) (hk : k = deg i) (h1 : (x.val i).1 = k),
          ((hk.symm ▸ f i : WreathCG G ℓ k)).hom (Finsupp.single (h1 ▸ (x.val i).2) (1 : ZMod ℓ)) =
          (f i).hom (Finsupp.single ((hne i hne_i) ▸ (x.val i).2) (1 : ZMod ℓ)) := by
        rintro _ rfl _; rfl
      exact (hcast_i _ (Function.update_of_ne hne_i _ deg) (hxr i)).symm
  · rw [dite_eq_right hxr, smul_zero]
    by_cases hr_pos : 0 < (x.val r).1
    · rw [dite_eq_left hr_pos, map_zsmul]
      refine (congrArg _ ?_).trans (smul_zero _)
      simp_rw [powReplace_eq]; rw [Finsupp.sum, map_sum]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      rw [← Finsupp.smul_single_one, map_smul]
      change _ • (powCochain G ℓ deg hdeg f).hom (Finsupp.single _ (1 : ZMod ℓ)) = 0
      rw [powCochain_apply_single]
      split_ifs with hall
      · exfalso
        exact hxr (hcond_iff.mpr ⟨by
          have h := hall r; simp [PowCell.update_val] at h; omega,
          fun i hi ↦ by
            have h := hall i; simpa [PowCell.update_val, Function.update_of_ne hi] using h⟩)
      · exact smul_zero _
    · rw [dite_eq_right hr_pos, map_zero]

end WreathCochainModel

end PaperLib.Algebra.KTheory.QuillenFiniteField
