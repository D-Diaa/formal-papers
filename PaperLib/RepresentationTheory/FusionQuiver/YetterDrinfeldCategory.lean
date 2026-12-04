module

public import PaperLib.Algebra.Coalgebra.LeftComodule
public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.BraidedSpace.Quotient
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.Algebra.Bialgebra.Module.TensorProduct
public import TauCeti.Algebra.HopfAlgebra.InverseAntipode

/-!
# General Hopf Yetter–Drinfeld Modules, Braided Monoidal Category, and Nichols Bridge

Over a commutative semiring or ring $R$ and an $R$-bialgebra or $R$-Hopf algebra $H$, this module
formalizes left-left Yetter–Drinfeld modules ${}^H_H\mathcal{YD}$, their braided monoidal category
(when the antipode of $H$ is bijective), the invertible Yang–Baxter braiding, and the bridge to
Woronowicz braided Nichols algebras, all under standard Lean axioms.

## Main declarations

- `HopfAlgebra.LeftYetterDrinfeldModule`, `HopfAlgebra.LeftYetterDrinfeldHom`,
  `HopfAlgebra.YetterDrinfeldCat`, `HopfAlgebra.YetterDrinfeldCat.instMonoidalCategory`,
  `HopfAlgebra.YetterDrinfeldCat.braidedCategory`.
- `HopfAlgebra.ydBraiding`, `HopfAlgebra.ydBraiding_yangBaxter`, `HopfAlgebra.ydBraidingInv`,
  `HopfAlgebra.ydBraidingEquiv`, `HopfAlgebra.LeftYetterDrinfeldModule.toBraidedVectorSpace`,
  `HopfAlgebra.HopfYDNicholsAlgebra`.
-/

public section

open scoped Coalgebra TensorProduct
open Coalgebra CategoryTheory MonoidalCategory
open _root_.TensorProduct (assoc comm lid rid map lift inductionOn tmul_add add_tmul sum_tmul
  tmul_sum smul_tmul' tmul_smul tensorTensorTensorComm)
open TauCeti.BialgebraModule (Tensor Trivial tmul tensorEquiv trivialEquiv tensorEquiv_tmul
  tensorEquiv_symm_tmul tensorEquiv_tensorMap tensorEquiv_assoc tensorEquiv_smul
  tensorAction_apply tensorPairAction tensorPairAction_tmul assoc_tmul assoc_symm_tmul
  lid_tmul rid_tmul lid_apply rid_apply)

namespace HopfAlgebra

universe u v w w' w''

/-! ### Private Helpers -/
private lemma ext_12 {R A B C M : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] [AddCommMonoid C] [Module R C] [AddCommMonoid M] [Module R M]
    {f g : A ⊗[R] (B ⊗[R] C) →ₗ[R] M}
    (h : ∀ a b c, f (a ⊗ₜ[R] (b ⊗ₜ[R] c)) = g (a ⊗ₜ[R] (b ⊗ₜ[R] c))) : f = g :=
  _root_.TensorProduct.ext' fun a bc ↦ inductionOn bc (fun b c ↦ h a b c)
    (fun _ _ hp hq ↦ by simp only [tmul_add, map_add, hp, hq])
/-- Inverse of an $H$-linear left $H$-colinear equivalence is left $H$-colinear. -/
theorem lcoact_symm_of_equiv {R H V W : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
    [AddCommMonoid V] [Module R V] [Module H V] [IsScalarTower R H V] [LeftComodule R H V]
    [AddCommMonoid W] [Module R W] [Module H W] [IsScalarTower R H W] [LeftComodule R H W]
    (e : V ≃ₗ[H] W)
    (he : (e.toLinearMap.restrictScalars R).lTensor H ∘ₗ
        LeftComodule.lcoact (R := R) (C := H) (M := V) =
      LeftComodule.lcoact (R := R) (C := H) (M := W) ∘ₗ e.toLinearMap.restrictScalars R) :
    (e.symm.toLinearMap.restrictScalars R).lTensor H ∘ₗ
        LeftComodule.lcoact (R := R) (C := H) (M := W) =
      LeftComodule.lcoact (R := R) (C := H) (M := V) ∘ₗ e.symm.toLinearMap.restrictScalars R :=
  LinearMap.ext fun w ↦ by
    have h0 := LinearMap.congr_fun he (e.symm w)
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] at h0
    have h := congrArg ((e.symm.toLinearMap.restrictScalars R).lTensor H) h0
    have hc : (e.symm.toLinearMap.restrictScalars R).lTensor H ∘ₗ
        (e.toLinearMap.restrictScalars R).lTensor H = LinearMap.id :=
      _root_.TensorProduct.ext' fun a v ↦ by simp
    have h1 := LinearMap.congr_fun hc (LeftComodule.lcoact (R := R) (C := H) (e.symm w))
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    exact h.symm.trans h1

/-! ### 1. Left-Left Yetter–Drinfeld Modules, Tensor Products, and Morphisms -/

section YDActionMaps

variable (R : Type u) (H : Type v) (V : Type w) [CommSemiring R] [Semiring H] [Algebra R H]
  [AddCommMonoid V] [Module R V] [Module H V] [IsScalarTower R H V]
/-- Scalar-tower commutativity $h \cdot (r \cdot v) = r \cdot (h \cdot v)$ for $H$-modules. -/
theorem yd_smul_comm (r : R) (h : H) (v : V) : h • (r • v) = r • (h • v) := by
  have h1 : ∀ x : V, r • x = algebraMap R H r • x := fun x ↦ by
    rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
  rw [h1 v, ← mul_smul, ← Algebra.commutes, mul_smul, ← h1 (h • v)]
/-- The $R$-linear action map $v \mapsto h \cdot v$ of an $H$-module $V$. -/
def ydActLinearMap (h : H) : V →ₗ[R] V where
  toFun v := h • v; map_add' := smul_add h; map_smul' r v := yd_smul_comm R H V r h v
@[simp, grind =] theorem ydActLinearMap_apply (h : H) (v : V) :
    ydActLinearMap R H V h v = h • v := (rfl)
/-- The $R$-linear orbit map $h \mapsto h \cdot v$ for fixed $v \in V$. -/
def ydActRightMap (v : V) : H →ₗ[R] V where
  toFun h := h • v; map_add' h₁ h₂ := add_smul h₁ h₂ v; map_smul' r h := smul_assoc r h v
@[simp, grind =] theorem ydActRightMap_apply (v : V) (h : H) :
    ydActRightMap R H V v h = h • v := (rfl)
/-- The $R$-linearized action map $H \otimes_R V \to_R V$, $h \otimes v \mapsto h \cdot v$. -/
noncomputable def ydActMap : H ⊗[R] V →ₗ[R] V :=
  lift <| LinearMap.mk₂ R (fun h v ↦ h • v) (fun _ _ _ ↦ add_smul _ _ _)
    (fun _ _ _ ↦ smul_assoc _ _ _) (fun _ _ _ ↦ smul_add _ _ _)
    (fun r h v ↦ yd_smul_comm R H V r h v)
@[simp, grind =] theorem ydActMap_tmul (h : H) (v : V) :
    ydActMap R H V (h ⊗ₜ[R] v) = h • v := (rfl)

end YDActionMaps

section YDCompatDef

variable (R : Type u) (H : Type v) (V : Type w) [CommSemiring R] [Semiring H] [Bialgebra R H]
  [AddCommMonoid V] [Module R V] [Module H V] [IsScalarTower R H V] [LeftComodule R H V]
/-- Left-hand side of Yetter–Drinfeld compatibility:
$h \otimes v \mapsto \sum (h_{(1)} \cdot v)_{(-1)} h_{(2)} \otimes (h_{(1)} \cdot v)_{(0)}$. -/
noncomputable def ydCompatLhs : H ⊗[R] V →ₗ[R] H ⊗[R] V := (LinearMap.mul' R H).rTensor V ∘ₗ
    ((assoc R H V H).trans (((comm R V H).lTensor H).trans (assoc R H H V).symm)).toLinearMap ∘ₗ
    (LeftComodule.lcoact (R := R) (C := H) (M := V) ∘ₗ ydActMap R H V).rTensor H ∘ₗ
    ((assoc R H H V).trans (((comm R H V).lTensor H).trans (assoc R H V H).symm)).toLinearMap ∘ₗ
    (Coalgebra.comul (R := R) (A := H)).rTensor V
/-- Right-hand side of Yetter–Drinfeld compatibility:
$h \otimes v \mapsto \sum h_{(1)} v_{(-1)} \otimes (h_{(2)} \cdot v_{(0)})$. -/
noncomputable def ydCompatRhs : H ⊗[R] V →ₗ[R] H ⊗[R] V :=
  map (LinearMap.mul' R H) (ydActMap R H V) ∘ₗ (tensorTensorTensorComm R H H H V).toLinearMap ∘ₗ
    (LeftComodule.lcoact (R := R) (C := H) (M := V)).lTensor (H ⊗[R] H) ∘ₗ
    (Coalgebra.comul (R := R) (A := H)).rTensor V
theorem ydCompatLhs_def : ydCompatLhs R H V = (LinearMap.mul' R H).rTensor V ∘ₗ
    ((assoc R H V H).trans (((comm R V H).lTensor H).trans (assoc R H H V).symm)).toLinearMap ∘ₗ
    (LeftComodule.lcoact (R := R) (C := H) (M := V) ∘ₗ ydActMap R H V).rTensor H ∘ₗ
    ((assoc R H H V).trans (((comm R H V).lTensor H).trans (assoc R H V H).symm)).toLinearMap ∘ₗ
    (Coalgebra.comul (R := R) (A := H)).rTensor V := (rfl)
theorem ydCompatRhs_def : ydCompatRhs R H V =
    map (LinearMap.mul' R H) (ydActMap R H V) ∘ₗ (tensorTensorTensorComm R H H H V).toLinearMap ∘ₗ
      (LeftComodule.lcoact (R := R) (C := H) (M := V)).lTensor (H ⊗[R] H) ∘ₗ
      (Coalgebra.comul (R := R) (A := H)).rTensor V := (rfl)
private noncomputable def ydCompatLhsCore (v : V) : H ⊗[R] H →ₗ[R] H ⊗[R] V :=
  (LinearMap.mul' R H).rTensor V ∘ₗ
    ((assoc R H V H).trans (((comm R V H).lTensor H).trans (assoc R H H V).symm)).toLinearMap ∘ₗ
    (LeftComodule.lcoact (R := R) (C := H) (M := V) ∘ₗ ydActRightMap R H V v).rTensor H
private noncomputable def ydCompatRhsCore (v : V) : H ⊗[R] H →ₗ[R] H ⊗[R] V :=
  map (LinearMap.mul' R H) (ydActMap R H V) ∘ₗ (tensorTensorTensorComm R H H H V).toLinearMap ∘ₗ
    (_root_.TensorProduct.mk R (H ⊗[R] H) (H ⊗[R] V)).flip
      (LeftComodule.lcoact (R := R) (C := H) v)
private lemma ydCompatLhs_eq_core (h : H) (v : V) :
    ydCompatLhs R H V (h ⊗ₜ[R] v) = ydCompatLhsCore R H V v (Coalgebra.comul (R := R) h) := by
  have hz : ∀ z : H ⊗[R] H, ((LinearMap.mul' R H).rTensor V ∘ₗ
      ((assoc R H V H).trans (((comm R V H).lTensor H).trans (assoc R H H V).symm)).toLinearMap ∘ₗ
      (LeftComodule.lcoact (R := R) (C := H) (M := V) ∘ₗ ydActMap R H V).rTensor H ∘ₗ
      ((assoc R H H V).trans (((comm R H V).lTensor H).trans (assoc R H V H).symm)).toLinearMap)
        (z ⊗ₜ[R] v) = ydCompatLhsCore R H V v z := fun z ↦
    inductionOn z (fun _ _ ↦ by simp [ydCompatLhsCore])
      (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hx, hy])
  exact hz (Coalgebra.comul (R := R) h)
private lemma ydCompatRhs_eq_core (h : H) (v : V) :
    ydCompatRhs R H V (h ⊗ₜ[R] v) = ydCompatRhsCore R H V v (Coalgebra.comul (R := R) h) := rfl
private lemma ydCompatLhsCore_tmul (v : V) (a b : H) : ydCompatLhsCore R H V v (a ⊗ₜ[R] b) =
      (LinearMap.mulRight R b).rTensor V (LeftComodule.lcoact (R := R) (C := H) (a • v)) := by
  have h : ∀ z : H ⊗[R] V, ((LinearMap.mul' R H).rTensor V ∘ₗ
      ((assoc R H V H).trans (((comm R V H).lTensor H).trans (assoc R H H V).symm)).toLinearMap)
        (z ⊗ₜ[R] b) = (LinearMap.mulRight R b).rTensor V z := fun z ↦
    inductionOn z (fun _ _ ↦ by simp) (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hx, hy])
  exact h (LeftComodule.lcoact (R := R) (C := H) (a • v))
private lemma ydCompatRhsCore_tmul (v : V) (a b : H) : ydCompatRhsCore R H V v (a ⊗ₜ[R] b) =
      map (LinearMap.mulLeft R a) (ydActLinearMap R H V b)
        (LeftComodule.lcoact (R := R) (C := H) v) := by
  have h : ∀ z : H ⊗[R] V, (map (LinearMap.mul' R H) (ydActMap R H V) ∘ₗ
      (tensorTensorTensorComm R H H H V).toLinearMap) ((a ⊗ₜ[R] b) ⊗ₜ[R] z) =
      map (LinearMap.mulLeft R a) (ydActLinearMap R H V b) z := fun z ↦
    inductionOn z (fun _ _ ↦ by simp) (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hx, hy])
  exact h (LeftComodule.lcoact (R := R) (C := H) v)
/-- Sweedler sum expansion of `ydCompatLhs R H V (h ⊗ₜ v)`. -/
theorem ydCompatLhs_tmul_sum {ι : Type*} {h : H} (r : Coalgebra.Repr R h ι) (v : V) :
    ydCompatLhs R H V (h ⊗ₜ[R] v) = ∑ i ∈ r.index, (LinearMap.mulRight R (r.right i)).rTensor V
        (LeftComodule.lcoact (R := R) (C := H) (r.left i • v)) := by
  rw [ydCompatLhs_eq_core, ← r.eq, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ ydCompatLhsCore_tmul R H V v _ _
/-- Sweedler sum expansion of `ydCompatRhs R H V (h ⊗ₜ v)`. -/
theorem ydCompatRhs_tmul_sum {ι : Type*} {h : H} (r : Coalgebra.Repr R h ι) (v : V) :
    ydCompatRhs R H V (h ⊗ₜ[R] v) =
      ∑ i ∈ r.index, map (LinearMap.mulLeft R (r.left i)) (ydActLinearMap R H V (r.right i))
        (LeftComodule.lcoact (R := R) (C := H) v) := by
  rw [ydCompatRhs_eq_core, ← r.eq, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ ydCompatRhsCore_tmul R H V v _ _
/-- A **left-left Yetter–Drinfeld module** over an $R$-bialgebra $H$: a left $H$-module and left
`Coalgebra.LeftComodule R H V` satisfying `ydCompatLhs R H V = ydCompatRhs R H V`. -/
class LeftYetterDrinfeldModule : Prop where
  /-- Yetter–Drinfeld compatibility as an equality of $R$-linear maps
  $H \otimes_R V \to_R H \otimes_R V$. -/
  yd_compat : ydCompatLhs R H V = ydCompatRhs R H V
/-- Definitional characterization of `LeftYetterDrinfeldModule`. -/
theorem leftYetterDrinfeldModule_def :
    LeftYetterDrinfeldModule R H V = (ydCompatLhs R H V = ydCompatRhs R H V) :=
  propext ⟨fun h ↦ h.yd_compat, fun h ↦ ⟨h⟩⟩
/-- Pointwise pure-tensor characterization of `LeftYetterDrinfeldModule`. -/
theorem leftYetterDrinfeldModule_iff : LeftYetterDrinfeldModule R H V ↔
      ∀ (h : H) (v : V), ydCompatLhs R H V (h ⊗ₜ[R] v) = ydCompatRhs R H V (h ⊗ₜ[R] v) :=
  ⟨fun h h₀ v ↦ LinearMap.congr_fun h.yd_compat (h₀ ⊗ₜ[R] v),
    fun h ↦ ⟨_root_.TensorProduct.ext' h⟩⟩
/-- Pure-tensor Yetter–Drinfeld compatibility identity. -/
theorem LeftYetterDrinfeldModule.yd_compat_tmul [LeftYetterDrinfeldModule R H V] (h : H) (v : V) :
    ydCompatLhs R H V (h ⊗ₜ[R] v) = ydCompatRhs R H V (h ⊗ₜ[R] v) :=
  LinearMap.congr_fun (LeftYetterDrinfeldModule.yd_compat (R := R) (H := H) (V := V)) (h ⊗ₜ[R] v)
/-- Sweedler sum form of Yetter–Drinfeld compatibility. -/
theorem LeftYetterDrinfeldModule.yd_compat_sum [LeftYetterDrinfeldModule R H V] {ι : Type*}
    {h : H} (r : Coalgebra.Repr R h ι) (v : V) :
    ∑ i ∈ r.index, (LinearMap.mulRight R (r.right i)).rTensor V
        (LeftComodule.lcoact (R := R) (C := H) (r.left i • v)) =
      ∑ i ∈ r.index, map (LinearMap.mulLeft R (r.left i)) (ydActLinearMap R H V (r.right i))
        (LeftComodule.lcoact (R := R) (C := H) v) := by
  rw [← ydCompatLhs_tmul_sum R H V r v, ← ydCompatRhs_tmul_sum R H V r v,
    LeftYetterDrinfeldModule.yd_compat_tmul]

end YDCompatDef

section TensorAndTrivial

variable (R : Type u) (H : Type v) [CommSemiring R] [Semiring H] [Bialgebra R H]
private noncomputable def coactMul (V : Type w) (W : Type w') [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W] : (H ⊗[R] V) ⊗[R] (H ⊗[R] W) →ₗ[R] H ⊗[R] (V ⊗[R] W) :=
  map (LinearMap.mul' R H) LinearMap.id ∘ₗ (tensorTensorTensorComm R H V H W).toLinearMap
@[simp] private lemma coactMul_tmul {V : Type w} {W : Type w'} [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W] (a b : H) (v : V) (w : W) :
    coactMul R H V W ((a ⊗ₜ[R] v) ⊗ₜ[R] (b ⊗ₜ[R] w)) = (a * b) ⊗ₜ[R] (v ⊗ₜ[R] w) := (rfl)
/-- Left tensor-product coaction on $V \otimes_R W$:
$v \otimes w \mapsto \sum (v_{(-1)} w_{(-1)}) \otimes (v_{(0)} \otimes w_{(0)})$. -/
noncomputable def leftTensorCoact (V : Type w) (W : Type w') [AddCommMonoid V] [Module R V]
    [LeftComodule R H V] [AddCommMonoid W] [Module R W] [LeftComodule R H W] :
    (V ⊗[R] W) →ₗ[R] H ⊗[R] (V ⊗[R] W) :=
  coactMul R H V W ∘ₗ map (LeftComodule.lcoact (R := R) (C := H) (M := V))
    (LeftComodule.lcoact (R := R) (C := H) (M := W))
@[simp] theorem leftTensorCoact_tmul {V : Type w} {W : Type w'} [AddCommMonoid V] [Module R V]
    [LeftComodule R H V] [AddCommMonoid W] [Module R W] [LeftComodule R H W] (v : V) (w : W) :
    leftTensorCoact R H V W (v ⊗ₜ[R] w) = map (LinearMap.mul' R H) LinearMap.id
      ((tensorTensorTensorComm R H V H W).toLinearMap
        (LeftComodule.lcoact (R := R) (C := H) v ⊗ₜ[R]
          LeftComodule.lcoact (R := R) (C := H) w)) := (rfl)
private lemma leftTensorCoact_coassoc (V : Type w) (W : Type w') [AddCommMonoid V] [Module R V]
    [LeftComodule R H V] [AddCommMonoid W] [Module R W] [LeftComodule R H W] :
    (assoc R H H (V ⊗[R] W)).toLinearMap ∘ₗ (Coalgebra.comul (R := R)).rTensor (V ⊗[R] W) ∘ₗ
        leftTensorCoact R H V W =
      (leftTensorCoact R H V W).lTensor H ∘ₗ leftTensorCoact R H V W :=
  _root_.TensorProduct.ext' fun v w ↦ by
    let M3 : (H ⊗[R] (H ⊗[R] V)) ⊗[R] (H ⊗[R] (H ⊗[R] W)) →ₗ[R] H ⊗[R] (H ⊗[R] (V ⊗[R] W)) :=
      map (LinearMap.mul' R H) (coactMul R H V W) ∘ₗ
        (tensorTensorTensorComm R H (H ⊗[R] V) H (H ⊗[R] W)).toLinearMap
    have hA : ∀ (u : H ⊗[R] V) (z : H ⊗[R] W),
        (assoc R H H (V ⊗[R] W)).toLinearMap ((Coalgebra.comul (R := R)).rTensor (V ⊗[R] W)
          (coactMul R H V W (u ⊗ₜ[R] z))) =
        M3 (((assoc R H H V).toLinearMap ((Coalgebra.comul (R := R)).rTensor V u)) ⊗ₜ[R]
          ((assoc R H H W).toLinearMap ((Coalgebra.comul (R := R)).rTensor W z))) :=
      fun u z ↦ inductionOn u (fun a v₀ ↦ inductionOn z (fun b w₀ ↦ by
        simp only [coactMul_tmul, LinearMap.rTensor_tmul, Bialgebra.comul_mul]
        exact inductionOn (Coalgebra.comul (R := R) a) (fun a₁ a₂ ↦
          inductionOn (Coalgebra.comul (R := R) b)
            (fun b₁ b₂ ↦ by simp [M3, Algebra.TensorProduct.tmul_mul_tmul])
            (fun _ _ hx hy ↦ by simp only [mul_add, add_tmul, tmul_add, map_add, hx, hy]))
          (fun _ _ hx hy ↦ by simp only [add_mul, add_tmul, map_add, hx, hy]))
        (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hx, hy]))
        (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hx, hy])
    have hB : ∀ (u : H ⊗[R] V) (z : H ⊗[R] W),
        (leftTensorCoact R H V W).lTensor H (coactMul R H V W (u ⊗ₜ[R] z)) =
        M3 (((LeftComodule.lcoact (R := R) (C := H) (M := V)).lTensor H u) ⊗ₜ[R]
          ((LeftComodule.lcoact (R := R) (C := H) (M := W)).lTensor H z)) :=
      fun u z ↦ inductionOn u (fun a v₀ ↦ inductionOn z (fun b w₀ ↦ by
        simp only [coactMul_tmul, LinearMap.lTensor_tmul, leftTensorCoact, LinearMap.comp_apply,
          _root_.TensorProduct.map_tmul]
        exact inductionOn (LeftComodule.lcoact (R := R) (C := H) v₀) (fun a₂ v₁ ↦
          inductionOn (LeftComodule.lcoact (R := R) (C := H) w₀) (fun b₂ w₁ ↦ by simp [M3])
            (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hx, hy]))
          (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, hx, hy]))
        (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hx, hy]))
        (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hx, hy])
    change (assoc R H H (V ⊗[R] W)).toLinearMap ((Coalgebra.comul (R := R)).rTensor (V ⊗[R] W)
        (coactMul R H V W (LeftComodule.lcoact (R := R) (C := H) v ⊗ₜ[R]
          LeftComodule.lcoact (R := R) (C := H) w))) =
      (leftTensorCoact R H V W).lTensor H (coactMul R H V W
        (LeftComodule.lcoact (R := R) (C := H) v ⊗ₜ[R]
          LeftComodule.lcoact (R := R) (C := H) w))
    rw [hA, hB, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      LeftComodule.lcoassoc_apply (R := R) (C := H) v,
      LeftComodule.lcoassoc_apply (R := R) (C := H) w]
private lemma leftTensorCoact_counit (V : Type w) (W : Type w') [AddCommMonoid V] [Module R V]
    [LeftComodule R H V] [AddCommMonoid W] [Module R W] [LeftComodule R H W] :
    (Coalgebra.counit (R := R)).rTensor (V ⊗[R] W) ∘ₗ leftTensorCoact R H V W =
      _root_.TensorProduct.mk R R (V ⊗[R] W) 1 :=
  _root_.TensorProduct.ext' fun v w ↦ by
    have h : ∀ (u : H ⊗[R] V) (z : H ⊗[R] W),
        (Coalgebra.counit (R := R)).rTensor (V ⊗[R] W) (coactMul R H V W (u ⊗ₜ[R] z)) =
        (map (LinearMap.mul' R R) LinearMap.id ∘ₗ (tensorTensorTensorComm R R V R W).toLinearMap)
          (((Coalgebra.counit (R := R)).rTensor V u) ⊗ₜ[R]
            ((Coalgebra.counit (R := R)).rTensor W z)) :=
      fun u z ↦ inductionOn u (fun a v₀ ↦ inductionOn z
        (fun b w₀ ↦ by simp [Bialgebra.counit_mul])
        (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hx, hy]))
        (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hx, hy])
    simp only [LinearMap.comp_apply, leftTensorCoact, _root_.TensorProduct.map_tmul,
      _root_.TensorProduct.mk_apply]
    rw [h, LeftComodule.lcounit_apply (R := R) (C := H) v,
      LeftComodule.lcounit_apply (R := R) (C := H) w]
    simp
/-- Left $H$-comodule structure on `TauCeti.BialgebraModule.Tensor R H V W` via
`leftTensorCoact`. Not registered as a global instance. -/
@[expose, implicit_reducible]
noncomputable def leftComoduleTensor (V : Type w) (W : Type w') [AddCommMonoid V] [Module R V]
    [Module H V] [IsScalarTower R H V] [LeftComodule R H V] [AddCommMonoid W] [Module R W]
    [Module H W] [IsScalarTower R H W] [LeftComodule R H W] :
    LeftComodule R H (Tensor R H V W) where
  lcoact := (tensorEquiv R H V W).symm.toLinearMap.lTensor H ∘ₗ
    leftTensorCoact R H V W ∘ₗ (tensorEquiv R H V W).toLinearMap
  lcoassoc := LinearMap.ext fun x ↦ by
    have hL : (assoc R H H _).toLinearMap ∘ₗ (Coalgebra.comul (R := R)).rTensor _ ∘ₗ
        (tensorEquiv R H V W).symm.toLinearMap.lTensor H =
        ((tensorEquiv R H V W).symm.toLinearMap.lTensor H).lTensor H ∘ₗ
          (assoc R H H _).toLinearMap ∘ₗ (Coalgebra.comul (R := R)).rTensor (V ⊗[R] W) :=
      _root_.TensorProduct.ext' fun a t ↦ by
        simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
        exact inductionOn (Coalgebra.comul (R := R) a) (fun a₁ a₂ ↦ by simp)
          (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hx, hy])
    have hR : ((tensorEquiv R H V W).symm.toLinearMap.lTensor H ∘ₗ leftTensorCoact R H V W ∘ₗ
          (tensorEquiv R H V W).toLinearMap).lTensor H ∘ₗ
          (tensorEquiv R H V W).symm.toLinearMap.lTensor H =
        ((tensorEquiv R H V W).symm.toLinearMap.lTensor H).lTensor H ∘ₗ
          (leftTensorCoact R H V W).lTensor H :=
      _root_.TensorProduct.ext' fun a t ↦ by
        simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply]
    have hco := congrArg (((tensorEquiv R H V W).symm.toLinearMap.lTensor H).lTensor H)
      (LinearMap.congr_fun (leftTensorCoact_coassoc R H V W) (tensorEquiv R H V W x))
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe] using
      (LinearMap.congr_fun hL (leftTensorCoact R H V W (tensorEquiv R H V W x))).trans
        (hco.trans (LinearMap.congr_fun hR
          (leftTensorCoact R H V W (tensorEquiv R H V W x))).symm)
  lcounit := LinearMap.ext fun x ↦ by
    have hL : (Coalgebra.counit (R := R)).rTensor _ ∘ₗ
          (tensorEquiv R H V W).symm.toLinearMap.lTensor H =
        (tensorEquiv R H V W).symm.toLinearMap.lTensor R ∘ₗ
          (Coalgebra.counit (R := R)).rTensor (V ⊗[R] W) :=
      _root_.TensorProduct.ext' fun a t ↦ by simp
    have h := congrArg ((tensorEquiv R H V W).symm.toLinearMap.lTensor R)
      (LinearMap.congr_fun (leftTensorCoact_counit R H V W) (tensorEquiv R H V W x))
    simpa only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, _root_.TensorProduct.mk_apply] using
      (LinearMap.congr_fun hL (leftTensorCoact R H V W (tensorEquiv R H V W x))).trans h
theorem leftComoduleTensor_lcoact_apply {V : Type w} {W : Type w'} [AddCommMonoid V] [Module R V]
    [Module H V] [IsScalarTower R H V] [LeftComodule R H V] [AddCommMonoid W] [Module R W]
    [Module H W] [IsScalarTower R H W] [LeftComodule R H W] (x : Tensor R H V W) :
    let : LeftComodule R H (Tensor R H V W) := leftComoduleTensor R H V W
    LeftComodule.lcoact (R := R) (C := H) x = (tensorEquiv R H V W).symm.toLinearMap.lTensor H
      (leftTensorCoact R H V W (tensorEquiv R H V W x)) := (rfl)
/-- Trivial left $H$-comodule on `TauCeti.BialgebraModule.Trivial R H`:
$\delta(r) = 1 \otimes r$. -/
@[expose, implicit_reducible]
noncomputable def leftComoduleTrivial : LeftComodule R H (Trivial R H) where
  lcoact := _root_.TensorProduct.mk R H (Trivial R H) (1 : H)
  lcoassoc := LinearMap.ext fun r ↦ by simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  lcounit := LinearMap.ext fun r ↦ by simp
@[simp] theorem leftComoduleTrivial_lcoact_apply (r : Trivial R H) :
    let : LeftComodule R H (Trivial R H) := leftComoduleTrivial R H
    LeftComodule.lcoact (R := R) (C := H) r = (1 : H) ⊗ₜ[R] r := (rfl)
/-- `TauCeti.BialgebraModule.Trivial R H` with trivial coaction is a left-left YD module. -/
theorem leftYetterDrinfeldModuleTrivial :
    let : LeftComodule R H (Trivial R H) := leftComoduleTrivial R H
    LeftYetterDrinfeldModule R H (Trivial R H) := by
  let : LeftComodule R H (Trivial R H) := leftComoduleTrivial R H
  rw [leftYetterDrinfeldModule_iff]; intro h r
  have hact : ∀ a : H, a • r = Coalgebra.counit (R := R) a • r := fun a ↦ by
    apply (trivialEquiv R H).injective
    rw [TauCeti.BialgebraModule.trivialEquiv_smul, map_smul, smul_eq_mul]
  have hL : ydCompatLhsCore R H _ r =
      (_root_.TensorProduct.mk R H _).flip r ∘ₗ (lid R H).toLinearMap ∘ₗ
        (Coalgebra.counit (R := R)).rTensor H :=
    _root_.TensorProduct.ext' fun a b ↦ by rw [ydCompatLhsCore_tmul]; simp [hact, smul_tmul']
  have hR : ydCompatRhsCore R H _ r =
      (_root_.TensorProduct.mk R H _).flip r ∘ₗ (rid R H).toLinearMap ∘ₗ
        (Coalgebra.counit (R := R)).lTensor H :=
    _root_.TensorProduct.ext' fun a b ↦ by
      rw [ydCompatRhsCore_tmul]; simp [hact, tmul_smul, smul_tmul']
  rw [ydCompatLhs_eq_core, ydCompatRhs_eq_core, hL, hR]
  simp only [LinearMap.comp_apply, Coalgebra.rTensor_counit_comul,
    Coalgebra.lTensor_counit_comul, LinearEquiv.coe_coe, _root_.TensorProduct.lid_tmul,
    _root_.TensorProduct.rid_tmul, one_smul]
/-- Tensor product of two left-left YD modules on `TauCeti.BialgebraModule.Tensor R H V W`. -/
theorem leftYetterDrinfeldModuleTensor (V : Type w) (W : Type w') [AddCommMonoid V] [Module R V]
    [Module H V] [IsScalarTower R H V] [LeftComodule R H V] [LeftYetterDrinfeldModule R H V]
    [AddCommMonoid W] [Module R W] [Module H W] [IsScalarTower R H W] [LeftComodule R H W]
    [LeftYetterDrinfeldModule R H W] :
    let : LeftComodule R H (Tensor R H V W) := leftComoduleTensor R H V W
    LeftYetterDrinfeldModule R H (Tensor R H V W) := by
  let : LeftComodule R H (Tensor R H V W) := leftComoduleTensor R H V W
  rw [leftYetterDrinfeldModule_iff]; intro h x
  induction x using Tensor.inductionOn with
  | hadd x₁ x₂ hx₁ hx₂ => simp only [tmul_add, map_add, hx₁, hx₂]
  | htmul v w =>
    let actW : H →ₗ[R] H ⊗[R] W := (ydActMap R H W).lTensor H ∘ₗ (assoc R H H W).toLinearMap ∘ₗ
        (comm R H H).toLinearMap.rTensor W ∘ₗ (assoc R H H W).symm.toLinearMap ∘ₗ
        (_root_.TensorProduct.mk R H (H ⊗[R] W)).flip (LeftComodule.lcoact (R := R) (C := H) w)
    let ΦL : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] (V ⊗[R] W) :=
      coactMul R H V W ∘ₗ map (LeftComodule.lcoact (R := R) (C := H) (M := V) ∘ₗ
        ydActRightMap R H V v) (ydCompatLhsCore R H W w)
    let ΦM : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] (V ⊗[R] W) :=
      coactMul R H V W ∘ₗ map (ydCompatLhsCore R H V v) actW ∘ₗ (assoc R H H H).symm.toLinearMap
    let ΦR : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] (V ⊗[R] W) :=
      coactMul R H V W ∘ₗ map (ydCompatRhsCore R H V v) actW ∘ₗ (assoc R H H H).symm.toLinearMap
    have h1 : ydCompatLhs R H _ (h ⊗ₜ[R] tmul R H v w) =
        (tensorEquiv R H V W).symm.toLinearMap.lTensor H (ΦL ((assoc R H H H).toLinearMap
          ((Coalgebra.comul (R := R)).rTensor H (Coalgebra.comul (R := R) h)))) := by
      rw [ydCompatLhs_eq_core]; exact inductionOn (Coalgebra.comul (R := R) h) (fun a b ↦ by
        rw [ydCompatLhsCore_tmul, leftComoduleTensor_lcoact_apply, tensorEquiv_smul,
          tensorEquiv_tmul, tensorAction_apply, LinearMap.rTensor_tmul]
        exact inductionOn (Coalgebra.comul (R := R) a) (fun a₁ a₂ ↦ by
          simp only [tensorPairAction_tmul, leftTensorCoact, LinearMap.comp_apply,
            LinearEquiv.coe_coe, _root_.TensorProduct.assoc_tmul, _root_.TensorProduct.map_tmul,
            ΦL, ydActRightMap_apply, ydCompatLhsCore_tmul]
          exact inductionOn (LeftComodule.lcoact (R := R) (C := H) (a₁ • v)) (fun c₁ v₁ ↦
            inductionOn (LeftComodule.lcoact (R := R) (C := H) (a₂ • w))
              (fun c₂ w₁ ↦ by simp [tensorEquiv_symm_tmul, mul_assoc])
              (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hx, hy]))
            (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hx, hy]))
          (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, LinearMap.add_apply, hx, hy]))
        (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])
    have h2 : ΦL ((Coalgebra.comul (R := R)).lTensor H (Coalgebra.comul (R := R) h)) =
        ΦM ((Coalgebra.comul (R := R)).lTensor H (Coalgebra.comul (R := R) h)) :=
      inductionOn (Coalgebra.comul (R := R) h) (fun a b ↦ by
        have hW : ydCompatLhsCore R H W w (Coalgebra.comul (R := R) b) =
            ydCompatRhsCore R H W w (Coalgebra.comul (R := R) b) := by
          rw [← ydCompatLhs_eq_core, ← ydCompatRhs_eq_core]
          exact LeftYetterDrinfeldModule.yd_compat_tmul R H W b w
        simp only [ΦL, LinearMap.comp_apply, LinearMap.lTensor_tmul,
          _root_.TensorProduct.map_tmul, ydActRightMap_apply, hW]
        exact inductionOn (Coalgebra.comul (R := R) b) (fun b₁ b₂ ↦ by
          simp only [ydCompatRhsCore_tmul, ΦM, actW, LinearMap.comp_apply, LinearEquiv.coe_coe,
            _root_.TensorProduct.assoc_symm_tmul, _root_.TensorProduct.map_tmul,
            ydCompatLhsCore_tmul, LinearMap.flip_apply, _root_.TensorProduct.mk_apply]
          exact inductionOn (LeftComodule.lcoact (R := R) (C := H) (a • v)) (fun c₁ v₁ ↦
            inductionOn (LeftComodule.lcoact (R := R) (C := H) w)
              (fun c₂ w₁ ↦ by simp [mul_assoc])
              (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hx, hy]))
            (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hx, hy]))
          (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hx, hy]))
        (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])
    have h3 : ΦM ((assoc R H H H).toLinearMap ((Coalgebra.comul (R := R)).rTensor H
          (Coalgebra.comul (R := R) h))) =
        ΦR ((assoc R H H H).toLinearMap ((Coalgebra.comul (R := R)).rTensor H
          (Coalgebra.comul (R := R) h))) :=
      inductionOn (Coalgebra.comul (R := R) h) (fun a b ↦ by
        have hV : ydCompatLhsCore R H V v (Coalgebra.comul (R := R) a) =
            ydCompatRhsCore R H V v (Coalgebra.comul (R := R) a) := by
          rw [← ydCompatLhs_eq_core, ← ydCompatRhs_eq_core]
          exact LeftYetterDrinfeldModule.yd_compat_tmul R H V a v
        simp only [ΦM, ΦR, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
          LinearEquiv.symm_apply_apply, _root_.TensorProduct.map_tmul, hV])
        (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])
    have h4 : (tensorEquiv R H V W).symm.toLinearMap.lTensor H
          (ΦR ((Coalgebra.comul (R := R)).lTensor H (Coalgebra.comul (R := R) h))) =
        ydCompatRhs R H _ (h ⊗ₜ[R] tmul R H v w) := by
      let e := tensorEquiv R H V W
      have hrhs : ∀ (a b : H) (t : H ⊗[R] (V ⊗[R] W)),
          map (LinearMap.mulLeft R a) (ydActLinearMap R H _ b) (e.symm.toLinearMap.lTensor H t) =
          e.symm.toLinearMap.lTensor H (map (LinearMap.mulLeft R a)
            (tensorPairAction R V W (Coalgebra.comul (R := R) b)) t) :=
        fun a b t ↦ inductionOn t (fun c vw ↦ by
          have hsm : b • e.symm vw = e.symm (tensorPairAction R V W
              (Coalgebra.comul (R := R) b) vw) := e.injective (by
            rw [tensorEquiv_smul, tensorAction_apply, LinearEquiv.apply_symm_apply,
              LinearEquiv.apply_symm_apply])
          simp [e, hsm]) (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])
      have hmap_add : ∀ (a : H) (g₁ g₂ : V ⊗[R] W →ₗ[R] V ⊗[R] W) (t : H ⊗[R] (V ⊗[R] W)),
          map (LinearMap.mulLeft R a) (g₁ + g₂) t =
            map (LinearMap.mulLeft R a) g₁ t + map (LinearMap.mulLeft R a) g₂ t :=
        fun a g₁ g₂ t ↦ inductionOn t (fun _ _ ↦ by simp [tmul_add])
          (fun _ _ hx hy ↦ by simp only [map_add, hx, hy]; abel)
      rw [ydCompatRhs_eq_core]; exact inductionOn (Coalgebra.comul (R := R) h) (fun a b ↦ by
        simp only [ydCompatRhsCore_tmul, leftComoduleTensor_lcoact_apply, tensorEquiv_tmul,
          leftTensorCoact, LinearMap.comp_apply, _root_.TensorProduct.map_tmul,
          LinearMap.lTensor_tmul]
        change (e.symm.toLinearMap.lTensor H) (ΦR (a ⊗ₜ[R] Coalgebra.comul (R := R) b)) = _
        rw [hrhs]; refine congrArg (e.symm.toLinearMap.lTensor H) ?_
        exact inductionOn (Coalgebra.comul (R := R) b) (fun b₁ b₂ ↦ by
          simp only [ΦR, actW, LinearMap.comp_apply, LinearEquiv.coe_coe,
            _root_.TensorProduct.assoc_symm_tmul, _root_.TensorProduct.map_tmul,
            ydCompatRhsCore_tmul, LinearMap.flip_apply, _root_.TensorProduct.mk_apply]
          exact inductionOn (LeftComodule.lcoact (R := R) (C := H) v) (fun c₁ v₁ ↦
            inductionOn (LeftComodule.lcoact (R := R) (C := H) w)
              (fun c₂ w₁ ↦ by simp [tensorPairAction_tmul, mul_assoc])
              (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hx, hy]))
            (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hx, hy]))
          (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hmap_add, hx, hy]))
        (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])
    have hco := Coalgebra.coassoc_apply (R := R) h
    rw [h1, LinearEquiv.coe_coe, hco, h2, ← hco, ← LinearEquiv.coe_coe, h3,
      LinearEquiv.coe_coe, hco, h4]

end TensorAndTrivial

section YDHom

/-- A morphism of left-left Yetter–Drinfeld modules: an $H$-linear map intertwining the left
$H$-coactions. -/
structure LeftYetterDrinfeldHom (R : Type u) (H : Type v) (V : Type w) (W : Type w')
    [CommSemiring R] [Semiring H] [Bialgebra R H]
    [AddCommMonoid V] [Module R V] [Module H V] [IsScalarTower R H V] [LeftComodule R H V]
    [AddCommMonoid W] [Module R W] [Module H W] [IsScalarTower R H W] [LeftComodule R H W]
    extends V →ₗ[H] W where
  /-- Left $H$-colinearity: $(\mathrm{id}_H \otimes f) \circ \delta_V = \delta_W \circ f$. -/
  map_lcoact' :
    (toLinearMap.restrictScalars R).lTensor H ∘ₗ LeftComodule.lcoact (R := R) (C := H) (M := V) =
      LeftComodule.lcoact (R := R) (C := H) (M := W) ∘ₗ toLinearMap.restrictScalars R

namespace LeftYetterDrinfeldHom

variable {R : Type u} {H : Type v} {V : Type w} {W : Type w'} {U : Type w''}
variable [CommSemiring R] [Semiring H] [Bialgebra R H]
variable [AddCommMonoid V] [Module R V] [Module H V] [IsScalarTower R H V] [LeftComodule R H V]
variable [AddCommMonoid W] [Module R W] [Module H W] [IsScalarTower R H W] [LeftComodule R H W]
variable [AddCommMonoid U] [Module R U] [Module H U] [IsScalarTower R H U] [LeftComodule R H U]
instance instFunLike : FunLike (LeftYetterDrinfeldHom R H V W) V W where
  coe f := f.toLinearMap
  coe_injective f g h := by cases f; cases g; congr; exact LinearMap.ext (congr_fun h)
instance instLinearMapClass : LinearMapClass (LeftYetterDrinfeldHom R H V W) H V W where
  map_add f := f.toLinearMap.map_add; map_smulₛₗ f := f.toLinearMap.map_smul
@[ext] theorem ext {f g : LeftYetterDrinfeldHom R H V W} (h : ∀ v : V, f v = g v) : f = g :=
  DFunLike.ext f g h
@[simp, grind =] theorem coe_toLinearMap (f : LeftYetterDrinfeldHom R H V W) :
    ⇑f.toLinearMap = f := (rfl)
@[simp] theorem mk_apply (f : V →ₗ[H] W) (hf) (v : V) :
    (⟨f, hf⟩ : LeftYetterDrinfeldHom R H V W) v = f v := (rfl)
@[simp] theorem map_lcoact_apply (f : LeftYetterDrinfeldHom R H V W) (v : V) :
    (f.toLinearMap.restrictScalars R).lTensor H (LeftComodule.lcoact (R := R) (C := H) v) =
      LeftComodule.lcoact (R := R) (C := H) (f v) := LinearMap.congr_fun f.map_lcoact' v
variable (R H V) in
/-- Identity Yetter–Drinfeld morphism on $V$. -/
def id : LeftYetterDrinfeldHom R H V V where
  toLinearMap := LinearMap.id; map_lcoact' := by ext v; simp
@[simp, grind =] theorem id_apply (v : V) : id R H V v = v := (rfl)
@[simp] theorem id_toLinearMap : (id R H V).toLinearMap = LinearMap.id := (rfl)
/-- Composition of Yetter–Drinfeld morphisms. -/
def comp (g : LeftYetterDrinfeldHom R H W U) (f : LeftYetterDrinfeldHom R H V W) :
    LeftYetterDrinfeldHom R H V U where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_lcoact' := LinearMap.ext fun v ↦ by
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, coe_toLinearMap]
    rw [← g.map_lcoact_apply (f v), ← f.map_lcoact_apply v]
    have h : ((g.toLinearMap.comp f.toLinearMap).restrictScalars R).lTensor H =
        (g.toLinearMap.restrictScalars R).lTensor H ∘ₗ
          (f.toLinearMap.restrictScalars R).lTensor H := _root_.TensorProduct.ext' fun _ _ ↦ rfl
    exact LinearMap.congr_fun h (LeftComodule.lcoact (R := R) (C := H) v)
@[simp, grind =] theorem comp_apply (g : LeftYetterDrinfeldHom R H W U)
    (f : LeftYetterDrinfeldHom R H V W) (v : V) : g.comp f v = g (f v) := (rfl)
@[simp] theorem comp_toLinearMap (g : LeftYetterDrinfeldHom R H W U)
    (f : LeftYetterDrinfeldHom R H V W) :
    (g.comp f).toLinearMap = g.toLinearMap ∘ₗ f.toLinearMap := (rfl)
section
variable {V' W' : Type*} [AddCommMonoid V'] [Module R V'] [Module H V']
  [IsScalarTower R H V'] [LeftComodule R H V'] [AddCommMonoid W'] [Module R W'] [Module H W']
  [IsScalarTower R H W'] [LeftComodule R H W']
/-- Tensor product of two Yetter–Drinfeld morphisms on `TauCeti.BialgebraModule.Tensor`. -/
noncomputable def tensorMap (f : LeftYetterDrinfeldHom R H V V')
    (g : LeftYetterDrinfeldHom R H W W') :
    let := leftComoduleTensor R H V W; let := leftComoduleTensor R H V' W'
    LeftYetterDrinfeldHom R H (Tensor R H V W) (Tensor R H V' W') := by
  let := leftComoduleTensor R H V W; let := leftComoduleTensor R H V' W'
  refine ⟨TauCeti.BialgebraModule.tensorMap R H f.toLinearMap g.toLinearMap,
    LinearMap.ext fun x ↦ ?_⟩
  induction x using Tensor.inductionOn with
  | hadd x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]
  | htmul v w =>
    have hnat : ((TauCeti.BialgebraModule.tensorMap R H f.toLinearMap
            g.toLinearMap).restrictScalars R).lTensor H ∘ₗ
          (tensorEquiv R H V W).symm.toLinearMap.lTensor H ∘ₗ coactMul R H V W =
        (tensorEquiv R H V' W').symm.toLinearMap.lTensor H ∘ₗ coactMul R H V' W' ∘ₗ
          map ((f.toLinearMap.restrictScalars R).lTensor H)
            ((g.toLinearMap.restrictScalars R).lTensor H) :=
      _root_.TensorProduct.ext' fun z₁ z₂ ↦ inductionOn z₁ (fun h₁ v₁ ↦
        inductionOn z₂ (fun h₂ w₁ ↦ by simp)
          (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hx, hy]))
        (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hx, hy])
    simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      TauCeti.BialgebraModule.tensorMap_tmul, leftComoduleTensor_lcoact_apply, tensorEquiv_tmul,
      leftTensorCoact, _root_.TensorProduct.map_tmul, coe_toLinearMap, f.map_lcoact_apply,
      g.map_lcoact_apply] using LinearMap.congr_fun hnat
        (LeftComodule.lcoact (R := R) (C := H) v ⊗ₜ[R] LeftComodule.lcoact (R := R) (C := H) w)
@[simp] theorem tensorMap_toLinearMap (f : LeftYetterDrinfeldHom R H V V')
    (g : LeftYetterDrinfeldHom R H W W') :
    let := leftComoduleTensor R H V W; let := leftComoduleTensor R H V' W'
    (tensorMap f g).toLinearMap =
      TauCeti.BialgebraModule.tensorMap R H f.toLinearMap g.toLinearMap := (rfl)
@[simp] theorem tensorMap_apply (f : LeftYetterDrinfeldHom R H V V')
    (g : LeftYetterDrinfeldHom R H W W') (x : Tensor R H V W) :
    let := leftComoduleTensor R H V W; let := leftComoduleTensor R H V' W'
    tensorMap f g x = TauCeti.BialgebraModule.tensorMap R H f.toLinearMap g.toLinearMap x := (rfl)
end

end LeftYetterDrinfeldHom

end YDHom

/-! ### 2. Invertible Braiding, Yang–Baxter Equation, `YetterDrinfeldCat`, and Bridges -/

section Braiding

variable (R : Type u) (H : Type v) [CommSemiring R] [Semiring H] [Bialgebra R H]
/-- Canonical Yetter–Drinfeld braiding $c_{V, W} \colon V \otimes_R W \to_R W \otimes_R V$,
sending $v \otimes w \mapsto \sum (v_{(-1)} \cdot w) \otimes v_{(0)}$. -/
noncomputable def ydBraiding (V : Type w) (W : Type w') [AddCommMonoid V] [Module R V]
    [LeftComodule R H V] [AddCommMonoid W] [Module R W] [Module H W] [IsScalarTower R H W] :
    (V ⊗[R] W) →ₗ[R] (W ⊗[R] V) := (ydActMap R H W).rTensor V ∘ₗ
    ((assoc R H V W).trans (((comm R V W).lTensor H).trans (assoc R H W V).symm)).toLinearMap ∘ₗ
    (LeftComodule.lcoact (R := R) (C := H) (M := V)).rTensor W
/-- Expansion of `ydBraiding` on a pure tensor. -/
theorem ydBraiding_tmul {V : Type w} {W : Type w'} [AddCommMonoid V] [Module R V]
    [LeftComodule R H V] [AddCommMonoid W] [Module R W] [Module H W] [IsScalarTower R H W]
    (v : V) (w : W) : ydBraiding R H V W (v ⊗ₜ[R] w) =
      map (ydActRightMap R H W w) LinearMap.id (LeftComodule.lcoact (R := R) (C := H) v) := by
  have h : (ydActMap R H W).rTensor V ∘ₗ
      ((assoc R H V W).trans (((comm R V W).lTensor H).trans (assoc R H W V).symm)).toLinearMap ∘ₗ
      (_root_.TensorProduct.mk R (H ⊗[R] V) W).flip w =
        map (ydActRightMap R H W w) LinearMap.id := _root_.TensorProduct.ext' fun a v₀ ↦ by simp
  exact LinearMap.congr_fun h (LeftComodule.lcoact (R := R) (C := H) v)
/-- Evaluation of `ydBraiding` on a homogeneous pure tensor. -/
theorem ydBraiding_tmul_of_lcoact {V : Type w} {W : Type w'} [AddCommMonoid V] [Module R V]
    [LeftComodule R H V] [AddCommMonoid W] [Module R W] [Module H W] [IsScalarTower R H W]
    {v v₀ : V} {h : H} (hv : LeftComodule.lcoact (R := R) (C := H) v = h ⊗ₜ[R] v₀) (w : W) :
    ydBraiding R H V W (v ⊗ₜ[R] w) = (h • w) ⊗ₜ[R] v₀ := by rw [ydBraiding_tmul, hv]; simp
/-- Naturality of `HopfAlgebra.ydBraiding` with respect to `LeftYetterDrinfeldHom`. -/
theorem ydBraiding_natural {V V' W W' : Type*} [AddCommMonoid V] [Module R V] [Module H V]
    [IsScalarTower R H V] [LeftComodule R H V] [AddCommMonoid V'] [Module R V'] [Module H V']
    [IsScalarTower R H V'] [LeftComodule R H V'] [AddCommMonoid W] [Module R W] [Module H W]
    [IsScalarTower R H W] [LeftComodule R H W] [AddCommMonoid W'] [Module R W'] [Module H W']
    [IsScalarTower R H W'] [LeftComodule R H W']
    (f : LeftYetterDrinfeldHom R H V V') (g : LeftYetterDrinfeldHom R H W W') :
    ydBraiding R H V' W' ∘ₗ
        map (f.toLinearMap.restrictScalars R) (g.toLinearMap.restrictScalars R) =
      map (g.toLinearMap.restrictScalars R) (f.toLinearMap.restrictScalars R) ∘ₗ
        ydBraiding R H V W :=
  _root_.TensorProduct.ext' fun v w ↦ by
    have h : map (ydActRightMap R H W' (g w)) LinearMap.id ∘ₗ
        (f.toLinearMap.restrictScalars R).lTensor H =
        map (g.toLinearMap.restrictScalars R) (f.toLinearMap.restrictScalars R) ∘ₗ
          map (ydActRightMap R H W w) LinearMap.id :=
      _root_.TensorProduct.ext' fun a v₀ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, _root_.TensorProduct.map_tmul,
          ydActRightMap_apply, LinearMap.id_apply, LinearMap.restrictScalars_apply,
          LeftYetterDrinfeldHom.coe_toLinearMap, map_smul]
    simpa only [LinearMap.comp_apply, _root_.TensorProduct.map_tmul,
      LinearMap.restrictScalars_apply, LeftYetterDrinfeldHom.coe_toLinearMap, ydBraiding_tmul,
      ← f.map_lcoact_apply v] using
        LinearMap.congr_fun h (LeftComodule.lcoact (R := R) (C := H) v)
/-- $H$-linearity of `HopfAlgebra.ydBraiding`. -/
theorem ydBraiding_tensorAction {V : Type w} {W : Type w'} [AddCommMonoid V] [Module R V]
    [Module H V] [IsScalarTower R H V] [LeftComodule R H V] [LeftYetterDrinfeldModule R H V]
    [AddCommMonoid W] [Module R W] [Module H W] [IsScalarTower R H W] (h : H) (x : V ⊗[R] W) :
    ydBraiding R H V W (TauCeti.BialgebraModule.tensorAction R H V W h x) =
      TauCeti.BialgebraModule.tensorAction R H W V h (ydBraiding R H V W x) :=
  inductionOn x (fun v w ↦ by
    rw [TauCeti.BialgebraModule.tensorAction_apply, TauCeti.BialgebraModule.tensorAction_apply]
    have hL : ∀ z : H ⊗[R] H, ydBraiding R H V W
          (TauCeti.BialgebraModule.tensorPairAction R V W z (v ⊗ₜ[R] w)) =
        map (ydActRightMap R H W w) LinearMap.id (ydCompatLhsCore R H V v z) := fun z ↦
      inductionOn z (fun a b ↦ by
        rw [TauCeti.BialgebraModule.tensorPairAction_tmul, ydBraiding_tmul, ydCompatLhsCore_tmul]
        exact inductionOn (LeftComodule.lcoact (R := R) (C := H) (a • v))
          (fun c v₀ ↦ by simp [mul_smul]) (fun _ _ hx hy ↦ by simp only [map_add, hx, hy]))
        (fun _ _ hx hy ↦ by simp only [map_add, LinearMap.add_apply, hx, hy])
    have hR : ∀ z : H ⊗[R] H, TauCeti.BialgebraModule.tensorPairAction R W V z
          (ydBraiding R H V W (v ⊗ₜ[R] w)) =
        map (ydActRightMap R H W w) LinearMap.id (ydCompatRhsCore R H V v z) := fun z ↦
      inductionOn z (fun a b ↦ by
        rw [ydBraiding_tmul, ydCompatRhsCore_tmul]
        exact inductionOn (LeftComodule.lcoact (R := R) (C := H) v)
          (fun c v₀ ↦ by simp [TauCeti.BialgebraModule.tensorPairAction_tmul, mul_smul])
          (fun _ _ hx hy ↦ by simp only [map_add, hx, hy]))
        (fun _ _ hx hy ↦ by simp only [map_add, LinearMap.add_apply, hx, hy])
    rw [hL, hR, ← ydCompatLhs_eq_core, ← ydCompatRhs_eq_core,
      LeftYetterDrinfeldModule.yd_compat_tmul])
    (fun _ _ hp hq ↦ by simp only [map_add, hp, hq])
/-- Left $H$-colinearity of `HopfAlgebra.ydBraiding`. -/
theorem ydBraiding_leftTensorCoact {V : Type w} {W : Type w'} [AddCommMonoid V] [Module R V]
    [LeftComodule R H V] [AddCommMonoid W] [Module R W] [Module H W] [IsScalarTower R H W]
    [LeftComodule R H W] [LeftYetterDrinfeldModule R H W] :
    leftTensorCoact R H W V ∘ₗ ydBraiding R H V W =
      (ydBraiding R H V W).lTensor H ∘ₗ leftTensorCoact R H V W :=
  _root_.TensorProduct.ext' fun v w ↦ by
    let ΨL : H ⊗[R] (H ⊗[R] V) →ₗ[R] H ⊗[R] (W ⊗[R] V) :=
      (assoc R H W V).toLinearMap ∘ₗ (ydCompatLhsCore R H W w).rTensor V ∘ₗ
        (assoc R H H V).symm.toLinearMap
    let ΨR : H ⊗[R] (H ⊗[R] V) →ₗ[R] H ⊗[R] (W ⊗[R] V) :=
      (assoc R H W V).toLinearMap ∘ₗ (ydCompatRhsCore R H W w).rTensor V ∘ₗ
        (assoc R H H V).symm.toLinearMap
    have h1 : leftTensorCoact R H W V (ydBraiding R H V W (v ⊗ₜ[R] w)) =
        ΨL ((LeftComodule.lcoact (R := R) (C := H) (M := V)).lTensor H
          (LeftComodule.lcoact (R := R) (C := H) v)) := by
      rw [ydBraiding_tmul]
      exact inductionOn (LeftComodule.lcoact (R := R) (C := H) v) (fun a v₀ ↦ by
        simp only [_root_.TensorProduct.map_tmul, ydActRightMap_apply, LinearMap.id_apply,
          leftTensorCoact, LinearMap.comp_apply, LinearMap.lTensor_tmul]
        exact inductionOn (LeftComodule.lcoact (R := R) (C := H) v₀) (fun b v₁ ↦ by
          simp only [ΨL, LinearMap.comp_apply, LinearEquiv.coe_coe,
            _root_.TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, ydCompatLhsCore_tmul]
          exact inductionOn (LeftComodule.lcoact (R := R) (C := H) (a • w))
            (fun c w₁ ↦ by simp) (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hx, hy]))
          (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hx, hy]))
        (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])
    have h2 : ΨL ((assoc R H H V).toLinearMap ((Coalgebra.comul (R := R)).rTensor V
          (LeftComodule.lcoact (R := R) (C := H) v))) =
        ΨR ((assoc R H H V).toLinearMap ((Coalgebra.comul (R := R)).rTensor V
          (LeftComodule.lcoact (R := R) (C := H) v))) :=
      inductionOn (LeftComodule.lcoact (R := R) (C := H) v) (fun a v₀ ↦ by
        have hW : ydCompatLhsCore R H W w (Coalgebra.comul (R := R) a) =
            ydCompatRhsCore R H W w (Coalgebra.comul (R := R) a) := by
          rw [← ydCompatLhs_eq_core, ← ydCompatRhs_eq_core]
          exact LeftYetterDrinfeldModule.yd_compat_tmul R H W a w
        simp only [ΨL, ΨR, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
          LinearEquiv.symm_apply_apply, hW])
        (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])
    have h3 : ΨR ((LeftComodule.lcoact (R := R) (C := H) (M := V)).lTensor H
          (LeftComodule.lcoact (R := R) (C := H) v)) =
        (ydBraiding R H V W).lTensor H (leftTensorCoact R H V W (v ⊗ₜ[R] w)) := by
      let ydRhsAux (zw : H ⊗[R] W) : H ⊗[R] H →ₗ[R] H ⊗[R] W :=
        map (LinearMap.mul' R H) (ydActMap R H W) ∘ₗ
          (tensorTensorTensorComm R H H H W).toLinearMap ∘ₗ
          (_root_.TensorProduct.mk R (H ⊗[R] H) (H ⊗[R] W)).flip zw
      have hyd_add : ∀ zw₁ zw₂, ydRhsAux (zw₁ + zw₂) = ydRhsAux zw₁ + ydRhsAux zw₂ :=
        fun zw₁ zw₂ ↦ by simp only [ydRhsAux, map_add, LinearMap.comp_add]
      have hadd_rT : ∀ (f g : H ⊗[R] H →ₗ[R] H ⊗[R] W) (t : (H ⊗[R] H) ⊗[R] V),
          (f + g).rTensor V t = f.rTensor V t + g.rTensor V t := fun f g t ↦
        inductionOn t (fun _ _ ↦ by simp) (fun _ _ hx hy ↦ by simp only [map_add, hx, hy]; abel)
      have h3p : ∀ (a c : H) (w₁ : W) (z₀ : H ⊗[R] V),
          ((assoc R H W V).toLinearMap ∘ₗ (ydRhsAux (c ⊗ₜ[R] w₁)).rTensor V ∘ₗ
            (assoc R H H V).symm.toLinearMap) (a ⊗ₜ[R] z₀) =
          (a * c) ⊗ₜ[R] map (ydActRightMap R H W w₁) LinearMap.id z₀ := fun a c w₁ z₀ ↦
        inductionOn z₀ (fun b v₁ ↦ by simp [ydRhsAux])
          (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hx, hy])
      have h3all : ∀ (a : H) (v₀ : V) (zw : H ⊗[R] W),
          ((assoc R H W V).toLinearMap ∘ₗ (ydRhsAux zw).rTensor V ∘ₗ
            (assoc R H H V).symm.toLinearMap)
              (a ⊗ₜ[R] LeftComodule.lcoact (R := R) (C := H) v₀) =
          (ydBraiding R H V W).lTensor H (coactMul R H V W ((a ⊗ₜ[R] v₀) ⊗ₜ[R] zw)) :=
        fun a v₀ zw ↦ inductionOn zw (fun c w₁ ↦ by simp [h3p, ydBraiding_tmul])
          (fun _ _ hx hy ↦ by
            simp only [LinearMap.comp_apply] at hx hy ⊢
            rw [hyd_add, hadd_rT, map_add, tmul_add, map_add, map_add, hx, hy])
      simp only [leftTensorCoact, LinearMap.comp_apply, _root_.TensorProduct.map_tmul]
      exact inductionOn (LeftComodule.lcoact (R := R) (C := H) v)
        (fun a v₀ ↦ h3all a v₀ (LeftComodule.lcoact (R := R) (C := H) w))
        (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hx, hy])
    simp only [LinearMap.comp_apply]
    rw [h1, ← LeftComodule.lcoassoc_apply (R := R) (C := H) v, ← LinearEquiv.coe_coe, h2,
      LinearEquiv.coe_coe, LeftComodule.lcoassoc_apply (R := R) (C := H) v, h3]
/-- `ydBraiding` bundled as a `LeftYetterDrinfeldHom` on `TauCeti.BialgebraModule.Tensor`. -/
noncomputable def ydBraidingHom (V : Type w) (W : Type w') [AddCommMonoid V] [Module R V]
    [Module H V] [IsScalarTower R H V] [LeftComodule R H V] [LeftYetterDrinfeldModule R H V]
    [AddCommMonoid W] [Module R W] [Module H W] [IsScalarTower R H W] [LeftComodule R H W]
    [LeftYetterDrinfeldModule R H W] :
    let := leftComoduleTensor R H V W; let := leftComoduleTensor R H W V
    LeftYetterDrinfeldHom R H (Tensor R H V W) (Tensor R H W V) := by
  let := leftComoduleTensor R H V W; let := leftComoduleTensor R H W V
  refine ⟨{ toFun := fun x ↦ (tensorEquiv R H W V).symm
              (ydBraiding R H V W (tensorEquiv R H V W x))
            map_add' := fun x y ↦ by simp
            map_smul' := fun h x ↦ (tensorEquiv R H W V).injective (by
              simp [tensorEquiv_smul, ydBraiding_tensorAction]) },
    LinearMap.ext fun x ↦ ?_⟩
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.coe_mk,
    AddHom.coe_mk, leftComoduleTensor_lcoact_apply]
  have h1 : ((tensorEquiv R H W V).symm.toLinearMap ∘ₗ ydBraiding R H V W ∘ₗ
        (tensorEquiv R H V W).toLinearMap).lTensor H ∘ₗ
      (tensorEquiv R H V W).symm.toLinearMap.lTensor H =
      (tensorEquiv R H W V).symm.toLinearMap.lTensor H ∘ₗ (ydBraiding R H V W).lTensor H :=
    _root_.TensorProduct.ext' fun a t ↦ by simp
  change (((tensorEquiv R H W V).symm.toLinearMap ∘ₗ ydBraiding R H V W ∘ₗ
    (tensorEquiv R H V W).toLinearMap).lTensor H ∘ₗ
    (tensorEquiv R H V W).symm.toLinearMap.lTensor H)
      (leftTensorCoact R H V W (tensorEquiv R H V W x)) = _
  rw [h1, LinearMap.comp_apply, LinearEquiv.apply_symm_apply]
  exact congrArg ((tensorEquiv R H W V).symm.toLinearMap.lTensor H)
    (LinearMap.congr_fun (ydBraiding_leftTensorCoact R H).symm (tensorEquiv R H V W x))
@[simp] theorem tensorEquiv_ydBraidingHom {V : Type w} {W : Type w'} [AddCommMonoid V]
    [Module R V] [Module H V] [IsScalarTower R H V] [LeftComodule R H V]
    [LeftYetterDrinfeldModule R H V] [AddCommMonoid W] [Module R W] [Module H W]
    [IsScalarTower R H W] [LeftComodule R H W] [LeftYetterDrinfeldModule R H W]
    (x : Tensor R H V W) :
    tensorEquiv R H W V (ydBraidingHom R H V W x) = ydBraiding R H V W (tensorEquiv R H V W x) :=
  (tensorEquiv R H W V).apply_symm_apply _
/-- First hexagon identity for `ydBraiding`:
$c_{V \otimes W, U} = (c_{V, U} \otimes \mathrm{id}_W) \circ (\mathrm{id}_V \otimes c_{W, U})$. -/
theorem ydBraiding_hexagon_left {V : Type w} {W : Type w'} {U : Type w''}
    [AddCommMonoid V] [Module R V] [LeftComodule R H V]
    [AddCommMonoid W] [Module R W] [LeftComodule R H W]
    [AddCommMonoid U] [Module R U] [Module H U] [IsScalarTower R H U] (v : V) (w : W) (u : U) :
    map (ydActRightMap R H U u) LinearMap.id (leftTensorCoact R H V W (v ⊗ₜ[R] w)) =
      ((assoc R U V W).toLinearMap ∘ₗ (ydBraiding R H V U).rTensor W ∘ₗ
        (assoc R V U W).symm.toLinearMap)
          ((ydBraiding R H W U).lTensor V (v ⊗ₜ[R] (w ⊗ₜ[R] u))) := by
  simp only [leftTensorCoact, LinearMap.comp_apply, _root_.TensorProduct.map_tmul,
    LinearMap.lTensor_tmul, ydBraiding_tmul]
  exact inductionOn (LeftComodule.lcoact (R := R) (C := H) w) (fun b w₀ ↦ by
    simp only [_root_.TensorProduct.map_tmul, ydActRightMap_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe, _root_.TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
      ydBraiding_tmul]
    exact inductionOn (LeftComodule.lcoact (R := R) (C := H) v)
      (fun a v₀ ↦ by simp [mul_smul])
      (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hx, hy]))
    (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hx, hy])
/-- Second hexagon identity for `ydBraiding`:
$c_{V, W \otimes U} = (\mathrm{id}_W \otimes c_{V, U}) \circ (c_{V, W} \otimes \mathrm{id}_U)$. -/
theorem ydBraiding_hexagon_right {V : Type w} {W : Type w'} {U : Type w''}
    [AddCommMonoid V] [Module R V] [LeftComodule R H V]
    [AddCommMonoid W] [Module R W] [Module H W] [IsScalarTower R H W]
    [AddCommMonoid U] [Module R U] [Module H U] [IsScalarTower R H U] (v : V) (w : W) (u : U) :
    (tensorEquiv R H W U).toLinearMap.rTensor V
        (ydBraiding R H V (Tensor R H W U) (v ⊗ₜ[R] tmul R H w u)) =
      ((assoc R W U V).symm.toLinearMap ∘ₗ (ydBraiding R H V U).lTensor W ∘ₗ
        (assoc R W V U).toLinearMap ∘ₗ (ydBraiding R H V W).rTensor U ∘ₗ
        (assoc R V W U).symm.toLinearMap) (v ⊗ₜ[R] (w ⊗ₜ[R] u)) := by
  let Φ : H ⊗[R] (H ⊗[R] V) →ₗ[R] (W ⊗[R] U) ⊗[R] V :=
    (map (ydActRightMap R H W w) (ydActRightMap R H U u)).rTensor V ∘ₗ
      (assoc R H H V).symm.toLinearMap
  have hL : (tensorEquiv R H W U).toLinearMap.rTensor V
        (ydBraiding R H V (Tensor R H W U) (v ⊗ₜ[R] tmul R H w u)) =
      Φ ((assoc R H H V).toLinearMap ((Coalgebra.comul (R := R)).rTensor V
        (LeftComodule.lcoact (R := R) (C := H) v))) := by
    rw [ydBraiding_tmul]
    exact inductionOn (LeftComodule.lcoact (R := R) (C := H) v) (fun a v₀ ↦ by
      simp only [_root_.TensorProduct.map_tmul, ydActRightMap_apply, LinearMap.id_apply,
        LinearMap.rTensor_tmul, LinearEquiv.coe_coe, tensorEquiv_smul, tensorEquiv_tmul,
        tensorAction_apply]
      exact inductionOn (Coalgebra.comul (R := R) a)
        (fun a₁ a₂ ↦ by simp [Φ, tensorPairAction_tmul])
        (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, LinearMap.add_apply, hx, hy]))
      (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])
  have hR : Φ ((LeftComodule.lcoact (R := R) (C := H) (M := V)).lTensor H
        (LeftComodule.lcoact (R := R) (C := H) v)) =
      ((assoc R W U V).symm.toLinearMap ∘ₗ (ydBraiding R H V U).lTensor W ∘ₗ
        (assoc R W V U).toLinearMap ∘ₗ (ydBraiding R H V W).rTensor U ∘ₗ
        (assoc R V W U).symm.toLinearMap) (v ⊗ₜ[R] (w ⊗ₜ[R] u)) := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, _root_.TensorProduct.assoc_symm_tmul,
      LinearMap.rTensor_tmul, ydBraiding_tmul]
    exact inductionOn (LeftComodule.lcoact (R := R) (C := H) v) (fun a v₀ ↦ by
      simp only [LinearMap.lTensor_tmul, _root_.TensorProduct.map_tmul, ydActRightMap_apply,
        LinearMap.id_apply, _root_.TensorProduct.assoc_tmul, ydBraiding_tmul]
      exact inductionOn (LeftComodule.lcoact (R := R) (C := H) v₀) (fun b v₁ ↦ by simp [Φ])
        (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hx, hy]))
      (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hx, hy])
  rw [hL, LinearEquiv.coe_coe, LeftComodule.lcoassoc_apply (R := R) (C := H) v, hR]
/-- The Yang–Baxter (braid) equation for `HopfAlgebra.ydBraiding`:
$(c_{W, U} \otimes \mathrm{id}_V) \circ (\mathrm{id}_W \otimes c_{V, U}) \circ
 (c_{V, W} \otimes \mathrm{id}_U) =
 (\mathrm{id}_U \otimes c_{V, W}) \circ (c_{V, U} \otimes \mathrm{id}_W) \circ
 (\mathrm{id}_V \otimes c_{W, U})$ on $V \otimes_R (W \otimes_R U)$. -/
theorem ydBraiding_yangBaxter (V : Type w) (W : Type w') (U : Type w'')
    [AddCommMonoid V] [Module R V] [LeftComodule R H V]
    [AddCommMonoid W] [Module R W] [Module H W] [IsScalarTower R H W] [LeftComodule R H W]
    [LeftYetterDrinfeldModule R H W]
    [AddCommMonoid U] [Module R U] [Module H U] [IsScalarTower R H U] :
    ((assoc R U W V).toLinearMap ∘ₗ (ydBraiding R H W U).rTensor V ∘ₗ
        (assoc R W U V).symm.toLinearMap) ∘ₗ (ydBraiding R H V U).lTensor W ∘ₗ
      ((assoc R W V U).toLinearMap ∘ₗ (ydBraiding R H V W).rTensor U ∘ₗ
        (assoc R V W U).symm.toLinearMap) =
    (ydBraiding R H V W).lTensor U ∘ₗ
      ((assoc R U V W).toLinearMap ∘ₗ (ydBraiding R H V U).rTensor W ∘ₗ
        (assoc R V U W).symm.toLinearMap) ∘ₗ (ydBraiding R H W U).lTensor V :=
  ext_12 fun v w u ↦ by
    have h1 : ∀ z : W ⊗[R] V,
        (assoc R U W V) ((ydBraiding R H W U).rTensor V ((assoc R W U V).symm
          ((ydBraiding R H V U).lTensor W ((assoc R W V U) (z ⊗ₜ[R] u))))) =
        map (ydActRightMap R H U u) LinearMap.id (leftTensorCoact R H W V z) := fun z ↦
      inductionOn z (fun w' v' ↦ by
          simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
            _root_.TensorProduct.assoc_tmul] using (ydBraiding_hexagon_left R H w' v' u).symm)
        (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hx, hy])
    have h2 : (ydBraiding R H V W).lTensor U ∘ₗ map (ydActRightMap R H U u) LinearMap.id =
        map (ydActRightMap R H U u) LinearMap.id ∘ₗ (ydBraiding R H V W).lTensor H :=
      _root_.TensorProduct.ext' fun a t ↦ by simp
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, _root_.TensorProduct.assoc_symm_tmul,
      LinearMap.rTensor_tmul]
    rw [h1 (ydBraiding R H V W (v ⊗ₜ[R] w))]
    have hhex := ydBraiding_hexagon_left R H v w u
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hhex
    rw [← hhex, ← LinearMap.comp_apply (f := (ydBraiding R H V W).lTensor U), h2,
      LinearMap.comp_apply, ← LinearMap.comp_apply (f := leftTensorCoact R H W V),
      ydBraiding_leftTensorCoact]; rfl

end Braiding

section InverseBraiding

variable (R : Type u) (H : Type v) [CommSemiring R] [Semiring H] [HopfAlgebra R H]
/-- Explicit inverse braiding $c_{V, W}^{-1} \colon W \otimes_R V \to_R V \otimes_R W$,
sending $w \otimes v \mapsto \sum v_{(0)} \otimes (S^{-1}(v_{(-1)}) \cdot w)$ when $S$ is
bijective. -/
noncomputable def ydBraidingInv (V : Type w) (W : Type w') [AddCommMonoid V] [Module R V]
    [LeftComodule R H V] [AddCommMonoid W] [Module R W] [Module H W] [IsScalarTower R H W]
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) :
    (W ⊗[R] V) →ₗ[R] (V ⊗[R] W) := (comm R W V).toLinearMap ∘ₗ (ydActMap R H W).rTensor V ∘ₗ
    ((assoc R H V W).trans (((comm R V W).lTensor H).trans (assoc R H W V).symm)).toLinearMap ∘ₗ
    ((TauCeti.HopfAlgebra.inverseAntipode hS).rTensor V ∘ₗ
      LeftComodule.lcoact (R := R) (C := H) (M := V)).rTensor W ∘ₗ (comm R W V).toLinearMap
section
variable {V : Type w} {W : Type w'} [AddCommMonoid V] [Module R V] [LeftComodule R H V]
  [AddCommMonoid W] [Module R W] [Module H W] [IsScalarTower R H W]
/-- Expansion of `ydBraidingInv` on a pure tensor. -/
theorem ydBraidingInv_tmul
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) (w : W) (v : V) :
    ydBraidingInv R H V W hS (w ⊗ₜ[R] v) =
      (comm R W V).toLinearMap (map (ydActRightMap R H W w ∘ₗ
        TauCeti.HopfAlgebra.inverseAntipode hS) LinearMap.id
          (LeftComodule.lcoact (R := R) (C := H) v)) := by
  have h : ∀ z : H ⊗[R] V, ((comm R W V).toLinearMap ∘ₗ (ydActMap R H W).rTensor V ∘ₗ
      ((assoc R H V W).trans (((comm R V W).lTensor H).trans (assoc R H W V).symm)).toLinearMap ∘ₗ
      (_root_.TensorProduct.mk R (H ⊗[R] V) W).flip w ∘ₗ
      (TauCeti.HopfAlgebra.inverseAntipode hS).rTensor V) z =
      (comm R W V).toLinearMap (map (ydActRightMap R H W w ∘ₗ
        TauCeti.HopfAlgebra.inverseAntipode hS) LinearMap.id z) := fun z ↦
    inductionOn z (fun _ _ ↦ by simp) (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])
  exact h (LeftComodule.lcoact (R := R) (C := H) v)
/-- Evaluation of `ydBraidingInv` on a homogeneous pure tensor. -/
theorem ydBraidingInv_tmul_of_lcoact
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) {v v₀ : V} {h : H}
    (hv : LeftComodule.lcoact (R := R) (C := H) v = h ⊗ₜ[R] v₀) (w : W) :
    ydBraidingInv R H V W hS (w ⊗ₜ[R] v) =
      v₀ ⊗ₜ[R] (TauCeti.HopfAlgebra.inverseAntipode hS h • w) := by
  rw [ydBraidingInv_tmul, hv]; simp
end
section
variable (V : Type w) (W : Type w') [AddCommMonoid V] [Module R V] [LeftComodule R H V]
  [AddCommMonoid W] [Module R W] [Module H W] [IsScalarTower R H W]
/-- Left inverse law $c_{V, W}^{-1} \circ c_{V, W} = \mathrm{id}_{V \otimes W}$. -/
theorem ydBraidingInv_comp_ydBraiding
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) :
    ydBraidingInv R H V W hS ∘ₗ ydBraiding R H V W = LinearMap.id :=
  _root_.TensorProduct.ext' fun v w ↦ by
    let F : H ⊗[R] (H ⊗[R] V) →ₗ[R] V ⊗[R] W := (comm R W V).toLinearMap ∘ₗ
      (ydActRightMap R H W w ∘ₗ LinearMap.mul' R H ∘ₗ
        (TauCeti.HopfAlgebra.inverseAntipode hS).rTensor H ∘ₗ (comm R H H).toLinearMap).rTensor V
      ∘ₗ (assoc R H H V).symm.toLinearMap
    have h1 : ydBraidingInv R H V W hS (ydBraiding R H V W (v ⊗ₜ[R] w)) =
        F ((LeftComodule.lcoact (R := R) (C := H) (M := V)).lTensor H
          (LeftComodule.lcoact (R := R) (C := H) v)) := by
      rw [ydBraiding_tmul]
      exact inductionOn (LeftComodule.lcoact (R := R) (C := H) v) (fun a v₀ ↦ by
        simp only [_root_.TensorProduct.map_tmul, ydActRightMap_apply, LinearMap.id_apply,
          ydBraidingInv_tmul, LinearMap.lTensor_tmul]
        exact inductionOn (LeftComodule.lcoact (R := R) (C := H) v₀)
          (fun b v₁ ↦ by simp [F, mul_smul])
          (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hx, hy]))
        (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])
    have h2 : F ((assoc R H H V).toLinearMap ((Coalgebra.comul (R := R)).rTensor V
          (LeftComodule.lcoact (R := R) (C := H) v))) = v ⊗ₜ[R] w := by
      have hm : ∀ z : H ⊗[R] V, F ((assoc R H H V).toLinearMap
            ((Coalgebra.comul (R := R)).rTensor V z)) =
          (_root_.TensorProduct.mk R V W).flip w ((lid R V).toLinearMap
            ((Coalgebra.counit (R := R)).rTensor V z)) := fun z ↦
        inductionOn z (fun a v₀ ↦ by
          simp only [F, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
            LinearEquiv.symm_apply_apply,
            TauCeti.HopfAlgebra.mul_inverseAntipode_rTensor_comm_comul_apply hS a,
            ydActRightMap_apply, algebraMap_smul, _root_.TensorProduct.comm_tmul,
            _root_.TensorProduct.lid_tmul, LinearMap.flip_apply, _root_.TensorProduct.mk_apply,
            tmul_smul, smul_tmul']) (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])
      rw [hm, LinearEquiv.coe_coe, LeftComodule.lid_rTensor_counit_lcoact]; rfl
    rw [LinearMap.comp_apply, LinearMap.id_apply, h1,
      ← LeftComodule.lcoassoc_apply (R := R) (C := H) v, ← LinearEquiv.coe_coe, h2]
/-- Right inverse law $c_{V, W} \circ c_{V, W}^{-1} = \mathrm{id}_{W \otimes V}$. -/
theorem ydBraiding_comp_ydBraidingInv
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) :
    ydBraiding R H V W ∘ₗ ydBraidingInv R H V W hS = LinearMap.id :=
  _root_.TensorProduct.ext' fun w v ↦ by
    let F : H ⊗[R] (H ⊗[R] V) →ₗ[R] W ⊗[R] V := (ydActRightMap R H W w ∘ₗ LinearMap.mul' R H ∘ₗ
        (TauCeti.HopfAlgebra.inverseAntipode hS).lTensor H ∘ₗ
          (comm R H H).toLinearMap).rTensor V ∘ₗ (assoc R H H V).symm.toLinearMap
    have h1 : ydBraiding R H V W (ydBraidingInv R H V W hS (w ⊗ₜ[R] v)) =
        F ((LeftComodule.lcoact (R := R) (C := H) (M := V)).lTensor H
          (LeftComodule.lcoact (R := R) (C := H) v)) := by
      rw [ydBraidingInv_tmul]
      exact inductionOn (LeftComodule.lcoact (R := R) (C := H) v) (fun a v₀ ↦ by
        simp only [_root_.TensorProduct.map_tmul, LinearMap.comp_apply, ydActRightMap_apply,
          LinearMap.id_apply, LinearEquiv.coe_coe, _root_.TensorProduct.comm_tmul,
          ydBraiding_tmul, LinearMap.lTensor_tmul]
        exact inductionOn (LeftComodule.lcoact (R := R) (C := H) v₀)
          (fun b v₁ ↦ by simp [F, mul_smul])
          (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hx, hy]))
        (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])
    have h2 : F ((assoc R H H V).toLinearMap ((Coalgebra.comul (R := R)).rTensor V
          (LeftComodule.lcoact (R := R) (C := H) v))) = w ⊗ₜ[R] v := by
      have hm : ∀ z : H ⊗[R] V, F ((assoc R H H V).toLinearMap
            ((Coalgebra.comul (R := R)).rTensor V z)) =
          _root_.TensorProduct.mk R W V w ((lid R V).toLinearMap
            ((Coalgebra.counit (R := R)).rTensor V z)) := fun z ↦
        inductionOn z (fun a v₀ ↦ by
          simp only [F, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
            LinearEquiv.symm_apply_apply,
            TauCeti.HopfAlgebra.mul_inverseAntipode_lTensor_comm_comul_apply hS a,
            ydActRightMap_apply, algebraMap_smul, _root_.TensorProduct.lid_tmul,
            _root_.TensorProduct.mk_apply, smul_tmul', tmul_smul])
          (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])
      rw [hm, LinearEquiv.coe_coe, LeftComodule.lid_rTensor_counit_lcoact]; rfl
    rw [LinearMap.comp_apply, LinearMap.id_apply, h1,
      ← LeftComodule.lcoassoc_apply (R := R) (C := H) v, ← LinearEquiv.coe_coe, h2]
/-- Invertible braiding linear equivalence $c_{V, W} \colon V \otimes_R W \simeq_R W \otimes_R V$
for any Hopf algebra $H$ with bijective antipode. -/
noncomputable def ydBraidingEquiv (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) :
    (V ⊗[R] W) ≃ₗ[R] (W ⊗[R] V) :=
  LinearEquiv.ofLinearMap (ydBraiding R H V W) (ydBraidingInv R H V W hS)
    (ydBraiding_comp_ydBraidingInv R H V W hS) (ydBraidingInv_comp_ydBraiding R H V W hS)
@[simp] theorem ydBraidingEquiv_toLinearMap
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) :
    (ydBraidingEquiv R H V W hS).toLinearMap = ydBraiding R H V W := (rfl)
@[simp] theorem ydBraidingEquiv_symm_toLinearMap
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) :
    (ydBraidingEquiv R H V W hS).symm.toLinearMap = ydBraidingInv R H V W hS := (rfl)
end
@[simp, grind =] theorem ydBraidingEquiv_apply {V W} [AddCommMonoid V] [Module R V]
    [LeftComodule R H V] [AddCommMonoid W] [Module R W] [Module H W] [IsScalarTower R H W]
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) (x : V ⊗[R] W) :
    ydBraidingEquiv R H V W hS x = ydBraiding R H V W x := (rfl)
@[simp, grind =] theorem ydBraidingEquiv_symm_apply {V W} [AddCommMonoid V] [Module R V]
    [LeftComodule R H V] [AddCommMonoid W] [Module R W] [Module H W] [IsScalarTower R H W]
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) (y : W ⊗[R] V) :
    (ydBraidingEquiv R H V W hS).symm y = ydBraidingInv R H V W hS y := (rfl)

end InverseBraiding

section NicholsBridge

section
variable (R : Type u) (H : Type v) [CommSemiring R] [Semiring H] [HopfAlgebra R H]
/-- Canonical `NicholsAlgebra.BraidedVectorSpace R V` structure attached to any left-left
Yetter–Drinfeld module over a Hopf algebra $H$ with bijective antipode. -/
@[instance_reducible]
noncomputable def LeftYetterDrinfeldModule.toBraidedVectorSpace (V : Type w) [AddCommMonoid V]
    [Module R V] [Module H V] [IsScalarTower R H V] [LeftComodule R H V]
    [LeftYetterDrinfeldModule R H V]
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) :
    NicholsAlgebra.BraidedVectorSpace R V where
  braid := ydBraidingEquiv R H V V hS; braid_eq := ydBraiding_yangBaxter R H V V V
@[simp] theorem LeftYetterDrinfeldModule.toBraidedVectorSpace_braid (V : Type w) [AddCommMonoid V]
    [Module R V] [Module H V] [IsScalarTower R H V] [LeftComodule R H V]
    [LeftYetterDrinfeldModule R H V]
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) :
    (LeftYetterDrinfeldModule.toBraidedVectorSpace R H V hS).braid =
      ydBraidingEquiv R H V V hS := (rfl)
/-- Every `LeftYetterDrinfeldHom` is a braided linear map for `toBraidedVectorSpace`. -/
theorem LeftYetterDrinfeldHom.isBraidedLinearMap {V : Type w} {W : Type w'} [AddCommMonoid V]
    [Module R V] [Module H V] [IsScalarTower R H V] [LeftComodule R H V]
    [LeftYetterDrinfeldModule R H V] [AddCommMonoid W] [Module R W] [Module H W]
    [IsScalarTower R H W] [LeftComodule R H W] [LeftYetterDrinfeldModule R H W]
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H))
    (f : LeftYetterDrinfeldHom R H V W) :
    let := LeftYetterDrinfeldModule.toBraidedVectorSpace R H V hS
    let := LeftYetterDrinfeldModule.toBraidedVectorSpace R H W hS
    NicholsAlgebra.IsBraidedLinearMap R (f.toLinearMap.restrictScalars R) := by
  let := LeftYetterDrinfeldModule.toBraidedVectorSpace R H V hS
  let := LeftYetterDrinfeldModule.toBraidedVectorSpace R H W hS
  rw [NicholsAlgebra.isBraidedLinearMap_iff]; exact ydBraiding_natural R H f f
end
/-- Woronowicz braided Nichols algebra $\mathfrak{B}(V)$ attached to a left-left Yetter–Drinfeld
module $V$ over a $K$-Hopf algebra $H$ with bijective antipode. -/
abbrev HopfYDNicholsAlgebra (K : Type u) (H : Type v) (V : Type w) [Field K] [Ring H]
    [HopfAlgebra K H] [AddCommGroup V] [Module K V] [Module H V] [IsScalarTower K H V]
    [LeftComodule K H V] [LeftYetterDrinfeldModule K H V]
    (hS : Function.Bijective (HopfAlgebra.antipode K : H →ₗ[K] H)) : Type (max u w) :=
  let _ := LeftYetterDrinfeldModule.toBraidedVectorSpace K H V hS
  NicholsAlgebra.BraidedNicholsAlgebra K V

end NicholsBridge

section YetterDrinfeldCategory

/-- Bundled category ${}^H_H\mathcal{YD}$ of left-left Yetter–Drinfeld modules over an
$R$-bialgebra $H$. -/
structure YetterDrinfeldCat (R : Type u) (H : Type v) [CommRing R] [Ring H] [Bialgebra R H] where
  /-- Underlying carrier type. -/
  carrier : Type u
  [isAddCommGroup : AddCommGroup carrier]
  [isModuleR : Module R carrier]
  [isModuleH : Module H carrier]
  [isScalarTower : IsScalarTower R H carrier]
  [isLeftComodule : LeftComodule R H carrier]
  [isYD : LeftYetterDrinfeldModule R H carrier]

namespace YetterDrinfeldCat

section

variable {R : Type u} {H : Type v} [CommRing R] [Ring H] [Bialgebra R H]
instance : CoeSort (YetterDrinfeldCat R H) (Type u) := ⟨YetterDrinfeldCat.carrier⟩
attribute [instance] isAddCommGroup isModuleR isModuleH isScalarTower isLeftComodule isYD
/-- Construct an object of `YetterDrinfeldCat R H` from a carrier with YD instances. -/
abbrev of (V : Type u) [AddCommGroup V] [Module R V] [Module H V] [IsScalarTower R H V]
    [LeftComodule R H V] [LeftYetterDrinfeldModule R H V] : YetterDrinfeldCat R H := ⟨V⟩
/-- Category structure on `YetterDrinfeldCat R H`. -/
instance instCategory : Category.{u, max (u + 1) v} (YetterDrinfeldCat R H) where
  Hom X Y := LeftYetterDrinfeldHom R H X Y; id X := LeftYetterDrinfeldHom.id R H X
  comp f g := g.comp f; id_comp _ := LeftYetterDrinfeldHom.ext fun _ ↦ by simp
  comp_id _ := LeftYetterDrinfeldHom.ext fun _ ↦ by simp
  assoc _ _ _ := LeftYetterDrinfeldHom.ext fun _ ↦ by simp
/-- View a categorical morphism in `YetterDrinfeldCat R H` as a `LeftYetterDrinfeldHom`. -/
@[expose] def toYD {X Y : YetterDrinfeldCat R H} (f : X ⟶ Y) : LeftYetterDrinfeldHom R H X Y := f
/-- View a `LeftYetterDrinfeldHom` as a morphism in `YetterDrinfeldCat R H`. -/
@[expose] def ofYD {X Y : YetterDrinfeldCat R H} (f : LeftYetterDrinfeldHom R H X Y) : X ⟶ Y := f
@[ext] theorem hom_ext {X Y : YetterDrinfeldCat R H} {f g : X ⟶ Y}
    (h : ∀ x : X, toYD f x = toYD g x) : f = g := LeftYetterDrinfeldHom.ext h
@[simp] theorem toYD_ofYD {X Y : YetterDrinfeldCat R H} (f : LeftYetterDrinfeldHom R H X Y) :
    toYD (ofYD f) = f := rfl
@[simp] theorem ofYD_toYD {X Y : YetterDrinfeldCat R H} (f : X ⟶ Y) : ofYD (toYD f) = f := rfl
@[simp] theorem toYD_id (X : YetterDrinfeldCat R H) :
    toYD (𝟙 X) = LeftYetterDrinfeldHom.id R H X := rfl
@[simp] theorem toYD_comp {X Y Z : YetterDrinfeldCat R H} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toYD (f ≫ g) = (toYD g).comp (toYD f) := rfl
variable (R H) in
/-- Faithful forgetful functor ${}^H_H\mathcal{YD} \to \mathrm{Mod}_R$. -/
@[expose] def forgetToModule : YetterDrinfeldCat R H ⥤ ModuleCat.{u} R where
  obj X := ModuleCat.of R X
  map f := ModuleCat.ofHom ((toYD f).toLinearMap.restrictScalars R)
  map_id _ := by ext x; simp
  map_comp _ _ := by ext x; simp
instance instFaithfulForgetToModule : (forgetToModule R H).Faithful where
  map_injective {X Y} _ _ h := hom_ext fun x ↦
    congrArg (fun φ : (forgetToModule R H).obj X ⟶ (forgetToModule R H).obj Y ↦ φ.hom x) h
theorem assoc_lcoact (X Y Z : YetterDrinfeldCat R H) :
    let := leftComoduleTensor R H X Y; let := leftComoduleTensor R H Y Z
    let := leftComoduleTensor R H (Tensor R H X Y) Z
    let := leftComoduleTensor R H X (Tensor R H Y Z)
    ((TauCeti.BialgebraModule.assoc R H X Y Z).toLinearMap.restrictScalars R).lTensor H ∘ₗ
        LeftComodule.lcoact (R := R) (C := H) = LeftComodule.lcoact (R := R) (C := H) ∘ₗ
        (TauCeti.BialgebraModule.assoc R H X Y Z).toLinearMap.restrictScalars R := by
  let := leftComoduleTensor R H X Y; let := leftComoduleTensor R H Y Z
  let := leftComoduleTensor R H (Tensor R H X Y) Z
  let := leftComoduleTensor R H X (Tensor R H Y Z)
  refine LinearMap.ext fun t ↦ ?_; induction t using Tensor.inductionOn with
  | hadd _ _ hx hy => simp only [map_add, hx, hy]
  | htmul xy z =>
    induction xy using Tensor.inductionOn with
    | hadd _ _ hx hy => simp only [TauCeti.BialgebraModule.add_tmul, map_add, hx, hy]
    | htmul x y =>
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe,
        assoc_tmul, leftComoduleTensor_lcoact_apply, tensorEquiv_tmul, leftTensorCoact,
        _root_.TensorProduct.map_tmul]
      exact inductionOn (LeftComodule.lcoact (R := R) (C := H) x) (fun a x₀ ↦
        inductionOn (LeftComodule.lcoact (R := R) (C := H) y) (fun b y₀ ↦
          inductionOn (LeftComodule.lcoact (R := R) (C := H) z)
            (fun c z₀ ↦ by simp [tensorEquiv_symm_tmul, mul_assoc])
            (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hx, hy]))
          (fun _ _ hx hy ↦ by simp only [tmul_add, add_tmul, map_add, hx, hy]))
        (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hx, hy])
theorem lid_lcoact (X : YetterDrinfeldCat R H) :
    let := leftComoduleTrivial R H; let := leftComoduleTensor R H (Trivial R H) X
    ((TauCeti.BialgebraModule.lid R H X).toLinearMap.restrictScalars R).lTensor H ∘ₗ
        LeftComodule.lcoact (R := R) (C := H) = LeftComodule.lcoact (R := R) (C := H) ∘ₗ
        (TauCeti.BialgebraModule.lid R H X).toLinearMap.restrictScalars R := by
  let := leftComoduleTrivial R H; let := leftComoduleTensor R H (Trivial R H) X
  refine LinearMap.ext fun t ↦ ?_; induction t using Tensor.inductionOn with
  | hadd _ _ hx hy => simp only [map_add, hx, hy]
  | htmul r x =>
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe,
      lid_tmul, leftComoduleTensor_lcoact_apply, tensorEquiv_tmul, leftTensorCoact,
      _root_.TensorProduct.map_tmul, leftComoduleTrivial_lcoact_apply, map_smul]
    exact inductionOn (LeftComodule.lcoact (R := R) (C := H) x)
      (fun a x₀ ↦ by simp [tmul_smul])
      (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, smul_add, hx, hy])
theorem rid_lcoact (X : YetterDrinfeldCat R H) :
    let := leftComoduleTrivial R H; let := leftComoduleTensor R H X (Trivial R H)
    ((TauCeti.BialgebraModule.rid R H X).toLinearMap.restrictScalars R).lTensor H ∘ₗ
        LeftComodule.lcoact (R := R) (C := H) = LeftComodule.lcoact (R := R) (C := H) ∘ₗ
        (TauCeti.BialgebraModule.rid R H X).toLinearMap.restrictScalars R := by
  let := leftComoduleTrivial R H; let := leftComoduleTensor R H X (Trivial R H)
  refine LinearMap.ext fun t ↦ ?_; induction t using Tensor.inductionOn with
  | hadd _ _ hx hy => simp only [map_add, hx, hy]
  | htmul x r =>
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe,
      rid_tmul, leftComoduleTensor_lcoact_apply, tensorEquiv_tmul, leftTensorCoact,
      _root_.TensorProduct.map_tmul, leftComoduleTrivial_lcoact_apply, map_smul]
    exact inductionOn (LeftComodule.lcoact (R := R) (C := H) x)
      (fun a x₀ ↦ by simp [tmul_smul])
      (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, smul_add, hx, hy])
/-- Monoidal category structure data on `YetterDrinfeldCat R H`. -/
noncomputable instance instMonoidalCategoryStruct :
    MonoidalCategoryStruct (YetterDrinfeldCat R H) where
  tensorObj X Y :=
    let := leftComoduleTensor R H X Y; let := leftYetterDrinfeldModuleTensor R H X Y
    of (Tensor R H X Y)
  whiskerLeft X _ _ g :=
    ofYD (LeftYetterDrinfeldHom.tensorMap (LeftYetterDrinfeldHom.id R H X) (toYD g))
  whiskerRight f Y :=
    ofYD (LeftYetterDrinfeldHom.tensorMap (toYD f) (LeftYetterDrinfeldHom.id R H Y))
  tensorHom f g := ofYD (LeftYetterDrinfeldHom.tensorMap (toYD f) (toYD g))
  tensorUnit := let := leftComoduleTrivial R H; let := leftYetterDrinfeldModuleTrivial R H
    of (Trivial R H)
  associator X Y Z := let := leftComoduleTensor R H X Y; let := leftComoduleTensor R H Y Z
    let := leftComoduleTensor R H (Tensor R H X Y) Z
    let := leftComoduleTensor R H X (Tensor R H Y Z)
    { hom := ofYD ⟨(TauCeti.BialgebraModule.assoc R H X Y Z).toLinearMap, assoc_lcoact X Y Z⟩
      inv := ofYD ⟨(TauCeti.BialgebraModule.assoc R H X Y Z).symm.toLinearMap,
        lcoact_symm_of_equiv (TauCeti.BialgebraModule.assoc R H X Y Z) (assoc_lcoact X Y Z)⟩
      hom_inv_id := hom_ext fun _ ↦ (by simp), inv_hom_id := hom_ext fun _ ↦ (by simp) }
  leftUnitor X := let := leftComoduleTrivial R H; let := leftComoduleTensor R H (Trivial R H) X
    { hom := ofYD ⟨(TauCeti.BialgebraModule.lid R H X).toLinearMap, lid_lcoact X⟩
      inv := ofYD ⟨(TauCeti.BialgebraModule.lid R H X).symm.toLinearMap,
        lcoact_symm_of_equiv (TauCeti.BialgebraModule.lid R H X) (lid_lcoact X)⟩
      hom_inv_id := hom_ext fun _ ↦ (by simp), inv_hom_id := hom_ext fun _ ↦ (by simp) }
  rightUnitor X := let := leftComoduleTrivial R H; let := leftComoduleTensor R H X (Trivial R H)
    { hom := ofYD ⟨(TauCeti.BialgebraModule.rid R H X).toLinearMap, rid_lcoact X⟩
      inv := ofYD ⟨(TauCeti.BialgebraModule.rid R H X).symm.toLinearMap,
        lcoact_symm_of_equiv (TauCeti.BialgebraModule.rid R H X) (rid_lcoact X)⟩
      hom_inv_id := hom_ext fun _ ↦ (by simp), inv_hom_id := hom_ext fun _ ↦ (by simp) }
@[simp] theorem toYD_whiskerLeft (X : YetterDrinfeldCat R H) {Y₁ Y₂ : YetterDrinfeldCat R H}
    (g : Y₁ ⟶ Y₂) : toYD (X ◁ g) =
      LeftYetterDrinfeldHom.tensorMap (LeftYetterDrinfeldHom.id R H X) (toYD g) := rfl
@[simp] theorem toYD_whiskerRight {X₁ X₂ : YetterDrinfeldCat R H} (f : X₁ ⟶ X₂)
    (Y : YetterDrinfeldCat R H) : toYD (f ▷ Y) =
      LeftYetterDrinfeldHom.tensorMap (toYD f) (LeftYetterDrinfeldHom.id R H Y) := rfl
/-- Monoidal category structure on `YetterDrinfeldCat R H`, induced along `forgetToModule`. -/
noncomputable instance instMonoidalCategory : MonoidalCategory (YetterDrinfeldCat R H) :=
  Monoidal.induced (forgetToModule R H)
    { μIso := fun X Y ↦ (tensorEquiv R H X Y).symm.toModuleIso
      whiskerLeft_eq := fun _ _ _ g ↦ by
        ext x; exact (LinearEquiv.eq_symm_apply _).mpr <|
          tensorEquiv_tensorMap R H LinearMap.id (toYD g).toLinearMap x
      whiskerRight_eq := fun f _ ↦ by
        ext x; exact (LinearEquiv.eq_symm_apply _).mpr <|
          tensorEquiv_tensorMap R H (toYD f).toLinearMap LinearMap.id x
      tensorHom_eq := fun f g ↦ by
        ext x; exact (LinearEquiv.eq_symm_apply _).mpr <|
          tensorEquiv_tensorMap R H (toYD f).toLinearMap (toYD g).toLinearMap x
      εIso := (trivialEquiv R H).symm.toModuleIso
      associator_eq := fun X Y Z ↦ by
        ext x; exact (LinearEquiv.eq_symm_apply _).mpr (tensorEquiv_assoc R H X Y Z x)
      leftUnitor_eq := fun X ↦ by ext x; exact lid_apply R H X x
      rightUnitor_eq := fun X ↦ by ext x; exact rid_apply R H X x }
end

section
variable {R : Type u} {H : Type v} [CommRing R] [Ring H] [HopfAlgebra R H]
  (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H))
private noncomputable def ydCatBraiding (X Y : YetterDrinfeldCat R H) : X ⊗ Y ≅ Y ⊗ X :=
  let := leftComoduleTensor R H X Y; let := leftComoduleTensor R H Y X
  let eXY := tensorEquiv R H X.carrier Y.carrier; let eYX := tensorEquiv R H Y.carrier X.carrier
  let fwd := ydBraidingHom R H X.carrier Y.carrier
  let bwd : Tensor R H Y X →ₗ[H] Tensor R H X Y :=
    { toFun := fun t ↦ eXY.symm (ydBraidingInv R H X Y hS (eYX t))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun h t ↦ eXY.injective (by
        have hinv : ∀ z, ydBraidingInv R H X Y hS (eYX (fwd z)) = eXY z := fun z ↦ by
          simpa [eXY, eYX, fwd] using LinearMap.congr_fun
            (ydBraidingInv_comp_ydBraiding R H X Y hS) (eXY z)
        have hfwd : fwd (eXY.symm (ydBraidingInv R H X Y hS (eYX t))) = t := eYX.injective (by
          simpa [eXY, eYX, fwd] using LinearMap.congr_fun
            (ydBraiding_comp_ydBraidingInv R H X Y hS) (eYX t))
        have h0 := congrArg (fun z ↦ ydBraidingInv R H X Y hS (eYX z))
          (fwd.map_smul h (eXY.symm (ydBraidingInv R H X Y hS (eYX t))))
        rw [LeftYetterDrinfeldHom.coe_toLinearMap, hinv, hfwd] at h0
        rw [RingHom.id_apply, eXY.apply_symm_apply]; exact h0.symm) }
  let eqv : Tensor R H X Y ≃ₗ[H] Tensor R H Y X := LinearEquiv.ofLinearMap fwd.toLinearMap bwd
    (LinearMap.ext fun t ↦ eYX.injective (by
      have h := LinearMap.congr_fun (ydBraiding_comp_ydBraidingInv R H X Y hS) (eYX t)
      simpa only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
        LeftYetterDrinfeldHom.coe_toLinearMap, bwd, fwd, eXY, eYX, tensorEquiv_ydBraidingHom,
        LinearEquiv.apply_symm_apply] using h))
    (LinearMap.ext fun t ↦ eXY.injective (by
      have h := LinearMap.congr_fun (ydBraidingInv_comp_ydBraiding R H X Y hS) (eXY t)
      simpa only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
        LeftYetterDrinfeldHom.coe_toLinearMap, bwd, fwd, eXY, eYX, tensorEquiv_ydBraidingHom,
        LinearEquiv.apply_symm_apply] using h))
  { hom := ofYD fwd
    inv := ofYD ⟨eqv.symm.toLinearMap, lcoact_symm_of_equiv eqv fwd.map_lcoact'⟩
    hom_inv_id := hom_ext fun t ↦ eqv.symm_apply_apply t
    inv_hom_id := hom_ext fun t ↦ eqv.apply_symm_apply t }
private lemma toYD_ydCatBraiding_hom (X Y : YetterDrinfeldCat R H) :
    let := leftComoduleTensor R H X Y; let := leftComoduleTensor R H Y X
    toYD (ydCatBraiding hS X Y).hom = ydBraidingHom R H X Y := (rfl)
private lemma ydCat_naturality_right (X : YetterDrinfeldCat R H)
    {Y₁ Y₂ : YetterDrinfeldCat R H} (g : Y₁ ⟶ Y₂) :
    (X ◁ g) ≫ (ydCatBraiding hS X Y₂).hom = (ydCatBraiding hS X Y₁).hom ≫ (g ▷ X) := by
  let := leftComoduleTensor R H X Y₁; let := leftComoduleTensor R H X Y₂
  let := leftComoduleTensor R H Y₁ X; let := leftComoduleTensor R H Y₂ X
  refine hom_ext fun t ↦ (tensorEquiv R H Y₂ X).injective ?_
  have h := LinearMap.congr_fun (ydBraiding_natural R H (LeftYetterDrinfeldHom.id R H X)
    (toYD g)) (tensorEquiv R H X Y₁ t)
  rw [toYD_comp, toYD_comp, LeftYetterDrinfeldHom.comp_apply, LeftYetterDrinfeldHom.comp_apply,
    toYD_whiskerLeft, toYD_whiskerRight, toYD_ydCatBraiding_hom, toYD_ydCatBraiding_hom,
    LeftYetterDrinfeldHom.tensorMap_apply, LeftYetterDrinfeldHom.tensorMap_apply,
    tensorEquiv_ydBraidingHom, tensorEquiv_tensorMap, tensorEquiv_tensorMap,
    tensorEquiv_ydBraidingHom]
  simpa only [LinearMap.comp_apply, LeftYetterDrinfeldHom.id_toLinearMap] using h
private lemma ydCat_naturality_left {X₁ X₂ : YetterDrinfeldCat R H} (f : X₁ ⟶ X₂)
    (Y : YetterDrinfeldCat R H) :
    (f ▷ Y) ≫ (ydCatBraiding hS X₂ Y).hom = (ydCatBraiding hS X₁ Y).hom ≫ (Y ◁ f) := by
  let := leftComoduleTensor R H X₁ Y; let := leftComoduleTensor R H X₂ Y
  let := leftComoduleTensor R H Y X₁; let := leftComoduleTensor R H Y X₂
  refine hom_ext fun t ↦ (tensorEquiv R H Y X₂).injective ?_
  have h := LinearMap.congr_fun (ydBraiding_natural R H (toYD f)
    (LeftYetterDrinfeldHom.id R H Y)) (tensorEquiv R H X₁ Y t)
  rw [toYD_comp, toYD_comp, LeftYetterDrinfeldHom.comp_apply, LeftYetterDrinfeldHom.comp_apply,
    toYD_whiskerLeft, toYD_whiskerRight, toYD_ydCatBraiding_hom, toYD_ydCatBraiding_hom,
    LeftYetterDrinfeldHom.tensorMap_apply, LeftYetterDrinfeldHom.tensorMap_apply,
    tensorEquiv_ydBraidingHom, tensorEquiv_tensorMap, tensorEquiv_tensorMap,
    tensorEquiv_ydBraidingHom]
  simpa only [LinearMap.comp_apply, LeftYetterDrinfeldHom.id_toLinearMap] using h
private lemma tensorEquiv_toYD_braiding (X Y : YetterDrinfeldCat R H) (t : (X ⊗ Y).carrier) :
    tensorEquiv R H Y.carrier X.carrier (toYD (ydCatBraiding hS X Y).hom t) =
      ydBraiding R H X.carrier Y.carrier (tensorEquiv R H X.carrier Y.carrier t) := by
  let := leftComoduleTensor R H X.carrier Y.carrier
  let := leftComoduleTensor R H Y.carrier X.carrier
  rw [toYD_ydCatBraiding_hom, tensorEquiv_ydBraidingHom]
private lemma toYD_ydCatBraiding_tmul (X Y : YetterDrinfeldCat R H) (x : X.carrier)
    (y : Y.carrier) : toYD (ydCatBraiding hS X Y).hom (tmul R H x y) =
      (tensorEquiv R H Y.carrier X.carrier).symm
        (ydBraiding R H X.carrier Y.carrier (x ⊗ₜ[R] y)) :=
  (LinearEquiv.eq_symm_apply _).mpr <| by rw [tensorEquiv_toYD_braiding, tensorEquiv_tmul]
private lemma ydCat_hexagon_forward (X Y Z : YetterDrinfeldCat R H) :
    (α_ X Y Z).hom ≫ (ydCatBraiding hS X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      ((ydCatBraiding hS X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫
        (Y ◁ (ydCatBraiding hS X Z).hom) := by
  refine hom_ext fun t ↦ ?_; induction t using Tensor.inductionOn with
  | hadd _ _ hx hy => simp only [map_add, hx, hy]
  | htmul xy z =>
    induction xy using Tensor.inductionOn with
    | hadd _ _ hx hy => simp only [TauCeti.BialgebraModule.add_tmul, map_add, hx, hy]
    | htmul x y =>
      let eZX := tensorEquiv R H Z.carrier X.carrier
      let eYX := tensorEquiv R H Y.carrier X.carrier
      let eYZX := tensorEquiv R H Y.carrier (Tensor R H Z.carrier X.carrier)
      let eYZX' := tensorEquiv R H (Tensor R H Y.carrier Z.carrier) X.carrier
      apply eYZX.injective; apply (eZX.lTensor Y.carrier).injective
      have h := congrArg (assoc R Y.carrier Z.carrier X.carrier)
        (ydBraiding_hexagon_right R H x y z)
      simp only [LinearEquiv.coe_coe, LinearMap.comp_apply, _root_.TensorProduct.assoc_symm_tmul,
        LinearMap.rTensor_tmul, LinearEquiv.apply_symm_apply] at h
      have hL : ∀ u : Tensor R H Y.carrier Z.carrier ⊗[R] X.carrier,
          eZX.lTensor Y.carrier (eYZX (TauCeti.BialgebraModule.assoc R H Y.carrier Z.carrier
            X.carrier (eYZX'.symm u))) = assoc R Y.carrier Z.carrier X.carrier
              ((tensorEquiv R H Y.carrier Z.carrier).toLinearMap.rTensor X.carrier u) :=
        fun u ↦ inductionOn u (fun yz x₀ ↦ by
          induction yz using Tensor.inductionOn with
          | hadd _ _ hx hy => simp only [add_tmul, map_add, hx, hy]
          | htmul y₀ z₀ => simp [eZX, eYZX, eYZX'])
          (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])
      have hR : ∀ u : Y.carrier ⊗[R] X.carrier,
          eZX.lTensor Y.carrier (eYZX (TauCeti.BialgebraModule.tensorMap R H LinearMap.id
            (toYD (ydCatBraiding hS X Z).hom).toLinearMap (TauCeti.BialgebraModule.assoc R H
              Y.carrier X.carrier Z.carrier (tmul R H (eYX.symm u) z)))) =
          (ydBraiding R H X.carrier Z.carrier).lTensor Y.carrier
            (assoc R Y.carrier X.carrier Z.carrier (u ⊗ₜ[R] z)) := fun u ↦ inductionOn u
        (fun y₀ x₀ ↦ by simp [eZX, eYZX, eYX, tensorEquiv_symm_tmul, tensorEquiv_toYD_braiding])
        (fun _ _ hx hy ↦ by
          simp only [add_tmul, TauCeti.BialgebraModule.add_tmul, map_add, hx, hy])
      refine Eq.trans (congrArg (fun u ↦ eZX.lTensor Y.carrier (eYZX u)) ?_)
        (((hL _).trans (h.trans (hR _).symm)).trans
          (congrArg (fun u ↦ eZX.lTensor Y.carrier (eYZX u)) ?_))
      · change TauCeti.BialgebraModule.assoc R H Y.carrier Z.carrier X.carrier
          (toYD (ydCatBraiding hS X (Y ⊗ Z)).hom (TauCeti.BialgebraModule.assoc R H X.carrier
            Y.carrier Z.carrier (tmul R H (tmul R H x y) z))) = _
        rw [assoc_tmul, toYD_ydCatBraiding_tmul hS X (Y ⊗ Z) x (tmul R H y z)]; rfl
      · symm; change TauCeti.BialgebraModule.tensorMap R H LinearMap.id
          (toYD (ydCatBraiding hS X Z).hom).toLinearMap (TauCeti.BialgebraModule.assoc R H
            Y.carrier X.carrier Z.carrier (TauCeti.BialgebraModule.tensorMap R H
              (toYD (ydCatBraiding hS X Y).hom).toLinearMap LinearMap.id
              (tmul R H (tmul R H x y) z))) = _
        rw [TauCeti.BialgebraModule.tensorMap_tmul, LinearMap.id_apply,
          LeftYetterDrinfeldHom.coe_toLinearMap, toYD_ydCatBraiding_tmul hS X Y x y]
private lemma ydCat_hexagon_reverse (X Y Z : YetterDrinfeldCat R H) :
    (α_ X Y Z).inv ≫ (ydCatBraiding hS (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      (X ◁ (ydCatBraiding hS Y Z).hom) ≫ (α_ X Z Y).inv ≫
        ((ydCatBraiding hS X Z).hom ▷ Y) := by
  let := leftComoduleTensor R H X.carrier Y.carrier
  refine hom_ext fun t ↦ ?_; induction t using Tensor.inductionOn with
  | hadd _ _ hx hy => simp only [map_add, hx, hy]
  | htmul x yz =>
    induction yz using Tensor.inductionOn with
    | hadd _ _ hx hy => simp only [TauCeti.BialgebraModule.tmul_add, map_add, hx, hy]
    | htmul y z =>
      let eZX := tensorEquiv R H Z.carrier X.carrier
      let eZY := tensorEquiv R H Z.carrier Y.carrier
      let eZXY := tensorEquiv R H (Tensor R H Z.carrier X.carrier) Y.carrier
      let eZXY' := tensorEquiv R H Z.carrier (Tensor R H X.carrier Y.carrier)
      apply eZXY.injective; apply (eZX.rTensor Y.carrier).injective
      have h := congrArg (assoc R Z.carrier X.carrier Y.carrier).symm
        (ydBraiding_hexagon_left R H x y z)
      simp only [LinearEquiv.coe_coe, LinearMap.comp_apply, LinearMap.lTensor_tmul,
        LinearEquiv.symm_apply_apply] at h
      have hL : ∀ u : Z.carrier ⊗[R] Tensor R H X.carrier Y.carrier,
          eZX.rTensor Y.carrier (eZXY ((TauCeti.BialgebraModule.assoc R H Z.carrier X.carrier
            Y.carrier).symm (eZXY'.symm u))) = (assoc R Z.carrier X.carrier Y.carrier).symm
              ((tensorEquiv R H X.carrier Y.carrier).toLinearMap.lTensor Z.carrier u) :=
        fun u ↦ inductionOn u (fun z₀ xy₀ ↦ by
          induction xy₀ using Tensor.inductionOn with
          | hadd _ _ hx hy => simp only [tmul_add, map_add, hx, hy]
          | htmul x₀ y₀ => simp [eZX, eZXY, eZXY'])
          (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])
      have hL' : (tensorEquiv R H X.carrier Y.carrier).toLinearMap.lTensor Z.carrier
            (ydBraiding R H (Tensor R H X.carrier Y.carrier) Z.carrier (tmul R H x y ⊗ₜ[R] z)) =
          map (ydActRightMap R H Z.carrier z) LinearMap.id
            (leftTensorCoact R H X.carrier Y.carrier (x ⊗ₜ[R] y)) := by
        rw [ydBraiding_tmul, leftComoduleTensor_lcoact_apply, tensorEquiv_tmul]
        exact inductionOn (leftTensorCoact R H X.carrier Y.carrier (x ⊗ₜ[R] y)) (fun a xy₀ ↦
          inductionOn xy₀ (fun x₀ y₀ ↦ by simp)
            (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hx, hy]))
          (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])
      have hR : ∀ u : Z.carrier ⊗[R] Y.carrier,
          eZX.rTensor Y.carrier (eZXY (TauCeti.BialgebraModule.tensorMap R H
            (toYD (ydCatBraiding hS X Z).hom).toLinearMap LinearMap.id
            ((TauCeti.BialgebraModule.assoc R H X.carrier Z.carrier Y.carrier).symm
              (tmul R H x (eZY.symm u))))) =
          (ydBraiding R H X.carrier Z.carrier).rTensor Y.carrier
            ((assoc R X.carrier Z.carrier Y.carrier).symm (x ⊗ₜ[R] u)) := fun u ↦ inductionOn u
        (fun z₀ y₀ ↦ by simp [eZX, eZXY, eZY, tensorEquiv_symm_tmul, tensorEquiv_toYD_braiding])
        (fun _ _ hx hy ↦ by
          simp only [tmul_add, TauCeti.BialgebraModule.tmul_add, map_add, hx, hy])
      have hL'' := (hL _).trans (congrArg (assoc R Z.carrier X.carrier Y.carrier).symm hL')
      refine Eq.trans (congrArg (fun u ↦ eZX.rTensor Y.carrier (eZXY u)) ?_)
        (((hL'').trans (h.trans (hR _).symm)).trans
          (congrArg (fun u ↦ eZX.rTensor Y.carrier (eZXY u)) ?_))
      · change (TauCeti.BialgebraModule.assoc R H Z.carrier X.carrier Y.carrier).symm
          (toYD (ydCatBraiding hS (X ⊗ Y) Z).hom ((TauCeti.BialgebraModule.assoc R H X.carrier
            Y.carrier Z.carrier).symm (tmul R H x (tmul R H y z)))) = _
        rw [assoc_symm_tmul, toYD_ydCatBraiding_tmul hS (X ⊗ Y) Z (tmul R H x y) z]; rfl
      · symm; change TauCeti.BialgebraModule.tensorMap R H
          (toYD (ydCatBraiding hS X Z).hom).toLinearMap LinearMap.id
          ((TauCeti.BialgebraModule.assoc R H X.carrier Z.carrier Y.carrier).symm
            (TauCeti.BialgebraModule.tensorMap R H LinearMap.id
              (toYD (ydCatBraiding hS Y Z).hom).toLinearMap (tmul R H x (tmul R H y z)))) = _
        rw [TauCeti.BialgebraModule.tensorMap_tmul, LinearMap.id_apply,
          LeftYetterDrinfeldHom.coe_toLinearMap, toYD_ydCatBraiding_tmul hS Y Z y z]
end
/-- Braided category structure on `YetterDrinfeldCat R H` when $H$ is a Hopf algebra with
bijective antipode. -/
@[instance_reducible]
noncomputable def braidedCategory {R : Type u} {H : Type v} [CommRing R] [Ring H]
    [HopfAlgebra R H] (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) :
    BraidedCategory (YetterDrinfeldCat R H) where
  braiding := ydCatBraiding hS; braiding_naturality_right := ydCat_naturality_right hS
  braiding_naturality_left := ydCat_naturality_left hS
  hexagon_forward := ydCat_hexagon_forward hS; hexagon_reverse := ydCat_hexagon_reverse hS
@[simp] theorem braidedCategory_braiding_hom {R : Type u} {H : Type v} [CommRing R] [Ring H]
    [HopfAlgebra R H] (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H))
    (X Y : YetterDrinfeldCat R H) :
    let _ := braidedCategory hS
    toYD (β_ X Y).hom = ydBraidingHom R H X Y := (rfl)
end YetterDrinfeldCat
end YetterDrinfeldCategory
end HopfAlgebra
