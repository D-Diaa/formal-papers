module

public import PaperLib.Algebra.HopfAlgebra.BiGalois
public import PaperLib.Algebra.HopfAlgebra.SmashProduct
public import PaperLib.RepresentationTheory.FusionQuiver.YetterDrinfeldCategory
public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.YetterDrinfeld
public import Mathlib.RingTheory.Bialgebra.Equiv
public import Mathlib.RingTheory.Bialgebra.Hom
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# Group-Algebra Yetter–Drinfeld Bridge, Braided Hopf Algebras, and Radford–Majid Bosonization

This module bridges general left-left Yetter–Drinfeld modules over a group algebra
`MonoidAlgebra K G` to `NicholsAlgebra.YetterDrinfeldModule K G V`, defines braided bialgebras and
braided Hopf algebras internal to ${}^H_H\mathcal{YD}$, constructs the Radford–Majid bosonization
$B \# H$ as a bialgebra and Hopf algebra for any general (possibly noncommutative) Hopf algebra
$H$, establishes the split bialgebra morphisms $H \hookrightarrow B \# H \twoheadrightarrow H$
(concrete witnesses and Sweedler's $H_4(R) \simeq R[\varepsilon] \# R[\mathbb{Z}/2\mathbb{Z}]$
live in `PaperLib.RepresentationTheory.FusionQuiver.BosonizationWitness`).

## Main declarations

- `HopfAlgebra.leftComoduleOfRightMonoidAlgebra`, `HopfAlgebra.monoidAlgebra_antipode_bijective`,
  `HopfAlgebra.leftYetterDrinfeldModule_monoidAlgebra_iff`,
  `HopfAlgebra.ydBraidingEquiv_monoidAlgebra_eq_ydBraid`.
- `HopfAlgebra.braidedTensorMul`, `HopfAlgebra.BraidedBialgebraInYD`,
  `HopfAlgebra.BraidedHopfAlgebraInYD`.
- `HopfAlgebra.Bosonization`, `HopfAlgebra.Bosonization.instCoalgebra`,
  `HopfAlgebra.Bosonization.instBialgebra`, `HopfAlgebra.Bosonization.instHopfAlgebra`,
  `HopfAlgebra.Bosonization.includeRightBialgHom`, `HopfAlgebra.Bosonization.projRightBialgHom`,
  `HopfAlgebra.Bosonization.includeLeftAlgHom`, `HopfAlgebra.Bosonization.counitRetract`.
-/

public section

open scoped Coalgebra TensorProduct
open Coalgebra
open LeftComodule (lcoact lcoassoc_apply lid_rTensor_counit_lcoact)
open _root_.TensorProduct (assoc comm lid rid map lift tmul_add add_tmul sum_tmul tmul_sum
  smul_tmul' tmul_smul tensorTensorTensorComm tensorTensorTensorComm_tmul assoc_tmul
  assoc_symm_tmul comm_tmul rid_tmul lid_tmul mk_apply map_tmul smul_tmul neg_tmul tmul_neg)
open LinearMap (comp_apply lTensor_tmul rTensor_tmul mul'_apply mulLeft_apply mulRight_apply
  id_apply)
open LinearEquiv (coe_coe)

namespace HopfAlgebra

universe u v w


/-! ### 1. Group-Algebra Yetter–Drinfeld Bridge -/

section GroupAlgebraBridge
open TauCeti.Comodule (coact weightDecomposition weightDecomposition_apply weightDecomposition_sum
  weightProj_mem_weightSpace weightSpace mem_weightSpace)
open NicholsAlgebra (conjAct conjAct_apply ydBraid_tmul_of_mem_weightSpace tensor_ext_weight_left)
open MonoidAlgebra (single single_mul_single lsingle_apply comul_single counit_single smul_single'
  induction_linear)
variable (K : Type u) (G : Type v) (V : Type w) [CommSemiring K] [AddCommMonoid V] [Module K V]
private lemma weightDecomposition_coact [TauCeti.Comodule K (MonoidAlgebra K G) V] (g : G)
    (v : V) : coact (R := K) (C := MonoidAlgebra K G) (weightDecomposition K G V v g) =
      weightDecomposition K G V v g ⊗ₜ[K] single g (1 : K) := mem_weightSpace.mp <| by
  rw [weightDecomposition_apply]; exact weightProj_mem_weightSpace g v
private lemma sum_weight_ext [TauCeti.Comodule K (MonoidAlgebra K G) V] {M : Type*}
    [AddCommMonoid M] [Module K M] {f₁ f₂ : V →ₗ[K] M}
    (h : ∀ g v, f₁ (weightDecomposition K G V v g) = f₂ (weightDecomposition K G V v g)) :
    f₁ = f₂ := LinearMap.ext fun v ↦ by
  rw [← weightDecomposition_sum (R := K) (G := G) v, Finsupp.sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun g _ ↦ h g v
/-- Canonical left `MonoidAlgebra K G`-comodule from a right `TauCeti.Comodule`. -/
@[implicit_reducible]
noncomputable def leftComoduleOfRightMonoidAlgebra
    [TauCeti.Comodule K (MonoidAlgebra K G) V] : LeftComodule K (MonoidAlgebra K G) V where
  lcoact := (comm K V (MonoidAlgebra K G)).toLinearMap ∘ₗ
    coact (R := K) (C := MonoidAlgebra K G) (M := V)
  lcoassoc := sum_weight_ext K G V fun g v ↦ by
    simp only [comp_apply, coe_coe, weightDecomposition_coact, comm_tmul, rTensor_tmul,
      comul_single, Bialgebra.comul_one, Algebra.TensorProduct.one_def, map_tmul, lsingle_apply,
      assoc_tmul, lTensor_tmul]
  lcounit := sum_weight_ext K G V fun g v ↦ by
    simp only [comp_apply, coe_coe, weightDecomposition_coact, comm_tmul, rTensor_tmul,
      counit_single, Bialgebra.counit_one, mk_apply]
@[simp] theorem leftComoduleOfRightMonoidAlgebra_lcoact_apply
    [TauCeti.Comodule K (MonoidAlgebra K G) V] (v : V) :
    let := leftComoduleOfRightMonoidAlgebra K G V
    LeftComodule.lcoact (R := K) (C := MonoidAlgebra K G) v = comm K V (MonoidAlgebra K G)
      (TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K G) v) := (rfl)
/-- The antipode on a group algebra `MonoidAlgebra K G` is involutive, hence bijective. -/
theorem monoidAlgebra_antipode_bijective [Group G] : Function.Bijective
    (HopfAlgebra.antipode K : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G) :=
  Function.Involutive.bijective fun x ↦ by induction x using induction_linear with
    | zero => simp | add _ _ hx hy => simp [hx, hy] | single _ _ => simp
/-- General-Hopf `LeftYetterDrinfeldModule K (MonoidAlgebra K G) V` is equivalent to
`NicholsAlgebra.YetterDrinfeldModule K G V`. -/
theorem leftYetterDrinfeldModule_monoidAlgebra_iff [Group G] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V] [TauCeti.Comodule K (MonoidAlgebra K G) V] :
    let := leftComoduleOfRightMonoidAlgebra K G V
    LeftYetterDrinfeldModule K (MonoidAlgebra K G) V ↔
      NicholsAlgebra.YetterDrinfeldModule K G V := by
  let := leftComoduleOfRightMonoidAlgebra K G V
  have hmem (h : G) {v : V} : v ∈ weightSpace K G V h ↔
      lcoact (R := K) (C := MonoidAlgebra K G) v = single h (1 : K) ⊗ₜ[K] v := by
    rw [mem_weightSpace]; exact ⟨fun hv ↦ by
      rw [leftComoduleOfRightMonoidAlgebra_lcoact_apply, hv]; rfl,
      fun hv ↦ (comm K V (MonoidAlgebra K G)).injective (hv.trans (by simp))⟩
  constructor
  · intro _; refine ⟨fun g h v hv ↦ ?_⟩
    have hcomp := LeftYetterDrinfeldModule.yd_compat_sum K (MonoidAlgebra K G) V
      (⟨{()}, fun _ ↦ single g (1 : K), fun _ ↦ single g (1 : K), by simp⟩ :
        Coalgebra.Repr K (single g (1 : K)) Unit) v
    simp only [Finset.sum_singleton, (hmem h).mp hv, map_tmul, mulLeft_apply,
      ydActLinearMap_apply, single_mul_single, one_mul] at hcomp
    have hid : (LinearMap.mulRight K (single g⁻¹ (1 : K))).rTensor V ∘ₗ
        (LinearMap.mulRight K (single g (1 : K))).rTensor V = LinearMap.id :=
      _root_.TensorProduct.ext' fun _ _ ↦ by
        simp [mul_assoc, single_mul_single, ← MonoidAlgebra.one_def]
    have hmul := congrArg ((LinearMap.mulRight K (single g⁻¹ (1 : K))).rTensor V) hcomp
    rw [← comp_apply, hid, id_apply] at hmul
    rw [hmem]; simpa [conjAct_apply, single_mul_single] using hmul
  · intro hGrp; rw [leftYetterDrinfeldModule_iff]; intro a v
    induction a using induction_linear with
    | zero => simp | add _ _ ha₁ ha₂ => simp only [add_tmul, map_add, ha₁, ha₂]
    | single g c =>
      rw [← weightDecomposition_sum (R := K) (G := G) v, Finsupp.sum, tmul_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      have hv : weightDecomposition K G V v h ∈ weightSpace K G V h := by
        rw [weightDecomposition_apply]; exact weightProj_mem_weightSpace h v
      let hr : Coalgebra.Repr K (single g c) Unit :=
        ⟨{()}, fun _ ↦ single g (1 : K), fun _ ↦ single g c, by simp⟩
      rw [ydCompatLhs_tmul_sum K (MonoidAlgebra K G) V hr,
        ydCompatRhs_tmul_sum K (MonoidAlgebra K G) V hr]
      have hact := (hmem (conjAct g h)).mp (hGrp.smul_mem_weightSpace g h hv)
      have hsm (x : G) : single x c = c • single x (1 : K) := by rw [smul_single', mul_one]
      simp only [hr, Finset.sum_singleton, hact, (hmem h).mp hv, rTensor_tmul, mulRight_apply,
        map_tmul, mulLeft_apply, ydActLinearMap_apply, single_mul_single, conjAct_apply,
        inv_mul_cancel_right, one_mul]
      rw [hsm (g * h), hsm g, smul_assoc, smul_tmul]
/-- Under `leftComoduleOfRightMonoidAlgebra`, `ydBraidingEquiv` agrees with
`NicholsAlgebra.ydBraid`. -/
theorem ydBraidingEquiv_monoidAlgebra_eq_ydBraid [Group G] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V] [TauCeti.Comodule K (MonoidAlgebra K G) V] :
    let := leftComoduleOfRightMonoidAlgebra K G V
    ydBraidingEquiv K (MonoidAlgebra K G) V V (monoidAlgebra_antipode_bijective K G) =
      NicholsAlgebra.ydBraid K G V := by
  let := leftComoduleOfRightMonoidAlgebra K G V; apply LinearEquiv.toLinearMap_injective
  refine tensor_ext_weight_left (G := G) fun g v w hv ↦ ?_
  have hl : lcoact (R := K) (C := MonoidAlgebra K G) v = single g (1 : K) ⊗ₜ[K] v := by
    rw [leftComoduleOfRightMonoidAlgebra_lcoact_apply, mem_weightSpace.mp hv]; rfl
  simp only [ydBraidingEquiv_toLinearMap, ydBraiding_tmul_of_lcoact K (MonoidAlgebra K G) hl w,
    coe_coe, ydBraid_tmul_of_mem_weightSpace hv]
end GroupAlgebraBridge

/-! ### 2. Braided Bialgebras and Braided Hopf Algebras in ${}^H_H\mathcal{YD}$ -/

section BraidedBialgebra
variable (R : Type u) (H : Type v) (B : Type w) [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring B] [Algebra R B] [Module H B] [IsScalarTower R H B] [LeftComodule R H B]
/-- Braided tensor multiplication $(m_B \otimes m_B) \circ (\mathrm{id} \otimes c_{B,B} \otimes
\mathrm{id})$ on $(B \otimes_R B) \otimes_R (B \otimes_R B) \to_R B \otimes_R B$. -/
noncomputable def braidedTensorMul : (B ⊗[R] B) ⊗[R] (B ⊗[R] B) →ₗ[R] (B ⊗[R] B) :=
  map (LinearMap.mul' R B) (LinearMap.mul' R B) ∘ₗ (assoc R B B (B ⊗[R] B)).symm.toLinearMap ∘ₗ
    (assoc R B B B).toLinearMap.lTensor B ∘ₗ ((ydBraiding R H B B).rTensor B).lTensor B ∘ₗ
    (assoc R B B B).symm.toLinearMap.lTensor B ∘ₗ (assoc R B B (B ⊗[R] B)).toLinearMap
@[simp] theorem braidedTensorMul_tmul (a₁ a₂ b₁ b₂ : B) :
    braidedTensorMul R H B ((a₁ ⊗ₜ[R] a₂) ⊗ₜ[R] (b₁ ⊗ₜ[R] b₂)) =
      map (LinearMap.mulLeft R a₁) (LinearMap.mulRight R b₂)
        (ydBraiding R H B B (a₂ ⊗ₜ[R] b₁)) := by
  simp only [braidedTensorMul, comp_apply, coe_coe, assoc_tmul, lTensor_tmul, assoc_symm_tmul,
    rTensor_tmul]
  refine _root_.TensorProduct.inductionOn (ydBraiding R H B B (a₂ ⊗ₜ[R] b₁)) (fun _a _b ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, hx, hy])
  simp
theorem braidedTensorMul_tmul_of_lcoact {a₁ a₂ a₂' b₁ b₂ : B} {h : H}
    (ha : LeftComodule.lcoact (R := R) (C := H) a₂ = h ⊗ₜ[R] a₂') :
    braidedTensorMul R H B ((a₁ ⊗ₜ[R] a₂) ⊗ₜ[R] (b₁ ⊗ₜ[R] b₂)) =
      (a₁ * (h • b₁)) ⊗ₜ[R] (a₂' * b₂) := by
  rw [braidedTensorMul_tmul, ydBraiding_tmul_of_lcoact R H ha b₁]; simp
/-- A **braided bialgebra** $B$ internal to ${}^H_H\mathcal{YD}$. -/
class BraidedBialgebraInYD [LeftYetterDrinfeldModule R H B] [Coalgebra R B] : Prop where
  /-- $H$-linearity of the unit: $h \cdot 1_B = \varepsilon_H(h) \cdot 1_B$. -/
  smul_one : ∀ h : H, h • (1 : B) = Coalgebra.counit (R := R) h • (1 : B)
  /-- $H$-linearity of multiplication:
  $h \cdot (a b) = \sum (h_{(1)} \cdot a)(h_{(2)} \cdot b)$. -/
  smul_mul : ∀ (h : H) (a b : B),
    h • (a * b) = Bialgebra.actMulLinearMap R H B (Coalgebra.comul (R := R) h) a b
  /-- Left $H$-colinearity of the unit: $\delta_B(1_B) = 1_H \otimes 1_B$. -/
  lcoact_one : LeftComodule.lcoact (R := R) (C := H) (1 : B) = 1
  /-- Left $H$-colinearity of multiplication: $\delta_B(a b) = \delta_B(a)\,\delta_B(b)$. -/
  lcoact_mul : ∀ a b : B, LeftComodule.lcoact (R := R) (C := H) (a * b) =
    LeftComodule.lcoact (R := R) (C := H) a * LeftComodule.lcoact (R := R) (C := H) b
  /-- $H$-linearity of comultiplication: $\Delta_B(h \cdot b) = h \cdot \Delta_B(b)$. -/
  comul_smul : ∀ (h : H) (b : B), Coalgebra.comul (R := R) (h • b) =
    TauCeti.BialgebraModule.tensorAction R H B B h (Coalgebra.comul (R := R) b)
  /-- Left $H$-colinearity of comultiplication $\Delta_B$. -/
  lcoact_comul : (Coalgebra.comul (R := R) (A := B)).lTensor H ∘ₗ
      LeftComodule.lcoact (R := R) (C := H) (M := B) =
    leftTensorCoact R H B B ∘ₗ Coalgebra.comul (R := R) (A := B)
  /-- $H$-linearity of the counit:
  $\varepsilon_B(h \cdot b) = \varepsilon_H(h)\,\varepsilon_B(b)$. -/
  counit_smul : ∀ (h : H) (b : B),
    Coalgebra.counit (R := R) (h • b) = Coalgebra.counit (R := R) h * Coalgebra.counit (R := R) b
  /-- Left $H$-colinearity of the counit $\varepsilon_B$. -/
  lcoact_counit : (Coalgebra.counit (R := R) (A := B)).lTensor H ∘ₗ
      LeftComodule.lcoact (R := R) (C := H) (M := B) =
    _root_.TensorProduct.mk R H R (1 : H) ∘ₗ Coalgebra.counit (R := R) (A := B)
  /-- Braided multiplicativity of comultiplication $\Delta_B(a b)$. -/
  comul_mul_braided : Coalgebra.comul (R := R) (A := B) ∘ₗ LinearMap.mul' R B =
    braidedTensorMul R H B ∘ₗ _root_.TensorProduct.map
      (Coalgebra.comul (R := R) (A := B)) (Coalgebra.comul (R := R) (A := B))
  /-- Comultiplication preserves the unit: $\Delta_B(1_B) = 1_B \otimes 1_B$. -/
  comul_one : Coalgebra.comul (R := R) (1 : B) = 1 ⊗ₜ[R] (1 : B)
  /-- Counit preserves multiplication:
  $\varepsilon_B(a b) = \varepsilon_B(a)\,\varepsilon_B(b)$. -/
  counit_mul : ∀ a b : B,
    Coalgebra.counit (R := R) (a * b) = Coalgebra.counit (R := R) a * Coalgebra.counit (R := R) b
  /-- Counit preserves the unit: $\varepsilon_B(1_B) = 1$. -/
  counit_one : Coalgebra.counit (R := R) (1 : B) = 1
namespace BraidedBialgebraInYD
open TauCeti.BialgebraModule (tensorAction_apply tensorPairAction_tmul)
variable {R H B} [LeftYetterDrinfeldModule R H B] [Coalgebra R B] [BraidedBialgebraInYD R H B]
/-- Any braided bialgebra in ${}^H_H\mathcal{YD}$ is a `Bialgebra.LeftModuleAlgebra R H B`. -/
instance (priority := 50) toLeftModuleAlgebra : Bialgebra.LeftModuleAlgebra R H B where
  smul_mul_eq := smul_mul; smul_one_eq := smul_one
/-- Underlying `Coalgebra.LeftComoduleAlgebra R H B` on a braided bialgebra in
${}^H_H\mathcal{YD}$. -/
@[instance_reducible]
def toLeftComoduleAlgebra : Coalgebra.LeftComoduleAlgebra R H B where
  lcoact_one := lcoact_one; lcoact_mul := lcoact_mul
theorem comul_smul_eq_sum {ι κ : Type*} {h : H} {b : B}
    (rh : Coalgebra.Repr R h ι) (rb : Coalgebra.Repr R b κ) :
    Coalgebra.comul (R := R) (h • b) = ∑ i ∈ rh.index, ∑ j ∈ rb.index,
      (rh.left i • rb.left j) ⊗ₜ[R] (rh.right i • rb.right j) := by
  rw [comul_smul (R := R) (H := H) h b, tensorAction_apply (R := R) (H := H), ← rh.eq, map_sum,
    LinearMap.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← rb.eq, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ tensorPairAction_tmul R B B _ _ _ _
theorem lcoact_comul_apply (b : B) :
    (Coalgebra.comul (R := R) (A := B)).lTensor H (LeftComodule.lcoact (R := R) (C := H) b) =
      leftTensorCoact R H B B (Coalgebra.comul (R := R) b) :=
  LinearMap.congr_fun (lcoact_comul (R := R) (H := H) (B := B)) b
theorem lcoact_counit_apply (b : B) :
    (Coalgebra.counit (R := R) (A := B)).lTensor H (LeftComodule.lcoact (R := R) (C := H) b) =
      (1 : H) ⊗ₜ[R] Coalgebra.counit (R := R) b :=
  LinearMap.congr_fun (lcoact_counit (R := R) (H := H) (B := B)) b
@[simp] theorem rid_counit_lcoact (b : B) : rid R H ((Coalgebra.counit (R := R) (A := B)).lTensor
    H (LeftComodule.lcoact (R := R) (C := H) b)) = Coalgebra.counit (R := R) b • (1 : H) := by
  rw [lcoact_counit_apply]; simp
theorem comul_mul_braided_apply (a b : B) : Coalgebra.comul (R := R) (a * b) =
    braidedTensorMul R H B (Coalgebra.comul (R := R) a ⊗ₜ[R] Coalgebra.comul (R := R) b) :=
  LinearMap.congr_fun (comul_mul_braided (R := R) (H := H) (B := B)) (a ⊗ₜ[R] b)
end BraidedBialgebraInYD
/-- A **braided Hopf algebra** $B$ internal to ${}^H_H\mathcal{YD}$: a `BraidedBialgebraInYD`
with an $H$-linear, $H$-colinear braided antipode $S_B \colon B \to_R B$. -/
class BraidedHopfAlgebraInYD [LeftYetterDrinfeldModule R H B] [Coalgebra R B] :
    Type (max u w) where
  /-- Underlying braided bialgebra axioms. -/
  toBraidedBialgebra : BraidedBialgebraInYD R H B
  /-- Braided antipode $S_B \colon B \to_R B$. -/
  antipode : B →ₗ[R] B
  /-- $H$-linearity of the braided antipode: $S_B(h \cdot b) = h \cdot S_B(b)$. -/
  antipode_smul : ∀ (h : H) (b : B), antipode (h • b) = h • antipode b
  /-- Left $H$-colinearity of the braided antipode. -/
  lcoact_antipode : antipode.lTensor H ∘ₗ LeftComodule.lcoact (R := R) (C := H) (M := B) =
    LeftComodule.lcoact (R := R) (C := H) (M := B) ∘ₗ antipode
  /-- Left convolution inverse law $\sum S_B(b^{(1)}) b^{(2)} = \varepsilon_B(b) 1_B$. -/
  mul_antipode_rTensor_comul :
    LinearMap.mul' R B ∘ₗ antipode.rTensor B ∘ₗ Coalgebra.comul (R := R) (A := B) =
      (Algebra.linearMap R B).comp (Coalgebra.counit (R := R) (A := B))
  /-- Right convolution inverse law $\sum b^{(1)} S_B(b^{(2)}) = \varepsilon_B(b) 1_B$. -/
  mul_antipode_lTensor_comul :
    LinearMap.mul' R B ∘ₗ antipode.lTensor B ∘ₗ Coalgebra.comul (R := R) (A := B) =
      (Algebra.linearMap R B).comp (Coalgebra.counit (R := R) (A := B))
attribute [instance] BraidedHopfAlgebraInYD.toBraidedBialgebra
namespace BraidedHopfAlgebraInYD
variable {R H B} [LeftYetterDrinfeldModule R H B] [Coalgebra R B] [BraidedHopfAlgebraInYD R H B]
/-- The braided antipode bundled as a `LeftYetterDrinfeldHom R H B B`. -/
def antipodeYD : LeftYetterDrinfeldHom R H B B where
  toLinearMap :=
    { toFun := BraidedHopfAlgebraInYD.antipode (R := R) (H := H) (B := B)
      map_add' := map_add _, map_smul' := fun h b ↦ antipode_smul (R := R) (H := H) h b }
  map_lcoact' := lcoact_antipode (R := R) (H := H) (B := B)
theorem mul_antipode_rTensor_comul_apply (b : B) :
    LinearMap.mul' R B ((BraidedHopfAlgebraInYD.antipode (R := R) (H := H) (B := B)).rTensor B
        (Coalgebra.comul (R := R) b)) = algebraMap R B (Coalgebra.counit (R := R) b) :=
  LinearMap.congr_fun (mul_antipode_rTensor_comul (R := R) (H := H) (B := B)) b
theorem mul_antipode_lTensor_comul_apply (b : B) :
    LinearMap.mul' R B ((BraidedHopfAlgebraInYD.antipode (R := R) (H := H) (B := B)).lTensor B
        (Coalgebra.comul (R := R) b)) = algebraMap R B (Coalgebra.counit (R := R) b) :=
  LinearMap.congr_fun (mul_antipode_lTensor_comul (R := R) (H := H) (B := B)) b
theorem sum_antipode_mul_eq_smul {ι : Type*} {b : B} (r : Coalgebra.Repr R b ι) :
    ∑ i ∈ r.index, BraidedHopfAlgebraInYD.antipode (R := R) (H := H) (B := B) (r.left i) *
        r.right i = Coalgebra.counit (R := R) b • (1 : B) := by
  have h := mul_antipode_rTensor_comul_apply (R := R) (H := H) b
  rw [← r.eq, map_sum, map_sum, Algebra.algebraMap_eq_smul_one] at h; exact h
theorem sum_mul_antipode_eq_smul {ι : Type*} {b : B} (r : Coalgebra.Repr R b ι) :
    ∑ i ∈ r.index, r.left i *
        BraidedHopfAlgebraInYD.antipode (R := R) (H := H) (B := B) (r.right i) =
      Coalgebra.counit (R := R) b • (1 : B) := by
  have h := mul_antipode_lTensor_comul_apply (R := R) (H := H) b
  rw [← r.eq, map_sum, map_sum, Algebra.algebraMap_eq_smul_one] at h; exact h
@[simp] theorem antipode_one :
    BraidedHopfAlgebraInYD.antipode (R := R) (H := H) (B := B) (1 : B) = 1 := by
  have h := mul_antipode_rTensor_comul_apply (R := R) (H := H) (1 : B)
  rw [BraidedBialgebraInYD.comul_one (R := R) (H := H),
    BraidedBialgebraInYD.counit_one (R := R) (H := H)] at h; simpa using h
@[simp] theorem counit_antipode (b : B) : Coalgebra.counit (R := R)
      (BraidedHopfAlgebraInYD.antipode (R := R) (H := H) (B := B) b) =
    Coalgebra.counit (R := R) b := by
  have h := congrArg (counit (R := R) (A := B)) (sum_mul_antipode_eq_smul (R := R) (H := H)
    (ℛ R b))
  simp only [map_sum, BraidedBialgebraInYD.counit_mul (R := R) (H := H), map_smul,
    BraidedBialgebraInYD.counit_one (R := R) (H := H), smul_eq_mul, mul_one] at h
  have hs := congrArg (counit (R := R) (A := B) ∘
    BraidedHopfAlgebraInYD.antipode (R := R) (H := H) (B := B)) (sum_counit_smul (ℛ R b))
  simp only [Function.comp_apply, map_sum, map_smul, smul_eq_mul] at hs; exact hs.symm.trans h
end BraidedHopfAlgebraInYD
end BraidedBialgebra

/-! ### 3. Radford–Majid Bosonization $B \# H$ -/

/-- Radford–Majid **bosonization** $B \# H$ of a braided bialgebra or braided Hopf algebra $B$ in
${}^H_H\mathcal{YD}$ with an $R$-bialgebra or $R$-Hopf algebra $H$, wrapping
`Bialgebra.SmashProduct R B H`. -/
@[ext] structure Bosonization (R : Type u) (H : Type v) (B : Type w) [CommSemiring R]
    [AddCommMonoid H] [Module R H] [AddCommMonoid B] [Module R B] where
  /-- Underlying smash product element in `Bialgebra.SmashProduct R B H`. -/
  toSmashProduct : Bialgebra.SmashProduct R B H

namespace Bosonization
open Bialgebra.SmashProduct (smash smash_add add_smash zero_smash smash_zero smul_smash
  smash_smul neg_smash smash_neg sum_smash smash_sum smash_mul_smash smash_one_mul_smash
  smash_mul_smash_of_isGroupLikeElem smash_mul_one_smash includeLeft includeRight lift lift_smash
  isCovariantPair_iff)
open Algebra.TensorProduct (tmul_mul_tmul)

section Module
variable {R : Type u} {H : Type v} {B : Type w} [CommSemiring R] [AddCommMonoid H] [Module R H]
  [AddCommMonoid B] [Module R B]
instance instZero : Zero (Bosonization R H B) := ⟨⟨0⟩⟩
instance instAdd : Add (Bosonization R H B) := ⟨fun x y ↦ ⟨x.1 + y.1⟩⟩
instance instSMul {S : Type*} [SMul S (Bialgebra.SmashProduct R B H)] :
    SMul S (Bosonization R H B) := ⟨fun s x ↦ ⟨s • x.1⟩⟩
instance instSMulCommClass {S T : Type*} [SMul S (Bialgebra.SmashProduct R B H)]
    [SMul T (Bialgebra.SmashProduct R B H)] [SMulCommClass S T (Bialgebra.SmashProduct R B H)] :
    SMulCommClass S T (Bosonization R H B) := ⟨fun s t x ↦ Bosonization.ext (smul_comm s t x.1)⟩
instance instIsScalarTower {S T : Type*} [SMul S T] [SMul S (Bialgebra.SmashProduct R B H)]
    [SMul T (Bialgebra.SmashProduct R B H)] [IsScalarTower S T (Bialgebra.SmashProduct R B H)] :
    IsScalarTower S T (Bosonization R H B) := ⟨fun s t x ↦ Bosonization.ext (smul_assoc s t x.1)⟩
instance instAddCommMonoid : AddCommMonoid (Bosonization R H B) :=
  Function.Injective.addCommMonoid toSmashProduct (fun _ _ ↦ Bosonization.ext) rfl
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl
instance instModule {S : Type*} [Semiring S] [Module S (Bialgebra.SmashProduct R B H)] :
    Module S (Bosonization R H B) := Function.Injective.module S ⟨⟨toSmashProduct, rfl⟩,
  fun _ _ ↦ rfl⟩ (fun _ _ ↦ Bosonization.ext) fun _ _ ↦ rfl
@[simp] theorem toSmashProduct_zero : (0 : Bosonization R H B).toSmashProduct = 0 := (rfl)
@[simp] theorem toSmashProduct_add (x y : Bosonization R H B) :
    (x + y).toSmashProduct = x.toSmashProduct + y.toSmashProduct := (rfl)
@[simp] theorem toSmashProduct_smul {S : Type*} [SMul S (Bialgebra.SmashProduct R B H)]
    (s : S) (x : Bosonization R H B) : (s • x).toSmashProduct = s • x.toSmashProduct := (rfl)
variable (R H B) in
/-- Canonical $R$-linear equivalence `Bosonization R H B ≃ₗ[R] Bialgebra.SmashProduct R B H`. -/
def toSmashLinearEquiv : Bosonization R H B ≃ₗ[R] Bialgebra.SmashProduct R B H where
  toFun := toSmashProduct; invFun := mk; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp] theorem toSmashLinearEquiv_apply (x : Bosonization R H B) :
    toSmashLinearEquiv R H B x = x.toSmashProduct := (rfl)
@[simp] theorem toSmashLinearEquiv_symm_apply (z : Bialgebra.SmashProduct R B H) :
    (toSmashLinearEquiv R H B).symm z = ⟨z⟩ := (rfl)
variable (R H B) in
/-- Canonical $R$-linear equivalence `Bosonization R H B ≃ₗ[R] B ⊗[R] H`. -/
def toTensorLinearEquiv : Bosonization R H B ≃ₗ[R] B ⊗[R] H :=
  (toSmashLinearEquiv R H B).trans (Bialgebra.SmashProduct.toTensorLinearEquiv R B H)
variable (R) in
/-- Pure bosonization tensor $b \# h \in B \# H$. -/
def bosonize (b : B) (h : H) : Bosonization R H B := ⟨smash R b h⟩
theorem bosonize_def (b : B) (h : H) : bosonize R b h = ⟨smash R b h⟩ := (rfl)
@[simp, grind =] theorem toSmashProduct_bosonize (b : B) (h : H) :
    (bosonize R b h : Bosonization R H B).toSmashProduct = smash R b h := (rfl)
@[simp] theorem toTensorLinearEquiv_bosonize (b : B) (h : H) :
    toTensorLinearEquiv R H B (bosonize R b h) = b ⊗ₜ[R] h := (rfl)
@[simp] theorem toTensorLinearEquiv_symm_tmul (b : B) (h : H) :
    (toTensorLinearEquiv R H B).symm (b ⊗ₜ[R] h) = bosonize R b h := (rfl)
@[elab_as_elim] theorem inductionOn {motive : Bosonization R H B → Prop} (z : Bosonization R H B)
    (hbosonize : ∀ (b : B) (h : H), motive (bosonize R b h))
    (hadd : ∀ x y, motive x → motive y → motive (x + y)) : motive z := by
  rcases z with ⟨z⟩
  exact Bialgebra.SmashProduct.inductionOn z hbosonize fun x y hx hy ↦ hadd ⟨x⟩ ⟨y⟩ hx hy
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : Bosonization R H B →ₗ[R] M}
    (h : ∀ (b : B) (x : H), f (bosonize R b x) = g (bosonize R b x)) : f = g :=
  LinearMap.ext fun z ↦ inductionOn z h fun _ _ hx hy ↦ by rw [map_add, map_add, hx, hy]
@[simp, grind =] theorem bosonize_add (b : B) (h₁ h₂ : H) :
    bosonize R b (h₁ + h₂) = bosonize R b h₁ + bosonize R b h₂ :=
  Bosonization.ext (smash_add b h₁ h₂)
@[simp, grind =] theorem add_bosonize (b₁ b₂ : B) (h : H) :
    bosonize R (b₁ + b₂) h = bosonize R b₁ h + bosonize R b₂ h :=
  Bosonization.ext (add_smash b₁ b₂ h)
@[simp, grind =] theorem zero_bosonize (h : H) :
    bosonize R (0 : B) h = 0 := Bosonization.ext (zero_smash h)
@[simp, grind =] theorem bosonize_zero (b : B) :
    bosonize R b (0 : H) = 0 := Bosonization.ext (smash_zero b)
@[simp, grind =] theorem smul_bosonize (c : R) (b : B) (h : H) :
    c • bosonize R b h = bosonize R (c • b) h := Bosonization.ext (smul_smash c b h)
@[simp, grind =] theorem bosonize_smul (b : B) (c : R) (h : H) :
    bosonize R b (c • h) = bosonize R (c • b) h := Bosonization.ext (smash_smul b c h)
@[simp] theorem toSmashProduct_sum {ι : Type*} (s : Finset ι) (f : ι → Bosonization R H B) :
    (∑ i ∈ s, f i).toSmashProduct = ∑ i ∈ s, (f i).toSmashProduct := map_sum
  ({ toFun := toSmashProduct, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    Bosonization R H B →+ Bialgebra.SmashProduct R B H) f s
theorem sum_bosonize {ι : Type*} (s : Finset ι) (f : ι → B) (h : H) :
    bosonize R (∑ i ∈ s, f i) h = ∑ i ∈ s, bosonize R (f i) h :=
  Bosonization.ext (by simp [sum_smash])
theorem bosonize_sum {ι : Type*} (b : B) (s : Finset ι) (f : ι → H) :
    bosonize R b (∑ i ∈ s, f i) = ∑ i ∈ s, bosonize R b (f i) :=
  Bosonization.ext (by simp [smash_sum])
variable (R H B) in
/-- Right-factor linear inclusion $h \mapsto b \# h$ for fixed $b \in B$. -/
def bosonizeRight (b : B) : H →ₗ[R] Bosonization R H B where
  toFun h := bosonize R b h; map_add' := bosonize_add b; map_smul' c h := by simp
@[simp] theorem bosonizeRight_apply (b : B) (h : H) :
    bosonizeRight R H B b h = bosonize R b h := (rfl)
variable (R H B) in
/-- Left-factor linear inclusion $b \mapsto b \# h$ for fixed $h \in H$. -/
def bosonizeLeft (h : H) : B →ₗ[R] Bosonization R H B where
  toFun b := bosonize R b h; map_add' _ _ := add_bosonize _ _ h
  map_smul' c b := (smul_bosonize c b h).symm
@[simp] theorem bosonizeLeft_apply (h : H) (b : B) :
    bosonizeLeft R H B h b = bosonize R b h := (rfl)
end Module

section CounitRetract
variable {R : Type u} {H : Type v} {B : Type w} [CommSemiring R] [AddCommMonoid H] [Module R H]
  [Coalgebra R H] [AddCommMonoid B] [Module R B]
/-- $R$-linear left retraction $b \# h \mapsto \varepsilon_H(h) \cdot b$. -/
noncomputable def counitRetract : Bosonization R H B →ₗ[R] B :=
  Bialgebra.SmashProduct.counitRetract.comp (toSmashLinearEquiv R H B).toLinearMap
theorem counitRetract_def : (counitRetract : Bosonization R H B →ₗ[R] B) =
    Bialgebra.SmashProduct.counitRetract.comp (toSmashLinearEquiv R H B).toLinearMap := (rfl)
@[simp, grind =] theorem counitRetract_bosonize (b : B) (h : H) :
    counitRetract (bosonize R b h) = Coalgebra.counit (R := R) h • b := (rfl)
end CounitRetract

section AddCommGroup
variable {R : Type u} {H : Type v} {B : Type w} [CommSemiring R] [AddCommGroup H] [Module R H]
  [AddCommGroup B] [Module R B]
instance instNeg : Neg (Bosonization R H B) := ⟨fun x ↦ ⟨-x.1⟩⟩
instance instSub : Sub (Bosonization R H B) := ⟨fun x y ↦ ⟨x.1 - y.1⟩⟩
instance instAddCommGroup : AddCommGroup (Bosonization R H B) := Function.Injective.addCommGroup
  toSmashProduct (fun _ _ ↦ Bosonization.ext) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
  (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl
@[simp] theorem toSmashProduct_neg (x : Bosonization R H B) :
    (-x).toSmashProduct = -x.toSmashProduct := (rfl)
@[simp, grind =] theorem neg_bosonize (b : B) (h : H) :
    -bosonize R b h = bosonize R (-b) h := Bosonization.ext (neg_smash b h)
@[simp, grind =] theorem bosonize_neg (b : B) (h : H) :
    bosonize R b (-h) = bosonize R (-b) h := Bosonization.ext (smash_neg b h)
end AddCommGroup

section One
variable {R : Type u} {H : Type v} {B : Type w} [CommSemiring R] [Semiring H] [Algebra R H]
  [Semiring B] [Algebra R B]
noncomputable instance instOne : One (Bosonization R H B) := ⟨⟨1⟩⟩
@[simp] theorem toSmashProduct_one : (1 : Bosonization R H B).toSmashProduct = 1 := (rfl)
theorem one_def : (1 : Bosonization R H B) = bosonize R 1 1 := (rfl)
end One

section Mul
variable {R : Type u} {H : Type v} {B : Type w} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring B] [Algebra R B] [Module H B] [IsScalarTower R H B]
noncomputable instance instMul : Mul (Bosonization R H B) := ⟨fun x y ↦ ⟨x.1 * y.1⟩⟩
@[simp] theorem toSmashProduct_mul (x y : Bosonization R H B) :
    (x * y).toSmashProduct = x.toSmashProduct * y.toSmashProduct := (rfl)
theorem bosonize_mul_bosonize {ι : Type*} (a b : B) {h : H} (r : Coalgebra.Repr R h ι) (g : H) :
    bosonize R a h * bosonize R b g =
      ∑ i ∈ r.index, bosonize R (a * (r.left i • b)) (r.right i * g) :=
  Bosonization.ext <| by rw [toSmashProduct_mul, toSmashProduct_bosonize, toSmashProduct_bosonize,
    smash_mul_smash a b r g]; simp
@[simp, grind =] theorem bosonize_one_mul_bosonize (a b : B) (g : H) :
    bosonize R a (1 : H) * bosonize R b g = bosonize R (a * b) g :=
  Bosonization.ext (smash_one_mul_smash a b g)
theorem bosonize_mul_bosonize_of_isGroupLikeElem (a b : B) {h : H}
    (hh : IsGroupLikeElem R h) (g : H) :
    bosonize R a h * bosonize R b g = bosonize R (a * (h • b)) (h * g) :=
  Bosonization.ext (smash_mul_smash_of_isGroupLikeElem a b hh g)
end Mul

section Semiring
variable {R : Type u} {H : Type v} {B : Type w} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring B] [Algebra R B] [Module H B] [IsScalarTower R H B]
  [Bialgebra.LeftModuleAlgebra R H B]
noncomputable instance instNatCast : NatCast (Bosonization R H B) :=
  ⟨fun n ↦ ⟨(n : Bialgebra.SmashProduct R B H)⟩⟩
noncomputable instance instPow : Pow (Bosonization R H B) ℕ := ⟨fun x n ↦ ⟨x.1 ^ n⟩⟩
noncomputable instance instSemiring : Semiring (Bosonization R H B) :=
  Function.Injective.semiring toSmashProduct (fun _ _ ↦ Bosonization.ext) rfl rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ ↦ rfl
noncomputable instance instAlgebra : Algebra R (Bosonization R H B) := Algebra.ofModule
  (fun r x y ↦ Bosonization.ext (Algebra.smul_mul_assoc r x.1 y.1))
  fun r x y ↦ Bosonization.ext (Algebra.mul_smul_comm r x.1 y.1)
@[simp] theorem toSmashProduct_algebraMap (r : R) :
    (algebraMap R (Bosonization R H B) r).toSmashProduct =
      algebraMap R (Bialgebra.SmashProduct R B H) r := by
  rw [Algebra.algebraMap_eq_smul_one, toSmashProduct_smul, toSmashProduct_one,
    ← Algebra.algebraMap_eq_smul_one]
@[simp, grind =] theorem bosonize_mul_one_bosonize (a : B) (h g : H) :
    bosonize R a h * bosonize R (1 : B) g = bosonize R a (h * g) :=
  Bosonization.ext (smash_mul_one_smash a h g)
variable (R H B) in
/-- Canonical $R$-algebra isomorphism `Bosonization R H B ≃ₐ[R] Bialgebra.SmashProduct R B H`. -/
noncomputable def toSmashAlgEquiv : Bosonization R H B ≃ₐ[R] Bialgebra.SmashProduct R B H where
  toFun := toSmashProduct; invFun := mk; left_inv _ := rfl; right_inv _ := rfl
  map_mul' _ _ := rfl; map_add' _ _ := rfl; commutes' _ := toSmashProduct_algebraMap _
theorem toSmashAlgEquiv_def :
    (toSmashAlgEquiv R H B : Bosonization R H B →ₐ[R] Bialgebra.SmashProduct R B H) =
      AlgHom.ofLinearMap (toSmashLinearEquiv R H B).toLinearMap (by simp) (fun _ _ ↦ by simp) :=
  AlgHom.ext fun _ ↦ rfl
@[simp] theorem toSmashAlgEquiv_apply (x : Bosonization R H B) :
    toSmashAlgEquiv R H B x = x.toSmashProduct := (rfl)
@[simp] theorem toSmashAlgEquiv_symm_apply (z : Bialgebra.SmashProduct R B H) :
    (toSmashAlgEquiv R H B).symm z = ⟨z⟩ := (rfl)
/-- Canonical left-factor $R$-algebra homomorphism $\iota_B \colon B \to_R B \# H$. -/
noncomputable def includeLeftAlgHom : B →ₐ[R] Bosonization R H B :=
  (toSmashAlgEquiv R H B).symm.toAlgHom.comp includeLeft
theorem includeLeftAlgHom_def : (includeLeftAlgHom : B →ₐ[R] Bosonization R H B) =
    (toSmashAlgEquiv R H B).symm.toAlgHom.comp includeLeft := (rfl)
@[simp, grind =] theorem includeLeftAlgHom_apply (b : B) :
    includeLeftAlgHom (H := H) b = bosonize R b 1 := (rfl)
/-- Canonical right-factor $R$-algebra homomorphism $\iota_H \colon H \to_R B \# H$. -/
noncomputable def includeRightAlgHom : H →ₐ[R] Bosonization R H B :=
  (toSmashAlgEquiv R H B).symm.toAlgHom.comp includeRight
theorem includeRightAlgHom_def : (includeRightAlgHom : H →ₐ[R] Bosonization R H B) =
    (toSmashAlgEquiv R H B).symm.toAlgHom.comp includeRight := (rfl)
@[simp, grind =] theorem includeRightAlgHom_apply (h : H) :
    includeRightAlgHom (B := B) h = bosonize R 1 h := (rfl)
@[simp] theorem counitRetract_comp_includeLeftAlgHom :
    (counitRetract : Bosonization R H B →ₗ[R] B) ∘ₗ includeLeftAlgHom.toLinearMap =
      LinearMap.id := LinearMap.ext fun b ↦ by simp
theorem includeLeftAlgHom_injective : Function.Injective
    (includeLeftAlgHom : B →ₐ[R] Bosonization R H B) :=
  Function.LeftInverse.injective (g := counitRetract) fun b ↦ by simp
theorem includeLeftAlgHom_mul_includeRightAlgHom (b : B) (h : H) :
    includeLeftAlgHom b * includeRightAlgHom h = bosonize R b h := by simp
theorem algHom_ext {A : Type*} [Semiring A] [Algebra R A] {Φ Ψ : Bosonization R H B →ₐ[R] A}
    (hL : Φ.comp includeLeftAlgHom = Ψ.comp includeLeftAlgHom)
    (hR : Φ.comp includeRightAlgHom = Ψ.comp includeRightAlgHom) : Φ = Ψ := by
  have h := Bialgebra.SmashProduct.algHom_ext (Φ := Φ.comp (toSmashAlgEquiv R H B).symm.toAlgHom)
    (Ψ := Ψ.comp (toSmashAlgEquiv R H B).symm.toAlgHom)
    (AlgHom.ext fun b ↦ DFunLike.congr_fun hL b) (AlgHom.ext fun x ↦ DFunLike.congr_fun hR x)
  ext z; simpa using DFunLike.congr_fun h (toSmashAlgEquiv R H B z)
end Semiring

section Ring
variable {R : Type u} {H : Type v} {B : Type w} [CommRing R] [Ring H] [Bialgebra R H]
  [Ring B] [Algebra R B] [Module H B] [IsScalarTower R H B] [Bialgebra.LeftModuleAlgebra R H B]
noncomputable instance instRing : Ring (Bosonization R H B) :=
  { instAddCommGroup, instSemiring with }
end Ring

section CoalgebraOps
section Counit
variable {R : Type u} {H : Type v} {B : Type w} [CommSemiring R] [AddCommMonoid H] [Module R H]
  [Coalgebra R H] [AddCommMonoid B] [Module R B] [Coalgebra R B]
variable (R H B) in
/-- Radford–Majid smash counit $\varepsilon_{\#}(b \# h) = \varepsilon_B(b)\,\varepsilon_H(h)$. -/
noncomputable def bosonizeCounit : Bosonization R H B →ₗ[R] R := (lid R R).toLinearMap ∘ₗ
  map (counit (R := R) (A := B)) (counit (R := R) (A := H)) ∘ₗ
  (toTensorLinearEquiv R H B).toLinearMap
@[simp] theorem bosonizeCounit_bosonize (b : B) (h : H) : bosonizeCounit R H B (bosonize R b h) =
    Coalgebra.counit (R := R) b * Coalgebra.counit (R := R) h := (rfl)
end Counit

section Cores
variable {R : Type u} {H : Type v} {B : Type w} [CommSemiring R] [Semiring H] [Algebra R H]
  [AddCommMonoid B] [Module R B]
private noncomputable def comulStepCore :
    (B ⊗[R] (H ⊗[R] B)) ⊗[R] (H ⊗[R] H) →ₗ[R] Bosonization R H B ⊗[R] Bosonization R H B :=
  map (toTensorLinearEquiv R H B).symm.toLinearMap (toTensorLinearEquiv R H B).symm.toLinearMap ∘ₗ
    map ((LinearMap.mul' R H).lTensor B ∘ₗ (assoc R B H H).toLinearMap) LinearMap.id ∘ₗ
    (tensorTensorTensorComm R (B ⊗[R] H) B H H).toLinearMap ∘ₗ
    ((assoc R B H B).symm.toLinearMap.rTensor (H ⊗[R] H))
@[simp] private lemma comulStepCore_tmul (b₁ b₂ : B) (c h₁ h₂ : H) :
    comulStepCore ((b₁ ⊗ₜ[R] (c ⊗ₜ[R] b₂)) ⊗ₜ[R] (h₁ ⊗ₜ[R] h₂)) =
      bosonize R b₁ (c * h₁) ⊗ₜ[R] bosonize R b₂ h₂ := (rfl)
private noncomputable def coassocCore :
    (B ⊗[R] (H ⊗[R] (B ⊗[R] (H ⊗[R] B)))) ⊗[R] (H ⊗[R] (H ⊗[R] H)) →ₗ[R]
      Bosonization R H B ⊗[R] (Bosonization R H B ⊗[R] Bosonization R H B) :=
  map ((toTensorLinearEquiv R H B).symm.toLinearMap ∘ₗ (LinearMap.mul' R H).lTensor B ∘ₗ
        (assoc R B H H).toLinearMap)
      (map ((toTensorLinearEquiv R H B).symm.toLinearMap ∘ₗ (LinearMap.mul' R H).lTensor B ∘ₗ
          (assoc R B H H).toLinearMap) (toTensorLinearEquiv R H B).symm.toLinearMap ∘ₗ
        (tensorTensorTensorComm R (B ⊗[R] H) B H H).toLinearMap ∘ₗ
        ((assoc R B H B).symm.toLinearMap.rTensor (H ⊗[R] H))) ∘ₗ
    (tensorTensorTensorComm R (B ⊗[R] H) (B ⊗[R] (H ⊗[R] B)) H (H ⊗[R] H)).toLinearMap ∘ₗ
    ((assoc R B H (B ⊗[R] (H ⊗[R] B))).symm.toLinearMap.rTensor (H ⊗[R] (H ⊗[R] H)))
@[simp] private lemma coassocCore_tmul (b₁ b₂ b₃ : B) (c₁₂ c₂ h₁ h₂ h₃ : H) :
    coassocCore ((b₁ ⊗ₜ[R] (c₁₂ ⊗ₜ[R] (b₂ ⊗ₜ[R] (c₂ ⊗ₜ[R] b₃)))) ⊗ₜ[R]
        (h₁ ⊗ₜ[R] (h₂ ⊗ₜ[R] h₃))) =
      bosonize R b₁ (c₁₂ * h₁) ⊗ₜ[R] (bosonize R b₂ (c₂ * h₂) ⊗ₜ[R] bosonize R b₃ h₃) := (rfl)
private noncomputable def combineLeft :
    (B ⊗[R] (H ⊗[R] B)) ⊗[R] (H ⊗[R] (H ⊗[R] B)) →ₗ[R]
      B ⊗[R] (H ⊗[R] (B ⊗[R] (H ⊗[R] B))) :=
  (map (LinearMap.mul' R H) LinearMap.id ∘ₗ
      (tensorTensorTensorComm R H B H (H ⊗[R] B)).toLinearMap).lTensor B ∘ₗ
    (assoc R B (H ⊗[R] B) (H ⊗[R] (H ⊗[R] B))).toLinearMap
@[simp] private lemma combineLeft_tmul (b₁₁ b₁₂' : B) (d c₁ : H) (w : H ⊗[R] B) :
    combineLeft ((b₁₁ ⊗ₜ[R] (d ⊗ₜ[R] b₁₂')) ⊗ₜ[R] (c₁ ⊗ₜ[R] w)) =
      b₁₁ ⊗ₜ[R] ((d * c₁) ⊗ₜ[R] (b₁₂' ⊗ₜ[R] w)) := by
  refine _root_.TensorProduct.inductionOn (w) (fun _a _b ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hx, hy])
  rfl
end Cores

section ComulDef
variable {R : Type u} {H : Type v} {B : Type w} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [AddCommMonoid B] [Module R B] [LeftComodule R H B] [Coalgebra R B]
omit [Coalgebra R B] in
private noncomputable def lcoactMulLcoact2 :
    B ⊗[R] (B ⊗[R] B) →ₗ[R] B ⊗[R] (H ⊗[R] (B ⊗[R] (H ⊗[R] B))) :=
  combineLeft ∘ₗ map ((lcoact (R := R) (C := H) (M := B)).lTensor B)
    ((lcoact (R := R) (C := H) (M := B)).lTensor H ∘ₗ lcoact (R := R) (C := H) (M := B)) ∘ₗ
    (assoc R B B B).symm.toLinearMap
omit [Coalgebra R B] in
@[simp] private lemma lcoactMulLcoact2_tmul (b₁ b₂ b₃ : B) :
    lcoactMulLcoact2 (b₁ ⊗ₜ[R] (b₂ ⊗ₜ[R] b₃)) = combineLeft
      (((lcoact (R := R) (C := H) (M := B)).lTensor B (b₁ ⊗ₜ[R] b₂)) ⊗ₜ[R]
        ((lcoact (R := R) (C := H) (M := B)).lTensor H (lcoact (R := R) (C := H) b₃))) := (rfl)
variable (R H B) in
/-- Radford–Majid smash comultiplication sending $b \# h$ to
$\sum (b^{(1)} \# (b^{(2)})_{(-1)} h_{(1)}) \otimes ((b^{(2)})_{(0)} \# h_{(2)})$. -/
noncomputable def bosonizeComul :
    Bosonization R H B →ₗ[R] Bosonization R H B ⊗[R] Bosonization R H B := comulStepCore ∘ₗ
  ((lcoact (R := R) (C := H) (M := B)).lTensor B).rTensor (H ⊗[R] H) ∘ₗ
  map (comul (R := R) (A := B)) (comul (R := R) (A := H)) ∘ₗ
  (toTensorLinearEquiv R H B).toLinearMap
private lemma bosonizeComul_bosonize_eq (b : B) (h : H) : bosonizeComul R H B (bosonize R b h) =
    comulStepCore (((lcoact (R := R) (C := H) (M := B)).lTensor B (comul (R := R) b)) ⊗ₜ[R]
      comul (R := R) h) := (rfl)
private lemma bosonizeComul_sum {ι κ : Type*} {b : B} {h : H}
    (rb : Coalgebra.Repr R b ι) (rh : Coalgebra.Repr R h κ) :
    bosonizeComul R H B (bosonize R b h) = ∑ i ∈ rb.index, ∑ j ∈ rh.index,
      map ((bosonizeRight R H B (rb.left i)).comp (LinearMap.mulRight R (rh.left j)))
        (bosonizeLeft R H B (rh.right j)) (lcoact (R := R) (C := H) (rb.right i)) := by
  rw [bosonizeComul_bosonize_eq, ← rb.eq, ← rh.eq, map_sum, sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [lTensor_tmul]
  refine _root_.TensorProduct.inductionOn (lcoact (R := R) (C := H) (rb.right i))
    (fun _a _b ↦ ?_) (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, hx, hy])
  simp
private lemma bosonizeComul_rTensor_counit :
    (bosonizeCounit R H B).rTensor (Bosonization R H B) ∘ₗ bosonizeComul R H B =
      _root_.TensorProduct.mk R R (Bosonization R H B) 1 := linearMap_ext fun b h ↦ by
  have hw (b₁ : B) (w : H ⊗[R] B) (h₁ h₂ : H) : (bosonizeCounit R H B).rTensor
      (Bosonization R H B) (comulStepCore ((b₁ ⊗ₜ[R] w) ⊗ₜ[R] (h₁ ⊗ₜ[R] h₂))) = (1 : R) ⊗ₜ[R]
      bosonize R (counit (R := R) b₁ • lid R B ((counit (R := R) (A := H)).rTensor B w))
      (counit (R := R) h₁ • h₂) := by
    refine _root_.TensorProduct.inductionOn (w) (fun c b₂' ↦ ?_)
      (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, smul_add,
      HopfAlgebra.Bosonization.add_bosonize, hx, hy])
    simp only [comulStepCore_tmul, rTensor_tmul, bosonizeCounit_bosonize, Bialgebra.counit_mul,
      lid_tmul, bosonize_smul, smul_smul]
    rw [show (counit (R := R) b₁ * (counit (R := R) c * counit (R := R) h₁) : R) =
        (counit (R := R) b₁ * (counit (R := R) c * counit (R := R) h₁)) • (1 : R) by simp,
      smul_tmul, smul_bosonize]
    congr 3; ring
  have h1 (u : B ⊗[R] B) (v : H ⊗[R] H) : (bosonizeCounit R H B).rTensor (Bosonization R H B)
      (comulStepCore (((lcoact (R := R) (C := H) (M := B)).lTensor B u) ⊗ₜ[R] v)) =
      (1 : R) ⊗ₜ[R] bosonize R (lid R B ((counit (R := R)).rTensor B u))
      (lid R H ((counit (R := R)).rTensor H v)) := by
    refine _root_.TensorProduct.inductionOn (u) (fun b₁ b₂ ↦ ?_)
      (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add,
      HopfAlgebra.Bosonization.add_bosonize, hx, hy])
    refine _root_.TensorProduct.inductionOn (v) (fun h₁ h₂ ↦ ?_)
      (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, HopfAlgebra.Bosonization.bosonize_add, hx,
      hy])
    simp only [lTensor_tmul, hw, LeftComodule.lcounit_apply, rTensor_tmul, lid_tmul,
      bosonize_smul, one_smul]
  rw [comp_apply, bosonizeComul_bosonize_eq, h1, rTensor_counit_comul, rTensor_counit_comul]
  simp only [lid_tmul, one_smul, mk_apply]
end ComulDef
end CoalgebraOps

section Coalgebra
variable {R : Type u} {H : Type v} {B : Type w} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring B] [Algebra R B] [Module H B] [IsScalarTower R H B] [LeftComodule R H B]
  [LeftYetterDrinfeldModule R H B] [Coalgebra R B] [BraidedBialgebraInYD R H B]
omit [Module H B] [IsScalarTower R H B] [LeftYetterDrinfeldModule R H B]
  [BraidedBialgebraInYD R H B] in
private lemma bosonizeComul_coassoc_L (u : B ⊗[R] B) (v : H ⊗[R] H) :
    (assoc R (Bosonization R H B) (Bosonization R H B) (Bosonization R H B))
      ((bosonizeComul R H B).rTensor (Bosonization R H B) (comulStepCore
        (((lcoact (R := R) (C := H) (M := B)).lTensor B u) ⊗ₜ[R] v))) =
      coassocCore (lcoactMulLcoact2 ((assoc R B B B) ((comul (R := R)).rTensor B u)) ⊗ₜ[R]
        (assoc R H H H) ((comul (R := R)).rTensor H v)) := by
  refine _root_.TensorProduct.inductionOn (u) (fun b₁ b₂ ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hx, hy])
  refine _root_.TensorProduct.inductionOn (v) (fun h₁ h₂ ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hx, hy])
  simp only [lTensor_tmul, rTensor_tmul]
  have hstep (w : H ⊗[R] B) : (assoc R (Bosonization R H B) (Bosonization R H B)
      (Bosonization R H B)) ((bosonizeComul R H B).rTensor (Bosonization R H B)
        (comulStepCore ((b₁ ⊗ₜ[R] w) ⊗ₜ[R] (h₁ ⊗ₜ[R] h₂)))) = coassocCore (combineLeft
          (((lcoact (R := R) (C := H) (M := B)).lTensor B (comul (R := R) b₁)) ⊗ₜ[R]
            ((assoc R H H B) ((comul (R := R)).rTensor B w))) ⊗ₜ[R]
          (assoc R H H H) (comul (R := R) h₁ ⊗ₜ[R] h₂)) := by
    refine _root_.TensorProduct.inductionOn (w) (fun c b₂' ↦ ?_)
      (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, hx, hy])
    simp only [comulStepCore_tmul, rTensor_tmul, bosonizeComul_bosonize_eq, Bialgebra.comul_mul]
    change (assoc R (Bosonization R H B) (Bosonization R H B) (Bosonization R H B))
      (comulStepCore (((lcoact (R := R) (C := H) (M := B)).lTensor B (comul (R := R) b₁)) ⊗ₜ[R]
        (comul (R := R) c * comul (R := R) h₁)) ⊗ₜ[R] bosonize R b₂' h₂) = _
    refine _root_.TensorProduct.inductionOn (((lcoact (R := R) (C := H) (M := B)).lTensor B (comul
      (R := R) b₁))) (fun _a db₁₂ ↦ ?_) (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hx, hy])
    refine _root_.TensorProduct.inductionOn (db₁₂) (fun _a _b ↦ ?_)
      (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, hx, hy])
    refine _root_.TensorProduct.inductionOn (comul (R := R) h₁) (fun _a _b ↦ ?_)
      (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, mul_add, hx, hy])
    refine _root_.TensorProduct.inductionOn (comul (R := R) c) (fun _a _b ↦ ?_)
      (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, add_mul, hx, hy])
    simp [tmul_mul_tmul, mul_assoc]
  rw [hstep (lcoact (R := R) (C := H) b₂), lcoassoc_apply (R := R) (C := H) b₂]
  refine congrArg (fun z ↦ coassocCore (z ⊗ₜ[R]
    (assoc R H H H) (comul (R := R) h₁ ⊗ₜ[R] h₂))) ?_
  refine _root_.TensorProduct.inductionOn (comul (R := R) b₁) (fun _a _b ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hx, hy])
  simp [lcoactMulLcoact2_tmul]
private lemma bosonizeComul_coassoc_R (u : B ⊗[R] B) (v : H ⊗[R] H) :
    (bosonizeComul R H B).lTensor (Bosonization R H B) (comulStepCore
      (((lcoact (R := R) (C := H) (M := B)).lTensor B u) ⊗ₜ[R] v)) =
      coassocCore (lcoactMulLcoact2 ((comul (R := R)).lTensor B u) ⊗ₜ[R]
        (comul (R := R)).lTensor H v) := by
  refine _root_.TensorProduct.inductionOn (u) (fun b₁ b₂ ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hx, hy])
  refine _root_.TensorProduct.inductionOn (v) (fun h₁ h₂ ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hx, hy])
  simp only [lTensor_tmul]
  let l := lcoact (R := R) (C := H) (M := B)
  let rhsMap (v₂ : H ⊗[R] H) : H ⊗[R] (B ⊗[R] B) →ₗ[R]
      Bosonization R H B ⊗[R] (Bosonization R H B ⊗[R] Bosonization R H B) :=
    map ((bosonizeRight R H B b₁).comp (LinearMap.mulRight R h₁))
      (comulStepCore ∘ₗ (_root_.TensorProduct.mk R _ (H ⊗[R] H)).flip v₂ ∘ₗ l.lTensor B)
  have h1 : (bosonizeComul R H B).lTensor (Bosonization R H B) (comulStepCore ((b₁ ⊗ₜ[R] l b₂)
      ⊗ₜ[R] (h₁ ⊗ₜ[R] h₂))) = rhsMap (comul (R := R) h₂) ((comul (R := R) (A := B)).lTensor H
        (l b₂)) := by
    refine _root_.TensorProduct.inductionOn (l b₂) (fun _a _b ↦ ?_)
      (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, hx, hy])
    rfl
  have h2 (v₂ : H ⊗[R] H) (w : H ⊗[R] (B ⊗[R] B)) : rhsMap v₂ w = coassocCore
      ((_root_.TensorProduct.mk R B _ b₁ ∘ₗ map LinearMap.id (l.lTensor B)) w ⊗ₜ[R]
        (h₁ ⊗ₜ[R] v₂)) := by
    dsimp only [rhsMap]
    refine _root_.TensorProduct.inductionOn (v₂) (fun _a _b ↦ ?_)
      (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, LinearMap.add_apply, LinearMap.add_comp,
      LinearMap.comp_add, _root_.TensorProduct.map_add_right, hx, hy])
    refine _root_.TensorProduct.inductionOn (w) (fun _a b₂₁₂ ↦ ?_)
      (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hx, hy])
    simp only [map_tmul, comp_apply, mulRight_apply, bosonizeRight_apply, mk_apply]
    refine _root_.TensorProduct.inductionOn (l.lTensor B b₂₁₂) (fun _b wb ↦ ?_)
      (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, hx, hy])
    refine _root_.TensorProduct.inductionOn (wb) (fun _a _b ↦ ?_)
      (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, hx, hy])
    rfl
  rw [h1, BraidedBialgebraInYD.lcoact_comul_apply, h2]
  refine congrArg (fun z ↦ coassocCore (z ⊗ₜ[R] (h₁ ⊗ₜ[R] comul (R := R) h₂))) ?_
  dsimp only [l]
  refine _root_.TensorProduct.inductionOn (comul (R := R) b₂) (fun b₂₁ b₂₂ ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hx, hy])
  simp only [leftTensorCoact_tmul, lcoactMulLcoact2_tmul, lTensor_tmul]
  refine _root_.TensorProduct.inductionOn (lcoact (R := R) (C := H) b₂₁) (fun _a _b ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, hx, hy])
  refine _root_.TensorProduct.inductionOn (lcoact (R := R) (C := H) b₂₂) (fun _a _b ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hx, hy])
  simp [combineLeft_tmul]
private lemma bosonizeComul_coassoc :
    (assoc R (Bosonization R H B) (Bosonization R H B) (Bosonization R H B)).toLinearMap ∘ₗ
        (bosonizeComul R H B).rTensor (Bosonization R H B) ∘ₗ bosonizeComul R H B =
      (bosonizeComul R H B).lTensor (Bosonization R H B) ∘ₗ bosonizeComul R H B :=
  linearMap_ext fun b h ↦ by
    rw [comp_apply, comp_apply, comp_apply, coe_coe, bosonizeComul_bosonize_eq,
      bosonizeComul_coassoc_L, bosonizeComul_coassoc_R, Coalgebra.coassoc_apply (R := R) b,
      Coalgebra.coassoc_apply (R := R) h]
private lemma bosonizeComul_lTensor_counit :
    (bosonizeCounit R H B).lTensor (Bosonization R H B) ∘ₗ bosonizeComul R H B =
      (_root_.TensorProduct.mk R (Bosonization R H B) R).flip 1 := linearMap_ext fun b h ↦ by
  have hw (b₁ : B) (w : H ⊗[R] B) (h₁ h₂ : H) : (bosonizeCounit R H B).lTensor
      (Bosonization R H B) (comulStepCore ((b₁ ⊗ₜ[R] w) ⊗ₜ[R] (h₁ ⊗ₜ[R] h₂))) =
      bosonize R b₁ (rid R H ((counit (R := R) (A := B)).lTensor H w) *
      rid R H (h₁ ⊗ₜ[R] counit (R := R) h₂)) ⊗ₜ[R] (1 : R) := by
    refine _root_.TensorProduct.inductionOn (w) (fun c b₂' ↦ ?_)
      (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, add_mul,
      HopfAlgebra.Bosonization.bosonize_add, hx, hy])
    simp only [comulStepCore_tmul, lTensor_tmul, bosonizeCounit_bosonize, rid_tmul,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, bosonize_smul, smul_smul]
    rw [show (counit (R := R) b₂' * counit (R := R) h₂ : R) =
        (counit (R := R) b₂' * counit (R := R) h₂) • (1 : R) by simp,
      tmul_smul, smul_tmul', smul_bosonize]
    congr 3; ring
  have h1 (u : B ⊗[R] B) (v : H ⊗[R] H) : (bosonizeCounit R H B).lTensor (Bosonization R H B)
      (comulStepCore (((lcoact (R := R) (C := H) (M := B)).lTensor B u) ⊗ₜ[R] v)) = bosonize R
      (rid R B ((counit (R := R)).lTensor B u)) (rid R H ((counit (R := R)).lTensor H v)) ⊗ₜ[R]
      (1 : R) := by
    refine _root_.TensorProduct.inductionOn (u) (fun b₁ b₂ ↦ ?_)
      (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, HopfAlgebra.Bosonization.add_bosonize, hx,
      hy])
    refine _root_.TensorProduct.inductionOn (v) (fun h₁ h₂ ↦ ?_)
      (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add,
      HopfAlgebra.Bosonization.bosonize_add, hx, hy])
    simp only [lTensor_tmul, hw, BraidedBialgebraInYD.rid_counit_lcoact (R := R) (H := H),
      Algebra.smul_mul_assoc, one_mul, rid_tmul, bosonize_smul, smul_smul]; congr 3; ring
  rw [comp_apply, bosonizeComul_bosonize_eq, h1, lTensor_counit_comul, lTensor_counit_comul]
  simp only [rid_tmul, one_smul, LinearMap.flip_apply, mk_apply]
/-- Canonical $R$-coalgebra structure on the Radford–Majid bosonization $B \# H$. -/
noncomputable instance instCoalgebra : Coalgebra R (Bosonization R H B) where
  comul := bosonizeComul R H B; counit := bosonizeCounit R H B
  coassoc := by exact bosonizeComul_coassoc
  rTensor_counit_comp_comul := by exact bosonizeComul_rTensor_counit
  lTensor_counit_comp_comul := by exact bosonizeComul_lTensor_counit
@[simp] theorem comul_bosonize_def :
    Coalgebra.comul (R := R) (A := Bosonization R H B) = bosonizeComul R H B := (rfl)
theorem counit_bosonize_def :
    Coalgebra.counit (R := R) (A := Bosonization R H B) = bosonizeCounit R H B := (rfl)
@[simp, grind =] theorem counit_bosonize (b : B) (h : H) : Coalgebra.counit (R := R)
    (bosonize R b h) = Coalgebra.counit (R := R) b * Coalgebra.counit (R := R) h := (rfl)
theorem comul_bosonize_sum {ι κ : Type*} {b : B} {h : H}
    (rb : Coalgebra.Repr R b ι) (rh : Coalgebra.Repr R h κ) :
    Coalgebra.comul (R := R) (bosonize R b h) = ∑ i ∈ rb.index, ∑ j ∈ rh.index,
      _root_.TensorProduct.map ((bosonizeRight R H B (rb.left i)).comp
        (LinearMap.mulRight R (rh.left j))) (bosonizeLeft R H B (rh.right j))
        (LeftComodule.lcoact (R := R) (C := H) (rb.right i)) := bosonizeComul_sum rb rh
end Coalgebra

section HComulHelpers
variable {R : Type u} {H : Type v} {B : Type w} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [AddCommMonoid B] [Module R B]
private lemma comul4_eq (h : H) :
    ((assoc R H H H).symm.toLinearMap.lTensor H ∘ₗ (assoc R H H (H ⊗[R] H)).toLinearMap)
        (map (comul (R := R)) (comul (R := R)) (comul (R := R) h)) =
      ((comul (R := R)).rTensor H).lTensor H ((comul (R := R)).lTensor H (comul (R := R) h)) := by
  have h1 (z : (H ⊗[R] H) ⊗[R] H) :
      (assoc R H H (H ⊗[R] H)).toLinearMap ((comul (R := R)).lTensor (H ⊗[R] H) z) =
        ((comul (R := R)).lTensor H).lTensor H ((assoc R H H H).toLinearMap z) := by
    refine _root_.TensorProduct.inductionOn (z) (fun ab _c ↦ ?_)
      (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])
    refine _root_.TensorProduct.inductionOn (ab) (fun _a _b ↦ ?_)
      (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hx, hy])
    simp only [lTensor_tmul, coe_coe, assoc_tmul]
  have hmap : map (comul (R := R) (A := H)) (comul (R := R) (A := H)) =
      (comul (R := R)).lTensor (H ⊗[R] H) ∘ₗ (comul (R := R)).rTensor H :=
    _root_.TensorProduct.ext' fun _ _ ↦ rfl
  rw [comp_apply, hmap, comp_apply, h1]
  have hco := Coalgebra.coassoc_apply (R := R) h
  simp only [← coe_coe] at hco ⊢
  rw [hco]
  refine _root_.TensorProduct.inductionOn (comul (R := R) h) (fun h₁ h₂ ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])
  simp only [lTensor_tmul, coe_coe]
  exact congrArg (h₁ ⊗ₜ[R] ·) ((LinearEquiv.symm_apply_eq _).mpr
    (Coalgebra.coassoc_apply (R := R) h₂).symm)
private noncomputable def prepBH_mid :
    (B ⊗[R] B) ⊗[R] (H ⊗[R] (H ⊗[R] H)) →ₗ[R] (B ⊗[R] H) ⊗[R] ((H ⊗[R] B) ⊗[R] H) :=
  ((comm R B H).toLinearMap.rTensor H ∘ₗ (assoc R B H H).symm.toLinearMap).lTensor (B ⊗[R] H) ∘ₗ
    (tensorTensorTensorComm R B B H (H ⊗[R] H)).toLinearMap
private noncomputable def prepBH4 {B₂ : Type*} [AddCommMonoid B₂] [Module R B₂] :
    (B ⊗[R] B₂) ⊗[R] ((H ⊗[R] H) ⊗[R] (H ⊗[R] H)) →ₗ[R]
      (B ⊗[R] H) ⊗[R] (((H ⊗[R] H) ⊗[R] B₂) ⊗[R] H) :=
  (((comm R B₂ (H ⊗[R] H)).toLinearMap.rTensor H ∘ₗ
      (assoc R B₂ (H ⊗[R] H) H).symm.toLinearMap).lTensor (B ⊗[R] H)) ∘ₗ
    (tensorTensorTensorComm R B B₂ H ((H ⊗[R] H) ⊗[R] H)).toLinearMap ∘ₗ
    ((assoc R H H H).symm.toLinearMap.lTensor H ∘ₗ
      (assoc R H H (H ⊗[R] H)).toLinearMap).lTensor (B ⊗[R] B₂)
@[simp] private lemma prepBH4_tmul {B₂ : Type*} [AddCommMonoid B₂] [Module R B₂]
    (b₁ : B) (b₂ : B₂) (h₁ h₂ h₃ h₄ : H) :
    prepBH4 ((b₁ ⊗ₜ[R] b₂) ⊗ₜ[R] ((h₁ ⊗ₜ[R] h₂) ⊗ₜ[R] (h₃ ⊗ₜ[R] h₄))) =
      (b₁ ⊗ₜ[R] h₁) ⊗ₜ[R] (((h₂ ⊗ₜ[R] h₃) ⊗ₜ[R] b₂) ⊗ₜ[R] h₄) := (rfl)
private noncomputable def packBH :
    (B ⊗[R] H) ⊗[R] ((H ⊗[R] B) ⊗[R] H) →ₗ[R] (B ⊗[R] (H ⊗[R] B)) ⊗[R] (H ⊗[R] H) :=
  (tensorTensorTensorComm R B H (H ⊗[R] B) H).toLinearMap
@[simp] private lemma packBH_tmul (b₁ : B) (h₁ : H) (yb : H ⊗[R] B) (h₄ : H) :
    packBH ((b₁ ⊗ₜ[R] h₁) ⊗ₜ[R] (yb ⊗ₜ[R] h₄)) = (b₁ ⊗ₜ[R] yb) ⊗ₜ[R] (h₁ ⊗ₜ[R] h₄) := (rfl)
private lemma prepBH4_comul4 (u_b : B ⊗[R] B) (h : H) :
    prepBH4 (u_b ⊗ₜ[R] map (comul (R := R)) (comul (R := R)) (comul (R := R) h)) =
      (((comul (R := R) (A := H)).rTensor B).rTensor H).lTensor (B ⊗[R] H)
        (prepBH_mid (u_b ⊗ₜ[R] ((comul (R := R)).lTensor H (comul (R := R) h)))) := by
  have hc := comul4_eq (R := R) (H := H) h; simp only [comp_apply] at hc
  dsimp only [prepBH4, comp_apply, lTensor_tmul]; rw [hc]
  refine _root_.TensorProduct.inductionOn (u_b) (fun _a _b ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hx, hy])
  refine _root_.TensorProduct.inductionOn ((comul (R := R)).lTensor H (comul (R := R) h))
    (fun _a w ↦ ?_) (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hx, hy])
  refine _root_.TensorProduct.inductionOn (w) (fun _a _b ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hx, hy])
  simp [prepBH_mid]
end HComulHelpers

section BialgebraHelpers
variable {R : Type u} {H : Type v} {B : Type w} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring B] [Algebra R B] [Module H B] [IsScalarTower R H B]
private noncomputable def smashMulFromComul (a b : B) (g : H) :
    H ⊗[R] H →ₗ[R] Bosonization R H B := (toTensorLinearEquiv R H B).symm.toLinearMap ∘ₗ
  map (LinearMap.mulLeft R a ∘ₗ ydActRightMap R H B b) (LinearMap.mulRight R g)
@[simp] private lemma smashMulFromComul_tmul (a b : B) (g h₁ h₂ : H) :
    smashMulFromComul a b g (h₁ ⊗ₜ[R] h₂) = bosonize R (a * (h₁ • b)) (h₂ * g) := by
  simp [smashMulFromComul]
private noncomputable def smashActMul : (B ⊗[R] H) ⊗[R] (B ⊗[R] H) →ₗ[R] B :=
  LinearMap.mul' R B ∘ₗ (ydActMap R H B ∘ₗ (LinearMap.mul' R H).rTensor B ∘ₗ
    (assoc R H H B).symm.toLinearMap).lTensor B ∘ₗ
    (assoc R B H (H ⊗[R] B)).toLinearMap ∘ₗ (comm R B H).toLinearMap.lTensor (B ⊗[R] H)
private noncomputable def evalCombineComulMul :
    ((B ⊗[R] (H ⊗[R] (H ⊗[R] B))) ⊗[R] ((B ⊗[R] (H ⊗[R] B)) ⊗[R] (H ⊗[R] H))) ⊗[R]
        (H ⊗[R] H) →ₗ[R] Bosonization R H B ⊗[R] Bosonization R H B :=
  ((toTensorLinearEquiv R H B).symm.toLinearMap).rTensor (Bosonization R H B) ∘ₗ
    (assoc R B H (Bosonization R H B)).symm.toLinearMap ∘ₗ
    map (smashActMul ∘ₗ (assoc R (B ⊗[R] H) B H).toLinearMap)
      (map (LinearMap.mul' R H) (toTensorLinearEquiv R H B).symm.toLinearMap ∘ₗ
        (tensorTensorTensorComm R H B H H).toLinearMap) ∘ₗ
    (tensorTensorTensorComm R ((B ⊗[R] H) ⊗[R] B) (H ⊗[R] B) H (H ⊗[R] H)).toLinearMap ∘ₗ
    map (map LinearMap.id (map (LinearMap.mul' R H) (LinearMap.mul' R B) ∘ₗ
        (tensorTensorTensorComm R H B H B).toLinearMap) ∘ₗ
      (tensorTensorTensorComm R (B ⊗[R] H) (H ⊗[R] B) B (H ⊗[R] B)).toLinearMap ∘ₗ
      (assoc R B H (H ⊗[R] B)).symm.toLinearMap.rTensor (B ⊗[R] (H ⊗[R] B)))
      (((LinearMap.mul' R H).lTensor H ∘ₗ (comm R H H).toLinearMap.lTensor H ∘ₗ
        (assoc R H H H).toLinearMap ∘ₗ (comm R H (H ⊗[R] H)).toLinearMap).lTensor H ∘ₗ
      (assoc R H H (H ⊗[R] H)).toLinearMap) ∘ₗ
    (assoc R ((B ⊗[R] (H ⊗[R] (H ⊗[R] B))) ⊗[R] (B ⊗[R] (H ⊗[R] B)))
      (H ⊗[R] H) (H ⊗[R] H)).toLinearMap ∘ₗ
    (assoc R (B ⊗[R] (H ⊗[R] (H ⊗[R] B))) (B ⊗[R] (H ⊗[R] B))
      (H ⊗[R] H)).symm.toLinearMap.rTensor (H ⊗[R] H)
@[simp] private lemma evalCombineComulMul_tmul (a₁ a₂' b₁ b₂' : B) (c₁ c₂ d h₁ h₄ g₁ g₂ : H) :
    evalCombineComulMul (((a₁ ⊗ₜ[R] (c₁ ⊗ₜ[R] (c₂ ⊗ₜ[R] a₂'))) ⊗ₜ[R]
        ((b₁ ⊗ₜ[R] (d ⊗ₜ[R] b₂')) ⊗ₜ[R] (h₁ ⊗ₜ[R] h₄))) ⊗ₜ[R] (g₁ ⊗ₜ[R] g₂)) =
      bosonize R (a₁ * ((c₁ * h₁) • b₁)) (c₂ * d * g₁) ⊗ₜ[R]
        bosonize R (a₂' * b₂') (h₄ * g₂) := by simp [evalCombineComulMul, smashActMul]
private lemma bosonize_mul_eq_smashMulFromComul (a b : B) (h g : H) :
    bosonize R a h * bosonize R b g = smashMulFromComul a b g (comul (R := R) h) := by
  rw [bosonize_mul_bosonize a b (ℛ R h) g, ← (ℛ R h).eq, map_sum]; simp
private noncomputable def ydRhsLcoact : (H ⊗[R] H) ⊗[R] (H ⊗[R] B) →ₗ[R] H ⊗[R] B :=
  map (LinearMap.mul' R H) (ydActMap R H B) ∘ₗ (tensorTensorTensorComm R H H H B).toLinearMap
@[simp] private lemma ydRhsLcoact_tmul (h₂ h₃ c : H) (b : B) :
    ydRhsLcoact ((h₂ ⊗ₜ[R] h₃) ⊗ₜ[R] (c ⊗ₜ[R] b)) = (h₂ * c) ⊗ₜ[R] (h₃ • b) := by
  simp [ydRhsLcoact]
section YDOnPair
variable [LeftComodule R H B]
private noncomputable def ydLhsOnPair : (H ⊗[R] H) ⊗[R] B →ₗ[R] H ⊗[R] B :=
  (LinearMap.mul' R H).rTensor B ∘ₗ
    ((assoc R H B H).trans (((comm R B H).lTensor H).trans (assoc R H H B).symm)).toLinearMap ∘ₗ
    (lcoact (R := R) (C := H) (M := B) ∘ₗ ydActMap R H B).rTensor H ∘ₗ
    ((assoc R H H B).trans (((comm R H B).lTensor H).trans (assoc R H B H).symm)).toLinearMap
@[simp] private lemma ydLhsOnPair_tmul (h₂ h₃ : H) (b : B) :
    ydLhsOnPair ((h₂ ⊗ₜ[R] h₃) ⊗ₜ[R] b) =
      (LinearMap.mulRight R h₃).rTensor B (lcoact (R := R) (C := H) (h₂ • b)) := by
  have hz (z : H ⊗[R] B) : ((LinearMap.mul' R H).rTensor B ∘ₗ ((assoc R H B H).trans
      (((comm R B H).lTensor H).trans (assoc R H H B).symm)).toLinearMap) (z ⊗ₜ[R] h₃) =
      (LinearMap.mulRight R h₃).rTensor B z := by
    refine _root_.TensorProduct.inductionOn (z) (fun _a _b ↦ ?_)
      (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hx, hy])
    rfl
  simpa [ydLhsOnPair] using hz (lcoact (R := R) (C := H) (h₂ • b))
private lemma ydLhsOnPair_comp :
    ydLhsOnPair ∘ₗ (comul (R := R) (A := H)).rTensor B = ydCompatLhs R H B := by
  rw [ydCompatLhs_def]; rfl
private noncomputable def ydRhsOnPair : (H ⊗[R] H) ⊗[R] B →ₗ[R] H ⊗[R] B :=
  ydRhsLcoact ∘ₗ (lcoact (R := R) (C := H) (M := B)).lTensor (H ⊗[R] H)
private lemma ydRhsOnPair_comp :
    ydRhsOnPair ∘ₗ (comul (R := R) (A := H)).rTensor B = ydCompatRhs R H B := by
  rw [ydCompatRhs_def]; rfl
private lemma ydRhsOnPair_prepBH4 (u_b : B ⊗[R] B) (w : (H ⊗[R] H) ⊗[R] (H ⊗[R] H)) :
    (ydRhsOnPair.rTensor H).lTensor (B ⊗[R] H) (prepBH4 (u_b ⊗ₜ[R] w)) =
      (ydRhsLcoact.rTensor H).lTensor (B ⊗[R] H)
        (prepBH4 (((lcoact (R := R) (C := H) (M := B)).lTensor B u_b) ⊗ₜ[R] w)) := by
  refine _root_.TensorProduct.inductionOn (u_b) (fun _a _b ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hx, hy])
  refine _root_.TensorProduct.inductionOn (w) (fun w₁ w₂ ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hx, hy])
  refine _root_.TensorProduct.inductionOn (w₁) (fun _a _b ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, hx, hy])
  refine _root_.TensorProduct.inductionOn (w₂) (fun _a _b ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hx, hy])
  rfl
end YDOnPair
end BialgebraHelpers

section Bialgebra
variable {R : Type u} {H : Type v} {B : Type w} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring B] [Algebra R B] [Module H B] [IsScalarTower R H B] [LeftComodule R H B]
  [LeftYetterDrinfeldModule R H B] [Coalgebra R B] [BraidedBialgebraInYD R H B]
private noncomputable def evalYD (a b : B) (g : H) (F : (H ⊗[R] H) ⊗[R] B →ₗ[R] H ⊗[R] B)
    (w : (H ⊗[R] H) ⊗[R] (H ⊗[R] H)) : Bosonization R H B ⊗[R] Bosonization R H B :=
  evalCombineComulMul ((((lcoact (R := R) (C := H) (M := B)).lTensor H ∘ₗ
      lcoact (R := R) (C := H) (M := B)).lTensor B (comul (R := R) a) ⊗ₜ[R]
    packBH ((F.rTensor H).lTensor (B ⊗[R] H) (prepBH4 (comul (R := R) b ⊗ₜ[R] w)))) ⊗ₜ[R]
    comul (R := R) g)
private lemma bosonizeComul_mul_L (a b : B) (g : H) (w : H ⊗[R] H) :
    bosonizeComul R H B (smashMulFromComul a b g w) =
      evalYD a b g ydLhsOnPair (map (comul (R := R)) (comul (R := R)) w) := by
  dsimp only [evalYD]
  refine _root_.TensorProduct.inductionOn (w) (fun hL hR ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, hx, hy])
  rw [smashMulFromComul_tmul, bosonizeComul_bosonize_eq,
    BraidedBialgebraInYD.comul_mul_braided_apply (H := H),
    BraidedBialgebraInYD.comul_smul (H := H), TauCeti.BialgebraModule.tensorAction_apply,
    Bialgebra.comul_mul, map_tmul]
  refine _root_.TensorProduct.inductionOn (comul (R := R) a) (fun _a a₂ ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hx, hy])
  refine _root_.TensorProduct.inductionOn (comul (R := R) b) (fun _b b₂ ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, hx, hy])
  refine _root_.TensorProduct.inductionOn (comul (R := R) hL) (fun _c h₂ ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, LinearMap.add_apply, hx, hy])
  refine _root_.TensorProduct.inductionOn (comul (R := R) hR) (fun _a _b ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, add_mul, hx, hy])
  refine _root_.TensorProduct.inductionOn (comul (R := R) g) (fun _a _b ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, mul_add, hx, hy])
  simp only [lTensor_tmul, rTensor_tmul, comp_apply, TauCeti.BialgebraModule.tensorPairAction_tmul,
    braidedTensorMul_tmul, ydBraiding_tmul, prepBH4_tmul, ydLhsOnPair_tmul, packBH_tmul]
  refine _root_.TensorProduct.inductionOn (lcoact (R := R) (C := H) a₂) (fun _d a₂' ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, hx, hy])
  simp only [map_tmul, ydActRightMap_apply, id_apply, mulLeft_apply, mulRight_apply, lTensor_tmul]
  rw [BraidedBialgebraInYD.lcoact_mul (R := R) (H := H)]
  refine _root_.TensorProduct.inductionOn (lcoact (R := R) (C := H) a₂') (fun _a _b ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, add_mul, hx, hy])
  refine _root_.TensorProduct.inductionOn (lcoact (R := R) (C := H) (h₂ • b₂)) (fun _a _b ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, mul_add, hx, hy])
  simp [tmul_mul_tmul, mul_smul, mul_assoc]
private lemma bosonizeComul_mul_R (a b : B) (g : H) (v : H ⊗[R] H) :
    comulStepCore (((lcoact (R := R) (C := H) (M := B)).lTensor B (comul (R := R) a)) ⊗ₜ[R] v) *
        bosonizeComul R H B (bosonize R b g) =
      evalYD a b g ydRhsOnPair (map (comul (R := R)) (comul (R := R)) v) := by
  dsimp only [evalYD]
  refine _root_.TensorProduct.inductionOn (v) (fun hA hB ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, add_mul, hx, hy])
  have huA : ((lcoact (R := R) (C := H) (M := B)).lTensor H ∘ₗ
        lcoact (R := R) (C := H) (M := B)).lTensor B (comul (R := R) a) =
      ((assoc R H H B).toLinearMap.lTensor B ∘ₗ ((comul (R := R)).rTensor B ∘ₗ
        lcoact (R := R) (C := H) (M := B)).lTensor B) (comul (R := R) a) := by
    rw [← LinearMap.lTensor_comp]; congr 2
    exact LinearMap.ext fun x ↦ (lcoassoc_apply (R := R) (C := H) x).symm
  rw [huA, bosonizeComul_bosonize_eq b g, ydRhsOnPair_prepBH4]; simp only [map_tmul]
  refine _root_.TensorProduct.inductionOn (comul (R := R) a) (fun _a a₂ ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, add_mul, hx, hy])
  refine _root_.TensorProduct.inductionOn (comul (R := R) b) (fun _b b₂ ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, mul_add, hx, hy])
  refine _root_.TensorProduct.inductionOn (comul (R := R) g) (fun _a _b ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, mul_add, hx, hy])
  simp only [lTensor_tmul, comp_apply, coe_coe]
  refine _root_.TensorProduct.inductionOn (lcoact (R := R) (C := H) a₂) (fun c _c ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, add_mul, hx, hy])
  refine _root_.TensorProduct.inductionOn (lcoact (R := R) (C := H) b₂) (fun _a _b ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, mul_add, hx, hy])
  simp only [rTensor_tmul, comulStepCore_tmul, tmul_mul_tmul, bosonize_mul_eq_smashMulFromComul,
    Bialgebra.comul_mul]
  refine _root_.TensorProduct.inductionOn (comul (R := R) hA) (fun _a _b ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, mul_add, hx, hy])
  refine _root_.TensorProduct.inductionOn (comul (R := R) hB) (fun _a _b ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, hx, hy])
  refine _root_.TensorProduct.inductionOn (comul (R := R) c) (fun _a _b ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, add_mul, hx, hy])
  simp [tmul_mul_tmul, mul_assoc]
private lemma bosonizeComul_mul (x y : Bosonization R H B) :
    bosonizeComul R H B (x * y) = bosonizeComul R H B x * bosonizeComul R H B y := by
  induction x using inductionOn with
  | hadd _ _ hx₁ hx₂ => rw [add_mul, map_add, map_add, add_mul, hx₁, hx₂]
  | hbosonize a h => induction y using inductionOn with
    | hadd _ _ hy₁ hy₂ => rw [mul_add, map_add, map_add, mul_add, hy₁, hy₂]
    | hbosonize b g =>
      rw [bosonize_mul_eq_smashMulFromComul, bosonizeComul_mul_L,
        bosonizeComul_bosonize_eq a h, bosonizeComul_mul_R]
      have hE (F : (H ⊗[R] H) ⊗[R] B →ₗ[R] H ⊗[R] B) : evalYD a b g F (map (comul (R := R))
            (comul (R := R)) (comul (R := R) h)) = evalCombineComulMul ((((lcoact (R := R)
              (C := H) (M := B)).lTensor H ∘ₗ lcoact (R := R) (C := H) (M := B)).lTensor B
              (comul (R := R) a) ⊗ₜ[R] packBH (((F ∘ₗ (comul (R := R) (A := H)).rTensor B).rTensor
              H).lTensor (B ⊗[R] H) (prepBH_mid (comul (R := R) b ⊗ₜ[R]
              ((comul (R := R)).lTensor H (comul (R := R) h)))))) ⊗ₜ[R] comul (R := R) g) := by
        simp only [evalYD, prepBH4_comul4]; congr 4
        rw [← comp_apply, ← LinearMap.lTensor_comp, ← LinearMap.rTensor_comp]
      rw [hE ydLhsOnPair, hE ydRhsOnPair, ydLhsOnPair_comp, ydRhsOnPair_comp,
        LeftYetterDrinfeldModule.yd_compat]
private lemma bosonizeComul_one :
    bosonizeComul R H B (1 : Bosonization R H B) = 1 ⊗ₜ[R] (1 : Bosonization R H B) := by
  change bosonizeComul R H B (bosonize R 1 1) = _
  rw [bosonizeComul_bosonize_eq, BraidedBialgebraInYD.comul_one (R := R) (H := H),
    Bialgebra.comul_one, Algebra.TensorProduct.one_def, lTensor_tmul,
    BraidedBialgebraInYD.lcoact_one (R := R) (H := H) (B := B), Algebra.TensorProduct.one_def,
    comulStepCore_tmul, mul_one]; rfl
private lemma bosonizeCounit_mul (x y : Bosonization R H B) :
    bosonizeCounit R H B (x * y) = bosonizeCounit R H B x * bosonizeCounit R H B y := by
  induction x using inductionOn with
  | hadd _ _ hx₁ hx₂ => simp only [add_mul, map_add, hx₁, hx₂]
  | hbosonize a h => induction y using inductionOn with
    | hadd _ _ hy₁ hy₂ => simp only [mul_add, map_add, hy₁, hy₂]
    | hbosonize b g =>
      rw [bosonize_mul_bosonize a b (ℛ R h) g, map_sum, bosonizeCounit_bosonize,
        bosonizeCounit_bosonize]
      have hsum : ∑ i ∈ (ℛ R h).index, counit (R := R) ((ℛ R h).left i) *
            counit (R := R) ((ℛ R h).right i) = counit (R := R) h := by
        simpa [map_sum, smul_eq_mul] using
          congrArg (counit (R := R) (A := H)) (sum_counit_smul (ℛ R h))
      simp only [bosonizeCounit_bosonize, BraidedBialgebraInYD.counit_mul (R := R) (H := H),
        BraidedBialgebraInYD.counit_smul (R := R) (H := H), Bialgebra.counit_mul]
      rw [← hsum]; simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
private lemma bosonizeCounit_one : bosonizeCounit R H B (1 : Bosonization R H B) = 1 := by
  change bosonizeCounit R H B (bosonize R 1 1) = 1
  rw [bosonizeCounit_bosonize, BraidedBialgebraInYD.counit_one (R := R) (H := H),
    Bialgebra.counit_one, mul_one]
/-- Canonical $R$-bialgebra structure on the Radford–Majid bosonization $B \# H$. -/
noncomputable instance instBialgebra : Bialgebra R (Bosonization R H B) :=
  Bialgebra.mk' R (Bosonization R H B) (by exact bosonizeCounit_one)
    (by intro _ _; exact bosonizeCounit_mul _ _) (by exact bosonizeComul_one)
    (by intro _ _; exact bosonizeComul_mul _ _)
end Bialgebra

section SplitMaps
variable {R : Type u} {H : Type v} {B : Type w} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring B] [Algebra R B] [Module H B] [IsScalarTower R H B] [LeftComodule R H B]
  [LeftYetterDrinfeldModule R H B] [Coalgebra R B] [BraidedBialgebraInYD R H B]
private lemma comul_bosonize_one (h : H) : Coalgebra.comul (R := R) (bosonize R (1 : B) h) =
    Algebra.TensorProduct.map (includeRightAlgHom (R := R) (B := B)) includeRightAlgHom
      (comul (R := R) h) := by
  let rb1 : Coalgebra.Repr R (1 : B) Unit := ⟨{()}, fun _ ↦ 1, fun _ ↦ 1,
    by simp [BraidedBialgebraInYD.comul_one (R := R) (H := H)]⟩
  simp only [comul_bosonize_def, bosonizeComul_sum rb1 (ℛ R h), rb1, Finset.sum_singleton,
    BraidedBialgebraInYD.lcoact_one (R := R) (H := H) (B := B), Algebra.TensorProduct.one_def,
    map_tmul, comp_apply, mulRight_apply, one_mul, bosonizeRight_apply, bosonizeLeft_apply,
    Algebra.TensorProduct.map_tmul, includeRightAlgHom_apply, ← (ℛ R h).eq, map_sum]
/-- Canonical bialgebra inclusion $\iota_H \colon H \hookrightarrow B \# H$. -/
noncomputable def includeRightBialgHom : H →ₐc[R] Bosonization R H B :=
  BialgHom.ofAlgHom includeRightAlgHom
    (AlgHom.ext fun _ ↦ by simp [BraidedBialgebraInYD.counit_one (R := R) (H := H)])
    (AlgHom.ext fun h ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
        Bialgebra.comulAlgHom_apply, includeRightAlgHom_apply, comul_bosonize_one])
@[simp] theorem includeRightBialgHom_apply (h : H) :
    includeRightBialgHom (R := R) (B := B) h = bosonize R 1 h := (rfl)
private noncomputable def counitAlgHomB : B →ₐ[R] R := AlgHom.ofLinearMap
  (counit (R := R) (A := B)) (BraidedBialgebraInYD.counit_one (R := R) (H := H))
  (BraidedBialgebraInYD.counit_mul (R := R) (H := H))
/-- Canonical $R$-algebra projection $\pi_H \colon B \# H \to_R H$, $b \# h \mapsto
\varepsilon_B(b)\,h$. -/
noncomputable def projRightAlgHom : Bosonization R H B →ₐ[R] H :=
  (lift (k := R) (A := B) (H := H) ((Algebra.ofId R H).comp (counitAlgHomB (H := H)))
    (AlgHom.id R H) (isCovariantPair_iff.mpr fun h b ↦ by
      simp only [AlgHom.id_apply, AlgHom.comp_apply, Algebra.ofId_apply, counitAlgHomB,
        AlgHom.ofLinearMap_apply]
      rw [← Algebra.commutes]; nth_rw 1 [← sum_counit_smul (ℛ R h)]
      simp only [Algebra.smul_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [BraidedBialgebraInYD.counit_smul (R := R) (H := H),
        mul_comm (counit (R := R) ((ℛ R h).left i)), map_mul, mul_assoc])).comp
    (toSmashAlgEquiv R H B).toAlgHom
@[simp, grind =] theorem projRightAlgHom_bosonize (b : B) (h : H) :
    projRightAlgHom (bosonize R b h) = Coalgebra.counit (R := R) b • h := by
  have hs : (toSmashAlgEquiv R H B).toAlgHom (bosonize R b h) = smash R b h := rfl
  rw [projRightAlgHom, AlgHom.comp_apply, hs, lift_smash]; simp [counitAlgHomB, Algebra.smul_def]
private lemma projRight_comul_map (b₁ : B) (w : H ⊗[R] B) :
    (Algebra.TensorProduct.map (projRightAlgHom (R := R) (H := H) (B := B)) projRightAlgHom)
      (map ((bosonizeRight R H B b₁).comp (LinearMap.mulRight R 1)) (bosonizeLeft R H B 1) w) =
      counit (R := R) b₁ • ((rid R H ((counit (R := R) (A := B)).lTensor H w)) ⊗ₜ[R] (1 : H)) := by
  refine _root_.TensorProduct.inductionOn (w) (fun _a _b ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, smul_add, smul_tmul', hx, hy])
  simp only [map_tmul, comp_apply, bosonizeRight_apply, mulRight_apply, mul_one, bosonizeLeft_apply,
    Algebra.TensorProduct.map_tmul, projRightAlgHom_bosonize, lTensor_tmul, rid_tmul, tmul_smul,
    ← smul_tmul']; rw [smul_comm]
/-- Canonical $R$-bialgebra projection $\pi_H \colon B \# H \twoheadrightarrow H$. -/
noncomputable def projRightBialgHom : Bosonization R H B →ₐc[R] H :=
  BialgHom.ofAlgHom projRightAlgHom
    (algHom_ext (AlgHom.ext fun _ ↦ by simp)
      (AlgHom.ext fun _ ↦ by simp [BraidedBialgebraInYD.counit_one (R := R) (H := H)]))
    (algHom_ext (AlgHom.ext fun b ↦ by
        let rh1 : Coalgebra.Repr R (1 : H) Unit := ⟨{()}, fun _ ↦ 1, fun _ ↦ 1,
          by simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def]⟩
        have hsum : ∑ i ∈ (ℛ R b).index, counit (R := R) ((ℛ R b).left i) *
              counit (R := R) ((ℛ R b).right i) = counit (R := R) b := by
          simpa [map_sum, smul_eq_mul] using
            congrArg (counit (R := R) (A := B)) (sum_counit_smul (ℛ R b))
        simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, includeLeftAlgHom_apply,
          comul_bosonize_def]; rw [bosonizeComul_sum (ℛ R b) rh1]
        simp only [rh1, Finset.sum_singleton, map_sum, projRight_comul_map,
          BraidedBialgebraInYD.rid_counit_lcoact, ← smul_tmul', ← mul_smul, ← Finset.sum_smul,
          hsum, projRightAlgHom_bosonize, map_smul, Bialgebra.comul_one,
          Algebra.TensorProduct.one_def])
      (AlgHom.ext fun h ↦ by
        have hmap : (Algebra.TensorProduct.map (projRightAlgHom (R := R) (H := H) (B := B))
              (projRightAlgHom (R := R) (H := H) (B := B))).comp (Algebra.TensorProduct.map
                (includeRightAlgHom (R := R) (B := B)) (includeRightAlgHom (R := R) (B := B))) =
              AlgHom.id R (H ⊗[R] H) := by
          ext x <;> simp [BraidedBialgebraInYD.counit_one (R := R) (H := H)]
        simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, includeRightAlgHom_apply,
          comul_bosonize_one]
        simpa [BraidedBialgebraInYD.counit_one (R := R) (H := H)] using
          DFunLike.congr_fun hmap (comul (R := R) h)))
@[simp, grind =] theorem projRightBialgHom_bosonize (b : B) (h : H) :
    projRightBialgHom (bosonize R b h) = Coalgebra.counit (R := R) b • h :=
  projRightAlgHom_bosonize b h
@[simp] theorem projRight_comp_includeRight :
    (projRightBialgHom : Bosonization R H B →ₐc[R] H).comp includeRightBialgHom =
      BialgHom.id R H := BialgHom.coe_toAlgHom_injective
  (AlgHom.ext fun _ ↦ by simp [BraidedBialgebraInYD.counit_one (R := R) (H := H)])
theorem includeRightBialgHom_injective :
    Function.Injective (includeRightBialgHom : H →ₐc[R] Bosonization R H B) :=
  Function.LeftInverse.injective (g := projRightBialgHom) fun _ ↦ by
    simp [BraidedBialgebraInYD.counit_one (R := R) (H := H)]
theorem projRightBialgHom_surjective :
    Function.Surjective (projRightBialgHom : Bosonization R H B →ₐc[R] H) :=
  Function.RightInverse.surjective (g := includeRightBialgHom) fun _ ↦ by
    simp [BraidedBialgebraInYD.counit_one (R := R) (H := H)]
end SplitMaps

section HopfAlgebra
variable {R : Type u} {H : Type v} {B : Type w} [CommRing R] [Ring H] [HopfAlgebra R H]
  [Ring B] [Algebra R B] [Module H B] [IsScalarTower R H B] [LeftComodule R H B]
  [LeftYetterDrinfeldModule R H B] [Coalgebra R B] [BraidedHopfAlgebraInYD R H B]
private noncomputable def bosonizeAntipodeCore : (H ⊗[R] B) ⊗[R] H →ₗ[R] Bosonization R H B :=
  LinearMap.mul' R (Bosonization R H B) ∘ₗ
    map includeRightAlgHom.toLinearMap includeLeftAlgHom.toLinearMap ∘ₗ
    map (antipode R ∘ₗ LinearMap.mul' R H)
      (BraidedHopfAlgebraInYD.antipode (R := R) (H := H) (B := B)) ∘ₗ
    ((assoc R H H B).symm.toLinearMap ∘ₗ (comm R B H).toLinearMap.lTensor H ∘ₗ
      (assoc R H B H).toLinearMap)
@[simp] private lemma bosonizeAntipodeCore_tmul (c : H) (b' : B) (h : H) :
    bosonizeAntipodeCore ((c ⊗ₜ[R] b') ⊗ₜ[R] h) = includeRightAlgHom (antipode R (c * h)) *
      includeLeftAlgHom (BraidedHopfAlgebraInYD.antipode (R := R) (H := H) b') := (rfl)
variable (R H B) in
/-- Radford–Majid smash antipode
$S(b \# h) = \sum (1_B \# S_H(b_{(-1)} h))\,(S_B(b_{(0)}) \# 1_H)$. -/
noncomputable def bosonizeAntipode : Bosonization R H B →ₗ[R] Bosonization R H B :=
  bosonizeAntipodeCore ∘ₗ (lcoact (R := R) (C := H) (M := B)).rTensor H ∘ₗ
    (toTensorLinearEquiv R H B).toLinearMap
private lemma bosonizeAntipode_bosonize_eq (b : B) (h : H) :
    bosonizeAntipode R H B (bosonize R b h) =
      bosonizeAntipodeCore (lcoact (R := R) (C := H) b ⊗ₜ[R] h) := (rfl)
theorem bosonizeAntipode_bosonize_of_lcoact {b b' : B} {c : H}
    (hb : LeftComodule.lcoact (R := R) (C := H) b = c ⊗ₜ[R] b') (h : H) :
    bosonizeAntipode R H B (bosonize R b h) =
      includeRightAlgHom (HopfAlgebra.antipode R (c * h)) *
        includeLeftAlgHom (BraidedHopfAlgebraInYD.antipode (R := R) (H := H) b') := by
  rw [bosonizeAntipode_bosonize_eq, hb, bosonizeAntipodeCore_tmul]
private noncomputable def rAntipodeCore :
    (H ⊗[R] (B ⊗[R] B)) ⊗[R] (H ⊗[R] H) →ₗ[R] Bosonization R H B :=
  LinearMap.mul' R (Bosonization R H B) ∘ₗ map
      (includeRightAlgHom.toLinearMap ∘ₗ antipode R ∘ₗ LinearMap.mul' R H)
      (LinearMap.mul' R (Bosonization R H B) ∘ₗ map (includeLeftAlgHom.toLinearMap ∘ₗ
        LinearMap.mul' R B ∘ₗ (BraidedHopfAlgebraInYD.antipode (R := R) (H := H) (B := B)).rTensor
          B) includeRightAlgHom.toLinearMap) ∘ₗ
    (tensorTensorTensorComm R H (B ⊗[R] B) H H).toLinearMap
@[simp] private lemma rAntipodeCore_tmul_u (e : H) (u_b : B ⊗[R] B) (h₁ h₂ : H) :
    rAntipodeCore ((e ⊗ₜ[R] u_b) ⊗ₜ[R] (h₁ ⊗ₜ[R] h₂)) =
      includeRightAlgHom (antipode R (e * h₁)) * (includeLeftAlgHom (LinearMap.mul' R B
        ((BraidedHopfAlgebraInYD.antipode (R := R) (H := H) (B := B)).rTensor B u_b)) *
        includeRightAlgHom h₂) := (rfl)
private lemma bosonize_mul_antipode_rTensor_comul_step (u : B ⊗[R] B) (v : H ⊗[R] H) :
    LinearMap.mul' R (Bosonization R H B) ((bosonizeAntipode R H B).rTensor (Bosonization R H B)
        (comulStepCore (((lcoact (R := R) (C := H) (M := B)).lTensor B u) ⊗ₜ[R] v))) =
      rAntipodeCore (leftTensorCoact R H B B u ⊗ₜ[R] v) := by
  refine _root_.TensorProduct.inductionOn (u) (fun b₁ b₂ ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hx, hy])
  refine _root_.TensorProduct.inductionOn (v) (fun _a h₂ ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hx, hy])
  simp only [lTensor_tmul, leftTensorCoact_tmul]
  refine _root_.TensorProduct.inductionOn (lcoact (R := R) (C := H) b₂) (fun _b b₂' ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, hx, hy])
  simp only [comulStepCore_tmul, rTensor_tmul, mul'_apply, bosonizeAntipode_bosonize_eq]
  refine _root_.TensorProduct.inductionOn (lcoact (R := R) (C := H) b₁) (fun _a _b ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, add_mul, hx, hy])
  simp only [bosonizeAntipodeCore_tmul, coe_coe, tensorTensorTensorComm_tmul, map_tmul, id_apply,
    rAntipodeCore_tmul_u, rTensor_tmul, mul'_apply]
  rw [← includeLeftAlgHom_mul_includeRightAlgHom b₂' h₂]; simp only [map_mul, mul_assoc]
private lemma bosonize_mul_antipode_rTensor_comul :
    LinearMap.mul' R (Bosonization R H B) ∘ₗ
        (bosonizeAntipode R H B).rTensor (Bosonization R H B) ∘ₗ bosonizeComul R H B =
      (Algebra.linearMap R (Bosonization R H B)).comp (bosonizeCounit R H B) :=
  linearMap_ext fun b h ↦ by
    have h2 (w : H ⊗[R] B) (h₁ h₂ : H) : rAntipodeCore (((comul (R := R) (A := B)).lTensor H w)
        ⊗ₜ[R] (h₁ ⊗ₜ[R] h₂)) = includeRightAlgHom (antipode R ((rid R H ((counit (R := R)
          (A := B)).lTensor H w)) * h₁) * h₂) := by
      refine _root_.TensorProduct.inductionOn (w) (fun _a b₀ ↦ ?_)
        (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, add_mul, hx, hy])
      simp only [lTensor_tmul, rAntipodeCore_tmul_u, Algebra.algebraMap_eq_smul_one,
        BraidedHopfAlgebraInYD.mul_antipode_rTensor_comul_apply (R := R) (H := H) b₀, map_smul,
        map_one, smul_mul_assoc, one_mul, Algebra.mul_smul_comm, ← map_mul, rid_tmul]
    have h3 : ∀ v : H ⊗[R] H, rAntipodeCore (((comul (R := R) (A := B)).lTensor H
          (lcoact (R := R) (C := H) b)) ⊗ₜ[R] v) = counit (R := R) b •
        includeRightAlgHom (LinearMap.mul' R H ((antipode R).rTensor H v)) := fun v ↦ by
      refine _root_.TensorProduct.inductionOn (v) (fun h₁ h₂ ↦ ?_)
        (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, smul_add, hx, hy])
      rw [h2 _ h₁ h₂, BraidedBialgebraInYD.rid_counit_lcoact (R := R) (H := H) b]; simp
    rw [comp_apply, comp_apply, bosonizeComul_bosonize_eq,
      bosonize_mul_antipode_rTensor_comul_step, ← BraidedBialgebraInYD.lcoact_comul_apply
        (R := R) (H := H) b, h3, mul_antipode_rTensor_comul_apply (R := R) h]
    simp only [comp_apply, Algebra.linearMap_apply, bosonizeCounit_bosonize,
      Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_smul]
private noncomputable def lAntipodeStepCore :
    (B ⊗[R] (H ⊗[R] (H ⊗[R] B))) ⊗[R] H →ₗ[R] Bosonization R H B :=
  LinearMap.mul' R (Bosonization R H B) ∘ₗ map includeLeftAlgHom.toLinearMap
    (LinearMap.mul' R (Bosonization R H B) ∘ₗ map includeRightAlgHom.toLinearMap
      includeLeftAlgHom.toLinearMap ∘ₗ map (LinearMap.mul' R H ∘ₗ (LinearMap.mul' R H ∘ₗ
        (antipode R).lTensor H).lTensor H) (BraidedHopfAlgebraInYD.antipode (R := R) (H := H)
        (B := B)) ∘ₗ (assoc R H (H ⊗[R] H) B).symm.toLinearMap ∘ₗ
      ((assoc R H H B).symm.toLinearMap).lTensor H ∘ₗ
      ((comm R (H ⊗[R] B) H).toLinearMap).lTensor H ∘ₗ (assoc R H (H ⊗[R] B) H).toLinearMap) ∘ₗ
    (assoc R B (H ⊗[R] (H ⊗[R] B)) H).toLinearMap
@[simp] private lemma lAntipodeStepCore_tmul (b₁ b₂ : B) (c m d : H) :
    lAntipodeStepCore ((b₁ ⊗ₜ[R] (c ⊗ₜ[R] (d ⊗ₜ[R] b₂))) ⊗ₜ[R] m) = includeLeftAlgHom b₁ *
      (includeRightAlgHom (c * (m * antipode R d)) * includeLeftAlgHom
        (BraidedHopfAlgebraInYD.antipode (R := R) (H := H) b₂)) := by simp [lAntipodeStepCore]
private lemma bosonize_mul_antipode_lTensor_comul_step (u : B ⊗[R] B) (v : H ⊗[R] H) :
    LinearMap.mul' R (Bosonization R H B) ((bosonizeAntipode R H B).lTensor (Bosonization R H B)
        (comulStepCore (((lcoact (R := R) (C := H) (M := B)).lTensor B u) ⊗ₜ[R] v))) =
      lAntipodeStepCore ((((lcoact (R := R) (C := H) (M := B)).lTensor H ∘ₗ
        lcoact (R := R) (C := H) (M := B)).lTensor B u) ⊗ₜ[R]
        LinearMap.mul' R H ((antipode R).lTensor H v)) := by
  refine _root_.TensorProduct.inductionOn (u) (fun b₁ b₂ ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hx, hy])
  refine _root_.TensorProduct.inductionOn (v) (fun h₁ _a ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hx, hy])
  simp only [lTensor_tmul, comp_apply]
  refine _root_.TensorProduct.inductionOn (lcoact (R := R) (C := H) b₂) (fun c b₂' ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, hx, hy])
  simp only [comulStepCore_tmul, lTensor_tmul, mul'_apply, bosonizeAntipode_bosonize_eq]
  refine _root_.TensorProduct.inductionOn (lcoact (R := R) (C := H) b₂') (fun _a _b ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, mul_add, hx, hy])
  simp only [bosonizeAntipodeCore_tmul, lAntipodeStepCore_tmul, antipode_mul_antidistrib,
    ← includeLeftAlgHom_mul_includeRightAlgHom b₁ (c * h₁)]
  rw [mul_assoc (includeLeftAlgHom b₁), ← mul_assoc (includeRightAlgHom (c * h₁)),
    ← map_mul includeRightAlgHom]; congr 3; simp only [mul_assoc]
private lemma bosonize_mul_antipode_lTensor_comul :
    LinearMap.mul' R (Bosonization R H B) ∘ₗ
        (bosonizeAntipode R H B).lTensor (Bosonization R H B) ∘ₗ bosonizeComul R H B =
      (Algebra.linearMap R (Bosonization R H B)).comp (bosonizeCounit R H B) :=
  linearMap_ext fun b h ↦ by
    have h2 : ∀ u : B ⊗[R] B, lAntipodeStepCore ((((assoc R H H B).toLinearMap ∘ₗ
          (comul (R := R)).rTensor B ∘ₗ lcoact (R := R) (C := H) (M := B)).lTensor B u) ⊗ₜ[R]
          (1 : H)) = includeLeftAlgHom (LinearMap.mul' R B
            ((BraidedHopfAlgebraInYD.antipode (R := R) (H := H) (B := B)).lTensor B u)) := by
      intro u
      refine _root_.TensorProduct.inductionOn (u) (fun b₁ b₂ ↦ ?_)
        (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hx, hy])
      have he (uh : H ⊗[R] H) (b₂''' : B) : lAntipodeStepCore ((b₁ ⊗ₜ[R] ((assoc R H H B)
            (uh ⊗ₜ[R] b₂'''))) ⊗ₜ[R] (1 : H)) = includeLeftAlgHom b₁ * (includeRightAlgHom
            (LinearMap.mul' R H ((antipode R).lTensor H uh)) * includeLeftAlgHom
              (BraidedHopfAlgebraInYD.antipode (R := R) (H := H) b₂''')) := by
        refine _root_.TensorProduct.inductionOn (uh) (fun _a _b ↦ ?_)
          (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, add_mul, mul_add, hx, hy])
        simp
      have hw (w : H ⊗[R] B) : lAntipodeStepCore ((b₁ ⊗ₜ[R] ((assoc R H H B)
            ((comul (R := R)).rTensor B w))) ⊗ₜ[R] (1 : H)) = includeLeftAlgHom (b₁ *
          BraidedHopfAlgebraInYD.antipode (R := R) (H := H)
            ((lid R B) ((counit (R := R)).rTensor B w))) := by
        refine _root_.TensorProduct.inductionOn (w) (fun e _a ↦ ?_)
          (fun _ _ hx hy ↦ by simp only [add_tmul, tmul_add, map_add, mul_add, hx, hy])
        simp only [rTensor_tmul, he, mul_antipode_lTensor_comul_apply (R := R) e,
          Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_mul_assoc, one_mul,
          Algebra.mul_smul_comm, ← map_mul, lid_tmul]
      simp only [lTensor_tmul, comp_apply, coe_coe, hw (lcoact (R := R) (C := H) b₂),
        lid_rTensor_counit_lcoact (R := R) (C := H) b₂]; rfl
    have hlco : (lcoact (R := R) (C := H) (M := B)).lTensor H ∘ₗ lcoact (R := R) (C := H) (M := B)
        = (assoc R H H B).toLinearMap ∘ₗ (comul (R := R)).rTensor B ∘ₗ
          lcoact (R := R) (C := H) (M := B) := LinearMap.ext fun x ↦ by
      simp only [comp_apply, coe_coe, lcoassoc_apply]
    rw [comp_apply, comp_apply, bosonizeComul_bosonize_eq,
      bosonize_mul_antipode_lTensor_comul_step, mul_antipode_lTensor_comul_apply (R := R) h,
      Algebra.algebraMap_eq_smul_one, tmul_smul, map_smul, hlco, h2,
      BraidedHopfAlgebraInYD.mul_antipode_lTensor_comul_apply (R := R) (H := H) b]
    simp only [comp_apply, Algebra.linearMap_apply, bosonizeCounit_bosonize,
      Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_smul, mul_comm]
/-- Canonical $R$-Hopf algebra structure on the Radford–Majid bosonization $B \# H$. -/
noncomputable instance instHopfAlgebra : HopfAlgebra R (Bosonization R H B) where
  antipode := bosonizeAntipode R H B
  mul_antipode_rTensor_comul := by exact bosonize_mul_antipode_rTensor_comul
  mul_antipode_lTensor_comul := by exact bosonize_mul_antipode_lTensor_comul
end HopfAlgebra
end Bosonization

end HopfAlgebra
