module

public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import PaperLib.RepresentationTheory.QuantumGroup.Quasitriangular
public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Trace
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon.Basic

import TauCeti.Algebra.HopfAlgebra.Antipode

/-!
# Drinfeld Elements, Ribbon Hopf Algebras, and Ribbon Categories of Finite-Dimensional Modules

Drinfeld elements of quasitriangular Hopf algebras, inner conjugation of $S^2$, coproduct and
centrality of the Drinfeld element, ribbon elements, charmed group-like pivots, Klein-four ribbon
realization, and balanced/ribbon/pivotal/spherical categories of finite-dimensional modules.

## Main declarations
- `PaperLib.HopfAlgebra.Quasitriangular.drinfeldElem`,
  `PaperLib.HopfAlgebra.Quasitriangular.drinfeldInvElem`,
  `PaperLib.HopfAlgebra.Quasitriangular.drinfeldUnit`,
  `PaperLib.HopfAlgebra.Quasitriangular.antipodeDrinfeldUnit`,
  `PaperLib.HopfAlgebra.Quasitriangular.IsRibbonElem`,
  `PaperLib.HopfAlgebra.Quasitriangular.ribbonPivotUnit`,
  `PaperLib.HopfAlgebra.Quasitriangular.rMatrixKleinUnit`,
  `PaperLib.HopfAlgebra.Quasitriangular.ribbonKleinUnit`,
  `PaperLib.FiniteHopfModuleCat.rigidCategoryOfQuasitriangular`,
  `PaperLib.FiniteHopfModuleCat.ribbonTwistIso`,
  `PaperLib.FiniteHopfModuleCat.ribbonTwistNatIso`,
  `PaperLib.FiniteHopfModuleCat.balancedCategoryOfRibbon`,
  `PaperLib.FiniteHopfModuleCat.pivotalCategoryOfRibbon`,
  `PaperLib.FiniteHopfModuleCat.ribbonCategoryOfRibbon`,
  `PaperLib.FiniteHopfModuleCat.sphericalCategoryOfRibbon`.
-/

public section
open scoped TensorProduct
open CategoryTheory MonoidalCategory BraidedCategory ExactPairing

namespace PaperLib.HopfAlgebra.Quasitriangular
open _root_.HopfAlgebra
section Helpers
variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
private lemma lm_eq {A B C : Type*} [AddCommMonoid A] [AddCommMonoid B] [Module k A] [Module k B]
    [AddCommMonoid C] [Module k C] (f g : A ⊗[k] B →ₗ[k] C)
    (h : ∀ a b, f (a ⊗ₜ[k] b) = g (a ⊗ₜ[k] b)) (z : A ⊗[k] B) : f z = g z :=
  DFunLike.congr_fun (_root_.TensorProduct.ext (LinearMap.ext₂ h)) z

private lemma lm_eq₂ {A₁ B₁ A₂ B₂ C : Type*} [AddCommMonoid A₁] [AddCommMonoid B₁]
    [Module k A₁] [Module k B₁] [AddCommMonoid A₂] [AddCommMonoid B₂] [Module k A₂]
    [Module k B₂] [AddCommMonoid C] [Module k C] (f g : A₁ ⊗[k] B₁ →ₗ[k] A₂ ⊗[k] B₂ →ₗ[k] C)
    (h : ∀ a b c d, f (a ⊗ₜ[k] b) (c ⊗ₜ[k] d) = g (a ⊗ₜ[k] b) (c ⊗ₜ[k] d))
    (u : A₁ ⊗[k] B₁) (v : A₂ ⊗[k] B₂) : f u v = g u v :=
  DFunLike.congr_fun (DFunLike.congr_fun (_root_.TensorProduct.ext <| LinearMap.ext₂ fun a b ↦
    _root_.TensorProduct.ext <| LinearMap.ext₂ (h a b)) u) v
end Helpers
section Drinfeld
variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
variable (k) in
/-- Drinfeld element $u_{\mathcal{R}} = \mu((S \otimes \mathrm{id})(\tau_{H, H}(\mathcal{R})))$. -/
@[expose] noncomputable def drinfeldElem (R : (H ⊗[k] H)ˣ) : H :=
  LinearMap.mul' k H ((antipode k).rTensor H (Algebra.TensorProduct.comm k H H (R : H ⊗[k] H)))

/-- Definitional unfolding of `PaperLib.HopfAlgebra.Quasitriangular.drinfeldElem`. -/
theorem drinfeldElem_def (R : (H ⊗[k] H)ˣ) : drinfeldElem k R = LinearMap.mul' k H
    ((antipode k).rTensor H (Algebra.TensorProduct.comm k H H (R : H ⊗[k] H))) := rfl

variable (k) in
/-- Candidate inverse $w_{\mathcal{R}} = \mu((S \otimes S^2)(\tau_{H, H}(\mathcal{R}^{-1})))$. -/
@[expose] noncomputable def drinfeldInvElem (R : (H ⊗[k] H)ˣ) : H :=
  LinearMap.mul' k H (_root_.TensorProduct.map (antipode k) (antipode k ∘ₗ antipode k)
    (Algebra.TensorProduct.comm k H H (↑R⁻¹ : H ⊗[k] H)))

/-- Definitional unfolding of `PaperLib.HopfAlgebra.Quasitriangular.drinfeldInvElem`. -/
theorem drinfeldInvElem_def (R : (H ⊗[k] H)ˣ) : drinfeldInvElem k R =
    LinearMap.mul' k H (_root_.TensorProduct.map (antipode k) (antipode k ∘ₗ antipode k)
      (Algebra.TensorProduct.comm k H H (↑R⁻¹ : H ⊗[k] H))) := rfl
section Quasitriangular
variable (R : (H ⊗[k] H)ˣ) [Bialgebra.IsQuasitriangular k R]
private lemma map_antipode_sq_rMatrix : _root_.TensorProduct.map (antipode k ∘ₗ antipode k)
    (antipode k ∘ₗ antipode k) (R : H ⊗[k] H) = (R : H ⊗[k] H) := by
  rw [_root_.TensorProduct.map_comp, LinearMap.comp_apply, map_antipode_antipode_rMatrix,
    map_antipode_antipode_rMatrix]

private lemma map_antipode_sq_rMatrix_inv : _root_.TensorProduct.map (antipode k ∘ₗ antipode k)
    (antipode k ∘ₗ antipode k) (↑R⁻¹ : H ⊗[k] H) = (↑R⁻¹ : H ⊗[k] H) := by
  rw [_root_.TensorProduct.map_comp, LinearMap.comp_apply, map_antipode_antipode_rMatrix_inv,
    map_antipode_antipode_rMatrix_inv]

/-- Formula $w_{\mathcal{R}} = \mu((\mathrm{id}_H \otimes S^2)(\tau_{H, H}(\mathcal{R})))$. -/
theorem drinfeldInvElem_eq_mul_id_antipode_sq : drinfeldInvElem k R =
    LinearMap.mul' k H (_root_.TensorProduct.map LinearMap.id (antipode k ∘ₗ antipode k)
      (Algebra.TensorProduct.comm k H H (R : H ⊗[k] H))) := by
  rw [drinfeldInvElem_def]; conv_rhs => rw [← map_id_antipode_rMatrix_inv (k := k) R]
  exact lm_eq (LinearMap.mul' k H ∘ₗ _root_.TensorProduct.map (antipode k)
      (antipode k ∘ₗ antipode k) ∘ₗ (Algebra.TensorProduct.comm k H H).toLinearMap)
    (LinearMap.mul' k H ∘ₗ _root_.TensorProduct.map .id (antipode k ∘ₗ antipode k) ∘ₗ
      (Algebra.TensorProduct.comm k H H).toLinearMap ∘ₗ _root_.TensorProduct.map .id (antipode k))
    (fun _ _ ↦ by simp) (↑R⁻¹ : H ⊗[k] H)

/-- Formula $w_{\mathcal{R}} = \mu((\mathrm{id}_H \otimes S)(\tau_{H, H}(\mathcal{R}^{-1})))$. -/
theorem drinfeldInvElem_eq_mul_id_antipode_inv : drinfeldInvElem k R = LinearMap.mul' k H
    ((antipode k).lTensor H (Algebra.TensorProduct.comm k H H (↑R⁻¹ : H ⊗[k] H))) := by
  rw [drinfeldInvElem_def]; conv_rhs => rw [← map_antipode_antipode_rMatrix_inv (k := k) R]
  exact lm_eq (LinearMap.mul' k H ∘ₗ _root_.TensorProduct.map (antipode k)
      (antipode k ∘ₗ antipode k) ∘ₗ (Algebra.TensorProduct.comm k H H).toLinearMap)
    (LinearMap.mul' k H ∘ₗ (antipode k).lTensor H ∘ₗ (Algebra.TensorProduct.comm k H H).toLinearMap
      ∘ₗ _root_.TensorProduct.map (antipode k) (antipode k))
    (fun _ _ ↦ by simp) (↑R⁻¹ : H ⊗[k] H)

/-- Intertwining relation $S^2(x) \cdot u_{\mathcal{R}} = u_{\mathcal{R}} \cdot x$ for $x \in H$. -/
theorem antipode_antipode_mul_drinfeldElem (x : H) :
    antipode k (antipode k x) * drinfeldElem k R = drinfeldElem k R * x := by
  let S1 : H →ₗ[k] H := antipode k; let τL := (Algebra.TensorProduct.comm k H H).toLinearMap
  let Φ : (H ⊗[k] H) ⊗[k] H →ₗ[k] H := LinearMap.mul' k H ∘ₗ
    _root_.TensorProduct.map (LinearMap.mul' k H ∘ₗ _root_.TensorProduct.map (S1 ∘ₗ S1) S1) .id ∘ₗ
    (_root_.TensorProduct.assoc k H H H).symm.toLinearMap ∘ₗ
    _root_.TensorProduct.map .id τL ∘ₗ (_root_.TensorProduct.comm k (H ⊗[k] H) H).toLinearMap
  have hΦ : ∀ p q r : H, Φ ((p ⊗ₜ[k] q) ⊗ₜ[k] r) = S1 (S1 r) * S1 q * p := fun _ _ _ ↦ rfl
  let ψ : H ⊗[k] H →ₗ[k] H ⊗[k] (H ⊗[k] H) →ₗ[k] H := LinearMap.mk₂ k
    (fun t z ↦ Φ ((_root_.TensorProduct.map (LinearMap.mul k (H ⊗[k] H) t) .id)
      ((_root_.TensorProduct.assoc k H H H).symm z)))
    (fun _ _ _ ↦ by simp [_root_.TensorProduct.map_add_left])
    (fun _ _ _ ↦ by simp [_root_.TensorProduct.map_smul_left]) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp); let rx := Coalgebra.Repr.arbitrary k x
  have hlhs : ∑ i ∈ rx.index, Φ ((Coalgebra.comulOp (k := k) (rx.left i) * (R : H ⊗[k] H)) ⊗ₜ[k]
      rx.right i) = S1 (S1 x) * drinfeldElem k R := by
    have h1 : ∀ i ∈ rx.index, Φ ((Coalgebra.comulOp (k := k) (rx.left i) * (R : H ⊗[k] H)) ⊗ₜ[k]
        rx.right i) = (Coalgebra.counit (R := k) (rx.left i) • S1 (S1 (rx.right i))) *
        drinfeldElem k R := fun i _ ↦
      lm_eq (Φ ∘ₗ (_root_.TensorProduct.mk k (H ⊗[k] H) H).flip (rx.right i) ∘ₗ
          LinearMap.mul k (H ⊗[k] H) (Coalgebra.comulOp (k := k) (rx.left i)))
        (LinearMap.mul k H (Coalgebra.counit (R := k) (rx.left i) • S1 (S1 (rx.right i))) ∘ₗ
          LinearMap.mul' k H ∘ₗ S1.rTensor H ∘ₗ τL) (fun a b ↦ by
          let rxi := Coalgebra.Repr.arbitrary k (rx.left i)
          simp only [LinearMap.comp_apply, LinearMap.flip_apply, _root_.TensorProduct.mk_apply,
            LinearMap.mul_apply', Coalgebra.comulOp_apply]
          rw [← rxi.eq, map_sum, Finset.sum_mul, TensorProduct.sum_tmul, map_sum]
          have hterm : ∀ j ∈ rxi.index, Φ (((_root_.TensorProduct.comm k H H
              (rxi.left j ⊗ₜ[k] rxi.right j)) * (a ⊗ₜ[k] b)) ⊗ₜ[k] rx.right i) =
              S1 (S1 (rx.right i)) * S1 b * (S1 (rxi.left j) * rxi.right j) * a := fun _ _ ↦ by
            simp [S1, Algebra.TensorProduct.tmul_mul_tmul, hΦ, antipode_mul_antidistrib, mul_assoc]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum,
            sum_antipode_mul_eq_smul rxi]; simp [τL, mul_assoc]) (R : H ⊗[k] H)
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
    simp_rw [← map_smul, ← map_sum, Coalgebra.sum_counit_smul rx]
  have hrhs : ∑ i ∈ rx.index, Φ (((R : H ⊗[k] H) * Coalgebra.comul (rx.left i)) ⊗ₜ[k] rx.right i) =
      drinfeldElem k R * x := by
    have h1 : ∑ i ∈ rx.index, Φ (((R : H ⊗[k] H) * Coalgebra.comul (rx.left i)) ⊗ₜ[k] rx.right i) =
        ψ (R : H ⊗[k] H) (_root_.TensorProduct.assoc k H H H
          ((Coalgebra.comul (R := k)).rTensor H (Coalgebra.comul x))) := by
      rw [← rx.eq, map_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.rTensor_tmul, ← (Coalgebra.Repr.arbitrary k (rx.left i)).eq, Finset.mul_sum,
        TensorProduct.sum_tmul, TensorProduct.sum_tmul, map_sum, map_sum, map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    have hψ : ∀ p y : H, ψ (R : H ⊗[k] H) (p ⊗ₜ[k] Coalgebra.comul y) =
        drinfeldElem k R * (Coalgebra.counit (R := k) y • p) := fun p y ↦
      lm_eq (LinearMap.applyₗ (p ⊗ₜ[k] Coalgebra.comul y) ∘ₗ ψ)
        ((LinearMap.mul k H).flip (Coalgebra.counit (R := k) y • p) ∘ₗ LinearMap.mul' k H ∘ₗ
          S1.rTensor H ∘ₗ τL) (fun a b ↦ by
          let ry := Coalgebra.Repr.arbitrary k y
          simp only [LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, LinearMap.flip_apply,
            LinearMap.mul_apply']; rw [← ry.eq, TensorProduct.tmul_sum, map_sum]
          have hterm : ∀ j ∈ ry.index, ψ (a ⊗ₜ[k] b) (p ⊗ₜ[k] (ry.left j ⊗ₜ[k] ry.right j)) =
              S1 (ry.left j * S1 (ry.right j)) * (S1 b * (a * p)) := fun _ _ ↦ by
            simp [ψ, S1, Algebra.TensorProduct.tmul_mul_tmul, hΦ, antipode_mul_antidistrib,
              mul_assoc]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← map_sum, sum_mul_antipode_eq_smul ry,
            map_smul, antipode_one]; simp [S1, τL, mul_assoc]) (R : H ⊗[k] H)
    have h2 : ∑ i ∈ rx.index, Coalgebra.counit (R := k) (rx.right i) • rx.left i = x := by
      simpa only [map_sum, _root_.TensorProduct.rid_tmul, one_smul] using
        congrArg (_root_.TensorProduct.rid k H) (Coalgebra.sum_tmul_counit_eq rx)
    rw [h1, Coalgebra.coassoc_apply, ← rx.eq, map_sum, map_sum]
    simp_rw [LinearMap.lTensor_tmul, hψ, ← Finset.mul_sum, h2]
  rw [← hlhs, ← hrhs]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Bialgebra.IsQuasitriangular.comulOp_mul (k := k)]

/-- The squared antipode fixes $w_{\mathcal{R}}$: $S^2(w_{\mathcal{R}}) = w_{\mathcal{R}}$. -/
@[simp, grind =] theorem antipode_antipode_drinfeldInvElem :
    antipode k (antipode k (drinfeldInvElem k R)) = drinfeldInvElem k R := by
  rw [drinfeldInvElem_def]; conv_rhs => rw [← map_antipode_sq_rMatrix_inv R]
  exact lm_eq (antipode k ∘ₗ antipode k ∘ₗ LinearMap.mul' k H ∘ₗ
      _root_.TensorProduct.map (antipode k) (antipode k ∘ₗ antipode k) ∘ₗ
      (Algebra.TensorProduct.comm k H H).toLinearMap)
    (LinearMap.mul' k H ∘ₗ _root_.TensorProduct.map (antipode k) (antipode k ∘ₗ antipode k) ∘ₗ
      (Algebra.TensorProduct.comm k H H).toLinearMap ∘ₗ
      _root_.TensorProduct.map (antipode k ∘ₗ antipode k) (antipode k ∘ₗ antipode k))
    (fun _ _ ↦ by simp [antipode_mul_antidistrib]) (↑R⁻¹ : H ⊗[k] H)

/-- Left inverse identity $w_{\mathcal{R}} \cdot u_{\mathcal{R}} = 1$. -/
@[simp, grind =] theorem drinfeldInvElem_mul_drinfeldElem :
    drinfeldInvElem k R * drinfeldElem k R = 1 := by
  let cMap := LinearMap.mul' k H ∘ₗ (antipode k).rTensor H ∘ₗ
    (Algebra.TensorProduct.comm k H H).toLinearMap
  have h1 : drinfeldInvElem k R * drinfeldElem k R = cMap ((R : H ⊗[k] H) * ↑R⁻¹) := by
    rw [drinfeldInvElem_def]; exact lm_eq ((LinearMap.mul k H).flip (drinfeldElem k R) ∘ₗ
        LinearMap.mul' k H ∘ₗ _root_.TensorProduct.map (antipode k) (antipode k ∘ₗ antipode k) ∘ₗ
        (Algebra.TensorProduct.comm k H H).toLinearMap)
      (cMap ∘ₗ LinearMap.mul k (H ⊗[k] H) (R : H ⊗[k] H)) (fun a₂ b₂ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.mul_apply',
          AlgEquiv.toLinearMap_apply, Algebra.TensorProduct.comm_tmul,
          _root_.TensorProduct.map_tmul, LinearMap.mul'_apply, mul_assoc]
        rw [antipode_antipode_mul_drinfeldElem R a₂, drinfeldElem_def]
        exact lm_eq (LinearMap.mul k H (antipode k b₂) ∘ₗ (LinearMap.mul k H).flip a₂ ∘ₗ cMap)
          (cMap ∘ₗ (LinearMap.mul k (H ⊗[k] H)).flip (a₂ ⊗ₜ[k] b₂))
          (fun _ _ ↦ by simp [cMap, Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib,
            mul_assoc]) (R : H ⊗[k] H)) (↑R⁻¹ : H ⊗[k] H)
  rw [h1, Units.mul_inv]; simp [cMap, Algebra.TensorProduct.one_def]

/-- Right inverse identity $u_{\mathcal{R}} \cdot w_{\mathcal{R}} = 1$. -/
@[simp, grind =] theorem drinfeldElem_mul_drinfeldInvElem :
    drinfeldElem k R * drinfeldInvElem k R = 1 := by
  rw [← antipode_antipode_mul_drinfeldElem R, antipode_antipode_drinfeldInvElem,
    drinfeldInvElem_mul_drinfeldElem]

variable (k) in
/-- The Drinfeld element packaged as a unit in $H^\times$ with inverse `drinfeldInvElem k R`. -/
@[expose] noncomputable def drinfeldUnit : Hˣ := ⟨drinfeldElem k R, drinfeldInvElem k R,
    drinfeldElem_mul_drinfeldInvElem R, drinfeldInvElem_mul_drinfeldElem R⟩

/-- Definitional unfolding of `PaperLib.HopfAlgebra.Quasitriangular.drinfeldUnit`. -/
theorem drinfeldUnit_def : drinfeldUnit k R = ⟨drinfeldElem k R, drinfeldInvElem k R,
    drinfeldElem_mul_drinfeldInvElem R, drinfeldInvElem_mul_drinfeldElem R⟩ := rfl

/-- Underlying Hopf algebra element of `drinfeldUnit k R`. -/
@[simp, grind =] theorem val_drinfeldUnit : (drinfeldUnit k R : H) = drinfeldElem k R := rfl

/-- Underlying Hopf algebra element of `(drinfeldUnit k R)⁻¹`. -/
@[simp, grind =]
theorem val_inv_drinfeldUnit : (↑(drinfeldUnit k R)⁻¹ : H) = drinfeldInvElem k R := rfl

/-- Counit normalization $\varepsilon(u_{\mathcal{R}}) = 1_k$. -/
@[simp, grind =]
theorem counit_drinfeldElem : Coalgebra.counit (R := k) (drinfeldElem k R) = 1 := by
  have hc : Coalgebra.counit (R := k) (drinfeldElem k R) = Coalgebra.counit (R := k)
      (_root_.TensorProduct.lid k H ((Coalgebra.counit (R := k)).rTensor H (R : H ⊗[k] H))) :=
    lm_eq (Coalgebra.counit ∘ₗ LinearMap.mul' k H ∘ₗ (antipode k).rTensor H ∘ₗ
        (Algebra.TensorProduct.comm k H H).toLinearMap)
      (Coalgebra.counit ∘ₗ (_root_.TensorProduct.lid k H).toLinearMap ∘ₗ
        (Coalgebra.counit (R := k)).rTensor H)
      (fun _ _ ↦ by simp [Bialgebra.counit_mul, mul_comm]) (R : H ⊗[k] H)
  rw [hc, Bialgebra.IsQuasitriangular.lid_counit_rTensor (k := k) R, Bialgebra.counit_one]

/-- The squared antipode fixes $u_{\mathcal{R}}$: $S^2(u_{\mathcal{R}}) = u_{\mathcal{R}}$. -/
@[simp, grind =] theorem antipode_antipode_drinfeldElem :
    antipode k (antipode k (drinfeldElem k R)) = drinfeldElem k R := by
  rw [← mul_one (antipode k _), ← drinfeldElem_mul_drinfeldInvElem R, ← mul_assoc,
    antipode_antipode_mul_drinfeldElem, mul_assoc, drinfeldElem_mul_drinfeldInvElem, mul_one]

/-- Inner square of the antipode $S^2(x) = u_{\mathcal{R}} x u_{\mathcal{R}}^{-1}$ for $x \in H$. -/
theorem antipode_antipode_eq_drinfeldUnit_conj (x : H) :
    antipode k (antipode k x) = (drinfeldUnit k R : H) * x * ↑(drinfeldUnit k R)⁻¹ := by
  rw [val_drinfeldUnit, ← antipode_antipode_mul_drinfeldElem R x, mul_assoc, ← val_drinfeldUnit,
    Units.mul_inv, mul_one]
end Quasitriangular
/-- Every quasitriangular $k$-Hopf algebra has a bijective antipode. -/
theorem antipode_bijective_of_quasitriangular (R : (H ⊗[k] H)ˣ) [Bialgebra.IsQuasitriangular k R] :
    Function.Bijective (antipode k : H →ₗ[k] H) :=
  TauCeti.HopfAlgebra.antipode_bijective_of_antipode_antipode
    (antipode_antipode_eq_drinfeldUnit_conj R)
section QuasitriangularComul
variable (R : (H ⊗[k] H)ˣ) [Bialgebra.IsQuasitriangular k R]
private lemma drinfeldElem_tmul_comm_rMatrix :
    (R : H ⊗[k] H) * (drinfeldElem k R ⊗ₜ[k] drinfeldElem k R) =
      (drinfeldElem k R ⊗ₜ[k] drinfeldElem k R) * (R : H ⊗[k] H) := by
  have h := lm_eq ((LinearMap.mul k (H ⊗[k] H)).flip (drinfeldElem k R ⊗ₜ[k] drinfeldElem k R) ∘ₗ
      _root_.TensorProduct.map (antipode k ∘ₗ antipode k) (antipode k ∘ₗ antipode k))
    (LinearMap.mul k (H ⊗[k] H) (drinfeldElem k R ⊗ₜ[k] drinfeldElem k R))
    (fun _ _ ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul, antipode_antipode_mul_drinfeldElem])
    (R : H ⊗[k] H)
  rwa [LinearMap.comp_apply, map_antipode_sq_rMatrix] at h

private lemma drinfeldElem_tmul_comm_monodromyUnit :
    (Bialgebra.monodromyUnit k R : H ⊗[k] H) * (drinfeldElem k R ⊗ₜ[k] drinfeldElem k R) =
      (drinfeldElem k R ⊗ₜ[k] drinfeldElem k R) * (Bialgebra.monodromyUnit k R : H ⊗[k] H) := by
  have hflip := congrArg (Algebra.TensorProduct.comm k H H) (drinfeldElem_tmul_comm_rMatrix R)
  rw [map_mul, map_mul, Algebra.TensorProduct.comm_tmul] at hflip
  rw [Bialgebra.val_monodromyUnit, mul_assoc, drinfeldElem_tmul_comm_rMatrix, ← mul_assoc, hflip,
    mul_assoc]

private lemma rMatrix_mul_comul_antipode (b : H) :
    (R : H ⊗[k] H) * Coalgebra.comul (R := k) (antipode k b) =
      _root_.TensorProduct.map (antipode k) (antipode k) (Coalgebra.comul b) * (R : H ⊗[k] H) := by
  let ss : H ⊗[k] H →ₗ[k] H ⊗[k] H := _root_.TensorProduct.map (antipode k) (antipode k)
  have nanti := lm_eq₂ ((LinearMap.mul k (H ⊗[k] H)).compr₂ ss)
    ((LinearMap.mul k (H ⊗[k] H)).flip.compl₁₂ ss ss)
    (fun _ _ _ _ ↦ by simp [ss, Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib])
  have h := congrArg ss (Bialgebra.IsQuasitriangular.comulOp_mul (k := k) (R := R) b)
  change (LinearMap.mul k (H ⊗[k] H)).compr₂ ss _ _ =
    (LinearMap.mul k (H ⊗[k] H)).compr₂ ss _ _ at h; rw [nanti, nanti] at h
  simpa only [LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearMap.mul_apply', ss,
    map_antipode_antipode_rMatrix, Coalgebra.comulOp_apply,
    ← TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply] using h

private noncomputable def xMap : H ⊗[k] H →ₗ[k] H ⊗[k] H :=
  LinearMap.mul' k (H ⊗[k] H) ∘ₗ _root_.TensorProduct.map
    (Algebra.TensorProduct.includeLeft.toLinearMap ∘ₗ antipode k) (Coalgebra.comul (R := k)) ∘ₗ
    (Algebra.TensorProduct.comm k H H).toLinearMap

private lemma xMap_tmul (a b : H) :
    xMap (k := k) (a ⊗ₜ[k] b) = (antipode k b ⊗ₜ[k] (1 : H)) * Coalgebra.comul (R := k) a := rfl

private lemma one_tmul_drinfeldElem_mul_xMap :
    ((1 : H) ⊗ₜ[k] drinfeldElem k R) * xMap (k := k) (R : H ⊗[k] H) =
      Algebra.TensorProduct.comm k H H (↑R⁻¹ : H ⊗[k] H) *
        (drinfeldElem k R ⊗ₜ[k] drinfeldElem k R) := by
  let S1 : H →ₗ[k] H := antipode k; let τL := (Algebra.TensorProduct.comm k H H).toLinearMap
  let c31 : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H := (LinearMap.mul' k H).rTensor H ∘ₗ
    _root_.TensorProduct.map (S1.rTensor H ∘ₗ τL) .id ∘ₗ
    (_root_.TensorProduct.assoc k H H H).symm.toLinearMap ∘ₗ _root_.TensorProduct.map .id τL
  have hc31 : ∀ p q r : H, c31 (p ⊗ₜ[k] (q ⊗ₜ[k] r)) = (S1 r * p) ⊗ₜ[k] q := fun _ _ _ ↦ rfl
  have hX_eq : c31 (Algebra.TensorProduct.assoc k k k H H H
      ((Coalgebra.comul (R := k)).rTensor H (R : H ⊗[k] H))) = xMap (k := k) (R : H ⊗[k] H) :=
    lm_eq (c31 ∘ₗ (_root_.TensorProduct.assoc k H H H).toLinearMap ∘ₗ
        (Coalgebra.comul (R := k)).rTensor H) (xMap (k := k)) (fun a b ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul, xMap_tmul]
        rw [← (Coalgebra.Repr.arbitrary k a).eq, TensorProduct.sum_tmul, map_sum, map_sum,
          Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
          simp [S1, hc31, Algebra.TensorProduct.tmul_mul_tmul]) (R : H ⊗[k] H)
  have hX_hex : xMap (k := k) (R : H ⊗[k] H) = _root_.TensorProduct.map
      ((LinearMap.mul k H).flip (drinfeldElem k R) ∘ₗ S1) .id
      (Algebra.TensorProduct.comm k H H (R : H ⊗[k] H)) := by
    rw [← hX_eq, Bialgebra.IsQuasitriangular.comul_rTensor (k := k) (R := R)]
    exact lm_eq₂ (((LinearMap.mul k (H ⊗[k] (H ⊗[k] H))).compr₂ c31).compl₁₂
        Bialgebra.leg13.toLinearMap Bialgebra.leg23.toLinearMap)
      (LinearMap.mk₂ k (fun u v ↦ _root_.TensorProduct.map
          ((LinearMap.mul k H).flip (LinearMap.mul' k H (S1.rTensor H (τL u))) ∘ₗ S1) .id (τL v))
        (fun _ _ _ ↦ by simp [_root_.TensorProduct.map_add_left, LinearMap.add_comp])
        (fun _ _ _ ↦ by simp [_root_.TensorProduct.map_smul_left, LinearMap.smul_comp])
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))
      (fun _ _ _ _ ↦ by simp [S1, τL, Bialgebra.leg13_tmul, Bialgebra.leg23_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, hc31, antipode_mul_antidistrib, mul_assoc])
      (R : H ⊗[k] H) (R : H ⊗[k] H)
  rw [hX_hex, ← map_antipode_id_rMatrix (k := k) R]
  conv_rhs => rw [← map_antipode_antipode_rMatrix (k := k) R]
  exact lm_eq (LinearMap.mul k (H ⊗[k] H) ((1 : H) ⊗ₜ[k] drinfeldElem k R) ∘ₗ
      _root_.TensorProduct.map ((LinearMap.mul k H).flip (drinfeldElem k R) ∘ₗ S1) .id ∘ₗ τL)
    ((LinearMap.mul k (H ⊗[k] H)).flip (drinfeldElem k R ⊗ₜ[k] drinfeldElem k R) ∘ₗ τL ∘ₗ
      _root_.TensorProduct.map S1 .id ∘ₗ _root_.TensorProduct.map S1 S1)
    (fun a _ ↦ by simp only [LinearMap.comp_apply, LinearMap.mul_apply', LinearMap.flip_apply, τL,
      AlgEquiv.toLinearMap_apply, Algebra.TensorProduct.comm_tmul, _root_.TensorProduct.map_tmul,
      LinearMap.id_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, S1,
      antipode_antipode_mul_drinfeldElem R a]) (R : H ⊗[k] H)

private lemma comm_xMap_mul_rMatrix :
    Algebra.TensorProduct.comm k H H (xMap (k := k) (R : H ⊗[k] H)) * (R : H ⊗[k] H) =
      (1 : H) ⊗ₜ[k] drinfeldElem k R := by
  have hflip := congrArg (Algebra.TensorProduct.comm k H H) (one_tmul_drinfeldElem_mul_xMap R)
  rw [map_mul, map_mul, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul,
    show Algebra.TensorProduct.comm k H H (Algebra.TensorProduct.comm k H H _) = _ from
      _root_.TensorProduct.comm_comm k H H _] at hflip
  let uL : (H ⊗[k] H)ˣ :=
    Units.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H).toMonoidHom (drinfeldUnit k R)
  have huL : (uL : H ⊗[k] H) = drinfeldElem k R ⊗ₜ[k] (1 : H) := rfl
  have hprod : (uL : H ⊗[k] H) * ((1 : H) ⊗ₜ[k] drinfeldElem k R) =
      drinfeldElem k R ⊗ₜ[k] drinfeldElem k R := by
    rw [huL, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [← huL] at hflip; calc Algebra.TensorProduct.comm k H H (xMap (k := k) (R : H ⊗[k] H)) * ↑R
    _ = (↑uL⁻¹ : H ⊗[k] H) * ((uL : H ⊗[k] H) *
          Algebra.TensorProduct.comm k H H (xMap (k := k) (R : H ⊗[k] H))) * (R : H ⊗[k] H) := by
        rw [← mul_assoc (↑uL⁻¹ : H ⊗[k] H), Units.inv_mul, one_mul]
    _ = (↑uL⁻¹ : H ⊗[k] H) * ((↑R⁻¹ : H ⊗[k] H) *
          ((drinfeldElem k R ⊗ₜ[k] drinfeldElem k R) * (R : H ⊗[k] H))) := by
        rw [hflip]; simp only [mul_assoc]
    _ = _ := by rw [← drinfeldElem_tmul_comm_rMatrix, ← mul_assoc (↑R⁻¹ : H ⊗[k] H), Units.inv_mul,
        one_mul, ← hprod, ← mul_assoc, Units.inv_mul, one_mul]

/-- Coproduct $\Delta(u_{\mathcal{R}}) = \mathcal{Q}^{-1} \cdot
(u_{\mathcal{R}} \otimes u_{\mathcal{R}})$. -/
theorem comul_drinfeldElem : Coalgebra.comul (R := k) (drinfeldElem k R) =
    (↑(Bialgebra.monodromyUnit k R)⁻¹ : H ⊗[k] H) * (drinfeldElem k R ⊗ₜ[k] drinfeldElem k R) := by
  let S1 : H →ₗ[k] H := antipode k; let τL := (Algebra.TensorProduct.comm k H H).toLinearMap
  let μT := LinearMap.mul' k (H ⊗[k] H); let X : H ⊗[k] H := xMap (k := k) (R : H ⊗[k] H)
  let Φ₃ : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H := μT ∘ₗ _root_.TensorProduct.map
    (_root_.TensorProduct.map S1 S1) ((LinearMap.mul k (H ⊗[k] H)).flip (R : H ⊗[k] H) ∘ₗ
      Coalgebra.comulOp (k := k)) ∘ₗ (_root_.TensorProduct.comm k H (H ⊗[k] H)).toLinearMap
  have hΦ₃ : ∀ p q r : H, Φ₃ (p ⊗ₜ[k] (q ⊗ₜ[k] r)) =
      (S1 q ⊗ₜ[k] S1 r) * (Coalgebra.comulOp (k := k) p * (R : H ⊗[k] H)) := fun _ _ _ ↦ rfl
  have hR_du_eq : (R : H ⊗[k] H) * Coalgebra.comul (drinfeldElem k R) =
      Φ₃ ((Coalgebra.comul (R := k)).lTensor H (R : H ⊗[k] H)) := by
    rw [drinfeldElem_def]
    exact lm_eq (LinearMap.mul k (H ⊗[k] H) (R : H ⊗[k] H) ∘ₗ Coalgebra.comul ∘ₗ LinearMap.mul' k H
        ∘ₗ S1.rTensor H ∘ₗ τL) (Φ₃ ∘ₗ (Coalgebra.comul (R := k)).lTensor H) (fun a b ↦ by
        simp only [LinearMap.comp_apply, LinearMap.mul_apply', τL, AlgEquiv.toLinearMap_apply,
          Algebra.TensorProduct.comm_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
          Bialgebra.comul_mul, LinearMap.lTensor_tmul]
        rw [← mul_assoc, rMatrix_mul_comul_antipode R b, mul_assoc,
          ← Bialgebra.IsQuasitriangular.comulOp_mul (k := k) (R := R) a,
          ← (Coalgebra.Repr.arbitrary k b).eq, TensorProduct.tmul_sum, map_sum, map_sum,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [S1, hΦ₃]) (R : H ⊗[k] H)
  have hΦ₃_hex : Φ₃ ((Coalgebra.comul (R := k)).lTensor H (R : H ⊗[k] H)) =
      ((1 : H) ⊗ₜ[k] drinfeldElem k R) * X := by
    rw [Bialgebra.IsQuasitriangular.comul_lTensor (k := k) (R := R)]
    have hpair : Φ₃ (Bialgebra.leg13 (R : H ⊗[k] H) * Bialgebra.leg12 (R : H ⊗[k] H)) =
        μT (_root_.TensorProduct.map ((LinearMap.mul k (H ⊗[k] H)).flip
          (Algebra.TensorProduct.comm k H H X * (R : H ⊗[k] H)) ∘ₗ
          Algebra.TensorProduct.includeLeft.toLinearMap ∘ₗ S1) (Coalgebra.comul (R := k))
          (Algebra.TensorProduct.comm k H H (R : H ⊗[k] H))) :=
      lm_eq₂ (((LinearMap.mul k (H ⊗[k] (H ⊗[k] H))).compr₂ Φ₃).compl₁₂
          Bialgebra.leg13.toLinearMap Bialgebra.leg12.toLinearMap)
        (LinearMap.mk₂ k (fun u v ↦ μT (_root_.TensorProduct.map
            ((LinearMap.mul k (H ⊗[k] H)).flip (τL (xMap u) * (R : H ⊗[k] H)) ∘ₗ
              Algebra.TensorProduct.includeLeft.toLinearMap ∘ₗ S1)
            (Coalgebra.comul (R := k)) (τL v)))
          (fun _ _ _ ↦ by simp [add_mul, _root_.TensorProduct.map_add_left, LinearMap.add_comp])
          (fun _ _ _ ↦ by simp [_root_.TensorProduct.map_smul_left, LinearMap.smul_comp])
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) (fun a₁ b₁ a₂ b₂ ↦ by
          have hcop : Coalgebra.comulOp (k := k) (a₁ * a₂) =
              Coalgebra.comulOp a₁ * Coalgebra.comulOp a₂ := by
            change (Algebra.TensorProduct.comm k H H).toAlgHom
              (Bialgebra.comulAlgHom k H (a₁ * a₂)) = _; rw [map_mul, map_mul]; rfl
          have hsplit : (S1 b₂ ⊗ₜ[k] S1 b₁) = (S1 b₂ ⊗ₜ[k] (1 : H)) * ((1 : H) ⊗ₜ[k] S1 b₁) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          have hx₁ : τL (xMap (a₁ ⊗ₜ[k] b₁)) = ((1 : H) ⊗ₜ[k] S1 b₁) * Coalgebra.comulOp a₁ := by
            rw [xMap_tmul]; change Algebra.TensorProduct.comm k H H _ = _
            rw [map_mul, Algebra.TensorProduct.comm_tmul]; rfl
          change Φ₃ (Bialgebra.leg13 (a₁ ⊗ₜ[k] b₁) * Bialgebra.leg12 (a₂ ⊗ₜ[k] b₂)) =
            (S1 b₂ ⊗ₜ[k] (1 : H) * (τL (xMap (a₁ ⊗ₜ[k] b₁)) * (R : H ⊗[k] H))) * Coalgebra.comul a₂
          rw [Bialgebra.leg13_tmul, Bialgebra.leg12_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hΦ₃, hcop,
            mul_assoc (Coalgebra.comulOp a₁),
            Bialgebra.IsQuasitriangular.comulOp_mul (k := k) (R := R) a₂, hx₁, hsplit]
          simp only [mul_assoc]) (R : H ⊗[k] H) (R : H ⊗[k] H)
    rw [hpair, comm_xMap_mul_rMatrix R]; exact lm_eq (μT ∘ₗ _root_.TensorProduct.map
        ((LinearMap.mul k (H ⊗[k] H)).flip ((1 : H) ⊗ₜ[k] drinfeldElem k R) ∘ₗ
          Algebra.TensorProduct.includeLeft.toLinearMap ∘ₗ S1) (Coalgebra.comul (R := k)) ∘ₗ τL)
      (LinearMap.mul k (H ⊗[k] H) ((1 : H) ⊗ₜ[k] drinfeldElem k R) ∘ₗ xMap (k := k)) (fun a₂ b₂ ↦ by
        simp only [LinearMap.comp_apply, τL, μT, AlgEquiv.toLinearMap_apply,
          Algebra.TensorProduct.comm_tmul, _root_.TensorProduct.map_tmul, LinearMap.flip_apply,
          LinearMap.mul_apply', AlgHom.toLinearMap_apply, Algebra.TensorProduct.includeLeft_apply,
          LinearMap.mul'_apply, xMap_tmul, S1]
        have hcomm : (antipode k b₂ ⊗ₜ[k] (1 : H)) * ((1 : H) ⊗ₜ[k] drinfeldElem k R) =
            ((1 : H) ⊗ₜ[k] drinfeldElem k R) * (antipode k b₂ ⊗ₜ[k] (1 : H)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
            one_mul, one_mul, mul_one]
        rw [hcomm, mul_assoc]) (R : H ⊗[k] H)
  rw [one_tmul_drinfeldElem_mul_xMap R] at hΦ₃_hex; rw [hΦ₃_hex] at hR_du_eq
  calc Coalgebra.comul (drinfeldElem k R)
    _ = (↑R⁻¹ : H ⊗[k] H) * ((R : H ⊗[k] H) * Coalgebra.comul (drinfeldElem k R)) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = _ := by rw [hR_du_eq, ← mul_assoc, Bialgebra.val_inv_monodromyUnit]

/-- Commuted coproduct $\Delta(u_{\mathcal{R}}) = (u_{\mathcal{R}} \otimes u_{\mathcal{R}})
\mathcal{Q}^{-1}$. -/
theorem comul_drinfeldElem_eq_mul_monodromyUnit_inv : Coalgebra.comul (R := k) (drinfeldElem k R) =
    (drinfeldElem k R ⊗ₜ[k] drinfeldElem k R) * (↑(Bialgebra.monodromyUnit k R)⁻¹ : H ⊗[k] H) := by
  rw [comul_drinfeldElem, (Commute.units_inv_left (drinfeldElem_tmul_comm_monodromyUnit R)).eq]

variable (k) in
/-- Unit witnessing invertibility of $S(u_{\mathcal{R}})$ with inverse $S(u_{\mathcal{R}}^{-1})$. -/
@[expose] noncomputable def antipodeDrinfeldUnit : Hˣ :=
  ⟨antipode k (drinfeldElem k R), antipode k (drinfeldInvElem k R),
    by rw [← antipode_mul_antidistrib, drinfeldInvElem_mul_drinfeldElem, antipode_one],
    by rw [← antipode_mul_antidistrib, drinfeldElem_mul_drinfeldInvElem, antipode_one]⟩

/-- Definitional unfolding of `PaperLib.HopfAlgebra.Quasitriangular.antipodeDrinfeldUnit`. -/
theorem antipodeDrinfeldUnit_def : antipodeDrinfeldUnit k R =
    ⟨antipode k (drinfeldElem k R), antipode k (drinfeldInvElem k R),
      by rw [← antipode_mul_antidistrib, drinfeldInvElem_mul_drinfeldElem, antipode_one],
      by rw [← antipode_mul_antidistrib, drinfeldElem_mul_drinfeldInvElem, antipode_one]⟩ := rfl

/-- Underlying Hopf algebra element of `antipodeDrinfeldUnit k R`. -/
@[simp, grind =] theorem val_antipodeDrinfeldUnit :
    (antipodeDrinfeldUnit k R : H) = antipode k (drinfeldElem k R) := rfl

/-- Underlying Hopf algebra element of `(antipodeDrinfeldUnit k R)⁻¹`. -/
@[simp, grind =] theorem val_inv_antipodeDrinfeldUnit :
    (↑(antipodeDrinfeldUnit k R)⁻¹ : H) = antipode k (drinfeldInvElem k R) := rfl

/-- Conjugation formula $S^2(x) = S(u_{\mathcal{R}})^{-1} x S(u_{\mathcal{R}})$ for $x \in H$. -/
theorem antipode_antipode_eq_antipodeDrinfeldUnit_conj (x : H) : antipode k (antipode k x) =
    (↑(antipodeDrinfeldUnit k R)⁻¹ : H) * x * (antipodeDrinfeldUnit k R : H) := by
  obtain ⟨y, rfl⟩ := (antipode_bijective_of_quasitriangular R).surjective x
  have h := congrArg (antipode k) (antipode_antipode_eq_drinfeldUnit_conj R y)
  rwa [antipode_mul_antidistrib, antipode_mul_antidistrib, val_drinfeldUnit, val_inv_drinfeldUnit,
    ← val_antipodeDrinfeldUnit, ← val_inv_antipodeDrinfeldUnit, ← mul_assoc] at h

/-- Commutation $u_{\mathcal{R}} S(u_{\mathcal{R}}) = S(u_{\mathcal{R}}) u_{\mathcal{R}}$. -/
theorem drinfeldElem_mul_antipode_comm : drinfeldElem k R * antipode k (drinfeldElem k R) =
    antipode k (drinfeldElem k R) * drinfeldElem k R := by
  have h := congrArg ((antipodeDrinfeldUnit k R : H) * ·)
    (antipode_antipode_eq_antipodeDrinfeldUnit_conj R (drinfeldElem k R))
  rw [antipode_antipode_drinfeldElem, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul,
    val_antipodeDrinfeldUnit] at h; exact h.symm

/-- Centrality $(u_{\mathcal{R}} S(u_{\mathcal{R}})) x = x (u_{\mathcal{R}} S(u_{\mathcal{R}}))$. -/
theorem drinfeldElem_mul_antipode_mul_comm (x : H) :
    (drinfeldElem k R * antipode k (drinfeldElem k R)) * x =
      x * (drinfeldElem k R * antipode k (drinfeldElem k R)) := by
  have heq := (antipode_antipode_eq_drinfeldUnit_conj R x).symm.trans
    (antipode_antipode_eq_antipodeDrinfeldUnit_conj R x); have hux : (drinfeldUnit k R : H) * x =
      ((↑(antipodeDrinfeldUnit k R)⁻¹ : H) * x * (antipodeDrinfeldUnit k R : H)) *
        (drinfeldUnit k R : H) := by rw [← heq, mul_assoc, mul_assoc, Units.inv_mul, mul_one]
  calc (drinfeldElem k R * antipode k (drinfeldElem k R)) * x
    _ = (antipodeDrinfeldUnit k R : H) * ((drinfeldUnit k R : H) * x) := by
        rw [drinfeldElem_mul_antipode_comm, ← val_antipodeDrinfeldUnit, ← val_drinfeldUnit,
          mul_assoc]
    _ = _ := by rw [hux, ← mul_assoc (antipodeDrinfeldUnit k R : H),
          ← mul_assoc (antipodeDrinfeldUnit k R : H), ← mul_assoc (antipodeDrinfeldUnit k R : H),
          Units.mul_inv, one_mul, mul_assoc, val_antipodeDrinfeldUnit, val_drinfeldUnit,
          drinfeldElem_mul_antipode_comm]

/-- The product $u_{\mathcal{R}} \cdot S(u_{\mathcal{R}})$ belongs to the center $Z(H)$ of $H$. -/
theorem drinfeldElem_mul_antipode_mem_center :
    drinfeldElem k R * antipode k (drinfeldElem k R) ∈ Subring.center H :=
  Subring.mem_center_iff.mpr fun x ↦ (drinfeldElem_mul_antipode_mul_comm R x).symm
end QuasitriangularComul
end Drinfeld
section Ribbon
variable (k : Type*) {H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
/-- A ribbon element for $(H, \mathcal{R})$ is a central unit $v \in H^\times$ obeying
$v^2 = u_{\mathcal{R}} S(u_{\mathcal{R}})$, $\Delta(v) = \mathcal{Q}^{-1} (v \otimes v)$,
$S(v) = v$, and $\varepsilon(v) = 1_k$. -/
class IsRibbonElem (R : (H ⊗[k] H)ˣ) [Bialgebra.IsQuasitriangular k R] (v : Hˣ) : Prop where
  /-- Centrality $v x = x v$ for all $x \in H$. -/
  mul_comm (x : H) : (v : H) * x = x * (v : H)
  /-- Square identity $v^2 = u_{\mathcal{R}} \cdot S(u_{\mathcal{R}})$. -/
  sq_eq : (v : H) ^ 2 = drinfeldElem k R * antipode k (drinfeldElem k R)
  /-- Coproduct identity $\Delta(v) = \mathcal{Q}^{-1} \cdot (v \otimes v)$. -/
  comul_val : Coalgebra.comul (R := k) (v : H) =
    (↑(Bialgebra.monodromyUnit k R)⁻¹ : H ⊗[k] H) * ((v : H) ⊗ₜ[k] (v : H))
  /-- Antipode invariance $S(v) = v$. -/
  antipode_val : antipode k (v : H) = (v : H)
  /-- Counit normalization $\varepsilon(v) = 1_k$. -/
  counit_val : Coalgebra.counit (R := k) (v : H) = 1
variable {k}
/-- Characterization of `PaperLib.HopfAlgebra.Quasitriangular.IsRibbonElem k R v` by its five
defining axioms. -/
theorem isRibbonElem_iff {R : (H ⊗[k] H)ˣ} [Bialgebra.IsQuasitriangular k R]
    (v : Hˣ) : IsRibbonElem k R v ↔ (∀ x : H, (v : H) * x = x * (v : H)) ∧
      (v : H) ^ 2 = drinfeldElem k R * antipode k (drinfeldElem k R) ∧
      Coalgebra.comul (R := k) (v : H) =
        (↑(Bialgebra.monodromyUnit k R)⁻¹ : H ⊗[k] H) * ((v : H) ⊗ₜ[k] (v : H)) ∧
      antipode k (v : H) = (v : H) ∧ Coalgebra.counit (R := k) (v : H) = 1 :=
  ⟨fun h ↦ ⟨h.mul_comm, h.sq_eq, h.comul_val, h.antipode_val, h.counit_val⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

variable (k) in
/-- Charmed group-like pivot $g = u_{\mathcal{R}} v^{-1} \in H^\times$ attached to a unit $v$. -/
@[expose] noncomputable def ribbonPivotUnit (R : (H ⊗[k] H)ˣ) [Bialgebra.IsQuasitriangular k R]
    (v : Hˣ) : Hˣ := drinfeldUnit k R * v⁻¹

/-- Definitional unfolding of `PaperLib.HopfAlgebra.Quasitriangular.ribbonPivotUnit`. -/
theorem ribbonPivotUnit_def (R : (H ⊗[k] H)ˣ) [Bialgebra.IsQuasitriangular k R] (v : Hˣ) :
    ribbonPivotUnit k R v = drinfeldUnit k R * v⁻¹ := rfl

/-- Underlying Hopf algebra element of `ribbonPivotUnit k R v`. -/
@[simp, grind =] theorem val_ribbonPivotUnit (R : (H ⊗[k] H)ˣ) [Bialgebra.IsQuasitriangular k R]
    (v : Hˣ) : (ribbonPivotUnit k R v : H) = drinfeldElem k R * ↑v⁻¹ := rfl

/-- Underlying Hopf algebra element of `(ribbonPivotUnit k R v)⁻¹`. -/
@[simp, grind =] theorem val_inv_ribbonPivotUnit (R : (H ⊗[k] H)ˣ) [Bialgebra.IsQuasitriangular k R]
    (v : Hˣ) : (↑(ribbonPivotUnit k R v)⁻¹ : H) = (v : H) * drinfeldInvElem k R := by
  rw [ribbonPivotUnit_def, mul_inv_rev, inv_inv, Units.val_mul, val_inv_drinfeldUnit]
section IsRibbonElemInv
variable (R : (H ⊗[k] H)ˣ) [Bialgebra.IsQuasitriangular k R] (v : Hˣ)
/-- Centrality of the inverse ribbon unit $v^{-1}$. -/
theorem inv_mul_comm_of_isRibbonElem [IsRibbonElem k R v] (x : H) :
    (↑v⁻¹ : H) * x = x * (↑v⁻¹ : H) :=
  (Commute.units_inv_left (IsRibbonElem.mul_comm (k := k) (R := R) x)).eq

private lemma tmul_inv_comm [IsRibbonElem k R v] (z : H ⊗[k] H) :
    ((↑v⁻¹ : H) ⊗ₜ[k] (↑v⁻¹ : H)) * z = z * ((↑v⁻¹ : H) ⊗ₜ[k] (↑v⁻¹ : H)) :=
  lm_eq (LinearMap.mul k (H ⊗[k] H) ((↑v⁻¹ : H) ⊗ₜ[k] (↑v⁻¹ : H)))
    ((LinearMap.mul k (H ⊗[k] H)).flip ((↑v⁻¹ : H) ⊗ₜ[k] (↑v⁻¹ : H))) (fun a b ↦ by
      simp only [LinearMap.mul_apply', LinearMap.flip_apply, Algebra.TensorProduct.tmul_mul_tmul,
        inv_mul_comm_of_isRibbonElem R v a, inv_mul_comm_of_isRibbonElem R v b]) z

/-- Antipode invariance $S(v^{-1}) = v^{-1}$ of the inverse ribbon element. -/
theorem antipode_inv_of_isRibbonElem [IsRibbonElem k R v] : antipode k (↑v⁻¹ : H) = (↑v⁻¹ : H) := by
  refine Units.eq_inv_of_mul_eq_one_right ?_
  rw [← IsRibbonElem.antipode_val (k := k) (R := R) (v := v), ← antipode_mul_antidistrib,
    Units.mul_inv, antipode_one]

private lemma counit_inv_of_isRibbonElem [IsRibbonElem k R v] :
    Coalgebra.counit (R := k) (↑v⁻¹ : H) = 1 := by
  have h : Coalgebra.counit (R := k) (v : H) * Coalgebra.counit (R := k) (↑v⁻¹ : H) = 1 := by
    rw [← Bialgebra.counit_mul, Units.mul_inv, Bialgebra.counit_one]
  rwa [IsRibbonElem.counit_val (k := k) (R := R) (v := v), one_mul] at h
section IsRibbonElemProps
variable [IsRibbonElem k R v]
/-- Coproduct $\Delta(v^{-1}) = \mathcal{Q} \cdot (v^{-1} \otimes v^{-1})$ of $v^{-1}$. -/
theorem comul_inv_of_isRibbonElem : Coalgebra.comul (R := k) (↑v⁻¹ : H) =
    (Bialgebra.monodromyUnit k R : H ⊗[k] H) * ((↑v⁻¹ : H) ⊗ₜ[k] (↑v⁻¹ : H)) := by
  let vv : (H ⊗[k] H)ˣ := ⟨(v : H) ⊗ₜ[k] (v : H), (↑v⁻¹ : H) ⊗ₜ[k] (↑v⁻¹ : H),
    by rw [Algebra.TensorProduct.tmul_mul_tmul, Units.mul_inv, Algebra.TensorProduct.one_def],
    by rw [Algebra.TensorProduct.tmul_mul_tmul, Units.inv_mul, Algebra.TensorProduct.one_def]⟩
  have h : ((Bialgebra.monodromyUnit k R)⁻¹ * vv : (H ⊗[k] H)ˣ).val *
      Coalgebra.comul (R := k) (↑v⁻¹ : H) = 1 := by
    rw [Units.val_mul, ← IsRibbonElem.comul_val (k := k) (R := R) (v := v),
      ← Bialgebra.comul_mul, Units.mul_inv, Bialgebra.comul_one]
  calc Coalgebra.comul (R := k) (↑v⁻¹ : H)
    _ = ↑((Bialgebra.monodromyUnit k R)⁻¹ * vv)⁻¹ := Units.eq_inv_of_mul_eq_one_left h
    _ = _ := by rw [mul_inv_rev, inv_inv, Units.val_mul]; exact tmul_inv_comm R v _

/-- For a ribbon element $v$, the charmed pivot $g = u_{\mathcal{R}} v^{-1}$ is group-like. -/
theorem isGroupLikeElem_ribbonPivotUnit : IsGroupLikeElem k (ribbonPivotUnit k R v : H) where
  counit_eq_one := by rw [val_ribbonPivotUnit, Bialgebra.counit_mul, counit_drinfeldElem,
    counit_inv_of_isRibbonElem R v, mul_one]
  comul_eq_tmul_self := by rw [val_ribbonPivotUnit, Bialgebra.comul_mul,
    comul_drinfeldElem_eq_mul_monodromyUnit_inv, comul_inv_of_isRibbonElem R v,
    mul_assoc (drinfeldElem k R ⊗ₜ[k] drinfeldElem k R),
    ← mul_assoc (↑(Bialgebra.monodromyUnit k R)⁻¹ : H ⊗[k] H), Units.inv_mul, one_mul,
    Algebra.TensorProduct.tmul_mul_tmul]

/-- Antipode of the charmed pivot: $S(g) = g^{-1}$. -/
theorem antipode_ribbonPivotUnit :
    antipode k (ribbonPivotUnit k R v : H) = ↑(ribbonPivotUnit k R v)⁻¹ :=
  Units.eq_inv_of_mul_eq_one_right (isGroupLikeElem_ribbonPivotUnit R v).antipode_mul_cancel

/-- Square of the charmed pivot: $g^2 = u_{\mathcal{R}} \cdot S(u_{\mathcal{R}})^{-1}$. -/
theorem ribbonPivotUnit_sq :
    (ribbonPivotUnit k R v : H) ^ 2 = drinfeldElem k R * ↑(antipodeDrinfeldUnit k R)⁻¹ := by
  have hv : (antipodeDrinfeldUnit k R * drinfeldUnit k R : Hˣ).val * (↑(v ^ 2)⁻¹ : H) = 1 := by
    rw [Units.val_mul, val_antipodeDrinfeldUnit, val_drinfeldUnit, ← drinfeldElem_mul_antipode_comm,
      ← IsRibbonElem.sq_eq (k := k) (R := R) (v := v), ← Units.val_pow_eq_pow_val, Units.mul_inv]
  have huSu : (↑(v ^ 2)⁻¹ : H) = ↑(antipodeDrinfeldUnit k R * drinfeldUnit k R)⁻¹ :=
    Units.eq_inv_of_mul_eq_one_left hv
  rw [mul_inv_rev, Units.val_mul, val_inv_drinfeldUnit, sq, mul_inv_rev, Units.val_mul] at huSu
  calc (ribbonPivotUnit k R v : H) ^ 2
    _ = drinfeldElem k R * (drinfeldElem k R * ((↑v⁻¹ : H) * ↑v⁻¹)) := by
        rw [sq, val_ribbonPivotUnit, mul_assoc (drinfeldElem k R),
          ← mul_assoc (↑v⁻¹ : H) (drinfeldElem k R),
          inv_mul_comm_of_isRibbonElem R v (drinfeldElem k R), mul_assoc (drinfeldElem k R)]
    _ = _ := by rw [huSu, ← mul_assoc (drinfeldElem k R) (drinfeldInvElem k R),
          drinfeldElem_mul_drinfeldInvElem, one_mul]

/-- The charmed group-like pivot $g = u_{\mathcal{R}} v^{-1}$ implements $S^2(x) = g x g^{-1}$. -/
theorem antipode_antipode_eq_ribbonPivotUnit_conj (x : H) :
    antipode k (antipode k x) = (ribbonPivotUnit k R v : H) * x * ↑(ribbonPivotUnit k R v)⁻¹ := by
  rw [antipode_antipode_eq_drinfeldUnit_conj R x, val_drinfeldUnit, val_inv_drinfeldUnit,
    val_ribbonPivotUnit, val_inv_ribbonPivotUnit, mul_assoc (drinfeldElem k R) (↑v⁻¹ : H) x,
    inv_mul_comm_of_isRibbonElem R v x, ← mul_assoc (drinfeldElem k R) x,
    mul_assoc (drinfeldElem k R * x), ← mul_assoc (↑v⁻¹ : H) (v : H), Units.inv_mul, one_mul]
end IsRibbonElemProps
end IsRibbonElemInv
end Ribbon
section KleinFour
variable {R : Type*} [CommRing R]
variable (R) in
/-- First generator $a = (1, 0)$ of $R[(\mathbb{Z}/2\mathbb{Z})^2]$. -/
@[expose] noncomputable def kleinGenA : AddMonoidAlgebra R (ZMod 2 × ZMod 2) :=
  AddMonoidAlgebra.single ((1 : ZMod 2), (0 : ZMod 2)) (1 : R)

/-- Definitional unfolding of `PaperLib.HopfAlgebra.Quasitriangular.kleinGenA`. -/
theorem kleinGenA_def : kleinGenA R = AddMonoidAlgebra.single ((1 : ZMod 2), (0 : ZMod 2)) 1 := rfl

variable (R) in
/-- Second generator $b = (0, 1)$ of $R[(\mathbb{Z}/2\mathbb{Z})^2]$. -/
@[expose] noncomputable def kleinGenB : AddMonoidAlgebra R (ZMod 2 × ZMod 2) :=
  AddMonoidAlgebra.single ((0 : ZMod 2), (1 : ZMod 2)) (1 : R)

/-- Definitional unfolding of `PaperLib.HopfAlgebra.Quasitriangular.kleinGenB`. -/
theorem kleinGenB_def : kleinGenB R = AddMonoidAlgebra.single ((0 : ZMod 2), (1 : ZMod 2)) 1 := rfl

/-- Involutivity $a^2 = 1$ of `kleinGenA R`. -/
@[simp, grind =] theorem kleinGenA_mul_self : kleinGenA R * kleinGenA R = 1 := by
  rw [kleinGenA_def, AddMonoidAlgebra.single_mul_single, mul_one, Prod.mk_add_mk,
    show (1 : ZMod 2) + 1 = 0 by decide, add_zero, Prod.mk_zero_zero, AddMonoidAlgebra.one_def]

/-- Involutivity $b^2 = 1$ of `kleinGenB R`. -/
@[simp, grind =] theorem kleinGenB_mul_self : kleinGenB R * kleinGenB R = 1 := by
  rw [kleinGenB_def, AddMonoidAlgebra.single_mul_single, mul_one, Prod.mk_add_mk, add_zero,
    show (1 : ZMod 2) + 1 = 0 by decide, Prod.mk_zero_zero, AddMonoidAlgebra.one_def]

/-- Antipode invariance $S(a) = a$ of `kleinGenA R`. -/
@[simp, grind =] theorem antipode_kleinGenA : antipode R (kleinGenA R) = kleinGenA R := by
  rw [kleinGenA_def, AddMonoidAlgebra.antipode_single, Prod.neg_mk,
    show -(1 : ZMod 2) = 1 by decide, neg_zero, CommSemiring.antipode_eq_id, LinearMap.id_apply]

/-- Antipode invariance $S(b) = b$ of `kleinGenB R`. -/
@[simp, grind =] theorem antipode_kleinGenB : antipode R (kleinGenB R) = kleinGenB R := by
  rw [kleinGenB_def, AddMonoidAlgebra.antipode_single, Prod.neg_mk, neg_zero,
    show -(1 : ZMod 2) = 1 by decide, CommSemiring.antipode_eq_id, LinearMap.id_apply]

/-- Group-like coproduct $\Delta(a) = a \otimes a$ of `kleinGenA R`. -/
@[simp, grind =] theorem comul_kleinGenA :
    Coalgebra.comul (R := R) (kleinGenA R) = kleinGenA R ⊗ₜ[R] kleinGenA R := by
  simp [kleinGenA_def]

/-- Group-like coproduct $\Delta(b) = b \otimes b$ of `kleinGenB R`. -/
@[simp, grind =] theorem comul_kleinGenB :
    Coalgebra.comul (R := R) (kleinGenB R) = kleinGenB R ⊗ₜ[R] kleinGenB R := by
  simp [kleinGenB_def]

/-- Counit normalization $\varepsilon(a) = 1$ of `kleinGenA R`. -/
@[simp, grind =] theorem counit_kleinGenA : Coalgebra.counit (R := R) (kleinGenA R) = 1 := by
  simp [kleinGenA_def]

/-- Counit normalization $\varepsilon(b) = 1$ of `kleinGenB R`. -/
@[simp, grind =] theorem counit_kleinGenB : Coalgebra.counit (R := R) (kleinGenB R) = 1 := by
  simp [kleinGenB_def]

variable (R) in
/-- Involutive generator $a \in (R[(\mathbb{Z}/2\mathbb{Z})^2])^\times$ as a unit. -/
@[expose] noncomputable def kleinGenAUnit : (AddMonoidAlgebra R (ZMod 2 × ZMod 2))ˣ :=
  ⟨kleinGenA R, kleinGenA R, kleinGenA_mul_self, kleinGenA_mul_self⟩

/-- Definitional unfolding of `PaperLib.HopfAlgebra.Quasitriangular.kleinGenAUnit`. -/
theorem kleinGenAUnit_def :
    kleinGenAUnit R = ⟨kleinGenA R, kleinGenA R, kleinGenA_mul_self, kleinGenA_mul_self⟩ := rfl

/-- Underlying group-algebra element of `kleinGenAUnit R`. -/
@[simp, grind =] theorem val_kleinGenAUnit :
    (kleinGenAUnit R : AddMonoidAlgebra R (ZMod 2 × ZMod 2)) = kleinGenA R := rfl

/-- Inverse of `kleinGenAUnit R` equals itself. -/
@[simp, grind =] theorem inv_kleinGenAUnit : (kleinGenAUnit R)⁻¹ = kleinGenAUnit R := rfl

private noncomputable def coeffHom (g : ZMod 2 × ZMod 2) :
    AddMonoidAlgebra R (ZMod 2 × ZMod 2) →ₗ[R] R :=
  Finsupp.lapply g ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

private lemma coeffHom_single (g h : ZMod 2 × ZMod 2) (r : R) :
    coeffHom (R := R) g (AddMonoidAlgebra.single h r) = Finsupp.single h r g := rfl

private lemma coeffHom_eval (g : ZMod 2 × ZMod 2) :
    coeffHom (R := R) g 1 = (if (0, 0) = g then 1 else 0) ∧
    coeffHom (R := R) g (kleinGenA R) = (if (1, 0) = g then 1 else 0) ∧
    coeffHom (R := R) g (kleinGenB R) = (if (0, 1) = g then 1 else 0) ∧
    coeffHom (R := R) g (kleinGenA R * kleinGenB R) = (if (1, 1) = g then 1 else 0) :=
  ⟨by rw [AddMonoidAlgebra.one_def, ← Prod.mk_zero_zero, coeffHom_single, Finsupp.single_apply],
    by rw [kleinGenA_def, coeffHom_single, Finsupp.single_apply],
    by rw [kleinGenB_def, coeffHom_single, Finsupp.single_apply],
    by rw [kleinGenA_def, kleinGenB_def, AddMonoidAlgebra.single_mul_single, mul_one,
      Prod.mk_add_mk, add_zero, zero_add, coeffHom_single, Finsupp.single_apply]⟩

/-- Over any nontrivial commutative ring $R$, $a \neq 1$ in $R[(\mathbb{Z}/2\mathbb{Z})^2]$. -/
theorem kleinGenA_ne_one [Nontrivial R] : kleinGenA R ≠ 1 := fun h ↦ by
  have hc := congrArg (coeffHom (R := R) (1, 0)) h
  rw [kleinGenA_def, AddMonoidAlgebra.one_def, ← Prod.mk_zero_zero, coeffHom_single,
    coeffHom_single, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide)] at hc
  exact one_ne_zero hc

/-- Over any nontrivial commutative ring $R$, `kleinGenAUnit R ≠ 1`. -/
theorem kleinGenAUnit_ne_one [Nontrivial R] : kleinGenAUnit R ≠ 1 := fun h ↦
  kleinGenA_ne_one (congrArg Units.val h)
section InvertibleTwo
variable [Invertible (2 : R)]
variable (R) in
/-- Asymmetric bicharacter $\mathcal{R}_{\mathrm{Kl}} = 2^{-1}(1 \otimes 1 + a \otimes 1 +
1 \otimes b - a \otimes b)$ when $2 \in R^\times$. -/
@[expose] noncomputable def rMatrixKleinElem :
    AddMonoidAlgebra R (ZMod 2 × ZMod 2) ⊗[R] AddMonoidAlgebra R (ZMod 2 × ZMod 2) :=
  ⅟(2 : R) • ((1 : AddMonoidAlgebra R (ZMod 2 × ZMod 2)) ⊗ₜ[R] 1 + kleinGenA R ⊗ₜ[R] 1 +
    1 ⊗ₜ[R] kleinGenB R - kleinGenA R ⊗ₜ[R] kleinGenB R)

/-- Definitional unfolding of `PaperLib.HopfAlgebra.Quasitriangular.rMatrixKleinElem`. -/
theorem rMatrixKleinElem_def : rMatrixKleinElem R = ⅟(2 : R) •
    ((1 : AddMonoidAlgebra R (ZMod 2 × ZMod 2)) ⊗ₜ[R] 1 + kleinGenA R ⊗ₜ[R] 1 +
      1 ⊗ₜ[R] kleinGenB R - kleinGenA R ⊗ₜ[R] kleinGenB R) := rfl

/-- The Klein-four element $\mathcal{R}_{\mathrm{Kl}}$ is involutive. -/
@[simp, grind =] theorem rMatrixKleinElem_mul_self :
    rMatrixKleinElem R * rMatrixKleinElem R = 1 := by
  let H := AddMonoidAlgebra R (ZMod 2 × ZMod 2); rw [rMatrixKleinElem_def, smul_mul_smul_comm]
  simp only [sub_mul, add_mul, mul_sub, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one, kleinGenA_mul_self, kleinGenB_mul_self]
  rw [← invOf_smul_smul (2 : R) (1 : H ⊗[R] H),
    ← invOf_smul_smul (2 : R) ((2 : R) • (1 : H ⊗[R] H)), ← mul_smul]
  congr 1; rw [Algebra.TensorProduct.one_def, two_smul, two_smul]; abel

variable (R) in
/-- Universal $R$-matrix unit $\mathcal{R}_{\mathrm{Kl}}$ when $2 \in R^\times$. -/
@[expose] noncomputable def rMatrixKleinUnit :
    (AddMonoidAlgebra R (ZMod 2 × ZMod 2) ⊗[R] AddMonoidAlgebra R (ZMod 2 × ZMod 2))ˣ :=
  ⟨rMatrixKleinElem R, rMatrixKleinElem R, rMatrixKleinElem_mul_self, rMatrixKleinElem_mul_self⟩

/-- Definitional unfolding of `PaperLib.HopfAlgebra.Quasitriangular.rMatrixKleinUnit`. -/
theorem rMatrixKleinUnit_def : rMatrixKleinUnit R = ⟨rMatrixKleinElem R, rMatrixKleinElem R,
    rMatrixKleinElem_mul_self, rMatrixKleinElem_mul_self⟩ := rfl

/-- Underlying tensor element of `rMatrixKleinUnit R`. -/
@[simp, grind =] theorem val_rMatrixKleinUnit : (rMatrixKleinUnit R :
    AddMonoidAlgebra R (ZMod 2 × ZMod 2) ⊗[R] AddMonoidAlgebra R (ZMod 2 × ZMod 2)) =
    rMatrixKleinElem R := rfl

/-- Inverse of `rMatrixKleinUnit R` equals itself. -/
@[simp, grind =] theorem inv_rMatrixKleinUnit : (rMatrixKleinUnit R)⁻¹ = rMatrixKleinUnit R := rfl

/-- Quasitriangularity of $\mathcal{R}_{\mathrm{Kl}}$ on $R[(\mathbb{Z}/2\mathbb{Z})^2]$. -/
instance isQuasitriangular_rMatrixKleinUnit :
    Bialgebra.IsQuasitriangular R (rMatrixKleinUnit R) where
  comulOp_mul x := by rw [Coalgebra.comulOp_apply, Coalgebra.comm_comul R x, mul_comm]
  comul_rTensor := by
    let H := AddMonoidAlgebra R (ZMod 2 × ZMod 2); rw [val_rMatrixKleinUnit, rMatrixKleinElem_def,
      map_smul, map_smul, map_smul, map_smul, smul_mul_smul_comm]
    simp only [map_sub, map_add, LinearMap.rTensor_tmul, Bialgebra.comul_one, comul_kleinGenA,
      Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_tmul, Bialgebra.leg13_tmul,
      Bialgebra.leg23_tmul, sub_mul, add_mul, mul_sub, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one, kleinGenB_mul_self]
    rw [← invOf_smul_smul (2 : R) ((1 : H) ⊗ₜ[R] (1 ⊗ₜ[R] 1) +
      kleinGenA R ⊗ₜ (kleinGenA R ⊗ₜ 1) + 1 ⊗ₜ (1 ⊗ₜ kleinGenB R) -
      kleinGenA R ⊗ₜ (kleinGenA R ⊗ₜ kleinGenB R)), ← mul_smul]; congr 1; rw [two_smul]; abel
  comul_lTensor := by
    let H := AddMonoidAlgebra R (ZMod 2 × ZMod 2)
    rw [val_rMatrixKleinUnit, rMatrixKleinElem_def, map_smul, map_smul, map_smul,
      smul_mul_smul_comm]; simp only [map_sub, map_add, LinearMap.lTensor_tmul, Bialgebra.comul_one,
      comul_kleinGenB, Algebra.TensorProduct.one_def, Bialgebra.leg13_tmul, Bialgebra.leg12_tmul,
      sub_mul, add_mul, mul_sub, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      kleinGenA_mul_self]
    rw [← invOf_smul_smul (2 : R) ((1 : H) ⊗ₜ[R] (1 ⊗ₜ[R] 1) + kleinGenA R ⊗ₜ (1 ⊗ₜ 1) +
      1 ⊗ₜ (kleinGenB R ⊗ₜ kleinGenB R) - kleinGenA R ⊗ₜ (kleinGenB R ⊗ₜ kleinGenB R)),
      ← mul_smul]; congr 1; rw [two_smul]; abel

/-- Over nontrivial $R$ with $2 \in R^\times$, `monodromyUnit R (rMatrixKleinUnit R) ≠ 1`. -/
theorem monodromyUnit_rMatrixKleinUnit_ne_one [Nontrivial R] :
    Bialgebra.monodromyUnit R (rMatrixKleinUnit R) ≠ 1 := fun h ↦ by
  let H := AddMonoidAlgebra R (ZMod 2 × ZMod 2); let φ :=
    (_root_.TensorProduct.lid R R).toLinearMap ∘ₗ
      _root_.TensorProduct.map (coeffHom (R := R) (1, 0)) (coeffHom (R := R) (1, 0))
  obtain ⟨h10_1, h10_a, h10_b, h10_ab⟩ := coeffHom_eval (R := R) (1, 0)
  have hφ := congrArg (fun u : (H ⊗[R] H)ˣ ↦ φ (u : _)) h
  simp only [Bialgebra.val_monodromyUnit, val_rMatrixKleinUnit, rMatrixKleinElem_def, Units.val_one,
    Algebra.TensorProduct.one_def, map_smul, smul_mul_smul_comm, map_sub, map_add,
    Algebra.TensorProduct.comm_tmul, sub_mul, add_mul, mul_sub, mul_add,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, mul_comm (kleinGenB R) (kleinGenA R), φ,
    LinearMap.comp_apply, LinearEquiv.coe_coe, _root_.TensorProduct.map_tmul,
    _root_.TensorProduct.lid_tmul, h10_1, h10_a, h10_b, h10_ab,
    show ((0 : ZMod 2), (0 : ZMod 2)) = (1, 0) ↔ False by decide,
    show ((0 : ZMod 2), (1 : ZMod 2)) = (1, 0) ↔ False by decide,
    show ((1 : ZMod 2), (1 : ZMod 2)) = (1, 0) ↔ False by decide,
    ite_true, ite_false, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add, sub_zero] at hφ
  let _ := invertibleMul (⅟(2 : R)) (⅟(2 : R))
  exact Invertible.ne_zero (⅟(2 : R) * ⅟(2 : R)) hφ

/-- Over nontrivial $R$ with $2 \in R^\times$, $\mathcal{R}_{\mathrm{Kl}}$ is not triangular. -/
theorem not_isTriangular_rMatrixKleinUnit [Nontrivial R] :
    ¬ Bialgebra.IsTriangular R (rMatrixKleinUnit R) := fun h ↦ monodromyUnit_rMatrixKleinUnit_ne_one
  (@Bialgebra.monodromyUnit_eq_one_of_isTriangular _ _ _ _ _ (rMatrixKleinUnit R) h)

/-- Formula $u_{\mathrm{Kl}} = 2^{-1}(1 + a + b - a b)$ for the Klein-four Drinfeld element. -/
theorem drinfeldElem_rMatrixKleinUnit : drinfeldElem R (rMatrixKleinUnit R) =
    ⅟(2 : R) • (1 + kleinGenA R + kleinGenB R - kleinGenA R * kleinGenB R) := by
  rw [drinfeldElem_def, val_rMatrixKleinUnit, rMatrixKleinElem_def]
  simp only [map_smul, map_sub, map_add, Algebra.TensorProduct.comm_tmul, LinearMap.rTensor_tmul,
    LinearMap.mul'_apply, antipode_one, antipode_kleinGenB, one_mul, mul_one,
    mul_comm (kleinGenB R) (kleinGenA R)]

/-- Over any nontrivial commutative ring $R$ with $2 \in R^\times$, $u_{\mathrm{Kl}} \neq 1$. -/
theorem drinfeldElem_rMatrixKleinUnit_ne_one [Nontrivial R] :
    drinfeldElem R (rMatrixKleinUnit R) ≠ 1 := fun h ↦ by
  obtain ⟨h11_1, h11_a, h11_b, h11_ab⟩ := coeffHom_eval (R := R) (1, 1)
  have hc := congrArg (coeffHom (R := R) (1, 1)) h; rw [drinfeldElem_rMatrixKleinUnit] at hc
  simp only [map_smul, map_sub, map_add, h11_1, h11_a, h11_b, h11_ab,
    show ((0 : ZMod 2), (0 : ZMod 2)) = (1, 1) ↔ False by decide,
    show ((1 : ZMod 2), (0 : ZMod 2)) = (1, 1) ↔ False by decide,
    show ((0 : ZMod 2), (1 : ZMod 2)) = (1, 1) ↔ False by decide,
    ite_true, ite_false, smul_eq_mul, add_zero, zero_sub, mul_neg, mul_one, neg_eq_zero] at hc
  exact Invertible.ne_zero (⅟(2 : R)) hc

/-- Involutivity $u_{\mathrm{Kl}}^2 = 1$ of the Drinfeld element of $\mathcal{R}_{\mathrm{Kl}}$. -/
@[simp, grind =] theorem drinfeldElem_rMatrixKleinUnit_sq :
    drinfeldElem R (rMatrixKleinUnit R) ^ 2 = 1 := by
  let H := AddMonoidAlgebra R (ZMod 2 × ZMod 2)
  have hu : drinfeldElem R (rMatrixKleinUnit R) =
      Algebra.TensorProduct.lmul' R (Algebra.TensorProduct.comm R H H (rMatrixKleinElem R)) := by
    rw [drinfeldElem_rMatrixKleinUnit, rMatrixKleinElem_def]; simp [map_sub, mul_comm (kleinGenB R)]
  rw [sq, hu, ← map_mul, ← map_mul, rMatrixKleinElem_mul_self, map_one, map_one]

variable (R) in
/-- Ribbon unit $v_{\mathrm{Kl}} = a \cdot u_{\mathrm{Kl}}$ on $R[(\mathbb{Z}/2\mathbb{Z})^2]$. -/
@[expose] noncomputable def ribbonKleinUnit : (AddMonoidAlgebra R (ZMod 2 × ZMod 2))ˣ :=
  kleinGenAUnit R * drinfeldUnit R (rMatrixKleinUnit R)

/-- Definitional unfolding of `PaperLib.HopfAlgebra.Quasitriangular.ribbonKleinUnit`. -/
theorem ribbonKleinUnit_def : ribbonKleinUnit R =
    kleinGenAUnit R * drinfeldUnit R (rMatrixKleinUnit R) := rfl

/-- Underlying group-algebra element of `ribbonKleinUnit R`. -/
@[simp, grind =] theorem val_ribbonKleinUnit :
    (ribbonKleinUnit R : AddMonoidAlgebra R (ZMod 2 × ZMod 2)) =
      kleinGenA R * drinfeldElem R (rMatrixKleinUnit R) := rfl

private lemma antipode_drinfeldElem_rMatrixKleinUnit :
    antipode R (drinfeldElem R (rMatrixKleinUnit R)) = drinfeldElem R (rMatrixKleinUnit R) := by
  rw [drinfeldElem_rMatrixKleinUnit]; simp only [map_smul, map_sub, map_add, antipode_one,
    antipode_kleinGenA, antipode_kleinGenB, antipode_mul_antidistrib, mul_comm (kleinGenB R)]

/-- Ribbon element instance for $v_{\mathrm{Kl}} = a \cdot u_{\mathrm{Kl}}$. -/
instance isRibbonElem_ribbonKleinUnit :
    IsRibbonElem R (rMatrixKleinUnit R) (ribbonKleinUnit R) where
  mul_comm x := mul_comm _ x
  sq_eq := by rw [val_ribbonKleinUnit, mul_pow, sq (kleinGenA R), kleinGenA_mul_self, one_mul,
    antipode_drinfeldElem_rMatrixKleinUnit, sq]
  comul_val := by rw [val_ribbonKleinUnit, Bialgebra.comul_mul, comul_kleinGenA, comul_drinfeldElem,
    mul_left_comm (kleinGenA R ⊗ₜ[R] kleinGenA R), Algebra.TensorProduct.tmul_mul_tmul]
  antipode_val := by rw [val_ribbonKleinUnit, antipode_mul_antidistrib,
    antipode_drinfeldElem_rMatrixKleinUnit, antipode_kleinGenA, mul_comm]
  counit_val := by rw [val_ribbonKleinUnit, Bialgebra.counit_mul, counit_kleinGenA,
    counit_drinfeldElem, mul_one]

/-- The charmed group-like pivot of $v_{\mathrm{Kl}} = a \cdot u_{\mathrm{Kl}}$ is $g = a$. -/
@[simp, grind =] theorem ribbonPivotUnit_ribbonKleinUnit :
    ribbonPivotUnit R (rMatrixKleinUnit R) (ribbonKleinUnit R) = kleinGenAUnit R := by
  ext; rw [val_ribbonPivotUnit, ribbonKleinUnit_def, mul_inv_rev, Units.val_mul, inv_kleinGenAUnit,
    val_kleinGenAUnit, val_inv_drinfeldUnit, ← mul_assoc, drinfeldElem_mul_drinfeldInvElem, one_mul]

/-- Over nontrivial $R$ with $2 \in R^\times$, $1$ is not a ribbon element. -/
theorem not_isRibbonElem_one_rMatrixKleinUnit [Nontrivial R] :
    ¬ IsRibbonElem R (rMatrixKleinUnit R) 1 := fun h ↦ by
  have hc := h.comul_val; rw [Units.val_one, Bialgebra.comul_one, ← Algebra.TensorProduct.one_def,
    mul_one] at hc; exact monodromyUnit_rMatrixKleinUnit_ne_one (inv_eq_one.mp (Units.ext hc.symm))
end InvertibleTwo
/-- Unconditional witness over $\mathbb{Q}$: $v_{\mathrm{Kl}}$ is a non-triangular ribbon element
with charmed pivot $a \neq 1$. -/
theorem isRibbonElem_ribbonKleinUnit_rat :
    let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
    IsRibbonElem ℚ (rMatrixKleinUnit ℚ) (ribbonKleinUnit ℚ) ∧
      ¬ Bialgebra.IsTriangular ℚ (rMatrixKleinUnit ℚ) ∧
      ribbonPivotUnit ℚ (rMatrixKleinUnit ℚ) (ribbonKleinUnit ℚ) = kleinGenAUnit ℚ ∧
      kleinGenAUnit ℚ ≠ 1 :=
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  ⟨isRibbonElem_ribbonKleinUnit, not_isTriangular_rMatrixKleinUnit,
    ribbonPivotUnit_ribbonKleinUnit, kleinGenAUnit_ne_one⟩

/-- Unconditional negative witness over $\mathbb{Q}$: $1$ is not a ribbon element. -/
theorem not_isRibbonElem_one_rMatrixKleinUnit_rat :
    let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
    ¬ IsRibbonElem ℚ (rMatrixKleinUnit ℚ) 1 :=
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  not_isRibbonElem_one_rMatrixKleinUnit
end KleinFour
end PaperLib.HopfAlgebra.Quasitriangular
namespace PaperLib.FiniteHopfModuleCat
open TauCeti TauCeti.BialgebraModule PaperLib.BialgebraModule TauCeti.FiniteHopfModuleCat
universe u v
variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]
/-- Contragredient rigid structure on `FiniteHopfModuleCat k H` induced by $\mathcal{R}$. -/
@[instance_reducible] noncomputable def rigidCategoryOfQuasitriangular (R : (H ⊗[k] H)ˣ)
    [Bialgebra.IsQuasitriangular k R] : RigidCategory (FiniteHopfModuleCat k H) :=
  rigidCategory (HopfAlgebra.Quasitriangular.antipode_bijective_of_quasitriangular R)

/-- Evaluating `drinfeldIso M` against $\varphi \in M^*$ acts on $m$ by $u_{\mathcal{R}}$. -/
theorem dualEquiv_drinfeldIso_hom_apply_of_quasitriangular (R : (H ⊗[k] H)ˣ)
    [Bialgebra.IsQuasitriangular k R] (M : FiniteHopfModuleCat k H) (m : M)
    (φ : (Mᘁ : FiniteHopfModuleCat k H)) :
    let _ := braidedCategoryOfQuasitriangular R
    dualEquiv k H (Mᘁ : FiniteHopfModuleCat k H) ((TauCeti.drinfeldIso M).hom.hom.hom m) φ =
      dualEquiv k H M φ (HopfAlgebra.Quasitriangular.drinfeldElem k R • m) := by
  let _ := braidedCategoryOfQuasitriangular R; have h := LinearMap.congr_fun
    (congrArg (fun u ↦ u.hom.hom) (TauCeti.drinfeldIso_hom_comp_evaluation M)) (tmul k H m φ)
  simp only [hom_hom_comp, LinearMap.comp_apply, braiding_hom_hom_of_quasitriangular,
    LinearEquiv.coe_coe] at h; rw [whiskerRight_tmul, evaluation_tmul,
    ← (tensorEquiv k H (Mᘁ : FiniteHopfModuleCat k H) M).symm_apply_apply
      (quasitriangularBraiding R M (Mᘁ : FiniteHopfModuleCat k H) (tmul k H m φ)),
    tensorEquiv_quasitriangularBraiding, tensorEquiv_tmul] at h
  have hcalc : ∀ t : H ⊗[k] H,
      (ε_ M Mᘁ).hom.hom ((tensorEquiv k H (Mᘁ : FiniteHopfModuleCat k H) M).symm
        (_root_.TensorProduct.comm k M (Mᘁ : FiniteHopfModuleCat k H)
          (tensorPairAction k M (Mᘁ : FiniteHopfModuleCat k H) t (m ⊗ₜ[k] φ)))) =
        (trivialEquiv k H).symm (dualEquiv k H M φ (LinearMap.mul' k H
          ((HopfAlgebra.antipode k).rTensor H (Algebra.TensorProduct.comm k H H t)) • m)) :=
    fun t ↦ by induction t using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [tensorPairAction_tmul, _root_.TensorProduct.comm_tmul, tensorEquiv_symm_tmul,
          evaluation_tmul, Algebra.TensorProduct.comm_tmul, LinearMap.rTensor_tmul,
          LinearMap.mul'_apply, mul_smul]
        exact congrArg _ (dualEquiv_smul_apply k H M b φ (a • m))
      | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, add_smul, hx, hy]
  rw [hcalc] at h; exact (trivialEquiv k H).symm.injective h
section RibbonTwist
variable (R : (H ⊗[k] H)ˣ) [Bialgebra.IsQuasitriangular k R] (v : Hˣ)
/-- Ribbon twist $\theta_M : M \cong M$ in `FiniteHopfModuleCat k H` acting by $v^{-1}$. -/
noncomputable def ribbonTwistIso [HopfAlgebra.Quasitriangular.IsRibbonElem k R v]
    (M : FiniteHopfModuleCat k H) : M ≅ M := LinearEquiv.toFiniteHopfModuleCatIso
  { toFun := fun m ↦ (↑v⁻¹ : H) • m, invFun := fun m ↦ (v : H) • m, map_add' := smul_add (↑v⁻¹ : H)
    map_smul' := fun h m ↦ by
      simp only [RingHom.id_apply, smul_smul,
        HopfAlgebra.Quasitriangular.inv_mul_comm_of_isRibbonElem R v h]
    left_inv := fun m ↦ by dsimp only; rw [smul_smul, Units.mul_inv, one_smul]
    right_inv := fun m ↦ by dsimp only; rw [smul_smul, Units.inv_mul, one_smul] }

/-- Forward action of `ribbonTwistIso R v M` scales by $v^{-1}$. -/
@[simp, grind =] theorem ribbonTwistIso_hom_apply [HopfAlgebra.Quasitriangular.IsRibbonElem k R v]
    (M : FiniteHopfModuleCat k H) (m : M) : (ribbonTwistIso R v M).hom.hom.hom m = (↑v⁻¹ : H) • m :=
  by rw [ribbonTwistIso, LinearEquiv.toFiniteHopfModuleCatIso_hom_hom]; rfl

/-- Inverse action of `ribbonTwistIso R v M` scales by $v$. -/
@[simp, grind =] theorem ribbonTwistIso_inv_apply [HopfAlgebra.Quasitriangular.IsRibbonElem k R v]
    (M : FiniteHopfModuleCat k H) (m : M) : (ribbonTwistIso R v M).inv.hom.hom m = (v : H) • m :=
  by rw [ribbonTwistIso, LinearEquiv.toFiniteHopfModuleCatIso_inv_hom]; rfl

/-- Natural automorphism $\theta : \mathrm{Id} \cong \mathrm{Id}$ on `FiniteHopfModuleCat k H`. -/
@[expose] noncomputable def ribbonTwistNatIso [HopfAlgebra.Quasitriangular.IsRibbonElem k R v] :
    𝟭 (FiniteHopfModuleCat k H) ≅ 𝟭 (FiniteHopfModuleCat k H) :=
  NatIso.ofComponents (ribbonTwistIso R v) fun f ↦ hom_ext <| LinearMap.ext fun m ↦ by
    simp [f.hom.hom.map_smul]

/-- Forward component of `ribbonTwistNatIso R v` at `M`. -/
@[simp, grind =]
theorem ribbonTwistNatIso_hom_app [HopfAlgebra.Quasitriangular.IsRibbonElem k R v]
    (M : FiniteHopfModuleCat k H) : (ribbonTwistNatIso R v).hom.app M =
      (ribbonTwistIso R v M).hom := rfl

/-- Inverse component of `ribbonTwistNatIso R v` at `M`. -/
@[simp, grind =]
theorem ribbonTwistNatIso_inv_app [HopfAlgebra.Quasitriangular.IsRibbonElem k R v]
    (M : FiniteHopfModuleCat k H) : (ribbonTwistNatIso R v).inv.app M =
      (ribbonTwistIso R v M).inv := rfl
section RibbonCategory
variable [HopfAlgebra.Quasitriangular.IsRibbonElem k R v]
/-- Balanced monoidal structure on `FiniteHopfModuleCat k H` induced by a ribbon element $v$. -/
@[instance_reducible] noncomputable def balancedCategoryOfRibbon :
    let _ := braidedCategoryOfQuasitriangular R
    TauCeti.BalancedCategory (FiniteHopfModuleCat k H) :=
  let _ := braidedCategoryOfQuasitriangular R
  { twist := ribbonTwistNatIso R v, twist_tensor := fun X Y ↦ hom_ext <| Tensor.ext fun x y ↦ by
      apply (tensorEquiv k H X Y).injective
      simp only [Functor.id_obj, ribbonTwistNatIso_hom_app, hom_hom_comp, LinearMap.comp_apply,
        braiding_hom_hom_of_quasitriangular, LinearEquiv.coe_coe]
      rw [ribbonTwistIso_hom_apply, tensorHom_tmul, ribbonTwistIso_hom_apply,
        ribbonTwistIso_hom_apply, quasitriangularBraiding_quasitriangularBraiding_apply,
        LinearEquiv.apply_symm_apply, tensorEquiv_smul, tensorAction_apply,
        HopfAlgebra.Quasitriangular.comul_inv_of_isRibbonElem R v, map_mul, mul_apply_eq_comp,
        tensorEquiv_tmul, tensorEquiv_tmul, tensorPairAction_tmul] }

/-- Componentwise identity $\theta_M \circ \psi^{\mathrm{Dr}}_M = j_{u_{\mathcal{R}} v^{-1}, M}$. -/
theorem ribbonTwist_comp_drinfeldIso_eq_unitEvalIso (M : FiniteHopfModuleCat k H) :
    let _ := braidedCategoryOfQuasitriangular R
    (ribbonTwistIso R v M).hom ≫ (TauCeti.drinfeldIso M).hom =
      (unitEvalIso (HopfAlgebra.Quasitriangular.ribbonPivotUnit k R v)
        (HopfAlgebra.Quasitriangular.antipode_antipode_eq_ribbonPivotUnit_conj R v) M).hom := by
  let _ := braidedCategoryOfQuasitriangular R; refine hom_ext <| LinearMap.ext fun m ↦
    (dualEquiv k H (Mᘁ : FiniteHopfModuleCat k H)).injective <| LinearMap.ext fun φ ↦ ?_
  rw [hom_hom_comp, LinearMap.comp_apply, ribbonTwistIso_hom_apply,
    dualEquiv_drinfeldIso_hom_apply_of_quasitriangular, dualEquiv_unitEvalIso_hom_apply,
    HopfAlgebra.Quasitriangular.val_ribbonPivotUnit, mul_smul]

/-- Pivotal structure on `FiniteHopfModuleCat k H` induced by $g = u_{\mathcal{R}} v^{-1}$. -/
@[instance_reducible] noncomputable def pivotalCategoryOfRibbon :
    let _ := rigidCategoryOfQuasitriangular R
    TauCeti.PivotalCategory (FiniteHopfModuleCat k H) :=
  pivotalCategory (g := HopfAlgebra.Quasitriangular.ribbonPivotUnit k R v)
    (HopfAlgebra.Quasitriangular.antipode_antipode_eq_ribbonPivotUnit_conj R v)
    (HopfAlgebra.Quasitriangular.isGroupLikeElem_ribbonPivotUnit R v)

/-- `TauCeti.pivotalOfBalanced` coincides with `pivotalCategoryOfRibbon R v`. -/
theorem pivotalOfBalanced_eq_pivotalCategoryOfRibbon :
    let _ := braidedCategoryOfQuasitriangular R; let _ := rigidCategoryOfQuasitriangular R
    let _ := balancedCategoryOfRibbon R v
    TauCeti.pivotalOfBalanced (FiniteHopfModuleCat k H) = pivotalCategoryOfRibbon R v := by
  let _ := braidedCategoryOfQuasitriangular R; let _ := rigidCategoryOfQuasitriangular R
  let _ := balancedCategoryOfRibbon R v
  refine TauCeti.PivotalCategory.ext (Iso.ext (NatTrans.ext (funext fun M ↦ ?_)))
  exact (@TauCeti.pivotalIso_hom_app _ _ _ _
    (TauCeti.pivotalOfBalanced (FiniteHopfModuleCat k H)) M).trans <|
    (TauCeti.pivotalOfBalanced_pivotalIsoApp_hom M).trans <|
    (ribbonTwist_comp_drinfeldIso_eq_unitEvalIso R v M).trans <|
    (congrArg Iso.hom (pivotalIsoApp_pivotalCategory
      (HopfAlgebra.Quasitriangular.antipode_antipode_eq_ribbonPivotUnit_conj R v)
      (HopfAlgebra.Quasitriangular.isGroupLikeElem_ribbonPivotUnit R v) M).symm).trans
    (@TauCeti.pivotalIso_hom_app _ _ _ _ (pivotalCategoryOfRibbon R v) M).symm

/-- Over a field $k$, a ribbon Hopf algebra makes `FiniteHopfModuleCat k H` a ribbon category. -/
theorem ribbonCategoryOfRibbon :
    let _ := braidedCategoryOfQuasitriangular R; let _ := rigidCategoryOfQuasitriangular R
    let _ := balancedCategoryOfRibbon R v
    TauCeti.RibbonCategory (FiniteHopfModuleCat k H) := by
  let _ := braidedCategoryOfQuasitriangular R; let _ := rigidCategoryOfQuasitriangular R
  let _ := balancedCategoryOfRibbon R v; refine ⟨fun X ↦ ?_⟩
  change (ribbonTwistIso R v (Xᘁ : FiniteHopfModuleCat k H)).hom = (ribbonTwistIso R v X).homᘁ
  refine hom_ext <| LinearMap.ext fun (φ : (Xᘁ : FiniteHopfModuleCat k H)) ↦
    (dualEquiv k H X).injective <| LinearMap.ext fun m ↦ ?_
  refine (congrArg (fun ψ ↦ dualEquiv k H X ψ m)
    (ribbonTwistIso_hom_apply R v (Xᘁ : FiniteHopfModuleCat k H) φ)).trans
    ((dualEquiv_smul_apply k H X (↑v⁻¹ : H) φ m).trans ?_)
  rw [HopfAlgebra.Quasitriangular.antipode_inv_of_isRibbonElem R v,
    ← ribbonTwistIso_hom_apply R v X m, ← dualEquiv_rightAdjointMate_apply]

/-- Over a field $k$, `FiniteHopfModuleCat k H` over a ribbon Hopf algebra is spherical. -/
theorem sphericalCategoryOfRibbon :
    let _ := rigidCategoryOfQuasitriangular R; let _ := pivotalCategoryOfRibbon R v
    TauCeti.SphericalCategory (FiniteHopfModuleCat k H) := by
  let _ := braidedCategoryOfQuasitriangular R; let _ := rigidCategoryOfQuasitriangular R
  let _ := balancedCategoryOfRibbon R v; have _ := ribbonCategoryOfRibbon R v
  have hsph : @TauCeti.SphericalCategory (FiniteHopfModuleCat k H) _ _ _
      (TauCeti.pivotalOfBalanced _) := TauCeti.sphericalCategory_pivotalOfBalanced
  rwa [pivotalOfBalanced_eq_pivotalCategoryOfRibbon R v] at hsph

/-- Quantum trace identity $\mathrm{tr}_M(g^{-1} \circ f) = \mathrm{tr}_M(g \circ f)$. -/
theorem trace_ribbonPivotUnit_inv_eq (M : FiniteHopfModuleCat k H) (f : M ⟶ M) :
    LinearMap.trace k M
        (Algebra.lsmul k k M (↑(HopfAlgebra.Quasitriangular.ribbonPivotUnit k R v)⁻¹ : H) ∘ₗ
          f.hom.hom.restrictScalars k) =
      LinearMap.trace k M
        (Algebra.lsmul k k M (HopfAlgebra.Quasitriangular.ribbonPivotUnit k R v : H) ∘ₗ
          f.hom.hom.restrictScalars k) :=
  (sphericalCategory_iff (HopfAlgebra.Quasitriangular.antipode_antipode_eq_ribbonPivotUnit_conj R v)
    (HopfAlgebra.Quasitriangular.isGroupLikeElem_ribbonPivotUnit R v)).mp
      (sphericalCategoryOfRibbon R v) M f
end RibbonCategory
end RibbonTwist
end PaperLib.FiniteHopfModuleCat
