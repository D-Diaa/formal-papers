module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.BundleExactness
public import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Localization
public import TauCeti.LinearAlgebra.ExteriorPower.Prod

/-!
# Exterior Power Short Exact Sequence and Koszul Euler Vanishing

This module establishes the sheaf-level wedge product and affine-section identification for
exterior powers of quasi-coherent sheaves, proves the short exact sequence
`0 → ⋀^{k+1} A → ⋀^{k+1} B → ⋀^k A ⊗ L → 0` associated to a short exact sequence
`0 → A → B → L → 0` of finite locally free sheaves with `L` of rank one, and deduces the
Koszul Euler characteristic vanishing `∑_{j=0}^N (-1)^j χ(X, ⋀^j G ⊗ T) = 0` whenever a
vector bundle `G` of rank `≤ N` admits an epimorphism `G ↠ 𝒪_X`.

## Main declarations

* `AlgebraicGeometry.exteriorPowerWedge`, `AlgebraicGeometry.exteriorPowerSectionsIso`: sheaf-level
  wedge product and affine-section identification for exterior powers.
* `AlgebraicGeometry.shortExact_exteriorPower_of_invertible_quot`: the exterior-power short exact
  sequence for a rank-one quotient.
* `AlgebraicGeometry.eulerChar_exteriorPower_altSum_eq_zero_of_epi_unit`: Koszul Euler
  characteristic vanishing for bundles admitting an epimorphism onto `𝒪_X`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TopologicalSpace AlgebraicGeometry Opposite
open TensorProduct Scheme.Modules TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry

universe u

section ExteriorProdAlgebra

/-- For a commutative ring `R`, the `q`-th exterior power of `R` vanishes whenever `2 ≤ q`. -/
private lemma subsingleton_exteriorPower_self {R : Type*} [CommRing R] {q : ℕ} (hq : 2 ≤ q) :
    Subsingleton (⋀[R]^q R) := by
  let b : Module.Basis Unit R R := Module.Basis.singleton Unit R
  have hempty : IsEmpty (Set.powersetCard (α := Unit) q) := by
    refine ⟨fun s ↦ ?_⟩
    have hcard : s.1.card ≤ Fintype.card Unit := Finset.card_le_univ s.1
    have hs : s.1.card = q := s.2
    have hu : Fintype.card Unit = 1 := Fintype.card_unique
    omega
  refine ⟨fun x y ↦ ?_⟩
  apply (b.exteriorPower q).repr.injective
  ext s
  exact (hempty.false s).elim

private lemma coe_wedgeTensor_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (n : ℕ) (t : ⋀[R]^n M ⊗[R] ⋀[R]^0 R) :
    (TauCeti.exteriorPower.wedgeTensor R M R n 0 n (by omega) t : ExteriorAlgebra R (M × R)) =
      ExteriorAlgebra.map (LinearMap.inl R M R)
        (TensorProduct.rid R (⋀[R]^n M)
          (TensorProduct.map LinearMap.id (_root_.exteriorPower.zeroEquiv R R).toLinearMap t) :
          ExteriorAlgebra R M) := by
  induction t using TensorProduct.inductionOn with
  | add u v hu hv => simp [hu, hv]
  | tmul u v =>
    have hv1 : ((_root_.exteriorPower.ιMulti R 0 (![] : Fin 0 → R) : ⋀[R]^0 R) :
        ExteriorAlgebra R R) = 1 := by
      rw [_root_.exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
      simp
    have hv : v = (_root_.exteriorPower.zeroEquiv R R v) •
        (_root_.exteriorPower.ιMulti R 0 (![] : Fin 0 → R)) := by
      apply (_root_.exteriorPower.zeroEquiv R R).injective
      rw [_root_.map_smul, _root_.exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]
    conv_lhs => rw [hv]
    simp only [TensorProduct.tmul_smul, _root_.map_smul, SetLike.val_smul,
      TauCeti.exteriorPower.coe_wedgeTensor_tmul, hv1, map_one, mul_one,
      TensorProduct.map_tmul, LinearMap.id_coe, id_eq, LinearEquiv.coe_coe,
      TensorProduct.rid_tmul]

private lemma coe_wedgeTensor_one {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (k : ℕ) (t : ⋀[R]^k M ⊗[R] ⋀[R]^1 R) :
    (TauCeti.exteriorPower.wedgeTensor R M R k 1 (k + 1) rfl t : ExteriorAlgebra R (M × R)) =
      (_root_.exteriorPower.map k (LinearMap.inl R M R)
        (TensorProduct.rid R (⋀[R]^k M)
          (TensorProduct.map LinearMap.id (_root_.exteriorPower.oneEquiv R R).toLinearMap t)) :
        ExteriorAlgebra R (M × R)) *
        ExteriorAlgebra.map (LinearMap.inr R M R)
          ((_root_.exteriorPower.oneEquiv R R).symm 1 : ExteriorAlgebra R R) := by
  induction t using TensorProduct.inductionOn with
  | add u v hu hv => simp [add_mul, hu, hv]
  | tmul u v =>
    have hv : v = (_root_.exteriorPower.oneEquiv R R v) •
        ((_root_.exteriorPower.oneEquiv R R).symm 1) := by
      apply (_root_.exteriorPower.oneEquiv R R).injective
      simp
    conv_lhs => rw [hv]
    simp only [TensorProduct.tmul_smul, _root_.map_smul, SetLike.val_smul,
      TauCeti.exteriorPower.coe_wedgeTensor_tmul, TensorProduct.map_tmul, LinearMap.id_coe,
      id_eq, LinearEquiv.coe_coe, TensorProduct.rid_tmul, _root_.exteriorPower.coe_map,
      smul_mul_assoc]

private lemma coe_wedgeTensor_map_proj_eq {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {i j j' n : ℕ} (hj : j = j') (h : i + j = n)
    (y : ExteriorAlgebra R M ⊗[R] ExteriorAlgebra R R) :
    (TauCeti.exteriorPower.wedgeTensor R M R i j n h
        (TensorProduct.map (TauCeti.exteriorPower.proj R M i)
          (TauCeti.exteriorPower.proj R R j) y) : ExteriorAlgebra R (M × R)) =
      (TauCeti.exteriorPower.wedgeTensor R M R i j' n (hj ▸ h)
        (TensorProduct.map (TauCeti.exteriorPower.proj R M i)
          (TauCeti.exteriorPower.proj R R j') y) : ExteriorAlgebra R (M × R)) := by
  subst hj
  rfl

/-- In the exterior algebra of `M × R`, any element of degree `k + 1` decomposes as the image of an
element of `⋀^{k+1} M` plus the wedge of an element of `⋀^k M` with `ι(0, 1)`. -/
private lemma exteriorPower_prod_self_decomp {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (k : ℕ) (z : ⋀[R]^(k + 1) (M × R)) :
    ∃ (a : ⋀[R]^(k + 1) M) (b : ⋀[R]^k M),
      z = _root_.exteriorPower.map (k + 1) (LinearMap.inl R M R) a +
        _root_.exteriorPower.wedge R (M × R) k 1
          (_root_.exteriorPower.map k (LinearMap.inl R M R) b)
          (_root_.exteriorPower.map 1 (LinearMap.inr R M R)
            ((_root_.exteriorPower.oneEquiv R R).symm 1)) := by
  let y : ExteriorAlgebra R M ⊗[R] ExteriorAlgebra R R :=
    (GradedTensorProduct.of R (fun i ↦ ⋀[R]^i M) (fun j ↦ ⋀[R]^j R)).symm
      (ExteriorAlgebra.prodEquivTensor R M R z.1)
  have hsum := TauCeti.exteriorPower.sum_coe_wedgeTensor_map_proj (R := R) (M := M) (N := R)
    (k + 1) y
  have hy : (ExteriorAlgebra.prodEquivTensor R M R).symm
      (GradedTensorProduct.of R (fun i ↦ ⋀[R]^i M) (fun j ↦ ⋀[R]^j R) y) = z.1 := by
    dsimp [y]
    rw [AlgEquiv.symm_apply_apply]
  rw [hy, TauCeti.exteriorPower.coe_proj_of_mem z.2, ite_eq_left rfl] at hsum
  have hzero : ∀ i : Fin (k + 2), i.1 < k →
      (TauCeti.exteriorPower.wedgeTensor R M R i.1 (k + 1 - i.1) (k + 1) (by omega)
        (TensorProduct.map (TauCeti.exteriorPower.proj R M i.1)
          (TauCeti.exteriorPower.proj R R (k + 1 - i.1)) y) : ExteriorAlgebra R (M × R)) = 0 := by
    intro i hi
    have : Subsingleton (⋀[R]^(k + 1 - i.1) R) :=
      subsingleton_exteriorPower_self (by omega)
    have hp : TauCeti.exteriorPower.proj R R (k + 1 - i.1) = 0 := Subsingleton.elim _ _
    simp [hp]
  have hpair : ∑ i : Fin (k + 2),
      (TauCeti.exteriorPower.wedgeTensor R M R i.1 (k + 1 - i.1) (k + 1) (by omega)
        (TensorProduct.map (TauCeti.exteriorPower.proj R M i.1)
          (TauCeti.exteriorPower.proj R R (k + 1 - i.1)) y) : ExteriorAlgebra R (M × R)) =
      (TauCeti.exteriorPower.wedgeTensor R M R k 1 (k + 1) rfl
        (TensorProduct.map (TauCeti.exteriorPower.proj R M k)
          (TauCeti.exteriorPower.proj R R 1) y) : ExteriorAlgebra R (M × R)) +
      (TauCeti.exteriorPower.wedgeTensor R M R (k + 1) 0 (k + 1) rfl
        (TensorProduct.map (TauCeti.exteriorPower.proj R M (k + 1))
          (TauCeti.exteriorPower.proj R R 0) y) : ExteriorAlgebra R (M × R)) := by
    let ik : Fin (k + 2) := ⟨k, by omega⟩
    let ik1 : Fin (k + 2) := ⟨k + 1, by omega⟩
    have hne : ik ≠ ik1 := by simp [ik, ik1]
    have hsplit := Finset.sum_eq_add (s := Finset.univ)
      (f := fun i : Fin (k + 2) ↦
        (TauCeti.exteriorPower.wedgeTensor R M R i.1 (k + 1 - i.1) (k + 1) (by omega)
          (TensorProduct.map (TauCeti.exteriorPower.proj R M i.1)
            (TauCeti.exteriorPower.proj R R (k + 1 - i.1)) y) : ExteriorAlgebra R (M × R)))
      ik ik1 hne
      (fun i _ ⟨hi1, hi2⟩ ↦ hzero i (by
        have h1 : i.1 ≠ k := fun h ↦ hi1 (Fin.ext h)
        have h2 : i.1 ≠ k + 1 := fun h ↦ hi2 (Fin.ext h)
        omega))
      (fun h ↦ (h (Finset.mem_univ ik)).elim)
      (fun h ↦ (h (Finset.mem_univ ik1)).elim)
    refine hsplit.trans ?_
    dsimp only [ik, ik1]
    congr 1
    · exact coe_wedgeTensor_map_proj_eq (by omega : k + 1 - k = 1) (by omega) y
    · exact coe_wedgeTensor_map_proj_eq (by omega : k + 1 - (k + 1) = 0) (by omega) y
  let t0 : ⋀[R]^(k + 1) M ⊗[R] ⋀[R]^0 R :=
    TensorProduct.map (TauCeti.exteriorPower.proj R M (k + 1))
      (TauCeti.exteriorPower.proj R R 0) y
  let t1 : ⋀[R]^k M ⊗[R] ⋀[R]^1 R :=
    TensorProduct.map (TauCeti.exteriorPower.proj R M k)
      (TauCeti.exteriorPower.proj R R 1) y
  let a : ⋀[R]^(k + 1) M :=
    (TensorProduct.rid R (⋀[R]^(k + 1) M))
      (TensorProduct.map LinearMap.id (_root_.exteriorPower.zeroEquiv R R).toLinearMap t0)
  let b : ⋀[R]^k M :=
    (TensorProduct.rid R (⋀[R]^k M))
      (TensorProduct.map LinearMap.id (_root_.exteriorPower.oneEquiv R R).toLinearMap t1)
  refine ⟨a, b, Subtype.ext ?_⟩
  rw [← hsum, hpair, Submodule.coe_add, add_comm]
  congr 1
  · exact (coe_wedgeTensor_zero (k + 1) t0).trans (_root_.exteriorPower.coe_map _ _).symm
  · exact (coe_wedgeTensor_one k t1).trans
      (by simp [b, _root_.exteriorPower.coe_map, DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul])

/-- The projection `⋀^{k+1} (M × R) →ₗ[R] ⋀^k M ⊗[R] R` picking out the `(k, 1)`-bidegree component
under `ExteriorAlgebra.prodEquivTensor`. -/
private def exteriorPowerProdSplitProj (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (k : ℕ) : ⋀[R]^(k + 1) (M × R) →ₗ[R] ⋀[R]^k M ⊗[R] R :=
  TensorProduct.map (TauCeti.exteriorPower.proj R M k)
      ((_root_.exteriorPower.oneEquiv R R).toLinearMap.comp (TauCeti.exteriorPower.proj R R 1)) ∘ₗ
    (GradedTensorProduct.of R (fun i ↦ ⋀[R]^i M) (fun j ↦ ⋀[R]^j R)).symm.toLinearMap ∘ₗ
    (ExteriorAlgebra.prodEquivTensor R M R).toLinearMap ∘ₗ
    (⋀[R]^(k + 1) (M × R)).subtype

private lemma exteriorPowerProdSplitProj_map_inl {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (k : ℕ) (a : ⋀[R]^(k + 1) M) :
    exteriorPowerProdSplitProj R M k (_root_.exteriorPower.map (k + 1) (LinearMap.inl R M R) a) =
      0 := by
  have hprod : ExteriorAlgebra.prodEquivTensor R M R
      (ExteriorAlgebra.map (LinearMap.inl R M R) (a : ExteriorAlgebra R M)) =
      GradedTensorProduct.of R (fun i ↦ ⋀[R]^i M) (fun j ↦ ⋀[R]^j R)
        ((a : ExteriorAlgebra R M) ⊗ₜ[R] (1 : ExteriorAlgebra R R)) := by
    apply (ExteriorAlgebra.prodEquivTensor R M R).symm.injective
    rw [AlgEquiv.symm_apply_apply, ExteriorAlgebra.prodEquivTensor_symm_tmul, map_one, mul_one]
  have h1 : (1 : ExteriorAlgebra R R) ∈ ⋀[R]^0 R := SetLike.one_mem_graded _
  have hproj1 : TauCeti.exteriorPower.proj R R 1 (1 : ExteriorAlgebra R R) = 0 := by
    apply Subtype.ext
    rw [TauCeti.exteriorPower.coe_proj_of_mem h1]
    simp
  simp [exteriorPowerProdSplitProj, _root_.exteriorPower.coe_map, hprod, hproj1]

private lemma exteriorPowerProdSplitProj_wedge_inl_inr {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (k : ℕ) (a : ⋀[R]^k M) (r : R) :
    exteriorPowerProdSplitProj R M k
      (_root_.exteriorPower.wedge R (M × R) k 1
        (_root_.exteriorPower.map k (LinearMap.inl R M R) a)
        (_root_.exteriorPower.map 1 (LinearMap.inr R M R)
          ((_root_.exteriorPower.oneEquiv R R).symm r))) = a ⊗ₜ[R] r := by
  have hprod : ExteriorAlgebra.prodEquivTensor R M R
      (ExteriorAlgebra.map (LinearMap.inl R M R) (a : ExteriorAlgebra R M) *
        ExteriorAlgebra.map (LinearMap.inr R M R)
          ((_root_.exteriorPower.oneEquiv R R).symm r : ExteriorAlgebra R R)) =
      GradedTensorProduct.of R (fun i ↦ ⋀[R]^i M) (fun j ↦ ⋀[R]^j R)
        ((a : ExteriorAlgebra R M) ⊗ₜ[R]
          ((_root_.exteriorPower.oneEquiv R R).symm r : ExteriorAlgebra R R)) := by
    apply (ExteriorAlgebra.prodEquivTensor R M R).symm.injective
    rw [AlgEquiv.symm_apply_apply, ExteriorAlgebra.prodEquivTensor_symm_tmul]
  have hpa : TauCeti.exteriorPower.proj R M k (a : ExteriorAlgebra R M) = a := by
    apply Subtype.ext
    rw [TauCeti.exteriorPower.coe_proj_of_mem a.2, ite_eq_left rfl]
  have hpr : TauCeti.exteriorPower.proj R R 1
      ((_root_.exteriorPower.oneEquiv R R).symm r : ExteriorAlgebra R R) =
      (_root_.exteriorPower.oneEquiv R R).symm r := by
    apply Subtype.ext
    rw [TauCeti.exteriorPower.coe_proj_of_mem ((_root_.exteriorPower.oneEquiv R R).symm r).2,
      ite_eq_left rfl]
  have hwedge : ((_root_.exteriorPower.wedge R (M × R) k 1
      (_root_.exteriorPower.map k (LinearMap.inl R M R) a)
      (_root_.exteriorPower.map 1 (LinearMap.inr R M R)
        ((_root_.exteriorPower.oneEquiv R R).symm r)) : ⋀[R]^(k + 1) (M × R)) :
      ExteriorAlgebra R (M × R)) =
      ExteriorAlgebra.map (LinearMap.inl R M R) (a : ExteriorAlgebra R M) *
        ExteriorAlgebra.map (LinearMap.inr R M R)
          ((_root_.exteriorPower.oneEquiv R R).symm r : ExteriorAlgebra R R) := by
    simp [_root_.exteriorPower.coe_map]
  simp only [exteriorPowerProdSplitProj, LinearMap.comp_apply, Submodule.coe_subtype,
    AlgEquiv.toLinearMap_apply, hwedge, hprod, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, TensorProduct.map_tmul, hpa, hpr, LinearEquiv.apply_symm_apply]

end ExteriorProdAlgebra

section ExteriorPowerSheaf

variable {X : Scheme.{u}}

/-- Module-level wedge product `⋀^p M ⊗ ⋀^q M ⟶ ⋀^{p + q} M` in `ModuleCat R`. -/
def moduleExteriorPowerWedge {R : Type u} [CommRing R] (M : ModuleCat.{u} R) (p q : ℕ) :
    M.exteriorPower p ⊗ M.exteriorPower q ⟶ M.exteriorPower (p + q) :=
  ModuleCat.ofHom (TensorProduct.lift (_root_.exteriorPower.wedge R M p q))

@[simp]
lemma moduleExteriorPowerWedge_tmul {R : Type u} [CommRing R] (M : ModuleCat.{u} R) (p q : ℕ)
    (a : M.exteriorPower p) (b : M.exteriorPower q) :
    moduleExteriorPowerWedge M p q (a ⊗ₜ[R] b) = _root_.exteriorPower.wedge R M p q a b := by
  change TensorProduct.lift (_root_.exteriorPower.wedge R M p q) (a ⊗ₜ[R] b) = _
  exact TensorProduct.lift.tmul a b

private lemma coe_exteriorPower_wedge {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (p q : ℕ) (a : ⋀[R]^p M) (b : ⋀[R]^q M) :
    ((_root_.exteriorPower.wedge R M p q a b : ⋀[R]^(p + q) M) : ExteriorAlgebra R M) =
      (a : ExteriorAlgebra R M) * (b : ExteriorAlgebra R M) := by
  simp [_root_.exteriorPower.wedge, DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul]

lemma moduleExteriorPowerWedge_naturality {R : Type u} [CommRing R] {M N : ModuleCat.{u} R}
    (φ : M ⟶ N) (p q : ℕ) :
    (ModuleCat.exteriorPower.map φ p ⊗ₘ ModuleCat.exteriorPower.map φ q) ≫
        moduleExteriorPowerWedge N p q =
      moduleExteriorPowerWedge M p q ≫ ModuleCat.exteriorPower.map φ (p + q) := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a b
  let a' : ⋀[R]^p M := a
  let b' : ⋀[R]^q M := b
  apply Subtype.ext
  change ((_root_.exteriorPower.wedge R N p q (_root_.exteriorPower.map p φ.hom a')
      (_root_.exteriorPower.map q φ.hom b') : ⋀[R]^(p + q) N) : ExteriorAlgebra R N) =
    (_root_.exteriorPower.map (p + q) φ.hom
      (_root_.exteriorPower.wedge R M p q a' b') : ExteriorAlgebra R N)
  rw [coe_exteriorPower_wedge, _root_.exteriorPower.coe_map,
    _root_.exteriorPower.coe_map, _root_.exteriorPower.coe_map, coe_exteriorPower_wedge,
    map_mul]

/-- Presheaf-level wedge product `⋀^p M ⊗ ⋀^q M ⟶ ⋀^{p + q} M`. -/
def presheafExteriorPowerWedge {C : Type*} [Category C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
    (M : PresheafOfModulesOfCommRing.{u} R) (p q : ℕ) :
    (PresheafOfModulesOfCommRing.exteriorPower p).obj M ⊗
        (PresheafOfModulesOfCommRing.exteriorPower q).obj M ⟶
      (PresheafOfModulesOfCommRing.exteriorPower (p + q)).obj M :=
  PresheafOfModulesOfCommRing.homMk
    (fun U ↦ moduleExteriorPowerWedge (M.obj U) p q)
    (fun {U V} f ↦ by
      apply ModuleCat.hom_ext
      apply TensorProduct.curry_injective
      apply _root_.exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro x
      apply _root_.exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro y
      change _root_.exteriorPower.wedge (R.obj V) (M.obj V) p q
          (((PresheafOfModulesOfCommRing.exteriorPower p).obj M).map f
            (ModuleCat.exteriorPower.mk x))
          (((PresheafOfModulesOfCommRing.exteriorPower q).obj M).map f
            (ModuleCat.exteriorPower.mk y)) =
        ((PresheafOfModulesOfCommRing.exteriorPower (p + q)).obj M).map f
          (_root_.exteriorPower.wedge (R.obj U) (M.obj U) p q
            (ModuleCat.exteriorPower.mk x) (ModuleCat.exteriorPower.mk y))
      rw [PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk,
        PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk]
      have hw : _root_.exteriorPower.wedge (R.obj U) (M.obj U) p q
          (ModuleCat.exteriorPower.mk x) (ModuleCat.exteriorPower.mk y) =
          ModuleCat.exteriorPower.mk (M := M.obj U) (Fin.append x y) := by
        let mx : ⋀[R.obj U]^p (M.obj U) := _root_.exteriorPower.ιMulti (R.obj U) p x
        let my : ⋀[R.obj U]^q (M.obj U) := _root_.exteriorPower.ιMulti (R.obj U) q y
        apply Subtype.ext
        change ((_root_.exteriorPower.wedge (R.obj U) (M.obj U) p q mx my :
            ⋀[R.obj U]^(p + q) (M.obj U)) : ExteriorAlgebra (R.obj U) (M.obj U)) =
          (_root_.exteriorPower.ιMulti (R.obj U) (p + q) (Fin.append x y) :
            ExteriorAlgebra (R.obj U) (M.obj U))
        rw [coe_exteriorPower_wedge]
        simp only [mx, my, _root_.exteriorPower.ιMulti_apply_coe,
          ExteriorAlgebra.ιMulti_mul_ιMulti]
      let fx : Fin p → M.obj V := fun j ↦ M.map f (x j)
      let fy : Fin q → M.obj V := fun j ↦ M.map f (y j)
      have hw' : _root_.exteriorPower.wedge (R.obj V) (M.obj V) p q
          (ModuleCat.exteriorPower.mk (M := M.obj V) fx)
          (ModuleCat.exteriorPower.mk (M := M.obj V) fy) =
          ModuleCat.exteriorPower.mk (M := M.obj V) (Fin.append fx fy) := by
        let mfx : ⋀[R.obj V]^p (M.obj V) := _root_.exteriorPower.ιMulti (R.obj V) p fx
        let mfy : ⋀[R.obj V]^q (M.obj V) := _root_.exteriorPower.ιMulti (R.obj V) q fy
        apply Subtype.ext
        change ((_root_.exteriorPower.wedge (R.obj V) (M.obj V) p q mfx mfy :
            ⋀[R.obj V]^(p + q) (M.obj V)) : ExteriorAlgebra (R.obj V) (M.obj V)) =
          (_root_.exteriorPower.ιMulti (R.obj V) (p + q) (Fin.append fx fy) :
            ExteriorAlgebra (R.obj V) (M.obj V))
        rw [coe_exteriorPower_wedge]
        simp only [mfx, mfy, _root_.exteriorPower.ιMulti_apply_coe,
          ExteriorAlgebra.ιMulti_mul_ιMulti]
      rw [hw, PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk]
      change _root_.exteriorPower.wedge (R.obj V) (M.obj V) p q
          (ModuleCat.exteriorPower.mk (M := M.obj V) fx)
          (ModuleCat.exteriorPower.mk (M := M.obj V) fy) = _
      rw [hw']
      congr 1
      ext j
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
      · rw [Fin.append_left, Fin.append_left]
      · rw [Fin.append_right, Fin.append_right])

lemma presheafExteriorPowerWedge_naturality {C : Type*} [Category C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
    {M N : PresheafOfModulesOfCommRing.{u} R} (φ : M ⟶ N) (p q : ℕ) :
    ((PresheafOfModulesOfCommRing.exteriorPower p).map φ ⊗ₘ
        (PresheafOfModulesOfCommRing.exteriorPower q).map φ) ≫
        presheafExteriorPowerWedge N p q =
      presheafExteriorPowerWedge M p q ≫
        (PresheafOfModulesOfCommRing.exteriorPower (p + q)).map φ := by
  ext U : 1
  exact moduleExteriorPowerWedge_naturality (φ.app' U) p q

section SiteWedge

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {R : Sheaf J CommRingCat.{u}}

private def siteExteriorPowerUnit (n : ℕ)
    (M : _root_.SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)) :
    (PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) n).obj M.val ⟶
      ((_root_.SheafOfModules.exteriorPower R n).obj M).val :=
  (TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit.app _ ≫
    (_root_.SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map
      (_root_.SheafOfModules.exteriorPowerIso n M).inv

private def siteExteriorPowerWedge
    (M : _root_.SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)) (p q : ℕ) :
    (_root_.SheafOfModules.exteriorPower R p).obj M ⊗
        (_root_.SheafOfModules.exteriorPower R q).obj M ⟶
      (_root_.SheafOfModules.exteriorPower R (p + q)).obj M :=
  ((_root_.SheafOfModules.exteriorPowerIso p M).hom ⊗ₘ
      (_root_.SheafOfModules.exteriorPowerIso q M).hom) ≫
    Functor.LaxMonoidal.μ
      (PresheafOfModules.sheafification
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)) _ _ ≫
      (PresheafOfModules.sheafification
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).map
        (presheafExteriorPowerWedge M.val p q) ≫
      (_root_.SheafOfModules.exteriorPowerIso (p + q) M).inv

private lemma siteExteriorPowerWedge_naturality
    {M N : _root_.SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)}
    (φ : M ⟶ N) (p q : ℕ) :
    ((_root_.SheafOfModules.exteriorPower R p).map φ ⊗ₘ
        (_root_.SheafOfModules.exteriorPower R q).map φ) ≫
        siteExteriorPowerWedge N p q =
      siteExteriorPowerWedge M p q ≫
        (_root_.SheafOfModules.exteriorPower R (p + q)).map φ := by
  let S := PresheafOfModules.sheafification (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)
  dsimp only [siteExteriorPowerWedge]
  rw [_root_.SheafOfModules.exteriorPower_map p φ, _root_.SheafOfModules.exteriorPower_map q φ,
    _root_.SheafOfModules.exteriorPower_map (p + q) φ]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [← tensorHom_comp_tensorHom_assoc]
  erw [Functor.LaxMonoidal.μ_natural_assoc S, ← S.map_comp_assoc, ← S.map_comp_assoc]
  congr 3
  exact congrArg S.map (presheafExteriorPowerWedge_naturality φ.val p q)

private lemma siteExteriorPowerUnit_wedge
    (M : _root_.SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)) (p q : ℕ) :
    (siteExteriorPowerUnit p M ⊗ₘ siteExteriorPowerUnit q M) ≫
        Functor.LaxMonoidal.μ
          (_root_.SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) _ _ ≫
          (siteExteriorPowerWedge M p q).val =
      presheafExteriorPowerWedge M.val p q ≫ siteExteriorPowerUnit (p + q) M := by
  let G := _root_.SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)
  let S := PresheafOfModules.sheafification (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)
  let P := fun n ↦ (PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) n).obj M.val
  let η := (TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit
  change ((η.app (P p) ≫ G.map (_root_.SheafOfModules.exteriorPowerIso p M).inv) ⊗ₘ
      (η.app (P q) ≫ G.map (_root_.SheafOfModules.exteriorPowerIso q M).inv)) ≫
      Functor.LaxMonoidal.μ G _ _ ≫ G.map (siteExteriorPowerWedge M p q) = _
  rw [siteExteriorPowerWedge, G.map_comp, G.map_comp, G.map_comp,
    ← Functor.LaxMonoidal.μ_natural_assoc, tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc, ← G.map_comp, Iso.inv_hom_id]
  have h : η.app (P p ⊗ P q) = (η.app (P p) ⊗ₘ η.app (P q)) ≫
      Functor.LaxMonoidal.μ G _ _ ≫ G.map (Functor.LaxMonoidal.μ S (P p) (P q)) :=
    (Category.id_comp _).symm.trans (NatTrans.IsMonoidal.tensor (τ := η) (P p) (P q))
  erw [CategoryTheory.Functor.map_id, Category.comp_id,
    CategoryTheory.Functor.map_id, Category.comp_id]
  simp only [CategoryTheory.Functor.map_comp]
  erw [← reassoc_of% h]
  exact (η.naturality_assoc (presheafExteriorPowerWedge M.val p q) _).symm

end SiteWedge

/-- The canonical map from sectionwise exterior powers to the underlying presheaf of the sheaf
exterior power. -/
def exteriorPowerUnit (n : ℕ) (M : X.Modules) :
    (PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) n).obj M.val ⟶
      ((_root_.SheafOfModules.exteriorPower X.sheaf n).obj M).val :=
  siteExteriorPowerUnit n M

/-- Sheaf-level wedge product `⋀^p M ⊗ ⋀^q M ⟶ ⋀^{p + q} M` on a scheme `X`. -/
def exteriorPowerWedge (M : X.Modules) (p q : ℕ) :
    ((_root_.SheafOfModules.exteriorPower X.sheaf p).obj M : X.Modules) ⊗
        ((_root_.SheafOfModules.exteriorPower X.sheaf q).obj M : X.Modules) ⟶
      ((_root_.SheafOfModules.exteriorPower X.sheaf (p + q)).obj M : X.Modules) :=
  siteExteriorPowerWedge M p q

/-- Naturality of the sheaf-level wedge product. -/
@[reassoc]
theorem exteriorPowerWedge_naturality {M N : X.Modules} (φ : M ⟶ N) (p q : ℕ) :
    (((_root_.SheafOfModules.exteriorPower X.sheaf p).map φ :
          ((_root_.SheafOfModules.exteriorPower X.sheaf p).obj M : X.Modules) ⟶
          ((_root_.SheafOfModules.exteriorPower X.sheaf p).obj N : X.Modules)) ⊗ₘ
        ((_root_.SheafOfModules.exteriorPower X.sheaf q).map φ :
          ((_root_.SheafOfModules.exteriorPower X.sheaf q).obj M : X.Modules) ⟶
          ((_root_.SheafOfModules.exteriorPower X.sheaf q).obj N : X.Modules))) ≫
        exteriorPowerWedge N p q =
      exteriorPowerWedge M p q ≫
        ((_root_.SheafOfModules.exteriorPower X.sheaf (p + q)).map φ :
          ((_root_.SheafOfModules.exteriorPower X.sheaf (p + q)).obj M : X.Modules) ⟶
          ((_root_.SheafOfModules.exteriorPower X.sheaf (p + q)).obj N : X.Modules)) :=
  siteExteriorPowerWedge_naturality φ p q

/-- Compatibility of `exteriorPowerUnit` with `exteriorPowerWedge`. -/
lemma exteriorPowerUnit_wedge (M : X.Modules) (p q : ℕ) :
    (exteriorPowerUnit p M ⊗ₘ exteriorPowerUnit q M) ≫
        Functor.LaxMonoidal.μ
          (_root_.SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) _ _ ≫
          (exteriorPowerWedge M p q).val =
      presheafExteriorPowerWedge M.val p q ≫ exteriorPowerUnit (p + q) M :=
  siteExteriorPowerUnit_wedge M p q

/-- On an affine open `U`, the sheafification unit identifies `⋀^n Γ(M, U)` with `Γ(⋀^n M, U)`
whenever `M` and `⋀^n M` are quasi-coherent. -/
def exteriorPowerSectionsIso (M : X.Modules) [M.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) (n : ℕ)
    [((_root_.SheafOfModules.exteriorPower X.sheaf n).obj M).IsQuasicoherent] :
    ((sectionsFunctor U).obj M).exteriorPower n ≅
      (sectionsFunctor U).obj ((_root_.SheafOfModules.exteriorPower X.sheaf n).obj M) := by
  let R₀ := TauCeti.SheafOfModules.ringCatSheaf X.sheaf
  let P := (PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) n).obj M.val
  let S : X.Modules := (PresheafOfModules.sheafification (𝟙 R₀.obj)).obj P
  have : S.IsQuasicoherent := (_root_.SheafOfModules.isQuasicoherent R₀).prop_of_iso
    (_root_.SheafOfModules.exteriorPowerIso n M) inferInstance
  let η : P ⟶ S.val :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 R₀.obj)).unit.app P
  have : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf (X.presheaf ⋙ forget₂ CommRingCat RingCat)).map η) :=
    (PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app
      (𝟙 R₀.obj) P).symm ▸
      Presheaf.isLocallyInjective_toSheafify' (J := Opens.grothendieckTopology X) P.presheaf
  have : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf (X.presheaf ⋙ forget₂ CommRingCat RingCat)).map η) :=
    (PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app
      (𝟙 R₀.obj) P).symm ▸
      Presheaf.isLocallySurjective_toSheafify' (J := Opens.grothendieckTopology X) P.presheaf
  have hbij : Function.Bijective (η.app (op U)) :=
    hU.bijective_app_of_isLocalizedModule (M := S) η fun f ↦
      M.isLocalizedModule_exteriorPower_map_basicOpen hU f n
  exact (LinearEquiv.ofBijective
      (PresheafOfModules.Hom.app' (R := X.presheaf) η (op U)).hom hbij).toModuleIso ≪≫
    (sectionsFunctor U).mapIso (_root_.SheafOfModules.exteriorPowerIso n M).symm

lemma exteriorPowerSectionsIso_hom_eq (M : X.Modules) [M.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) (n : ℕ)
    [((_root_.SheafOfModules.exteriorPower X.sheaf n).obj M).IsQuasicoherent] :
    (exteriorPowerSectionsIso M hU n).hom =
      PresheafOfModules.Hom.app' (R := X.presheaf) (exteriorPowerUnit n M) (op U) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hu := congrArg (fun α ↦ α.app (op U) x)
    (sheafificationForgetAdjunction_unit_app (X := X)
      ((PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) n).obj M.val))
  exact congrArg ((_root_.SheafOfModules.exteriorPowerIso n M).inv.val.app (op U)) hu.symm

/-- Naturality of `exteriorPowerSectionsIso`. -/
@[reassoc]
lemma exteriorPowerSectionsIso_naturality {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (φ : M ⟶ N) {U : X.Opens} (hU : IsAffineOpen U) (n : ℕ)
    [((_root_.SheafOfModules.exteriorPower X.sheaf n).obj M).IsQuasicoherent]
    [((_root_.SheafOfModules.exteriorPower X.sheaf n).obj N).IsQuasicoherent] :
    ModuleCat.exteriorPower.map ((sectionsFunctor U).map φ) n ≫
        (exteriorPowerSectionsIso N hU n).hom =
      (exteriorPowerSectionsIso M hU n).hom ≫
        (sectionsFunctor U).map ((_root_.SheafOfModules.exteriorPower X.sheaf n).map φ) := by
  apply ModuleCat.exteriorPower.hom_ext
  ext m
  change (exteriorPowerSectionsIso N hU n).hom
      (ModuleCat.exteriorPower.map ((sectionsFunctor U).map φ) n
        (ModuleCat.exteriorPower.mk m)) =
    (sectionsFunctor U).map ((_root_.SheafOfModules.exteriorPower X.sheaf n).map φ)
      ((exteriorPowerSectionsIso M hU n).hom (ModuleCat.exteriorPower.mk m))
  rw [ModuleCat.exteriorPower.map_mk]
  exact (_root_.SheafOfModules.exteriorPower_map_val_app_mk n φ (op U) m).symm

/-- `exteriorPowerSectionsIso` identifies `exteriorPowerWedge` with `moduleExteriorPowerWedge`. -/
@[reassoc]
lemma exteriorPowerSectionsIso_wedge (M : X.Modules) [M.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) (p q : ℕ)
    [((_root_.SheafOfModules.exteriorPower X.sheaf p).obj M).IsQuasicoherent]
    [((_root_.SheafOfModules.exteriorPower X.sheaf q).obj M).IsQuasicoherent]
    [((_root_.SheafOfModules.exteriorPower X.sheaf (p + q)).obj M).IsQuasicoherent] :
    ((exteriorPowerSectionsIso M hU p).hom ⊗ₘ (exteriorPowerSectionsIso M hU q).hom) ≫
        Functor.LaxMonoidal.μ (sectionsFunctor U) _ _ ≫
        (sectionsFunctor U).map (exteriorPowerWedge M p q) =
      moduleExteriorPowerWedge ((sectionsFunctor U).obj M) p q ≫
        (exteriorPowerSectionsIso M hU (p + q)).hom := by
  have h := congrArg (fun α ↦ PresheafOfModules.Hom.app' (R := X.presheaf) α (op U))
    (exteriorPowerUnit_wedge M p q)
  rw [exteriorPowerSectionsIso_hom_eq, exteriorPowerSectionsIso_hom_eq,
    exteriorPowerSectionsIso_hom_eq]
  exact h

/-- `exteriorPowerSectionsIso` at `n = 1` agrees with `exteriorPowerOneIso`. -/
@[reassoc]
lemma exteriorPowerSectionsIso_one_comp_oneIso (M : X.Modules) [M.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U)
    [((_root_.SheafOfModules.exteriorPower X.sheaf 1).obj M).IsQuasicoherent] :
    (exteriorPowerSectionsIso M hU 1).hom ≫
        (sectionsFunctor U).map ((_root_.SheafOfModules.exteriorPowerOneIso X.sheaf).hom.app M) =
      (ModuleCat.exteriorPower.iso₁ ((sectionsFunctor U).obj M)).hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have h := ConcreteCategory.congr_hom
    (congrArg (fun α ↦ PresheafOfModules.Hom.app' (R := X.presheaf) α (op U))
      (_root_.SheafOfModules.unit_comp_val_exteriorPowerOneIso_hom_app (R := X.sheaf) M)) x
  have h1 := ConcreteCategory.congr_hom
    (PresheafOfModulesOfCommRing.exteriorPowerOneIso_hom_app_app (R := X.presheaf) M.val (op U)) x
  exact h.trans h1

private lemma isQuasicoherent_exteriorPower_obj (E : FiniteLocallyFreeSheaf X) (n : ℕ) :
    ((_root_.SheafOfModules.exteriorPower X.sheaf n).obj E.obj).IsQuasicoherent :=
  FiniteLocallyFreeSheaf.exteriorPower_obj_obj n E ▸
    ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj
      ((FiniteLocallyFreeSheaf.exteriorPower X n).obj E)).property

private lemma mono_exteriorPower_of_invertible_quot
    {A B L : FiniteLocallyFreeSheaf X} (hL : ∀ x : X, L.rank x = 1)
    {i : A.obj ⟶ B.obj} {p : B.obj ⟶ L.obj} {hip : i ≫ p = 0}
    (hS : (ShortComplex.mk i p hip).ShortExact) (k : ℕ) :
    Mono ((_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).map i) := by
  have : ((_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).obj A.obj).IsQuasicoherent :=
    isQuasicoherent_exteriorPower_obj A (k + 1)
  have : ((_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).obj B.obj).IsQuasicoherent :=
    isQuasicoherent_exteriorPower_obj B (k + 1)
  refine mono_of_forall_sectionsFunctor _ fun x ↦ ?_
  obtain ⟨U, hxU, hU, ⟨eL⟩⟩ := exists_affineOpen_trivial_of_rank_one L hL x
  refine ⟨U, hxU, hU, ?_⟩
  have hSU := shortExact_sectionsFunctor_of_shortExact hU hS
  have hsurj : Function.Surjective ((sectionsFunctor U).map p).hom :=
    (ModuleCat.epi_iff_surjective _).mp hSU.epi_g
  obtain ⟨u, hu⟩ := hsurj (eL.symm 1)
  let sLin : (sectionsFunctor U).obj L.obj →ₗ[Γ(X, U)] (sectionsFunctor U).obj B.obj :=
    (LinearMap.toSpanSingleton Γ(X, U) _ u).comp eL.toLinearMap
  have hsLin : ∀ l, ((sectionsFunctor U).map p).hom (sLin l) = l := fun l ↦ by
    apply eL.injective
    change eL (((sectionsFunctor U).map p).hom (eL l • u)) = eL l
    rw [_root_.map_smul, hu, _root_.map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  let eSplit := splitLinearEquivOfSection hSU sLin hsLin
  have hmono_mod : Mono (ModuleCat.exteriorPower.map ((sectionsFunctor U).map i) (k + 1)) := by
    rw [ModuleCat.mono_iff_injective]
    have hleft : (_root_.exteriorPower.map (k + 1)
        ((LinearMap.fst Γ(X, U) _ _).comp eSplit.toLinearMap)).comp
        (_root_.exteriorPower.map (k + 1) ((sectionsFunctor U).map i).hom) = LinearMap.id := by
      rw [← _root_.exteriorPower.map_comp, LinearMap.comp_assoc,
        splitLinearEquivOfSection_comp_inl, LinearMap.fst_comp_inl, _root_.exteriorPower.map_id]
    intro a b hab
    have ha : _root_.exteriorPower.map (k + 1)
        ((LinearMap.fst Γ(X, U) _ _).comp eSplit.toLinearMap)
        (_root_.exteriorPower.map (k + 1) ((sectionsFunctor U).map i).hom a) = a :=
      LinearMap.congr_fun hleft a
    have hb : _root_.exteriorPower.map (k + 1)
        ((LinearMap.fst Γ(X, U) _ _).comp eSplit.toLinearMap)
        (_root_.exteriorPower.map (k + 1) ((sectionsFunctor U).map i).hom b) = b :=
      LinearMap.congr_fun hleft b
    have hab' : _root_.exteriorPower.map (k + 1) ((sectionsFunctor U).map i).hom a =
        _root_.exteriorPower.map (k + 1) ((sectionsFunctor U).map i).hom b := hab
    rw [← ha, hab', hb]
  have hEq : (sectionsFunctor U).map
        ((_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).map i) =
      (exteriorPowerSectionsIso A.obj hU (k + 1)).inv ≫
        ModuleCat.exteriorPower.map ((sectionsFunctor U).map i) (k + 1) ≫
        (exteriorPowerSectionsIso B.obj hU (k + 1)).hom := by
    rw [Iso.eq_inv_comp]
    exact (exteriorPowerSectionsIso_naturality i hU (k + 1)).symm
  rw [hEq]
  exact mono_comp _ _

private abbrev extObj (M : X.Modules) (n : ℕ) : X.Modules :=
  (_root_.SheafOfModules.exteriorPower X.sheaf n).obj M

private abbrev extMap {M N : X.Modules} (f : M ⟶ N) (n : ℕ) :
    extObj M n ⟶ extObj N n :=
  (_root_.SheafOfModules.exteriorPower X.sheaf n).map f

private lemma exteriorPower_quot_desc_tmul
    {A B L : FiniteLocallyFreeSheaf X}
    {i : A.obj ⟶ B.obj} {p : B.obj ⟶ L.obj} (k : ℕ)
    {U : X.Opens} (hU : IsAffineOpen U)
    (eL : (sectionsFunctor U).obj L.obj ≃ₗ[Γ(X, U)] Γ(X, U))
    (sR : Γ(X, U) →ₗ[Γ(X, U)] (sectionsFunctor U).obj B.obj)
    (hp_s : ∀ r : Γ(X, U), ((sectionsFunctor U).map p) (sR r) = eL.symm r)
    (ψ : extObj A.obj k ⊗ L.obj ⟶ cokernel (extMap i (k + 1)))
    (hψ_fac :
      (extObj A.obj k ◁ p) ≫ ψ =
        ((extMap i k ⊗ₘ
            (_root_.SheafOfModules.exteriorPowerOneIso X.sheaf).inv.app B.obj) ≫
          exteriorPowerWedge B.obj k 1) ≫
          cokernel.π (extMap i (k + 1)))
    (a : ((sectionsFunctor U).obj A.obj).exteriorPower k) (r : Γ(X, U))
    [(extObj A.obj k).IsQuasicoherent]
    [(extObj B.obj (k + 1)).IsQuasicoherent]
    [IsIso (Functor.LaxMonoidal.μ (sectionsFunctor U) (extObj A.obj k) L.obj)] :
    ((tensorIso (exteriorPowerSectionsIso A.obj hU k) eL.symm.toModuleIso ≪≫
        asIso (Functor.LaxMonoidal.μ (sectionsFunctor U) (extObj A.obj k) L.obj)).hom ≫
        (sectionsFunctor U).map ψ) (a ⊗ₜ[Γ(X, U)] r) =
      (sectionsFunctor U).map (cokernel.π (extMap i (k + 1)))
        ((exteriorPowerSectionsIso B.obj hU (k + 1)).hom
          (moduleExteriorPowerWedge ((sectionsFunctor U).obj B.obj) k 1
            (ModuleCat.exteriorPower.map ((sectionsFunctor U).map i) k a ⊗ₜ[Γ(X, U)]
              (ModuleCat.exteriorPower.iso₁ ((sectionsFunctor U).obj B.obj)).inv (sR r)))) := by
  let extA_k : X.Modules := extObj A.obj k
  let extB_k : X.Modules := extObj B.obj k
  let extB_1 : X.Modules := extObj B.obj 1
  let extB_k1 : X.Modules := extObj B.obj (k + 1)
  let i_k : extA_k ⟶ extB_k := extMap i k
  let i_k1 : extObj A.obj (k + 1) ⟶ extB_k1 := extMap i (k + 1)
  let oneInvB : B.obj ⟶ extB_1 :=
    (_root_.SheafOfModules.exteriorPowerOneIso X.sheaf).inv.app B.obj
  let wB' : extB_k ⊗ extB_1 ⟶ extB_k1 := exteriorPowerWedge B.obj k 1
  let wB : extA_k ⊗ B.obj ⟶ extB_k1 := (i_k ⊗ₘ oneInvB) ≫ wB'
  have : extB_k.IsQuasicoherent := isQuasicoherent_exteriorPower_obj B k
  have : extB_1.IsQuasicoherent := isQuasicoherent_exteriorPower_obj B 1
  have : IsIso (Functor.LaxMonoidal.μ (sectionsFunctor U) extA_k B.obj) :=
    isIso_sectionsFunctor_μ hU extA_k B.obj
  have : IsIso (Functor.LaxMonoidal.μ (sectionsFunctor U) extB_k extB_1) :=
    isIso_sectionsFunctor_μ hU extB_k extB_1
  let R : Type u := Γ(X, U)
  let MA : ModuleCat.{u} R := (sectionsFunctor U).obj A.obj
  let MB : ModuleCat.{u} R := (sectionsFunctor U).obj B.obj
  let iU : MA ⟶ MB := (sectionsFunctor U).map i
  let eExtA_k : MA.exteriorPower k ≅ (sectionsFunctor U).obj extA_k :=
    exteriorPowerSectionsIso A.obj hU k
  let eExtB_k : MB.exteriorPower k ≅ (sectionsFunctor U).obj extB_k :=
    exteriorPowerSectionsIso B.obj hU k
  let eExtB_1 : MB.exteriorPower 1 ≅ (sectionsFunctor U).obj extB_1 :=
    exteriorPowerSectionsIso B.obj hU 1
  have hfacU : (sectionsFunctor U).map (extA_k ◁ p) ≫ (sectionsFunctor U).map ψ =
      (sectionsFunctor U).map wB ≫ (sectionsFunctor U).map (cokernel.π i_k1) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hψ_fac]
  have hμ_nat := Functor.LaxMonoidal.μ_natural_right (sectionsFunctor U) extA_k p
  have h1 : (Functor.LaxMonoidal.μ (sectionsFunctor U) extA_k L.obj)
      (eExtA_k.hom a ⊗ₜ[R] eL.symm r) =
      (sectionsFunctor U).map (extA_k ◁ p)
        ((Functor.LaxMonoidal.μ (sectionsFunctor U) extA_k B.obj)
          (eExtA_k.hom a ⊗ₜ[R] sR r)) := by
    have h := ConcreteCategory.congr_hom hμ_nat (eExtA_k.hom a ⊗ₜ[R] sR r)
    change (Functor.LaxMonoidal.μ (sectionsFunctor U) extA_k L.obj)
        (eExtA_k.hom a ⊗ₜ[R] (sectionsFunctor U).map p (sR r)) =
      (sectionsFunctor U).map (extA_k ◁ p)
        ((Functor.LaxMonoidal.μ (sectionsFunctor U) extA_k B.obj)
          (eExtA_k.hom a ⊗ₜ[R] sR r)) at h
    rwa [hp_s r] at h
  have h2 : ((tensorIso eExtA_k eL.symm.toModuleIso ≪≫
        asIso (Functor.LaxMonoidal.μ (sectionsFunctor U) extA_k L.obj)).hom ≫
        (sectionsFunctor U).map ψ) (a ⊗ₜ[R] r) =
      (sectionsFunctor U).map (cokernel.π i_k1)
        ((sectionsFunctor U).map wB
          ((Functor.LaxMonoidal.μ (sectionsFunctor U) extA_k B.obj)
            (eExtA_k.hom a ⊗ₜ[R] sR r))) := by
    simp only [Iso.trans_hom, tensorIso_hom, asIso_hom, ModuleCat.comp_apply]
    change (sectionsFunctor U).map ψ
        ((Functor.LaxMonoidal.μ (sectionsFunctor U) extA_k L.obj)
          (eExtA_k.hom a ⊗ₜ[R] eL.symm r)) = _
    rw [h1, ← ModuleCat.comp_apply, hfacU, ModuleCat.comp_apply]
  rw [h2]
  congr 1
  have hμ_w := Functor.LaxMonoidal.μ_natural (sectionsFunctor U) i_k oneInvB
  have hstep1 : (sectionsFunctor U).map wB
      ((Functor.LaxMonoidal.μ (sectionsFunctor U) extA_k B.obj)
        (eExtA_k.hom a ⊗ₜ[R] sR r)) =
      (sectionsFunctor U).map wB'
        ((Functor.LaxMonoidal.μ (sectionsFunctor U) extB_k extB_1)
          ((sectionsFunctor U).map i_k (eExtA_k.hom a) ⊗ₜ[R]
            (sectionsFunctor U).map oneInvB (sR r))) := by
    have hwB_map : (sectionsFunctor U).map wB =
        (sectionsFunctor U).map (i_k ⊗ₘ oneInvB) ≫ (sectionsFunctor U).map wB' :=
      CategoryTheory.Functor.map_comp (sectionsFunctor U) (i_k ⊗ₘ oneInvB) wB'
    rw [hwB_map, ModuleCat.comp_apply]
    have h := ConcreteCategory.congr_hom hμ_w (eExtA_k.hom a ⊗ₜ[R] sR r)
    simp only [ModuleCat.comp_apply] at h
    exact congrArg ((sectionsFunctor U).map wB') h.symm
  rw [hstep1]
  have hi_a : (sectionsFunctor U).map i_k (eExtA_k.hom a) =
      eExtB_k.hom (ModuleCat.exteriorPower.map iU k a) := by
    have h := ConcreteCategory.congr_hom (exteriorPowerSectionsIso_naturality i hU k) a
    simp only [ModuleCat.comp_apply] at h
    exact h.symm
  have h1_s : (sectionsFunctor U).map oneInvB (sR r) =
      eExtB_1.hom ((ModuleCat.exteriorPower.iso₁ MB).inv (sR r)) := by
    let oneIsoB : extB_1 ≅ B.obj := (_root_.SheafOfModules.exteriorPowerOneIso X.sheaf).app B.obj
    have h1' : eExtB_1.hom ≫ (sectionsFunctor U).map oneIsoB.hom =
        (ModuleCat.exteriorPower.iso₁ MB).hom :=
      exteriorPowerSectionsIso_one_comp_oneIso B.obj hU
    have hinv : (ModuleCat.exteriorPower.iso₁ MB).inv ≫ eExtB_1.hom =
        (sectionsFunctor U).map oneInvB := by
      rw [← cancel_mono ((sectionsFunctor U).map oneIsoB.hom)]
      rw [Category.assoc, h1', Iso.inv_hom_id]
      change 𝟙 _ = (sectionsFunctor U).map oneIsoB.inv ≫ (sectionsFunctor U).map oneIsoB.hom
      rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    have h := ConcreteCategory.congr_hom hinv (sR r)
    simp only [ModuleCat.comp_apply] at h
    exact h.symm
  rw [hi_a, h1_s]
  have hw := ConcreteCategory.congr_hom
    (exteriorPowerSectionsIso_wedge B.obj hU k 1)
    (ModuleCat.exteriorPower.map iU k a ⊗ₜ[R] (ModuleCat.exteriorPower.iso₁ MB).inv (sR r))
  simp only [ModuleCat.comp_apply] at hw
  exact hw

private lemma isIso_exteriorPower_quot_desc_on_affine
    {A B L : FiniteLocallyFreeSheaf X}
    {i : A.obj ⟶ B.obj} {p : B.obj ⟶ L.obj} {hip : i ≫ p = 0}
    (hS : (ShortComplex.mk i p hip).ShortExact) (k : ℕ)
    (hmono_i : Mono (extMap i (k + 1)))
    (ψ : extObj A.obj k ⊗ L.obj ⟶ cokernel (extMap i (k + 1)))
    (hψ_fac :
      (extObj A.obj k ◁ p) ≫ ψ =
        ((extMap i k ⊗ₘ
            (_root_.SheafOfModules.exteriorPowerOneIso X.sheaf).inv.app B.obj) ≫
          exteriorPowerWedge B.obj k 1) ≫
          cokernel.π (extMap i (k + 1)))
    {U : X.Opens} (hU : IsAffineOpen U)
    (eL : (sectionsFunctor U).obj L.obj ≃ₗ[Γ(X, U)] Γ(X, U)) :
    IsIso ((sectionsFunctor U).map ψ) := by
  let extA_k : X.Modules := extObj A.obj k
  let extA_k1 : X.Modules := extObj A.obj (k + 1)
  let extB_k1 : X.Modules := extObj B.obj (k + 1)
  let i_k1 : extA_k1 ⟶ extB_k1 := extMap i (k + 1)
  have : extA_k.IsQuasicoherent := isQuasicoherent_exteriorPower_obj A k
  have : extA_k1.IsQuasicoherent := isQuasicoherent_exteriorPower_obj A (k + 1)
  have : extB_k1.IsQuasicoherent := isQuasicoherent_exteriorPower_obj B (k + 1)
  let R : Type u := Γ(X, U)
  let MA : ModuleCat.{u} R := (sectionsFunctor U).obj A.obj
  let MB : ModuleCat.{u} R := (sectionsFunctor U).obj B.obj
  let ML : ModuleCat.{u} R := (sectionsFunctor U).obj L.obj
  let iU : MA ⟶ MB := (sectionsFunctor U).map i
  let pU : MB ⟶ ML := (sectionsFunctor U).map p
  have hSU : ((ShortComplex.mk i p hip).map (sectionsFunctor U)).ShortExact :=
    shortExact_sectionsFunctor_of_shortExact hU hS
  have hsurj : Function.Surjective pU.hom := (ModuleCat.epi_iff_surjective _).mp hSU.epi_g
  obtain ⟨u, hu⟩ := hsurj (eL.symm 1)
  let sR : R →ₗ[R] MB := LinearMap.toSpanSingleton R MB u
  let sLin : ML →ₗ[R] MB := sR.comp eL.toLinearMap
  have hsLin : ∀ l : ML, pU.hom (sLin l) = l := fun l ↦ by
    apply eL.injective
    change eL (pU.hom (eL l • u)) = eL l
    rw [_root_.map_smul, hu, _root_.map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have hp_s : ∀ r : R, pU (sR r) = eL.symm r := fun r ↦ by
    have h := hsLin (eL.symm r)
    change pU.hom (sR (eL (eL.symm r))) = eL.symm r at h
    rwa [LinearEquiv.apply_symm_apply] at h
  let eSplit0 : MB ≃ₗ[R] MA × ML := splitLinearEquivOfSection hSU sLin hsLin
  let eSplit : MB ≃ₗ[R] MA × R := eSplit0.trans (LinearEquiv.prodCongr (LinearEquiv.refl R MA) eL)
  have heSplit_iU : eSplit.toLinearMap.comp iU.hom = LinearMap.inl R MA R := by
    ext a
    · have h := LinearMap.congr_fun (splitLinearEquivOfSection_comp_inl hSU sLin hsLin) a
      change (eSplit0 (iU.hom a)).1 = a
      exact congrArg Prod.fst h
    · have h := LinearMap.congr_fun (splitLinearEquivOfSection_comp_inl hSU sLin hsLin) a
      have h2 : (eSplit0 (iU.hom a)).2 = 0 := congrArg Prod.snd h
      change eL (eSplit0 (iU.hom a)).2 = 0
      rw [h2, map_zero]
  have heSplit_symm_inr : ∀ r : R, eSplit.symm (0, r) = sR r := fun r ↦ by
    change eSplit0.symm (0, eL.symm r) = sR r
    rw [splitLinearEquivOfSection_symm_inr]
    change sR (eL (eL.symm r)) = sR r
    rw [LinearEquiv.apply_symm_apply]
  have hSCok : (ShortComplex.mk i_k1 (cokernel.π i_k1) (cokernel.condition i_k1)).ShortExact :=
    ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i_k1)) hmono_i inferInstance
  have hSCokU := shortExact_sectionsFunctor_of_shortExact hU hSCok
  have : IsIso (Functor.LaxMonoidal.μ (sectionsFunctor U) extA_k L.obj) :=
    isIso_sectionsFunctor_μ hU extA_k L.obj
  let eExtA_k : MA.exteriorPower k ≅ (sectionsFunctor U).obj extA_k :=
    exteriorPowerSectionsIso A.obj hU k
  let eExtA_k1 : MA.exteriorPower (k + 1) ≅ (sectionsFunctor U).obj extA_k1 :=
    exteriorPowerSectionsIso A.obj hU (k + 1)
  let eExtB_k1 : MB.exteriorPower (k + 1) ≅ (sectionsFunctor U).obj extB_k1 :=
    exteriorPowerSectionsIso B.obj hU (k + 1)
  let Mdom : ModuleCat.{u} R :=
    MonoidalCategory.tensorObj (MA.exteriorPower k) (ModuleCat.of R R)
  let eDom : Mdom ≅ (sectionsFunctor U).obj (extA_k ⊗ L.obj) :=
    tensorIso eExtA_k eL.symm.toModuleIso ≪≫
      asIso (Functor.LaxMonoidal.μ (sectionsFunctor U) extA_k L.obj)
  let Φ : Mdom ⟶ (sectionsFunctor U).obj (cokernel i_k1) :=
    eDom.hom ≫ (sectionsFunctor U).map ψ
  suffices hΦ : IsIso Φ by
    have hcomp : IsIso (eDom.inv ≫ Φ) := inferInstance
    dsimp only [Φ] at hcomp
    rwa [Iso.inv_hom_id_assoc] at hcomp
  have hΦ_tmul : ∀ (a : MA.exteriorPower k) (r : R),
      Φ (a ⊗ₜ[R] r) =
        (sectionsFunctor U).map (cokernel.π i_k1)
          (eExtB_k1.hom
            (moduleExteriorPowerWedge MB k 1
              (ModuleCat.exteriorPower.map iU k a ⊗ₜ[R]
                (ModuleCat.exteriorPower.iso₁ MB).inv (sR r)))) :=
    fun a r ↦ exteriorPower_quot_desc_tmul k hU eL sR hp_s ψ hψ_fac a r
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨?_, ?_⟩
  · let Lmap : (sectionsFunctor U).obj extB_k1 ⟶ Mdom :=
      eExtB_k1.inv ≫
        ModuleCat.ofHom (_root_.exteriorPower.map (k + 1) eSplit.toLinearMap) ≫
        ModuleCat.ofHom (exteriorPowerProdSplitProj R MA k)
    have hL_zero : (sectionsFunctor U).map i_k1 ≫ Lmap = 0 := by
      have hEq : (sectionsFunctor U).map i_k1 =
          eExtA_k1.inv ≫ ModuleCat.exteriorPower.map iU (k + 1) ≫ eExtB_k1.hom := by
        rw [Iso.eq_inv_comp]
        exact (exteriorPowerSectionsIso_naturality i hU (k + 1)).symm
      rw [hEq]
      simp only [Lmap, Category.assoc, Iso.hom_inv_id_assoc]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      let a : ⋀[R]^(k + 1) MA := eExtA_k1.inv v
      have hcomp : _root_.exteriorPower.map (k + 1) eSplit.toLinearMap
          (_root_.exteriorPower.map (k + 1) iU.hom a) =
          _root_.exteriorPower.map (k + 1) (LinearMap.inl R MA R) a := by
        rw [← LinearMap.comp_apply, ← _root_.exteriorPower.map_comp, heSplit_iU]
      change exteriorPowerProdSplitProj R MA k
          (_root_.exteriorPower.map (k + 1) eSplit.toLinearMap
            (_root_.exteriorPower.map (k + 1) iU.hom a)) = 0
      rw [hcomp]
      exact exteriorPowerProdSplitProj_map_inl k a
    let Ldesc : (sectionsFunctor U).obj (cokernel i_k1) ⟶ Mdom :=
      hSCokU.gIsCokernel.desc (CokernelCofork.ofπ Lmap hL_zero)
    have hLdesc_fac : (sectionsFunctor U).map (cokernel.π i_k1) ≫ Ldesc = Lmap :=
      hSCokU.gIsCokernel.fac (CokernelCofork.ofπ Lmap hL_zero) WalkingParallelPair.one
    have hleft : Φ ≫ Ldesc = 𝟙 _ := by
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro a r
      rw [ModuleCat.comp_apply, ModuleCat.id_apply, hΦ_tmul, ← ModuleCat.comp_apply, hLdesc_fac]
      have hbi : ∀ z : MB.exteriorPower (k + 1), eExtB_k1.inv (eExtB_k1.hom z) = z := fun z ↦ by
        rw [← ModuleCat.comp_apply, eExtB_k1.hom_inv_id, ModuleCat.id_apply]
      dsimp only [Lmap]
      simp only [ModuleCat.comp_apply]
      rw [hbi, moduleExteriorPowerWedge_tmul]
      let a' : ⋀[R]^k MA := a
      have hmap_wedge : _root_.exteriorPower.map (k + 1) eSplit.toLinearMap
          (_root_.exteriorPower.wedge R MB k 1
            (_root_.exteriorPower.map k iU.hom a')
            ((_root_.exteriorPower.oneEquiv R MB).symm (sR r))) =
          _root_.exteriorPower.wedge R (MA × R) k 1
            (_root_.exteriorPower.map k (LinearMap.inl R MA R) a')
            (_root_.exteriorPower.map 1 (LinearMap.inr R MA R)
              ((_root_.exteriorPower.oneEquiv R R).symm r)) := by
        apply Subtype.ext
        have hs_img : eSplit (sR r) = (0, r) := by
          rw [← heSplit_symm_inr r, LinearEquiv.apply_symm_apply]
        have h1_img : ExteriorAlgebra.map eSplit.toLinearMap
            ((_root_.exteriorPower.oneEquiv R MB).symm (sR r) : ExteriorAlgebra R MB) =
            ExteriorAlgebra.map (LinearMap.inr R MA R)
              ((_root_.exteriorPower.oneEquiv R R).symm r : ExteriorAlgebra R R) := by
          rw [← _root_.exteriorPower.coe_map (n := 1), ← _root_.exteriorPower.coe_map (n := 1)]
          congr 1
          apply (_root_.exteriorPower.oneEquiv R (MA × R)).injective
          have hL := LinearMap.congr_fun
            (_root_.exteriorPower.oneEquiv_naturality eSplit.toLinearMap)
            ((_root_.exteriorPower.oneEquiv R MB).symm (sR r))
          have hR := LinearMap.congr_fun
            (_root_.exteriorPower.oneEquiv_naturality (LinearMap.inr R MA R))
            ((_root_.exteriorPower.oneEquiv R R).symm r)
          simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
            LinearEquiv.apply_symm_apply, LinearMap.inr_apply] at hL hR
          rw [hL, hR, hs_img]
        have ha_img : ExteriorAlgebra.map eSplit.toLinearMap
            (ExteriorAlgebra.map iU.hom (a' : ExteriorAlgebra R MA)) =
            ExteriorAlgebra.map (LinearMap.inl R MA R) (a' : ExteriorAlgebra R MA) := by
          rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, heSplit_iU]
        simp only [_root_.exteriorPower.coe_map, DirectSum.gMulLHom_apply_apply,
          SetLike.coe_gMul, map_mul, ha_img, h1_img]
      change exteriorPowerProdSplitProj R MA k
          (_root_.exteriorPower.map (k + 1) eSplit.toLinearMap
            (_root_.exteriorPower.wedge R MB k 1
              (_root_.exteriorPower.map k iU.hom a')
              ((_root_.exteriorPower.oneEquiv R MB).symm (sR r)))) = a' ⊗ₜ[R] r
      rw [hmap_wedge]
      exact exteriorPowerProdSplitProj_wedge_inl_inr k a' r
    exact Function.LeftInverse.injective (g := Ldesc) fun x ↦ by
      rw [← ModuleCat.comp_apply, hleft, ModuleCat.id_apply]
  · intro c
    have hsurjπ : Function.Surjective ((sectionsFunctor U).map (cokernel.π i_k1)) :=
      (ModuleCat.epi_iff_surjective _).mp hSCokU.epi_g
    obtain ⟨w, rfl⟩ := hsurjπ c
    let w' : ⋀[R]^(k + 1) MB := eExtB_k1.inv w
    let z : ⋀[R]^(k + 1) (MA × R) :=
      _root_.exteriorPower.map (k + 1) eSplit.toLinearMap w'
    obtain ⟨a, b, hz⟩ := exteriorPower_prod_self_decomp k z
    let a_mod : MA.exteriorPower (k + 1) := a
    let b_mod : MA.exteriorPower k := b
    refine ⟨b_mod ⊗ₜ[R] (1 : R), ?_⟩
    rw [hΦ_tmul]
    have hinv_z : eExtB_k1.inv w =
        ModuleCat.exteriorPower.map iU (k + 1) a_mod +
          moduleExteriorPowerWedge MB k 1
            (ModuleCat.exteriorPower.map iU k b_mod ⊗ₜ[R]
              (ModuleCat.exteriorPower.iso₁ MB).inv (sR 1)) := by
      rw [moduleExteriorPowerWedge_tmul]
      change w' =
          _root_.exteriorPower.map (k + 1) iU.hom a +
            _root_.exteriorPower.wedge R MB k 1
              (_root_.exteriorPower.map k iU.hom b)
              ((_root_.exteriorPower.oneEquiv R MB).symm (sR 1))
      have hback : _root_.exteriorPower.map (k + 1) eSplit.symm.toLinearMap z = w' := by
        dsimp only [z]
        rw [← LinearMap.comp_apply, ← _root_.exteriorPower.map_comp,
          LinearEquiv.symm_comp, _root_.exteriorPower.map_id, LinearMap.id_apply]
      rw [← hback, hz, map_add]
      have hsymm_inl : eSplit.symm.toLinearMap.comp (LinearMap.inl R MA R) = iU.hom := by
        ext v
        have h := LinearMap.congr_fun heSplit_iU v
        simpa using congrArg eSplit.symm h.symm
      congr 1
      · rw [← LinearMap.comp_apply, ← _root_.exteriorPower.map_comp, hsymm_inl]
      · apply Subtype.ext
        have h1_back : ExteriorAlgebra.map eSplit.symm.toLinearMap
            (ExteriorAlgebra.map (LinearMap.inr R MA R)
              ((_root_.exteriorPower.oneEquiv R R).symm 1 : ExteriorAlgebra R R)) =
            ((_root_.exteriorPower.oneEquiv R MB).symm (sR 1) : ExteriorAlgebra R MB) := by
          rw [← _root_.exteriorPower.coe_map (n := 1), ← _root_.exteriorPower.coe_map (n := 1)]
          congr 1
          apply (_root_.exteriorPower.oneEquiv R MB).injective
          have h1 := LinearMap.congr_fun
            (_root_.exteriorPower.oneEquiv_naturality eSplit.symm.toLinearMap)
            (_root_.exteriorPower.map 1 (LinearMap.inr R MA R)
              ((_root_.exteriorPower.oneEquiv R R).symm 1))
          have h2 := LinearMap.congr_fun
            (_root_.exteriorPower.oneEquiv_naturality (LinearMap.inr R MA R))
            ((_root_.exteriorPower.oneEquiv R R).symm 1)
          simpa [heSplit_symm_inr 1] using h1.trans (congrArg eSplit.symm h2)
        have hb_back : ExteriorAlgebra.map eSplit.symm.toLinearMap
            (ExteriorAlgebra.map (LinearMap.inl R MA R) (b : ExteriorAlgebra R MA)) =
            ExteriorAlgebra.map iU.hom (b : ExteriorAlgebra R MA) := by
          rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hsymm_inl]
        simp only [_root_.exteriorPower.coe_map, DirectSum.gMulLHom_apply_apply,
          SetLike.coe_gMul, map_mul, hb_back, h1_back]
    have hw_eq : w = (sectionsFunctor U).map i_k1 (eExtA_k1.hom a_mod) +
        eExtB_k1.hom
          (moduleExteriorPowerWedge MB k 1
            (ModuleCat.exteriorPower.map iU k b_mod ⊗ₜ[R]
              (ModuleCat.exteriorPower.iso₁ MB).inv (sR 1))) := by
      have h1 : w = eExtB_k1.hom (eExtB_k1.inv w) := by
        rw [← ModuleCat.comp_apply, eExtB_k1.inv_hom_id, ModuleCat.id_apply]
      rw [h1, hinv_z, map_add]
      congr 1
      have hnat := ConcreteCategory.congr_hom
        (exteriorPowerSectionsIso_naturality i hU (k + 1)) a_mod
      simp only [ModuleCat.comp_apply] at hnat
      exact hnat
    rw [hw_eq, map_add]
    have hkill : (sectionsFunctor U).map (cokernel.π i_k1)
        ((sectionsFunctor U).map i_k1 (eExtA_k1.hom a_mod)) = 0 := by
      have h0 : (sectionsFunctor U).map i_k1 ≫ (sectionsFunctor U).map (cokernel.π i_k1) = 0 := by
        rw [← CategoryTheory.Functor.map_comp, cokernel.condition,
          CategoryTheory.Functor.map_zero]
      rw [← ModuleCat.comp_apply, h0]
      rfl
    rw [hkill, zero_add]

/-- **Exterior power short exact sequence for a rank-one quotient.**
Given a short exact sequence `0 → A → B → L → 0` of finite locally free sheaves on `X` with
`L.rank x = 1` everywhere, for every `k : ℕ` there is a canonical morphism
`q : ⋀^{k+1} B ⟶ ⋀^k A ⊗ L` making `0 → ⋀^{k+1} A → ⋀^{k+1} B → ⋀^k A ⊗ L → 0` short exact. -/
theorem shortExact_exteriorPower_of_invertible_quot
    {A B L : FiniteLocallyFreeSheaf X} (hL : ∀ x : X, L.rank x = 1)
    {i : A.obj ⟶ B.obj} {p : B.obj ⟶ L.obj} {hip : i ≫ p = 0}
    (hS : (ShortComplex.mk i p hip).ShortExact) (k : ℕ) :
    ∃ (q : (_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).obj B.obj ⟶
        (_root_.SheafOfModules.exteriorPower X.sheaf k).obj A.obj ⊗ L.obj)
      (hiq : (_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).map i ≫ q = 0),
      (ShortComplex.mk ((_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).map i) q
        hiq).ShortExact := by
  let extA_k : X.Modules := extObj A.obj k
  let extA_k1 : X.Modules := extObj A.obj (k + 1)
  let extA_1 : X.Modules := extObj A.obj 1
  let extB_k : X.Modules := extObj B.obj k
  let extB_k1 : X.Modules := extObj B.obj (k + 1)
  let extB_1 : X.Modules := extObj B.obj 1
  let i_k1 : extA_k1 ⟶ extB_k1 := extMap i (k + 1)
  let i_k : extA_k ⟶ extB_k := extMap i k
  let i_1 : extA_1 ⟶ extB_1 := extMap i 1
  have : extA_k.IsQuasicoherent := isQuasicoherent_exteriorPower_obj A k
  have : extA_k1.IsQuasicoherent := isQuasicoherent_exteriorPower_obj A (k + 1)
  have : extA_1.IsQuasicoherent := isQuasicoherent_exteriorPower_obj A 1
  have : extB_k.IsQuasicoherent := isQuasicoherent_exteriorPower_obj B k
  have : extB_k1.IsQuasicoherent := isQuasicoherent_exteriorPower_obj B (k + 1)
  have : extB_1.IsQuasicoherent := isQuasicoherent_exteriorPower_obj B 1
  let oneInvA : A.obj ⟶ extA_1 :=
    (_root_.SheafOfModules.exteriorPowerOneIso X.sheaf).inv.app A.obj
  let oneInvB : B.obj ⟶ extB_1 :=
    (_root_.SheafOfModules.exteriorPowerOneIso X.sheaf).inv.app B.obj
  let wA : extA_k ⊗ extA_1 ⟶ extA_k1 := exteriorPowerWedge A.obj k 1
  let wB' : extB_k ⊗ extB_1 ⟶ extB_k1 := exteriorPowerWedge B.obj k 1
  let wB : extA_k ⊗ B.obj ⟶ extB_k1 := (i_k ⊗ₘ oneInvB) ≫ wB'
  have hwB_i : (extA_k ◁ i) ≫ wB ≫ cokernel.π i_k1 = 0 := by
    have hnat1 : i ≫ oneInvB = oneInvA ≫ i_1 :=
      (_root_.SheafOfModules.exteriorPowerOneIso X.sheaf).inv.naturality i
    have hnatW : (i_k ⊗ₘ i_1) ≫ wB' = wA ≫ i_k1 :=
      exteriorPowerWedge_naturality i k 1
    have hcomp : (extA_k ◁ i) ≫ wB = (extA_k ◁ oneInvA) ≫ wA ≫ i_k1 := by
      dsimp only [wB]
      rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, hnat1,
        ← Category.id_comp i_k, ← tensorHom_comp_tensorHom_assoc, hnatW, id_tensorHom]
    rw [reassoc_of% hcomp, cokernel.condition, comp_zero, comp_zero]
  have hS_ten := shortExact_tensorLeft_of_finiteLocallyFree (T := extA_k) L hS
  let ψ : extA_k ⊗ L.obj ⟶ cokernel i_k1 :=
    hS_ten.gIsCokernel.desc (CokernelCofork.ofπ (wB ≫ cokernel.π i_k1) hwB_i)
  have hψ_fac : (extA_k ◁ p) ≫ ψ = wB ≫ cokernel.π i_k1 :=
    hS_ten.gIsCokernel.fac (CokernelCofork.ofπ (wB ≫ cokernel.π i_k1) hwB_i) WalkingParallelPair.one
  have hmono_i : Mono i_k1 := mono_exteriorPower_of_invertible_quot hL hS k
  have hiso_ψ : IsIso ψ := isIso_of_forall_sectionsFunctor ψ fun x ↦ by
    obtain ⟨U, hxU, hU, ⟨eL⟩⟩ := exists_affineOpen_trivial_of_rank_one L hL x
    exact ⟨U, hxU, hU, isIso_exteriorPower_quot_desc_on_affine hS k hmono_i ψ hψ_fac hU eL⟩
  let q : extB_k1 ⟶ extA_k ⊗ L.obj := cokernel.π i_k1 ≫ inv ψ
  have hiq : i_k1 ≫ q = 0 := by simp [q, cokernel.condition_assoc]
  refine ⟨q, hiq, ?_⟩
  have hSC : (ShortComplex.mk i_k1 (cokernel.π i_k1) (cokernel.condition i_k1)).ShortExact :=
    ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i_k1)) hmono_i inferInstance
  refine ShortComplex.shortExact_of_iso ?_ hSC
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (asIso ψ).symm
    (by
      change (𝟙 extA_k1 ≫ i_k1 : extA_k1 ⟶ extB_k1) = i_k1 ≫ 𝟙 extB_k1
      rw [Category.id_comp, Category.comp_id])
    (by
      change (𝟙 extB_k1 ≫ q : extB_k1 ⟶ extA_k ⊗ L.obj) = cokernel.π i_k1 ≫ inv ψ
      rw [Category.id_comp])

/-- **Koszul Euler characteristic vanishing.** If a vector bundle `G` of rank `≤ N`
admits an epimorphism `φ : G ↠ 𝒪_X`, then for any vector bundle `T` such that every `⋀^j G ⊗ T`
(`j ≤ N`) has finite cohomology, the alternating sum
`∑_{j=0}^N (-1)^j χ(X, ⋀^j G ⊗ T)` vanishes. -/
theorem eulerChar_exteriorPower_altSum_eq_zero_of_epi_unit
    (k : Type u) [Field k] [Scheme.Over X (Spec (.of k))]
    (G T : FiniteLocallyFreeSheaf X) (N : ℕ) (hrank : ∀ x : X, G.rank x ≤ N)
    (φ : G.obj ⟶ 𝟙_ X.Modules) [Epi φ]
    (hfin : ∀ j : ℕ, j ≤ N →
      HasFiniteCohom k X ((_root_.SheafOfModules.exteriorPower X.sheaf j).obj G.obj ⊗ T.obj)) :
    ∑ j ∈ Finset.range (N + 1),
      (-1 : ℤ) ^ j *
        eulerChar k ((_root_.SheafOfModules.exteriorPower X.sheaf j).obj G.obj ⊗ T.obj) = 0 := by
  let unitFLF : FiniteLocallyFreeSheaf X := 𝟙_ (FiniteLocallyFreeSheaf X)
  have hunit_rank : ∀ x : X, unitFLF.rank x = 1 := rank_unit_apply
  have hKflf : Scheme.Modules.isFiniteLocallyFree X (kernel φ) :=
    isFiniteLocallyFree_kernel_of_epi (E := G) (F := unitFLF) φ
  let K : FiniteLocallyFreeSheaf X := ⟨kernel φ, hKflf⟩
  let S₀ : ShortComplex X.Modules := ShortComplex.mk (kernel.ι φ) φ (kernel.condition φ)
  have hS₀ : S₀.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel φ)) inferInstance inferInstance
  have hKrank : ∀ x : X, K.rank x < N := fun x ↦ by
    have hadd := rank_shortExact (A := K) (B := G) (C := unitFLF) hS₀ x
    have h1 := hunit_rank x
    have hle := hrank x
    omega
  have hKN_zero : IsZero ((_root_.SheafOfModules.exteriorPower X.sheaf N).obj K.obj ⊗ T.obj) :=
    (tensorRight T.obj).map_isZero (isZero_exteriorPower_of_rank_lt K N hKrank)
  have hqc : ∀ (E : FiniteLocallyFreeSheaf X) (n : ℕ),
      ((_root_.SheafOfModules.exteriorPower X.sheaf n).obj E.obj).IsQuasicoherent := fun E n ↦
    FiniteLocallyFreeSheaf.exteriorPower_obj_obj n E ▸
      ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj
        ((FiniteLocallyFreeSheaf.exteriorPower X n).obj E)).property
  have hstep : ∀ j : ℕ, ∃ (S : ShortComplex X.Modules), S.ShortExact ∧
      Nonempty (S.X₁ ≅ (_root_.SheafOfModules.exteriorPower X.sheaf (j + 1)).obj K.obj ⊗ T.obj) ∧
      Nonempty (S.X₂ ≅ (_root_.SheafOfModules.exteriorPower X.sheaf (j + 1)).obj G.obj ⊗ T.obj) ∧
      Nonempty (S.X₃ ≅ (_root_.SheafOfModules.exteriorPower X.sheaf j).obj K.obj ⊗ T.obj) := by
    intro j
    obtain ⟨q, hiq, hSq⟩ := shortExact_exteriorPower_of_invertible_quot (A := K) (B := G)
      (L := unitFLF) hunit_rank (i := kernel.ι φ) (p := φ) (hip := kernel.condition φ) hS₀ j
    have : ((_root_.SheafOfModules.exteriorPower X.sheaf (j + 1)).obj K.obj).IsQuasicoherent :=
      hqc K (j + 1)
    have : ((_root_.SheafOfModules.exteriorPower X.sheaf (j + 1)).obj G.obj).IsQuasicoherent :=
      hqc G (j + 1)
    let Cj : FiniteLocallyFreeSheaf X :=
      ⟨(_root_.SheafOfModules.exteriorPower X.sheaf j).obj K.obj ⊗ unitFLF.obj, by
        rw [← FiniteLocallyFreeSheaf.exteriorPower_obj_obj j K]
        exact (((FiniteLocallyFreeSheaf.exteriorPower X j).obj K) ⊗ unitFLF).property⟩
    have hT := shortExact_tensorRight_of_finiteLocallyFree (T := T.obj) Cj hSq
    refine ⟨_, hT, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩, ⟨whiskerRightIso (ρ_ _) T.obj⟩⟩
  have hKfin : ∀ d : ℕ, d ≤ N →
      HasFiniteCohom k X
        ((_root_.SheafOfModules.exteriorPower X.sheaf (N - d)).obj K.obj ⊗ T.obj) := by
    intro d
    induction d with
    | zero =>
      intro _
      exact HasFiniteCohom.of_isZero k hKN_zero
    | succ d ih =>
      intro hd
      have hN1 : N - (d + 1) + 1 = N - d := by omega
      obtain ⟨S, hS, ⟨e1⟩, ⟨e2⟩, ⟨e3⟩⟩ := hstep (N - (d + 1))
      have hfin1 : HasFiniteCohom k X S.X₁ :=
        (hN1 ▸ ih (by omega)).of_iso k e1.symm
      have hfin2 : HasFiniteCohom k X S.X₂ :=
        (hfin (N - (d + 1) + 1) (by omega)).of_iso k e2.symm
      exact (HasFiniteCohom.of_shortExact_right k hS hfin1 hfin2).of_iso k e3
  have hKfin' : ∀ j : ℕ, j ≤ N →
      HasFiniteCohom k X ((_root_.SheafOfModules.exteriorPower X.sheaf j).obj K.obj ⊗ T.obj) := by
    intro j hj
    have h := hKfin (N - j) (Nat.sub_le N j)
    rwa [Nat.sub_sub_self hj] at h
  have hrec : ∀ j : ℕ, j < N →
      eulerChar k ((_root_.SheafOfModules.exteriorPower X.sheaf (j + 1)).obj G.obj ⊗ T.obj) =
        eulerChar k ((_root_.SheafOfModules.exteriorPower X.sheaf (j + 1)).obj K.obj ⊗ T.obj) +
        eulerChar k ((_root_.SheafOfModules.exteriorPower X.sheaf j).obj K.obj ⊗ T.obj) := by
    intro j hj
    obtain ⟨S, hS, ⟨e1⟩, ⟨e2⟩, ⟨e3⟩⟩ := hstep j
    have hfin1 : HasFiniteCohom k X S.X₁ := (hKfin' (j + 1) (by omega)).of_iso k e1.symm
    have hfin2 : HasFiniteCohom k X S.X₂ := (hfin (j + 1) (by omega)).of_iso k e2.symm
    have hfin3 : HasFiniteCohom k X S.X₃ := (hKfin' j (by omega)).of_iso k e3.symm
    have he := eulerChar_shortExact k hS hfin1 hfin2 hfin3
    rw [eulerChar_congr k e2, eulerChar_congr k e1, eulerChar_congr k e3] at he
    exact he
  have h0 : eulerChar k ((_root_.SheafOfModules.exteriorPower X.sheaf 0).obj G.obj ⊗ T.obj) =
      eulerChar k ((_root_.SheafOfModules.exteriorPower X.sheaf 0).obj K.obj ⊗ T.obj) := by
    let e0 : (_root_.SheafOfModules.exteriorPower X.sheaf 0).obj G.obj ⊗ T.obj ≅
        (_root_.SheafOfModules.exteriorPower X.sheaf 0).obj K.obj ⊗ T.obj :=
      whiskerRightIso
        ((_root_.SheafOfModules.exteriorPowerZeroIso X.sheaf).app G.obj ≪≫
          ((_root_.SheafOfModules.exteriorPowerZeroIso X.sheaf).app K.obj).symm) T.obj
    exact eulerChar_congr k e0
  let a : ℕ → ℤ := fun j ↦
    eulerChar k ((_root_.SheafOfModules.exteriorPower X.sheaf j).obj K.obj ⊗ T.obj)
  have htelesc : ∀ m : ℕ, m ≤ N →
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ j *
          eulerChar k ((_root_.SheafOfModules.exteriorPower X.sheaf j).obj G.obj ⊗ T.obj) =
        (-1 : ℤ) ^ m * a m := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [a, h0]
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega), hrec m (by omega)]
      ring
  rw [htelesc N le_rfl]
  have haN : a N = 0 := eulerChar_of_isZero k hKN_zero
  simp [haN]

end ExteriorPowerSheaf

end AlgebraicGeometry
