module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.BraidedTensor

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Braided Coproduct on Group Yetter–Drinfeld Nichols Algebras

Scoped Yetter–Drinfeld algebra instances on `YDNicholsAlgebra K G V`, descended left braided
differential `nicholsLeftDiff`, braided coproduct `ydComul` with counit and coassociativity laws,
and linear tensor operators (`btMapLin`, `btmulMul`, `btSwap`, `btAssoc`, `btMidSwap`).

## Main declarations

- `NicholsAlgebra.YDNichols` (scoped instances for `YDNicholsAlgebra` and `M₁ × M₂`),
  `NicholsAlgebra.IsYDAlgebra.actAlgHom`, `NicholsAlgebra.IsYDAlgebra.coactAlgHom`,
  `NicholsAlgebra.ydι`, `NicholsAlgebra.ydCounit`, `NicholsAlgebra.ydDegSpace`,
  `NicholsAlgebra.ydDegProj`, `NicholsAlgebra.ydBidegSpace`, `NicholsAlgebra.ydBidegProj`,
  `NicholsAlgebra.ydNicholsMap`.
- `NicholsAlgebra.nicholsLeftDiff`, `NicholsAlgebra.braidedNicholsSkewDeriv`,
  `NicholsAlgebra.eq_zero_of_counit_eq_zero_of_nicholsLeftDiff_eq_zero`,
  `NicholsAlgebra.ydLeftDiff`.
- `NicholsAlgebra.ydComul`, `NicholsAlgebra.counitLeft_ydComul`,
  `NicholsAlgebra.counitRight_ydComul`, `NicholsAlgebra.ydComul_coassoc`,
  `NicholsAlgebra.ydComul_ydNicholsMap`.
- `NicholsAlgebra.btMapLin`, `NicholsAlgebra.btmulMul`, `NicholsAlgebra.btSwap`,
  `NicholsAlgebra.btAssoc`, `NicholsAlgebra.btMidSwap`.
- `NicholsAlgebra.bidegComp`, `NicholsAlgebra.ydComul_bidegSpace_sum`.

## Source correspondence

- Heckenberger–Schneider, *Proc. London Math. Soc.* (3) 101 (2010), 623–654, §2–§3.
-/

@[expose] public section

open scoped Quandles TensorProduct
open TauCeti.Comodule (weightSpace weightProj weightDecomposition weightDecomposition_sum
  weightDecomposition_apply weightProj_mem_weightSpace weightProj_of_mem weightProj_of_mem_of_ne
  mem_weightSpace)

namespace NicholsAlgebra

/-! ### 1. Scoped Yetter–Drinfeld Instances and Shorthand Wrappers -/

section YDAlgebraHoms

variable {K G A : Type*} [CommSemiring K] [Group G] [Semiring A] [Algebra K A]
variable [Module (MonoidAlgebra K G) A] [IsScalarTower K (MonoidAlgebra K G) A]
variable [TauCeti.Comodule K (MonoidAlgebra K G) A] [YetterDrinfeldModule K G A]
variable [IsYDAlgebra K G A]

/-- Group action of `g : G` on a `G`-Yetter–Drinfeld algebra as a `K`-algebra endomorphism. -/
noncomputable def IsYDAlgebra.actAlgHom (g : G) : A →ₐ[K] A where
  toFun a := MonoidAlgebra.single g (1 : K) • a
  map_one' := IsYDAlgebra.smul_one g
  map_mul' a b := IsYDAlgebra.smul_mul g a b
  map_zero' := smul_zero _
  map_add' a b := smul_add _ a b
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, single_one_smul_smul, IsYDAlgebra.smul_one]

@[simp] theorem IsYDAlgebra.actAlgHom_apply (g : G) (a : A) :
    IsYDAlgebra.actAlgHom (K := K) g a = MonoidAlgebra.single g (1 : K) • a := rfl

/-- Coaction `A →ₐ[K] A ⊗[K] K[G]` of a `G`-Yetter–Drinfeld algebra as a `K`-algebra hom. -/
noncomputable def IsYDAlgebra.coactAlgHom : A →ₐ[K] A ⊗[K] MonoidAlgebra K G where
  toFun := TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K G)
  map_one' := mem_weightSpace.mp (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G))
  map_mul' a b := by
    conv_lhs =>
      rw [← weightDecomposition_sum (R := K) (G := G) a,
        ← weightDecomposition_sum (R := K) (G := G) b, Finsupp.sum, Finsupp.sum]
    conv_rhs =>
      rw [← weightDecomposition_sum (R := K) (G := G) a,
        ← weightDecomposition_sum (R := K) (G := G) b, Finsupp.sum, Finsupp.sum]
    rw [Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [weightDecomposition_apply, weightDecomposition_apply]
    have ha := weightProj_mem_weightSpace (R := K) (G := G) g a
    have hb := weightProj_mem_weightSpace (R := K) (G := G) h b
    rw [mem_weightSpace.mp (IsYDAlgebra.mul_mem_weightSpace ha hb), mem_weightSpace.mp ha,
      mem_weightSpace.mp hb, Algebra.TensorProduct.tmul_mul_tmul,
      MonoidAlgebra.single_mul_single, one_mul]
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul,
      mem_weightSpace.mp (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G)),
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul']
    rfl

@[simp] theorem IsYDAlgebra.coactAlgHom_apply (a : A) :
    IsYDAlgebra.coactAlgHom (K := K) (G := G) a =
      TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K G) a := rfl

end YDAlgebraHoms

namespace YDNichols

section ScopedInstances

variable {K G V M₁ M₂ : Type*} [Field K] [Group G]
variable [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
variable [IsScalarTower K (MonoidAlgebra K G) V] [TauCeti.Comodule K (MonoidAlgebra K G) V]
variable [YetterDrinfeldModule K G V]

/-- Scoped `MonoidAlgebra K G`-module instance on `YDNicholsAlgebra K G V`. -/
noncomputable scoped instance instModuleYDNichols :
    Module (MonoidAlgebra K G) (YDNicholsAlgebra K G V) :=
  ydNicholsModule K G V

/-- Scoped `IsScalarTower K (MonoidAlgebra K G)` instance on `YDNicholsAlgebra K G V`. -/
scoped instance instIsScalarTowerYDNichols :
    IsScalarTower K (MonoidAlgebra K G) (YDNicholsAlgebra K G V) :=
  ydNicholsIsScalarTower K G V

/-- Scoped `TauCeti.Comodule K (MonoidAlgebra K G)` instance on `YDNicholsAlgebra K G V`. -/
noncomputable scoped instance instComoduleYDNichols :
    TauCeti.Comodule K (MonoidAlgebra K G) (YDNicholsAlgebra K G V) :=
  ydNicholsComodule K G V

/-- Scoped `YetterDrinfeldModule K G` instance on `YDNicholsAlgebra K G V`. -/
scoped instance instYetterDrinfeldYDNichols :
    YetterDrinfeldModule K G (YDNicholsAlgebra K G V) :=
  ydNicholsYetterDrinfeld K G V

/-- Scoped `IsYDAlgebra K G` instance on `YDNicholsAlgebra K G V`. -/
scoped instance instIsYDAlgebraYDNichols : IsYDAlgebra K G (YDNicholsAlgebra K G V) :=
  ydNicholsIsYDAlgebra K G V

variable [AddCommGroup M₁] [Module K M₁] [Module (MonoidAlgebra K G) M₁]
variable [IsScalarTower K (MonoidAlgebra K G) M₁] [TauCeti.Comodule K (MonoidAlgebra K G) M₁]
variable [YetterDrinfeldModule K G M₁]
variable [AddCommGroup M₂] [Module K M₂] [Module (MonoidAlgebra K G) M₂]
variable [IsScalarTower K (MonoidAlgebra K G) M₂] [TauCeti.Comodule K (MonoidAlgebra K G) M₂]
variable [YetterDrinfeldModule K G M₂]

/-- Scoped product `K[G]`-comodule instance on `M₁ × M₂`. -/
noncomputable scoped instance instComoduleProdYD :
    TauCeti.Comodule K (MonoidAlgebra K G) (M₁ × M₂) :=
  prodYDComodule K G M₁ M₂

/-- Scoped product `YetterDrinfeldModule K G` instance on `M₁ × M₂`. -/
scoped instance instYetterDrinfeldProdYD : YetterDrinfeldModule K G (M₁ × M₂) :=
  prodYetterDrinfeld K G M₁ M₂

end ScopedInstances

end YDNichols

open scoped YDNichols

section YDWrappers

variable {K G V W : Type*} [Field K] [Group G]
variable [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
variable [IsScalarTower K (MonoidAlgebra K G) V] [TauCeti.Comodule K (MonoidAlgebra K G) V]
variable [YetterDrinfeldModule K G V]

variable (K G V) in
/-- Quotient map `TensorAlgebra K V →ₐ[K] YDNicholsAlgebra K G V`. -/
noncomputable def ydMk : TensorAlgebra K V →ₐ[K] YDNicholsAlgebra K G V :=
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  BraidedNicholsAlgebra.mk K V

variable (K G V) in
/-- Generator embedding `V →ₗ[K] YDNicholsAlgebra K G V`. -/
noncomputable def ydι : V →ₗ[K] YDNicholsAlgebra K G V :=
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  BraidedNicholsAlgebra.ι K V

variable (K G V) in
/-- Augmentation counit `YDNicholsAlgebra K G V →ₐ[K] K`. -/
noncomputable def ydCounit : YDNicholsAlgebra K G V →ₐ[K] K :=
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  BraidedNicholsAlgebra.counit K V

variable (K G V) in
/-- Homogeneous degree-`n` subspace of `YDNicholsAlgebra K G V`. -/
noncomputable def ydDegSpace (n : ℕ) : Submodule K (YDNicholsAlgebra K G V) :=
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  degSpace K V n

variable (K G V) in
/-- Homogeneous degree-`n` projection on `YDNicholsAlgebra K G V`. -/
noncomputable def ydDegProj (n : ℕ) : YDNicholsAlgebra K G V →ₗ[K] YDNicholsAlgebra K G V :=
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  degProj K V n

theorem ydMk_surjective : Function.Surjective (ydMk K G V) := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  exact BraidedNicholsAlgebra.mk_surjective

@[simp] theorem ydMk_ι (v : V) : ydMk K G V (TensorAlgebra.ι K v) = ydι K G V v := rfl

theorem ydι_injective : Function.Injective (ydι K G V) := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  exact BraidedNicholsAlgebra.ι_injective

@[simp] theorem ydCounit_ι (v : V) : ydCounit K G V (ydι K G V v) = 0 := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  exact BraidedNicholsAlgebra.counit_ι v

theorem ydCounit_algebraMap (r : K) :
    ydCounit K G V (algebraMap K (YDNicholsAlgebra K G V) r) = r := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  exact BraidedNicholsAlgebra.counit_algebraMap r

@[simp] theorem yd_single_one_smul_ι (g : G) (v : V) :
    MonoidAlgebra.single g (1 : K) • ydι K G V v =
      ydι K G V (MonoidAlgebra.single g (1 : K) • v) :=
  ydNichols_smul_ι g v

theorem ydι_mem_weightSpace {g : G} {v : V} (hv : v ∈ weightSpace K G V g) :
    ydι K G V v ∈ weightSpace K G (YDNicholsAlgebra K G V) g := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  exact ι_mem_weightSpace_nichols (isWeightPreservingBraiding_yd (K := K) (G := G) (V := V)) hv

theorem yd_algHom_ext_ι {A : Type*} [Semiring A] [Algebra K A]
    {f g : YDNicholsAlgebra K G V →ₐ[K] A}
    (h : ∀ v : V, f (ydι K G V v) = g (ydι K G V v)) : f = g := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  exact BraidedNicholsAlgebra.algHom_ext (TensorAlgebra.hom_ext (LinearMap.ext h))

theorem yd_sum_mul {ι : Type*} (s : Finset ι) (f : ι → YDNicholsAlgebra K G V)
    (a : YDNicholsAlgebra K G V) : (∑ i ∈ s, f i) * a = ∑ i ∈ s, f i * a :=
  Finset.sum_mul s f a

theorem yd_mul_sum {ι : Type*} (a : YDNicholsAlgebra K G V) (s : Finset ι)
    (f : ι → YDNicholsAlgebra K G V) : a * (∑ i ∈ s, f i) = ∑ i ∈ s, a * f i :=
  Finset.mul_sum s f a

theorem ydCounit_single_one_smul (g : G) (b : YDNicholsAlgebra K G V) :
    ydCounit K G V (MonoidAlgebra.single g (1 : K) • b) = ydCounit K G V b :=
  AlgHom.congr_fun
    (yd_algHom_ext_ι (f := (ydCounit K G V).comp (IsYDAlgebra.actAlgHom g))
      (g := ydCounit K G V) fun v ↦ by simp) b

theorem ydCounit_eq_zero_of_mem_weightSpace {g : G} (hg : g ≠ 1)
    {b : YDNicholsAlgebra K G V} (hb : b ∈ weightSpace K G (YDNicholsAlgebra K G V) g) :
    ydCounit K G V b = 0 := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  rw [← weightProj_of_mem hb]
  exact counit_weightProj_nichols_eq_zero (isWeightPreservingBraiding_yd (K := K) (G := G) (V := V))
    hg b

theorem one_mem_ydDegSpace : (1 : YDNicholsAlgebra K G V) ∈ ydDegSpace K G V 0 := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  exact one_mem_degSpace

theorem ydι_mem_ydDegSpace (v : V) : ydι K G V v ∈ ydDegSpace K G V 1 := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  exact ι_mem_degSpace v

theorem mul_mem_ydDegSpace {m n : ℕ} {x y : YDNicholsAlgebra K G V}
    (hx : x ∈ ydDegSpace K G V m) (hy : y ∈ ydDegSpace K G V n) :
    x * y ∈ ydDegSpace K G V (m + n) := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  exact mul_mem_degSpace hx hy

theorem ydDegProj_mem_ydDegSpace (n : ℕ) (b : YDNicholsAlgebra K G V) :
    ydDegProj K G V n b ∈ ydDegSpace K G V n := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  exact degProj_mem_degSpace n b

@[simp] theorem ydDegProj_of_mem {n : ℕ} {b : YDNicholsAlgebra K G V}
    (hb : b ∈ ydDegSpace K G V n) : ydDegProj K G V n b = b := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  exact degProj_of_mem hb

theorem ydDegProj_of_mem_of_ne {m n : ℕ} (hmn : m ≠ n) {b : YDNicholsAlgebra K G V}
    (hb : b ∈ ydDegSpace K G V n) : ydDegProj K G V m b = 0 := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  exact degProj_of_mem_of_ne hmn hb

theorem ydDegProj_zero_eq_counit (b : YDNicholsAlgebra K G V) :
    ydDegProj K G V 0 b = algebraMap K (YDNicholsAlgebra K G V) (ydCounit K G V b) := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  exact degProj_zero_eq_counit b

theorem ydCounit_eq_zero_of_mem_ydDegSpace {n : ℕ} (hn : n ≠ 0)
    {b : YDNicholsAlgebra K G V} (hb : b ∈ ydDegSpace K G V n) :
    ydCounit K G V b = 0 := by
  have h0 := ydDegProj_of_mem_of_ne hn.symm hb
  rw [ydDegProj_zero_eq_counit] at h0
  simpa using congrArg (ydCounit K G V) h0

theorem exists_finset_sum_ydDegProj (b : YDNicholsAlgebra K G V) :
    ∃ s : Finset ℕ, (∀ n ∉ s, ydDegProj K G V n b = 0) ∧
      b = ∑ n ∈ s, ydDegProj K G V n b := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  exact exists_finset_sum_degProj b

/-- Functorial `K`-algebra morphism on `YDNicholsAlgebra` induced by a YD linear map. -/
noncomputable def ydNicholsMap [AddCommGroup W] [Module K W] [Module (MonoidAlgebra K G) W]
    [IsScalarTower K (MonoidAlgebra K G) W] [TauCeti.Comodule K (MonoidAlgebra K G) W]
    [YetterDrinfeldModule K G W] (f : V →ₗ[K] W)
    (hact : ∀ (g : G) (v : V), f (MonoidAlgebra.single g (1 : K) • v) =
      MonoidAlgebra.single g (1 : K) • f v)
    (hwt : ∀ (g : G) {v : V}, v ∈ weightSpace K G V g → f v ∈ weightSpace K G W g) :
    YDNicholsAlgebra K G V →ₐ[K] YDNicholsAlgebra K G W :=
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G W
  BraidedNicholsAlgebra.map (isBraidedLinearMap_of_ydHom f hact hwt)

@[simp] theorem ydNicholsMap_ι [AddCommGroup W] [Module K W] [Module (MonoidAlgebra K G) W]
    [IsScalarTower K (MonoidAlgebra K G) W] [TauCeti.Comodule K (MonoidAlgebra K G) W]
    [YetterDrinfeldModule K G W] (f : V →ₗ[K] W)
    (hact : ∀ (g : G) (v : V), f (MonoidAlgebra.single g (1 : K) • v) =
      MonoidAlgebra.single g (1 : K) • f v)
    (hwt : ∀ (g : G) {v : V}, v ∈ weightSpace K G V g → f v ∈ weightSpace K G W g) (v : V) :
    ydNicholsMap f hact hwt (ydι K G V v) = ydι K G W (f v) := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G W
  exact BraidedNicholsAlgebra.map_ι (isBraidedLinearMap_of_ydHom f hact hwt) v

theorem ydNicholsMap_single_one_smul [AddCommGroup W] [Module K W] [Module (MonoidAlgebra K G) W]
    [IsScalarTower K (MonoidAlgebra K G) W] [TauCeti.Comodule K (MonoidAlgebra K G) W]
    [YetterDrinfeldModule K G W] (f : V →ₗ[K] W)
    (hact : ∀ (g : G) (v : V), f (MonoidAlgebra.single g (1 : K) • v) =
      MonoidAlgebra.single g (1 : K) • f v)
    (hwt : ∀ (g : G) {v : V}, v ∈ weightSpace K G V g → f v ∈ weightSpace K G W g)
    (g : G) (b : YDNicholsAlgebra K G V) :
    ydNicholsMap f hact hwt (MonoidAlgebra.single g (1 : K) • b) =
      MonoidAlgebra.single g (1 : K) • ydNicholsMap f hact hwt b :=
  AlgHom.congr_fun
    (yd_algHom_ext_ι (f := (ydNicholsMap f hact hwt).comp (IsYDAlgebra.actAlgHom g))
      (g := (IsYDAlgebra.actAlgHom g).comp (ydNicholsMap f hact hwt))
      fun v ↦ by simp [hact]) b

theorem ydNicholsMap_mem_weightSpace [AddCommGroup W] [Module K W] [Module (MonoidAlgebra K G) W]
    [IsScalarTower K (MonoidAlgebra K G) W] [TauCeti.Comodule K (MonoidAlgebra K G) W]
    [YetterDrinfeldModule K G W] (f : V →ₗ[K] W)
    (hact : ∀ (g : G) (v : V), f (MonoidAlgebra.single g (1 : K) • v) =
      MonoidAlgebra.single g (1 : K) • f v)
    (hwt : ∀ (g : G) {v : V}, v ∈ weightSpace K G V g → f v ∈ weightSpace K G W g)
    (g : G) {b : YDNicholsAlgebra K G V} (hb : b ∈ weightSpace K G (YDNicholsAlgebra K G V) g) :
    ydNicholsMap f hact hwt b ∈ weightSpace K G (YDNicholsAlgebra K G W) g := by
  have heq : (IsYDAlgebra.coactAlgHom (K := K) (G := G)).comp (ydNicholsMap f hact hwt) =
      (Algebra.TensorProduct.map (ydNicholsMap f hact hwt) (AlgHom.id K (MonoidAlgebra K G))).comp
        (IsYDAlgebra.coactAlgHom (K := K) (G := G)) :=
    yd_algHom_ext_ι fun v ↦ by
      rw [← weightDecomposition_sum (R := K) (G := G) v, Finsupp.sum]
      simp_rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [weightDecomposition_apply]
      have hv := weightProj_mem_weightSpace (R := K) (G := G) k v
      simp only [AlgHom.comp_apply, ydNicholsMap_ι, IsYDAlgebra.coactAlgHom_apply,
        mem_weightSpace.mp (ydι_mem_weightSpace (hwt k hv)),
        mem_weightSpace.mp (ydι_mem_weightSpace hv),
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  rw [mem_weightSpace] at hb ⊢
  simpa [hb] using AlgHom.congr_fun heq b

theorem ydCounit_ydNicholsMap [AddCommGroup W] [Module K W] [Module (MonoidAlgebra K G) W]
    [IsScalarTower K (MonoidAlgebra K G) W] [TauCeti.Comodule K (MonoidAlgebra K G) W]
    [YetterDrinfeldModule K G W] (f : V →ₗ[K] W)
    (hact : ∀ (g : G) (v : V), f (MonoidAlgebra.single g (1 : K) • v) =
      MonoidAlgebra.single g (1 : K) • f v)
    (hwt : ∀ (g : G) {v : V}, v ∈ weightSpace K G V g → f v ∈ weightSpace K G W g)
    (b : YDNicholsAlgebra K G V) :
    ydCounit K G W (ydNicholsMap f hact hwt b) = ydCounit K G V b :=
  AlgHom.congr_fun
    (yd_algHom_ext_ι (f := (ydCounit K G W).comp (ydNicholsMap f hact hwt))
      (g := ydCounit K G V) fun v ↦ by simp) b

end YDWrappers

section BidegWrappers

variable {K G M₁ M₂ : Type*} [Field K] [Group G]
variable [AddCommGroup M₁] [Module K M₁] [Module (MonoidAlgebra K G) M₁]
variable [IsScalarTower K (MonoidAlgebra K G) M₁] [TauCeti.Comodule K (MonoidAlgebra K G) M₁]
variable [YetterDrinfeldModule K G M₁]
variable [AddCommGroup M₂] [Module K M₂] [Module (MonoidAlgebra K G) M₂]
variable [IsScalarTower K (MonoidAlgebra K G) M₂] [TauCeti.Comodule K (MonoidAlgebra K G) M₂]
variable [YetterDrinfeldModule K G M₂]

variable (K G M₁ M₂) in
/-- Homogeneous bidegree-`(p, q)` subspace of `YDNicholsAlgebra K G (M₁ × M₂)`. -/
noncomputable def ydBidegSpace (p q : ℕ) : Submodule K (YDNicholsAlgebra K G (M₁ × M₂)) :=
  bidegSpace K G M₁ M₂ p q

variable (K G M₁ M₂) in
/-- Homogeneous bidegree-`(p, q)` projection on `YDNicholsAlgebra K G (M₁ × M₂)`. -/
noncomputable def ydBidegProj (p q : ℕ) :
    YDNicholsAlgebra K G (M₁ × M₂) →ₗ[K] YDNicholsAlgebra K G (M₁ × M₂) :=
  bidegProj K G M₁ M₂ p q

theorem ydBidegProj_mem (p q : ℕ) (x : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydBidegProj K G M₁ M₂ p q x ∈ ydBidegSpace K G M₁ M₂ p q :=
  bidegProj_mem_bidegSpace p q x

@[simp] theorem ydBidegProj_of_mem {p q : ℕ} {x : YDNicholsAlgebra K G (M₁ × M₂)}
    (hx : x ∈ ydBidegSpace K G M₁ M₂ p q) : ydBidegProj K G M₁ M₂ p q x = x :=
  bidegProj_of_mem hx

theorem ydBidegProj_of_mem_of_ne {p₁ q₁ p₂ q₂ : ℕ} (hne : (p₁, q₁) ≠ (p₂, q₂))
    {x : YDNicholsAlgebra K G (M₁ × M₂)} (hx : x ∈ ydBidegSpace K G M₁ M₂ p₂ q₂) :
    ydBidegProj K G M₁ M₂ p₁ q₁ x = 0 :=
  bidegProj_of_mem_of_ne hne hx

theorem one_mem_ydBidegSpace : (1 : YDNicholsAlgebra K G (M₁ × M₂)) ∈ ydBidegSpace K G M₁ M₂ 0 0 :=
  one_mem_bidegSpace

theorem ydι_inl_mem_ydBidegSpace (v : M₁) :
    ydι K G (M₁ × M₂) (v, (0 : M₂)) ∈ ydBidegSpace K G M₁ M₂ 1 0 :=
  ι_inl_mem_bidegSpace v

theorem ydι_inr_mem_ydBidegSpace (w : M₂) :
    ydι K G (M₁ × M₂) ((0 : M₁), w) ∈ ydBidegSpace K G M₁ M₂ 0 1 :=
  ι_inr_mem_bidegSpace w

theorem mul_mem_ydBidegSpace {p₁ q₁ p₂ q₂ : ℕ} {x y : YDNicholsAlgebra K G (M₁ × M₂)}
    (hx : x ∈ ydBidegSpace K G M₁ M₂ p₁ q₁) (hy : y ∈ ydBidegSpace K G M₁ M₂ p₂ q₂) :
    x * y ∈ ydBidegSpace K G M₁ M₂ (p₁ + p₂) (q₁ + q₂) :=
  mul_mem_bidegSpace hx hy

theorem ydBidegSpace_le_ydDegSpace (p q : ℕ) :
    ydBidegSpace K G M₁ M₂ p q ≤ ydDegSpace K G (M₁ × M₂) (p + q) :=
  bidegSpace_le_degSpace p q

theorem single_one_smul_mem_ydBidegSpace {p q : ℕ} (g : G) {x : YDNicholsAlgebra K G (M₁ × M₂)}
    (hx : x ∈ ydBidegSpace K G M₁ M₂ p q) :
    MonoidAlgebra.single g (1 : K) • x ∈ ydBidegSpace K G M₁ M₂ p q :=
  (isYDSubmodule_bidegSpace (K := K) (G := G) (M₁ := M₁) (M₂ := M₂) p q).1 g hx

theorem weightProj_mem_ydBidegSpace {p q : ℕ} (g : G) {x : YDNicholsAlgebra K G (M₁ × M₂)}
    (hx : x ∈ ydBidegSpace K G M₁ M₂ p q) :
    weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) g x ∈ ydBidegSpace K G M₁ M₂ p q :=
  (isYDSubmodule_bidegSpace (K := K) (G := G) (M₁ := M₁) (M₂ := M₂) p q).2 g hx

theorem exists_finset_sum_ydBidegProj (x : YDNicholsAlgebra K G (M₁ × M₂)) :
    ∃ s : Finset (ℕ × ℕ), (∀ pq ∉ s, ydBidegProj K G M₁ M₂ pq.1 pq.2 x = 0) ∧
      x = ∑ pq ∈ s, ydBidegProj K G M₁ M₂ pq.1 pq.2 x :=
  exists_finset_sum_bidegProj x

end BidegWrappers

/-! ### 2. Descended Left Differential on `BraidedNicholsAlgebra` -/

section DescendedLeftDiff

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [BraidedVectorSpace K V]

variable (K V) in
/-- Descended left braided differential
`BraidedNicholsAlgebra K V →ₗ[K] V ⊗[K] BraidedNicholsAlgebra K V`. -/
noncomputable def nicholsLeftDiff :
    BraidedNicholsAlgebra K V →ₗ[K] V ⊗[K] BraidedNicholsAlgebra K V :=
  let f : TensorAlgebra K V →ₗ[K] V ⊗[K] BraidedNicholsAlgebra K V :=
    ((BraidedNicholsAlgebra.mk K V).toLinearMap.lTensor V) ∘ₗ leftDiff K V
  have hker : ∀ u ∈ (braidedNicholsIdeal K V).toAddSubgroup, f u = 0 := fun u hu ↦ by
    obtain ⟨η, hη⟩ := leftDiff_mem_tensor_radical (mem_braidedNicholsIdeal_iff.mp hu)
    change ((BraidedNicholsAlgebra.mk K V).toLinearMap.lTensor V) (leftDiff K V u) = 0
    rw [← hη]; clear hη
    induction η using TensorProduct.inductionOn with
    | tmul _ x => simp [BraidedNicholsAlgebra.mk_eq_zero_iff.mpr x.2]
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  { toFun := QuotientAddGroup.lift (braidedNicholsIdeal K V).toAddSubgroup f.toAddMonoidHom hker
    map_add' := map_add _
    map_smul' r x := by
      obtain ⟨u, rfl⟩ := BraidedNicholsAlgebra.mk_surjective x
      change f (r • u) = r • f u
      exact map_smul f r u }

@[simp] theorem nicholsLeftDiff_mk (u : TensorAlgebra K V) :
    nicholsLeftDiff K V (BraidedNicholsAlgebra.mk K V u) =
      ((BraidedNicholsAlgebra.mk K V).toLinearMap.lTensor V) (leftDiff K V u) := rfl

@[simp] theorem nicholsLeftDiff_one :
    nicholsLeftDiff K V (1 : BraidedNicholsAlgebra K V) = 0 := by
  rw [← map_one (BraidedNicholsAlgebra.mk K V), nicholsLeftDiff_mk, leftDiff_one, map_zero]

@[simp] theorem nicholsLeftDiff_algebraMap (r : K) :
    nicholsLeftDiff K V (algebraMap K (BraidedNicholsAlgebra K V) r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, nicholsLeftDiff_one, smul_zero]

@[simp] theorem nicholsLeftDiff_ι (v : V) :
    nicholsLeftDiff K V (BraidedNicholsAlgebra.ι K V v) = v ⊗ₜ[K] 1 := by
  rw [← BraidedNicholsAlgebra.mk_ι, nicholsLeftDiff_mk, leftDiff_ι, LinearMap.lTensor_tmul,
    AlgHom.toLinearMap_apply, map_one]

/-- Left braided Leibniz rule for `nicholsLeftDiff K V` on `ι v * b`. -/
theorem nicholsLeftDiff_ι_mul (v : V) (b : BraidedNicholsAlgebra K V) :
    nicholsLeftDiff K V (BraidedNicholsAlgebra.ι K V v * b) =
      v ⊗ₜ[K] b + braidStepAlg (BraidedNicholsAlgebra.ι K V) v (nicholsLeftDiff K V b) := by
  obtain ⟨u, rfl⟩ := BraidedNicholsAlgebra.mk_surjective b
  rw [← BraidedNicholsAlgebra.mk_ι, ← map_mul, nicholsLeftDiff_mk, leftDiff_mul, map_add]
  congr 1
  · rw [leftDiff_ι, LinearMap.lTensor_tmul, LinearMap.mulRight_apply, one_mul,
      LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply]
  · rw [braidShift_ι, nicholsLeftDiff_mk]
    induction leftDiff K V u using TensorProduct.inductionOn with
    | tmul w a =>
      simp only [braidStep_tmul, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
        braidStepAlg_tmul]
      induction BraidedVectorSpace.braid (v ⊗ₜ[K] w) using TensorProduct.inductionOn with
      | tmul _ _ =>
        simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, mulLeftV_tmul,
          AlgHom.toLinearMap_apply, map_mul, BraidedNicholsAlgebra.mk_ι, mulLeftAlg_tmul]
      | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- Descended braided skew derivation `evalDual φ ∘ nicholsLeftDiff K V`. -/
noncomputable def braidedNicholsSkewDeriv (φ : Module.Dual K V) :
    BraidedNicholsAlgebra K V →ₗ[K] BraidedNicholsAlgebra K V :=
  evalDual φ ∘ₗ nicholsLeftDiff K V

@[simp] theorem braidedNicholsSkewDeriv_mk (φ : Module.Dual K V) (u : TensorAlgebra K V) :
    braidedNicholsSkewDeriv φ (BraidedNicholsAlgebra.mk K V u) =
      BraidedNicholsAlgebra.mk K V (braidedSkewDeriv φ u) := by
  rw [braidedNicholsSkewDeriv, LinearMap.comp_apply, nicholsLeftDiff_mk, braidedSkewDeriv_apply]
  induction leftDiff K V u using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- Primitive-zero criterion on `BraidedNicholsAlgebra K V`: an element killed by both the counit
and the left differential is zero. -/
theorem eq_zero_of_counit_eq_zero_of_nicholsLeftDiff_eq_zero {b : BraidedNicholsAlgebra K V}
    (hε : BraidedNicholsAlgebra.counit K V b = 0) (hD : nicholsLeftDiff K V b = 0) : b = 0 := by
  obtain ⟨u, rfl⟩ := BraidedNicholsAlgebra.mk_surjective b
  rw [BraidedNicholsAlgebra.mk_eq_zero_iff]
  intro w
  induction w using List.reverseRecOn with
  | nil => simpa using hε
  | append_singleton w φ _ =>
    have hφ : BraidedNicholsAlgebra.mk K V (braidedSkewDeriv φ u) = 0 := by
      rw [← braidedNicholsSkewDeriv_mk, braidedNicholsSkewDeriv, LinearMap.comp_apply, hD,
        map_zero]
    rw [iteratedBraidedSkewDeriv_append, LinearMap.comp_apply, iteratedBraidedSkewDeriv_cons,
      iteratedBraidedSkewDeriv_nil, LinearMap.comp_id]
    exact (BraidedNicholsAlgebra.mk_eq_zero_iff.mp hφ) w

private theorem tensorMap_braidShift_aux [AddCommGroup W] [Module K W] [BraidedVectorSpace K W]
    {f : V →ₗ[K] W} (hf : IsBraidedLinearMap K f) (u : TensorAlgebra K V)
    (ξ : V ⊗[K] TensorAlgebra K V) :
    TensorProduct.map f (TensorAlgebra.map f).toLinearMap (braidShift K V u ξ) =
      braidShift K W (TensorAlgebra.map f u)
        (TensorProduct.map f (TensorAlgebra.map f).toLinearMap ξ) := by
  induction u using TensorAlgebra.induction generalizing ξ with
  | algebraMap _ => simp
  | ι v =>
    rw [braidShift_ι, TensorAlgebra.map_apply_ι, braidShift_ι]
    induction ξ using TensorProduct.inductionOn with
    | tmul w _ =>
      simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, braidStep_tmul,
        isBraidedLinearMap_iff_tmul.mp hf v w]
      induction BraidedVectorSpace.braid (v ⊗ₜ[K] w) using TensorProduct.inductionOn with
      | tmul _ _ => simp
      | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add, h₁, h₂]
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul _ _ ihx ihy => rw [braidShift_mul, map_mul, braidShift_mul, ihx, ihy]
  | add _ _ ihx ihy => simp [map_add, ihx, ihy]

/-- Functoriality of `nicholsLeftDiff` under any braided linear map. -/
theorem nicholsLeftDiff_map [AddCommGroup W] [Module K W] [BraidedVectorSpace K W]
    {f : V →ₗ[K] W} (hf : IsBraidedLinearMap K f) (b : BraidedNicholsAlgebra K V) :
    nicholsLeftDiff K W (BraidedNicholsAlgebra.map hf b) =
      TensorProduct.map f (BraidedNicholsAlgebra.map hf).toLinearMap (nicholsLeftDiff K V b) := by
  have hdiff : ∀ x : TensorAlgebra K V,
      TensorProduct.map f (TensorAlgebra.map f).toLinearMap (leftDiff K V x) =
        leftDiff K W (TensorAlgebra.map f x) := fun x ↦ by
    induction x using TensorAlgebra.induction with
    | algebraMap _ => simp
    | ι _ => simp
    | mul a _ iha ihb =>
      rw [leftDiff_mul, map_add, map_mul, leftDiff_mul, tensorMap_braidShift_aux hf, ihb]; congr 1
      rw [← iha]
      induction leftDiff K V a using TensorProduct.inductionOn with
      | tmul _ _ => simp
      | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | add _ _ iha ihb => simp [map_add, iha, ihb]
  obtain ⟨u, rfl⟩ := BraidedNicholsAlgebra.mk_surjective b
  rw [BraidedNicholsAlgebra.map_mk, nicholsLeftDiff_mk, nicholsLeftDiff_mk, ← hdiff u]
  induction leftDiff K V u using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

end DescendedLeftDiff

section YDLeftDiff

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
variable [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
variable [TauCeti.Comodule K (MonoidAlgebra K G) V] [YetterDrinfeldModule K G V]

variable (K G V) in
/-- Left braided differential on `YDNicholsAlgebra K G V`. -/
noncomputable def ydLeftDiff :
    YDNicholsAlgebra K G V →ₗ[K] V ⊗[K] YDNicholsAlgebra K G V :=
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  nicholsLeftDiff K V

@[simp] theorem ydLeftDiff_one : ydLeftDiff K G V (1 : YDNicholsAlgebra K G V) = 0 := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  exact nicholsLeftDiff_one

@[simp] theorem ydLeftDiff_ι (v : V) : ydLeftDiff K G V (ydι K G V v) = v ⊗ₜ[K] 1 := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  exact nicholsLeftDiff_ι v

theorem ydLeftDiff_ι_mul (v : V) (b : YDNicholsAlgebra K G V) :
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
    ydLeftDiff K G V (ydι K G V v * b) =
      v ⊗ₜ[K] b + braidStepAlg (ydι K G V) v (ydLeftDiff K G V b) := by
  intro _
  exact nicholsLeftDiff_ι_mul v b

theorem ydLeftDiff_single_one_smul (g : G) (b : YDNicholsAlgebra K G V) :
    ydLeftDiff K G V (MonoidAlgebra.single g (1 : K) • b) =
      TensorProduct.map (ydActEquiv K G V g).toLinearMap
        (ydActEquiv K G (YDNicholsAlgebra K G V) g).toLinearMap (ydLeftDiff K G V b) := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  rw [ydNichols_single_one_smul]
  have h := nicholsLeftDiff_map (isBraidedLinearMap_ydActEquiv (K := K) (G := G) (V := V) g) b
  have heq : ∀ t : V ⊗[K] YDNicholsAlgebra K G V,
      TensorProduct.map (ydActEquiv K G V g).toLinearMap
          (BraidedNicholsAlgebra.map
            (isBraidedLinearMap_ydActEquiv (K := K) (G := G) (V := V) g)).toLinearMap t =
        TensorProduct.map (ydActEquiv K G V g).toLinearMap
          (ydActEquiv K G (YDNicholsAlgebra K G V) g).toLinearMap t := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul _ _ =>
      simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearEquiv.coe_coe,
        ydActEquiv_apply, ydNichols_single_one_smul]
      rfl
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  exact h.trans (heq _)

theorem eq_zero_of_ydCounit_of_ydLeftDiff {b : YDNicholsAlgebra K G V}
    (hε : ydCounit K G V b = 0) (hD : ydLeftDiff K G V b = 0) : b = 0 := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  exact eq_zero_of_counit_eq_zero_of_nicholsLeftDiff_eq_zero hε hD

end YDLeftDiff

/-! ### 3. Braided Coproduct on `YDNicholsAlgebra` -/

section BraidedCoproduct

section DegSpanHelper

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private noncomputable def degSpan : ℕ → Submodule K (TensorAlgebra K V)
  | 0 => Submodule.span K {(1 : TensorAlgebra K V)}
  | n + 1 => Submodule.span K {x | ∃ (v : V) (u : TensorAlgebra K V),
      u ∈ degSpan n ∧ x = TensorAlgebra.ι K v * u}

private theorem algebraMap_mem_degSpan_zero (r : K) :
    algebraMap K (TensorAlgebra K V) r ∈ degSpan (K := K) (V := V) 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ r (Submodule.subset_span rfl)

private theorem ι_mul_mem_degSpan {n : ℕ} (v : V) {u : TensorAlgebra K V}
    (hu : u ∈ degSpan (K := K) (V := V) n) :
    TensorAlgebra.ι K v * u ∈ degSpan (K := K) (V := V) (n + 1) :=
  Submodule.subset_span ⟨v, u, hu, rfl⟩

private theorem mul_mem_degSpan {m n : ℕ} {x y : TensorAlgebra K V}
    (hx : x ∈ degSpan (K := K) (V := V) m) (hy : y ∈ degSpan (K := K) (V := V) n) :
    x * y ∈ degSpan (K := K) (V := V) (m + n) := by
  induction m generalizing x with
  | zero =>
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
      rw [add_mul]; exact Submodule.add_mem _ ha hb) (fun r _ _ ha ↦ by
      rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha) hx
    rintro _ rfl; simpa using hy
  | succ m ih =>
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
      rw [add_mul]; exact Submodule.add_mem _ ha hb) (fun r _ _ ha ↦ by
      rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha) hx
    rintro _ ⟨v, u, hu, rfl⟩
    rw [mul_assoc, Nat.succ_add]
    exact ι_mul_mem_degSpan v (ih hu)

private theorem degSpan_le_weightSpace (n : ℕ) :
    let _ := constWeightComodule K (Multiplicative ℤ) V (Multiplicative.ofAdd (1 : ℤ))
    let _ := tensorComodule K (Multiplicative ℤ) V
    degSpan (K := K) (V := V) n ≤
      weightSpace K (Multiplicative ℤ) (TensorAlgebra K V) (Multiplicative.ofAdd (n : ℤ)) := by
  intro _ _
  induction n with
  | zero =>
    refine Submodule.span_le.mpr ?_
    rintro _ rfl; exact one_mem_weightSpace_tensor
  | succ n ih =>
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, u, hu, rfl⟩
    have h := mul_mem_weightSpace_tensor
      (ι_mem_weightSpace_tensor (mem_weightSpace_constWeight K (Multiplicative ℤ) V _ v)) (ih hu)
    simpa [← ofAdd_add, Nat.cast_add, add_comm] using h

private theorem exists_finset_sum_degSpan (u : TensorAlgebra K V) :
    ∃ s : Finset ℕ, ∃ f : ℕ → TensorAlgebra K V,
      (∀ n ∈ s, f n ∈ degSpan (K := K) (V := V) n) ∧ u = ∑ n ∈ s, f n := by
  classical
  induction u using TensorAlgebra.induction with
  | algebraMap r =>
    exact ⟨{0}, fun _ ↦ algebraMap K (TensorAlgebra K V) r, fun n hn ↦ by
      rw [Finset.mem_singleton.mp hn]; exact algebraMap_mem_degSpan_zero r, by simp⟩
  | ι v =>
    refine ⟨{1}, fun _ ↦ TensorAlgebra.ι K v, fun n hn ↦ ?_, by simp⟩
    rw [Finset.mem_singleton.mp hn]
    have h1 : (1 : TensorAlgebra K V) ∈ degSpan (K := K) (V := V) 0 :=
      Submodule.subset_span (Set.mem_singleton (1 : TensorAlgebra K V))
    simpa using ι_mul_mem_degSpan v h1
  | add x y ihx ihy =>
    rcases ihx with ⟨sx, fx, hfx, rfl⟩; rcases ihy with ⟨sy, fy, hfy, rfl⟩
    refine ⟨sx ∪ sy, fun n ↦ (if n ∈ sx then fx n else 0) + (if n ∈ sy then fy n else 0),
      fun n _ ↦ Submodule.add_mem _
        (by split_ifs with h; exacts [hfx n h, Submodule.zero_mem _])
        (by split_ifs with h; exacts [hfy n h, Submodule.zero_mem _]), ?_⟩
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.union_inter_cancel_left, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.union_inter_cancel_right]
  | mul x y ihx ihy =>
    rcases ihx with ⟨sx, fx, hfx, rfl⟩; rcases ihy with ⟨sy, fy, hfy, rfl⟩
    let s := (sx ×ˢ sy).image fun p ↦ p.1 + p.2
    let f : ℕ → TensorAlgebra K V := fun k ↦
      ∑ p ∈ (sx ×ˢ sy).filter (fun p ↦ p.1 + p.2 = k), fx p.1 * fy p.2
    refine ⟨s, f, fun k _ ↦ Submodule.sum_mem _ fun p hp ↦ ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_product] at hp
      rw [← hp.2]
      exact mul_mem_degSpan (hfx p.1 hp.1.1) (hfy p.2 hp.1.2)
    · rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      exact (Finset.sum_fiberwise_of_maps_to (fun p hp ↦ Finset.mem_image_of_mem _ hp)
        (fun p : ℕ × ℕ ↦ fx p.1 * fy p.2)).symm

private theorem braidedSkewDeriv_mem_degSpan [BraidedVectorSpace K V] :
    ∀ n : ℕ, ∀ {u : TensorAlgebra K V}, u ∈ degSpan (K := K) (V := V) n →
      ∀ φ : Module.Dual K V,
        (n = 0 → braidedSkewDeriv φ u = 0) ∧
        (∀ m, n = m + 1 → braidedSkewDeriv φ u ∈ degSpan (K := K) (V := V) m) := by
  intro n
  induction n with
  | zero =>
    intro u hu φ
    refine ⟨fun _ ↦ ?_, fun _ h ↦ absurd h (Nat.zero_ne_add_one _)⟩
    refine Submodule.span_induction ?_ (map_zero _) (fun _ _ _ _ ha hb ↦ by
      rw [map_add, ha, hb, add_zero]) (fun _ _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hu
    rintro _ rfl; exact braidedSkewDeriv_one φ
  | succ n ih =>
    intro u hu φ
    refine ⟨fun h ↦ absurd h (Nat.succ_ne_zero _), fun m hm ↦ ?_⟩
    cases Nat.succ.inj hm
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun _ _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ ha) hu
    rintro _ ⟨v, x, hx, rfl⟩
    rw [braidedSkewDeriv_mul, braidedSkewDeriv_ι, ← Algebra.smul_def]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ hx) ?_
    let b := Module.Basis.ofVectorSpace K V
    obtain ⟨s, _, hdiff⟩ := tensor_eq_sum_basis_evalDual b (leftDiff K V x)
    rw [hdiff, braidShift_ι, map_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hcoeff : evalDual (b.coord i) (leftDiff K V x) = braidedSkewDeriv (b.coord i) x := rfl
    rw [hcoeff, braidStep_tmul]
    cases n with
    | zero =>
      rw [(ih hx (b.coord i)).1 rfl, TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
      exact Submodule.zero_mem _
    | succ k =>
      have hkx := (ih hx (b.coord i)).2 k rfl
      induction BraidedVectorSpace.braid (v ⊗ₜ[K] b i) using TensorProduct.inductionOn with
      | tmul w₁ w₂ =>
        simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, mulLeftV_tmul, evalDual_tmul]
        exact Submodule.smul_mem _ _ (ι_mul_mem_degSpan w₂ hkx)
      | add _ _ h₁ h₂ =>
        simp only [TensorProduct.add_tmul, map_add]
        exact Submodule.add_mem _ h₁ h₂

end DegSpanHelper

variable {K G V W : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
variable [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
variable [TauCeti.Comodule K (MonoidAlgebra K G) V] [YetterDrinfeldModule K G V]

variable (K G V) in
/-- Primitive generator map `V →ₗ[K] B ⊗_c B`, `v ↦ ι v ⊗ 1 + 1 ⊗ ι v`. -/
noncomputable def ydPrimMap :
    V →ₗ[K] BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V) :=
  (BraidedTensor.inl K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V)).toLinearMap.comp
      (ydι K G V) +
    (BraidedTensor.inr K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V)).toLinearMap.comp
      (ydι K G V)

@[simp] theorem ydPrimMap_apply (v : V) :
    ydPrimMap K G V v =
      BraidedTensor.btmul (ydι K G V v) 1 + BraidedTensor.btmul 1 (ydι K G V v) := rfl

private noncomputable def comulLeftDiff :
    BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V) →ₗ[K]
      V ⊗[K] BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V) :=
  ((BraidedTensor.toTensorEquiv K G (YDNicholsAlgebra K G V)
        (YDNicholsAlgebra K G V)).symm.toLinearMap.lTensor V) ∘ₗ
    (TensorProduct.assoc K V (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V)).toLinearMap ∘ₗ
    ((ydLeftDiff K G V).rTensor (YDNicholsAlgebra K G V)) ∘ₗ
    (BraidedTensor.toTensorEquiv K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V)).toLinearMap

private theorem comulLeftDiff_btmul (a b : YDNicholsAlgebra K G V) :
    comulLeftDiff (K := K) (G := G) (V := V) (BraidedTensor.btmul a b) =
      ((BraidedTensor.toTensorEquiv K G (YDNicholsAlgebra K G V)
          (YDNicholsAlgebra K G V)).symm.toLinearMap.lTensor V)
        ((TensorProduct.assoc K V (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V))
          (ydLeftDiff K G V a ⊗ₜ[K] b)) := rfl

private theorem comulLeftDiff_one :
    comulLeftDiff (K := K) (G := G) (V := V) 1 = 0 := by
  rw [BraidedTensor.one_def, comulLeftDiff_btmul, ydLeftDiff_one, TensorProduct.zero_tmul,
    map_zero, map_zero]

private theorem comulLeftDiff_ydPrimMap_mul (v : V)
    (x : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V)) :
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
    comulLeftDiff (K := K) (G := G) (V := V) (ydPrimMap K G V v * x) =
      v ⊗ₜ[K] x + braidStepAlg (ydPrimMap K G V) v (comulLeftDiff x) := by
  intro _
  let B := YDNicholsAlgebra K G V
  rw [← weightDecomposition_sum (R := K) (G := G) v, Finsupp.sum, map_sum, Finset.sum_mul,
    map_sum, TensorProduct.sum_tmul, map_sum, LinearMap.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [weightDecomposition_apply]
  have hv := weightProj_mem_weightSpace (R := K) (G := G) g v
  set vg := weightProj K G V g v
  have hbraid : ∀ (w : V) (z : BraidedTensor K G B B),
      braidStepAlg (ydPrimMap K G V) vg (w ⊗ₜ[K] z) =
        (MonoidAlgebra.single g (1 : K) • w) ⊗ₜ[K] (ydPrimMap K G V vg * z) := fun w z ↦ by
    rw [braidStepAlg_tmul]
    change ((mulLeftAlg (ydPrimMap K G V)).lTensor V)
      (TensorProduct.assoc K V V _ (ydBraid K G V (vg ⊗ₜ[K] w) ⊗ₜ[K] z)) = _
    rw [ydBraid_tmul_of_mem_weightSpace hv]; simp
  induction x using BraidedTensor.inductionOn with
  | add_case u₁ u₂ h₁ h₂ =>
    simp only [mul_add, map_add, TensorProduct.tmul_add, h₁, h₂]
    rw [add_add_add_comm]
  | btmul_case a b =>
    have hmul_ab : ∀ a' : B, ydPrimMap K G V vg * BraidedTensor.btmul a' b =
        BraidedTensor.btmul (ydι K G V vg * a') b +
          BraidedTensor.btmul (MonoidAlgebra.single g (1 : K) • a') (ydι K G V vg * b) :=
      fun a' ↦ by
        rw [ydPrimMap_apply, add_mul,
          BraidedTensor.btmul_mul_btmul_of_mem_weightSpace
            (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G)),
          single_one_one_smul, one_mul,
          BraidedTensor.btmul_mul_btmul_of_mem_weightSpace (ydι_mem_weightSpace hv), one_mul]
    rw [hmul_ab a, map_add, comulLeftDiff_btmul, comulLeftDiff_btmul, ydLeftDiff_ι_mul,
      ydLeftDiff_single_one_smul, TensorProduct.add_tmul, map_add, map_add, add_assoc]
    congr 1
    rw [comulLeftDiff_btmul]
    induction ydLeftDiff K G V a using TensorProduct.inductionOn with
    | tmul w a' =>
      simp only [braidStepAlg_tmul, TensorProduct.map_tmul, LinearEquiv.coe_coe,
        ydActEquiv_apply, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
        BraidedTensor.toTensorEquiv_symm_tmul]
      change ((BraidedTensor.toTensorEquiv K G B B).symm.toLinearMap.lTensor V)
          (TensorProduct.assoc K V B B (((mulLeftAlg (ydι K G V)).lTensor V)
            (TensorProduct.assoc K V V B (ydBraid K G V (vg ⊗ₜ[K] w) ⊗ₜ[K] a')) ⊗ₜ[K] b)) +
        (MonoidAlgebra.single g (1 : K) • w) ⊗ₜ[K]
          BraidedTensor.btmul (MonoidAlgebra.single g (1 : K) • a') (ydι K G V vg * b) =
        braidStepAlg (ydPrimMap K G V) vg (w ⊗ₜ[K] BraidedTensor.btmul a' b)
      rw [ydBraid_tmul_of_mem_weightSpace hv, hbraid w (BraidedTensor.btmul a' b), hmul_ab a']
      simp [TensorProduct.tmul_add]
    | add _ _ h₁ h₂ =>
      simp only [TensorProduct.add_tmul, map_add]
      rw [add_add_add_comm, h₁, h₂]

private theorem tensor_eq_zero_of_rightEval {M N : Type*}
    [AddCommMonoid M] [Module K M] [AddCommMonoid N] [Module K N] {t : M ⊗[K] N}
    (h : ∀ φ : Module.Dual K N, ((TensorProduct.rid K M).toLinearMap ∘ₗ φ.lTensor M) t = 0) :
    t = 0 := by
  let _ := Module.addCommMonoidToAddCommGroup K (M := M)
  let _ := Module.addCommMonoidToAddCommGroup K (M := N)
  let bN := Module.Basis.ofVectorSpace K N
  obtain ⟨s, _, hsum⟩ := tensor_eq_sum_basis_evalDual bN (TensorProduct.comm K M N t)
  have hcomp : ∀ (φ : Module.Dual K N) (y : M ⊗[K] N),
      evalDual φ (TensorProduct.comm K M N y) =
        ((TensorProduct.rid K M).toLinearMap ∘ₗ φ.lTensor M) y := fun φ y ↦ by
    induction y using TensorProduct.inductionOn with
    | tmul _ _ => simp
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  have h0 : TensorProduct.comm K M N t = 0 := by
    rw [hsum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hcomp, h, TensorProduct.tmul_zero]
  exact (TensorProduct.comm K M N).injective (by simpa using h0)

private theorem eq_zero_of_counitLeft_of_comulLeftDiff
    {x : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V)}
    (hε : BraidedTensor.counitLeft (ydCounit K G V) (ydCounit_single_one_smul (K := K) (G := G))
      x = 0)
    (hD : comulLeftDiff (K := K) (G := G) (V := V) x = 0) : x = 0 := by
  let B := YDNicholsAlgebra K G V
  let rightEval (φ : Module.Dual K B) : BraidedTensor K G B B →ₗ[K] B :=
    (TensorProduct.rid K B).toLinearMap ∘ₗ φ.lTensor B ∘ₗ
      (BraidedTensor.toTensorEquiv K G B B).toLinearMap
  have hre : ∀ (φ : Module.Dual K B) (a b : B), rightEval φ (BraidedTensor.btmul a b) = φ b • a :=
    fun _ _ _ ↦ rfl
  have hre_zero : ∀ φ : Module.Dual K B, rightEval φ x = 0 := fun φ ↦ by
    apply eq_zero_of_ydCounit_of_ydLeftDiff
    · have hc : ∀ y : BraidedTensor K G B B, ydCounit K G V (rightEval φ y) =
          φ (BraidedTensor.counitLeft (ydCounit K G V)
            (ydCounit_single_one_smul (K := K) (G := G)) y) := fun y ↦ by
        induction y using BraidedTensor.inductionOn with
        | btmul_case a b => simp [hre, mul_comm]
        | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      rw [hc x, hε, map_zero]
    · have hd : ∀ y : BraidedTensor K G B B, ydLeftDiff K G V (rightEval φ y) =
          ((rightEval φ).lTensor V) (comulLeftDiff y) := fun y ↦ by
        induction y using BraidedTensor.inductionOn with
        | btmul_case a b =>
          rw [hre, map_smul, comulLeftDiff_btmul]
          induction ydLeftDiff K G V a using TensorProduct.inductionOn with
          | tmul w a' => simp [hre, TensorProduct.tmul_smul]
          | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, smul_add, map_add, h₁, h₂]
        | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      rw [hd x, hD, map_zero]
  exact (BraidedTensor.toTensorEquiv K G B B).injective (by
    rw [map_zero]
    exact tensor_eq_zero_of_rightEval (K := K) fun φ ↦ hre_zero φ)

/-- The primitive lift `T(V) →ₐ[K] B ⊗_c B` vanishes on `braidedNicholsRadical K V`. -/
theorem lift_ydPrimMap_eq_zero_of_mem_radical {u : TensorAlgebra K V} :
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
    u ∈ braidedNicholsRadical K V → TensorAlgebra.lift K (ydPrimMap K G V) u = 0 := by
  intro _ hu
  let B := YDNicholsAlgebra K G V
  let F : TensorAlgebra K V →ₐ[K] BraidedTensor K G B B := TensorAlgebra.lift K (ydPrimMap K G V)
  let cL := BraidedTensor.counitLeft (G := G) (B := B) (ydCounit K G V)
    (ydCounit_single_one_smul (K := K) (G := G))
  have hcL : ∀ x : TensorAlgebra K V, cL (F x) = ydMk K G V x :=
    AlgHom.congr_fun (φ₁ := cL.comp F) (φ₂ := ydMk K G V) (TensorAlgebra.hom_ext
      (LinearMap.ext fun v ↦ by
        change cL (F (TensorAlgebra.ι K v)) = ydι K G V v
        simp [cL, F, ydPrimMap]))
  let actF : TensorAlgebra K V →ₐ[K] Module.End K
      (BraidedTensor K G B B × (V ⊗[K] BraidedTensor K G B B)) :=
    TensorAlgebra.lift K (diffStepAlg (ydPrimMap K G V))
  have hactF : ∀ (x : TensorAlgebra K V) (a : BraidedTensor K G B B),
      actF x (a, comulLeftDiff a) = (F x * a, comulLeftDiff (F x * a)) := by
    intro x
    induction x using TensorAlgebra.induction with
    | algebraMap _ =>
      intro a; ext
      · simp [actF, F, AlgHom.commutes, Algebra.smul_def]
      · simp only [actF, F, AlgHom.commutes, Module.algebraMap_end_apply, Prod.smul_snd]
        rw [← Algebra.smul_def, map_smul]
    | ι _ =>
      intro a; ext
      · simp [actF, F]
      · simp only [actF, F, TensorAlgebra.lift_ι_apply, diffStepAlg_apply]
        exact (comulLeftDiff_ydPrimMap_mul _ _).symm
    | mul x y ihx ihy =>
      intro a; rw [map_mul]; change actF x (actF y (a, comulLeftDiff a)) = _
      rw [ihy, ihx, ← mul_assoc, ← map_mul F]
    | add _ _ ihx ihy => intro a; simp [map_add, ihx, ihy, add_mul]
  have hinter : ∀ (x y : TensorAlgebra K V) (ξ : V ⊗[K] TensorAlgebra K V),
      (F (diffAction K V x (y, ξ)).1, (F.toLinearMap.lTensor V) (diffAction K V x (y, ξ)).2) =
        actF x (F y, (F.toLinearMap.lTensor V) ξ) := fun x ↦ by
    induction x using TensorAlgebra.induction with
    | algebraMap _ => intro _ _; ext <;> simp [diffAction_def, actF, AlgHom.commutes]
    | ι v =>
      intro _ ξ; ext
      · simp [diffAction_def, actF, F]
      · simp only [diffAction_def, actF, TensorAlgebra.lift_ι_apply, diffStepAlg_apply,
          map_add, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply]; congr 1
        induction ξ using TensorProduct.inductionOn with
        | tmul w _ =>
          simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, braidStepAlg_tmul]
          induction BraidedVectorSpace.braid (v ⊗ₜ[K] w) using TensorProduct.inductionOn with
          | tmul _ _ => simp [F]
          | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add, h₁, h₂]
        | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul a b iha ihb =>
      intro y ξ; rw [map_mul, map_mul]
      change (F (diffAction K V a (diffAction K V b (y, ξ))).1,
        (F.toLinearMap.lTensor V) (diffAction K V a (diffAction K V b (y, ξ))).2) =
        actF a (actF b (F y, (F.toLinearMap.lTensor V) ξ))
      rw [← ihb, iha]
    | add _ _ iha ihb => intro _ _; ext <;> simp [map_add, ← iha, ← ihb]
  have hDF : ∀ x : TensorAlgebra K V,
      comulLeftDiff (F x) = (F.toLinearMap.lTensor V) (leftDiff K V x) := fun x ↦ by
    have h1 := congrArg Prod.snd (hinter x 1 0)
    have h2 := congrArg Prod.snd (hactF x 1)
    simp only [map_one, map_zero, mul_one, comulLeftDiff_one] at h1 h2
    exact h2.symm.trans h1.symm
  have hderiv : ∀ (φ : Module.Dual K V) (x : TensorAlgebra K V),
      evalDual φ (comulLeftDiff (F x)) = F (braidedSkewDeriv φ x) := fun φ x ↦ by
    rw [hDF, braidedSkewDeriv_apply]
    induction leftDiff K V x using TensorProduct.inductionOn with
    | tmul _ _ => simp
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  have hhom : ∀ n : ℕ, ∀ {x : TensorAlgebra K V},
      x ∈ degSpan (K := K) (V := V) n → x ∈ braidedNicholsRadical K V → F x = 0 := by
    intro n
    induction n with
    | zero =>
      intro x hx hrad
      have hspan : ∃ r : K, x = algebraMap K (TensorAlgebra K V) r := by
        refine Submodule.span_induction ?_ ⟨0, by simp⟩
          (fun _ _ _ _ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ↦ ⟨r₁ + r₂, by simp [hr₁, hr₂]⟩)
          (fun c _ _ ⟨r, hr⟩ ↦ ⟨c * r, by simp [hr, Algebra.algebraMap_eq_smul_one, mul_smul]⟩) hx
        rintro _ rfl; exact ⟨1, by simp⟩
      rcases hspan with ⟨r, rfl⟩
      have hr : r = 0 := by
        simpa [TensorAlgebra.algebraMap_leftInverse] using
          algebraMapInv_eq_zero_of_mem_braidedNicholsRadical hrad
      simp [hr]
    | succ n ih =>
      intro x hx hrad
      refine eq_zero_of_counitLeft_of_comulLeftDiff ?_ ?_
      · rw [hcL]; exact BraidedNicholsAlgebra.mk_eq_zero_iff.mpr hrad
      · let bV := Module.Basis.ofVectorSpace K V
        obtain ⟨s, _, hsum⟩ := tensor_eq_sum_basis_evalDual bV (comulLeftDiff (F x))
        rw [hsum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [hderiv, ih ((braidedSkewDeriv_mem_degSpan (n + 1) hx (bV.coord i)).2 n rfl)
          (braidedSkewDeriv_mem_radical (bV.coord i) hrad), TensorProduct.tmul_zero]
  let _ := constWeightComodule K (Multiplicative ℤ) V (Multiplicative.ofAdd (1 : ℤ))
  let _ := tensorComodule K (Multiplicative ℤ) V
  obtain ⟨s, f, hf, hsum⟩ := exists_finset_sum_degSpan u
  have hfn : ∀ n ∈ s, f n = weightProj K (Multiplicative ℤ) (TensorAlgebra K V)
      (Multiplicative.ofAdd (n : ℤ)) u := fun n hn ↦ by
    rw [hsum, map_sum, Finset.sum_eq_single n]
    · exact (weightProj_of_mem (degSpan_le_weightSpace n (hf n hn))).symm
    · intro m hm hmn
      exact weightProj_of_mem_of_ne (fun heq ↦ hmn (Int.ofNat.inj
        (by simpa using congrArg Multiplicative.toAdd heq)).symm)
        (degSpan_le_weightSpace m (hf m hm))
    · intro habs; exact absurd hn habs
  rw [hsum, map_sum]
  refine Finset.sum_eq_zero fun n hn ↦ hhom n (hf n hn) ?_
  rw [hfn n hn]
  exact weightProj_mem_braidedNicholsRadical (isWeightPreservingBraiding_deg (K := K) (V := V)) _ hu

variable (K G V) in
/-- Braided coproduct `Δ : YDNicholsAlgebra K G V →ₐ[K] B ⊗_c B`. -/
noncomputable def ydComul :
    YDNicholsAlgebra K G V →ₐ[K]
      BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V) :=
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  BraidedNicholsAlgebra.lift (TensorAlgebra.lift K (ydPrimMap K G V))
    fun _ hu ↦ lift_ydPrimMap_eq_zero_of_mem_radical hu

@[simp] theorem ydComul_ι (v : V) :
    ydComul K G V (ydι K G V v) =
      BraidedTensor.btmul (ydι K G V v) 1 + BraidedTensor.btmul 1 (ydι K G V v) := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  change BraidedNicholsAlgebra.lift (TensorAlgebra.lift K (ydPrimMap K G V)) _
    (BraidedNicholsAlgebra.ι K V v) = _
  rw [BraidedNicholsAlgebra.lift_ι, TensorAlgebra.lift_ι_apply, ydPrimMap_apply]

theorem counitLeft_ydComul (b : YDNicholsAlgebra K G V) :
    BraidedTensor.counitLeft (ydCounit K G V) (ydCounit_single_one_smul (K := K) (G := G))
      (ydComul K G V b) = b :=
  AlgHom.congr_fun
    (yd_algHom_ext_ι
      (f := (BraidedTensor.counitLeft (ydCounit K G V)
        (ydCounit_single_one_smul (K := K) (G := G))).comp (ydComul K G V))
      (g := AlgHom.id K (YDNicholsAlgebra K G V)) fun v ↦ by simp) b

theorem counitRight_ydComul (b : YDNicholsAlgebra K G V) :
    BraidedTensor.counitRight (ydCounit K G V)
      (fun _ _ hg hb ↦ ydCounit_eq_zero_of_mem_weightSpace hg hb)
      (ydComul K G V b) = b :=
  AlgHom.congr_fun
    (yd_algHom_ext_ι
      (f := (BraidedTensor.counitRight (ydCounit K G V)
        (fun _ _ hg hb ↦ ydCounit_eq_zero_of_mem_weightSpace hg hb)).comp (ydComul K G V))
      (g := AlgHom.id K (YDNicholsAlgebra K G V)) fun v ↦ by simp) b

theorem ydComul_single_one_smul (g : G) (b : YDNicholsAlgebra K G V) :
    ydComul K G V (MonoidAlgebra.single g (1 : K) • b) =
      MonoidAlgebra.single g (1 : K) • ydComul K G V b :=
  AlgHom.congr_fun
    (yd_algHom_ext_ι (f := (ydComul K G V).comp (IsYDAlgebra.actAlgHom g))
      (g := (IsYDAlgebra.actAlgHom g).comp (ydComul K G V)) fun v ↦ by
        simp [IsYDAlgebra.smul_one]) b

theorem ydComul_mem_weightSpace {g : G} {b : YDNicholsAlgebra K G V}
    (hb : b ∈ weightSpace K G (YDNicholsAlgebra K G V) g) :
    ydComul K G V b ∈ weightSpace K G
      (BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V)) g := by
  have heq : (IsYDAlgebra.coactAlgHom (K := K) (G := G)).comp (ydComul K G V) =
      (Algebra.TensorProduct.map (ydComul K G V) (AlgHom.id K (MonoidAlgebra K G))).comp
        (IsYDAlgebra.coactAlgHom (K := K) (G := G)) :=
    yd_algHom_ext_ι fun v ↦ by
      rw [← weightDecomposition_sum (R := K) (G := G) v, Finsupp.sum]
      simp_rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [weightDecomposition_apply]
      have hv := weightProj_mem_weightSpace (R := K) (G := G) k v
      have h1 : BraidedTensor.btmul (K := K) (G := G)
            (ydι K G V (weightProj K G V k v)) (1 : YDNicholsAlgebra K G V) ∈
          weightSpace K G (BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V))
            k := by
        simpa using BraidedTensor.btmul_mem_weightSpace (ydι_mem_weightSpace hv)
          (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G) (A := YDNicholsAlgebra K G V))
      have h2 : BraidedTensor.btmul (K := K) (G := G)
            (1 : YDNicholsAlgebra K G V) (ydι K G V (weightProj K G V k v)) ∈
          weightSpace K G (BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V))
            k := by
        simpa using BraidedTensor.btmul_mem_weightSpace
          (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G) (A := YDNicholsAlgebra K G V))
          (ydι_mem_weightSpace hv)
      simp only [AlgHom.comp_apply, ydComul_ι, IsYDAlgebra.coactAlgHom_apply,
        mem_weightSpace.mp (Submodule.add_mem _ h1 h2), mem_weightSpace.mp (ydι_mem_weightSpace hv),
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  rw [mem_weightSpace] at hb ⊢
  simpa [hb] using AlgHom.congr_fun heq b

/-- Coassociativity of `ydComul`. -/
theorem ydComul_coassoc :
    (BraidedTensor.assoc K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V)
        (YDNicholsAlgebra K G V)).toAlgHom.comp
      ((BraidedTensor.map (ydComul K G V) (AlgHom.id K (YDNicholsAlgebra K G V))
        (ydComul_single_one_smul (K := K) (G := G))
        (fun _ _ h ↦ by simpa using h)).comp (ydComul K G V)) =
    (BraidedTensor.map (AlgHom.id K (YDNicholsAlgebra K G V)) (ydComul K G V)
      (fun _ _ ↦ by simp) (fun _ _ h ↦ ydComul_mem_weightSpace h)).comp (ydComul K G V) :=
  yd_algHom_ext_ι fun v ↦ by
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, ydComul_ι, map_add,
      BraidedTensor.map_btmul, map_one, AlgHom.id_apply, BraidedTensor.add_btmul,
      BraidedTensor.btmul_add, BraidedTensor.assoc_btmul, add_assoc]
    have h1 : (1 : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V)) =
        BraidedTensor.btmul 1 1 := BraidedTensor.one_def
    rw [h1, BraidedTensor.assoc_btmul]

/-- Naturality of `ydComul` under any YD linear map `f : V →ₗ[K] W`. -/
theorem ydComul_ydNicholsMap [AddCommGroup W] [Module K W] [Module (MonoidAlgebra K G) W]
    [IsScalarTower K (MonoidAlgebra K G) W] [TauCeti.Comodule K (MonoidAlgebra K G) W]
    [YetterDrinfeldModule K G W] (f : V →ₗ[K] W)
    (hact : ∀ (g : G) (v : V), f (MonoidAlgebra.single g (1 : K) • v) =
      MonoidAlgebra.single g (1 : K) • f v)
    (hwt : ∀ (g : G) {v : V}, v ∈ weightSpace K G V g → f v ∈ weightSpace K G W g) :
    (BraidedTensor.map (ydNicholsMap f hact hwt) (ydNicholsMap f hact hwt)
      (ydNicholsMap_single_one_smul f hact hwt)
      (ydNicholsMap_mem_weightSpace f hact hwt)).comp (ydComul K G V) =
    (ydComul K G W).comp (ydNicholsMap f hact hwt) :=
  yd_algHom_ext_ι fun v ↦ by simp

end BraidedCoproduct

/-! ### 4. Linear Tensor Operators -/

section TensorLinearOps

variable {K G A B A' B' : Type*} [CommRing K]
variable [AddCommMonoid A] [Module K A] [AddCommMonoid B] [Module K B]
variable [AddCommMonoid A'] [Module K A'] [AddCommMonoid B'] [Module K B']

/-- Functorial `K`-linear map `BraidedTensor K G A B →ₗ[K] BraidedTensor K G A' B'`. -/
noncomputable def btMapLin (f : A →ₗ[K] A') (h : B →ₗ[K] B') :
    BraidedTensor K G A B →ₗ[K] BraidedTensor K G A' B' :=
  (BraidedTensor.toTensorEquiv K G A' B').symm.toLinearMap ∘ₗ
    TensorProduct.map f h ∘ₗ (BraidedTensor.toTensorEquiv K G A B).toLinearMap

@[simp] theorem btMapLin_btmul (f : A →ₗ[K] A') (h : B →ₗ[K] B') (a : A) (b : B) :
    btMapLin (G := G) f h (BraidedTensor.btmul a b) = BraidedTensor.btmul (f a) (h b) := rfl

theorem btMapLin_comp {A'' B'' : Type*} [AddCommMonoid A''] [Module K A'']
    [AddCommMonoid B''] [Module K B''] (f₂ : A' →ₗ[K] A'') (h₂ : B' →ₗ[K] B'')
    (f₁ : A →ₗ[K] A') (h₁ : B →ₗ[K] B') :
    btMapLin (G := G) (f₂ ∘ₗ f₁) (h₂ ∘ₗ h₁) = btMapLin f₂ h₂ ∘ₗ btMapLin f₁ h₁ :=
  BraidedTensor.linearMap_ext fun _ _ ↦ rfl

/-- Multiplication collapse `BraidedTensor K G R R →ₗ[K] R`, `a ⊗ b ↦ a * b`. -/
noncomputable def btmulMul {R : Type*} [Semiring R] [Algebra K R] :
    BraidedTensor K G R R →ₗ[K] R :=
  LinearMap.mul' K R ∘ₗ (BraidedTensor.toTensorEquiv K G R R).toLinearMap

@[simp] theorem btmulMul_btmul {R : Type*} [Semiring R] [Algebra K R] (a b : R) :
    btmulMul (K := K) (G := G) (BraidedTensor.btmul a b) = a * b := rfl

variable (K G A B) in
/-- Linear associator equivalence
`BraidedTensor K G (BraidedTensor K G A B) C ≃ₗ[K] BraidedTensor K G A (BraidedTensor K G B C)`
for arbitrary `K`-modules. -/
noncomputable def btAssoc (C : Type*) [AddCommMonoid C] [Module K C] :
    BraidedTensor K G (BraidedTensor K G A B) C ≃ₗ[K]
      BraidedTensor K G A (BraidedTensor K G B C) :=
  (BraidedTensor.toTensorEquiv K G (BraidedTensor K G A B) C).trans
    ((TensorProduct.congr (BraidedTensor.toTensorEquiv K G A B) (LinearEquiv.refl K C)).trans
      ((TensorProduct.assoc K A B C).trans
        ((TensorProduct.congr (LinearEquiv.refl K A)
            (BraidedTensor.toTensorEquiv K G B C).symm).trans
          (BraidedTensor.toTensorEquiv K G A (BraidedTensor K G B C)).symm)))

@[simp] theorem btAssoc_btmul {C : Type*} [AddCommMonoid C] [Module K C]
    (a : A) (b : B) (c : C) :
    btAssoc K G A B C (BraidedTensor.btmul (BraidedTensor.btmul a b) c) =
      BraidedTensor.btmul a (BraidedTensor.btmul b c) := rfl

@[simp] theorem btAssoc_symm_btmul {C : Type*} [AddCommMonoid C] [Module K C]
    (a : A) (b : B) (c : C) :
    (btAssoc K G A B C).symm (BraidedTensor.btmul a (BraidedTensor.btmul b c)) =
      BraidedTensor.btmul (BraidedTensor.btmul a b) c := rfl

variable [Group G]

/-- Braided swap `BraidedTensor K G A B →ₗ[K] BraidedTensor K G B A`,
sending `a ⊗ b ↦ (g • b) ⊗ a` for `a ∈ A_g`. -/
noncomputable def btSwap [TauCeti.Comodule K (MonoidAlgebra K G) A]
    [Module (MonoidAlgebra K G) B] [IsScalarTower K (MonoidAlgebra K G) B] :
    BraidedTensor K G A B →ₗ[K] BraidedTensor K G B A :=
  (BraidedTensor.toTensorEquiv K G B A).symm.toLinearMap ∘ₗ
    ydSwap K G A B ∘ₗ (BraidedTensor.toTensorEquiv K G A B).toLinearMap

theorem btSwap_btmul_of_mem_weightSpace [TauCeti.Comodule K (MonoidAlgebra K G) A]
    [Module (MonoidAlgebra K G) B] [IsScalarTower K (MonoidAlgebra K G) B]
    {g : G} {a : A} (ha : a ∈ weightSpace K G A g) (b : B) :
    btSwap (K := K) (G := G) (BraidedTensor.btmul a b) =
      BraidedTensor.btmul (MonoidAlgebra.single g (1 : K) • b) a := by
  change (BraidedTensor.toTensorEquiv K G B A).symm (ydSwap K G A B (a ⊗ₜ[K] b)) = _
  rw [ydSwap_tmul_of_mem_weightSpace ha b]; rfl

/-- Middle braided swap
`BraidedTensor K G (BraidedTensor K G A₁ A₂) (BraidedTensor K G B₁ B₂) →ₗ[K]
 BraidedTensor K G (BraidedTensor K G A₁ B₁) (BraidedTensor K G A₂ B₂)`,
sending `(a₁ ⊗ a₂) ⊗ (b₁ ⊗ b₂) ↦ (a₁ ⊗ (g • b₁)) ⊗ (a₂ ⊗ b₂)` for `a₂ ∈ (A₂)_g`. -/
noncomputable def btMidSwap
    {A₁ A₂ B₁ B₂ : Type*}
    [AddCommMonoid A₁] [Module K A₁] [AddCommMonoid A₂] [Module K A₂]
    [AddCommMonoid B₁] [Module K B₁] [AddCommMonoid B₂] [Module K B₂]
    [TauCeti.Comodule K (MonoidAlgebra K G) A₂]
    [Module (MonoidAlgebra K G) B₁] [IsScalarTower K (MonoidAlgebra K G) B₁] :
    BraidedTensor K G (BraidedTensor K G A₁ A₂) (BraidedTensor K G B₁ B₂) →ₗ[K]
      BraidedTensor K G (BraidedTensor K G A₁ B₁) (BraidedTensor K G A₂ B₂) :=
  (btAssoc K G A₁ B₁ (BraidedTensor K G A₂ B₂)).symm.toLinearMap ∘ₗ
    btMapLin LinearMap.id
      ((btAssoc K G B₁ A₂ B₂).toLinearMap ∘ₗ
        btMapLin (btSwap (K := K) (G := G)) LinearMap.id ∘ₗ
        (btAssoc K G A₂ B₁ B₂).symm.toLinearMap) ∘ₗ
    (btAssoc K G A₁ A₂ (BraidedTensor K G B₁ B₂)).toLinearMap

theorem btMidSwap_btmul_of_mem_weightSpace
    {A₁ A₂ B₁ B₂ : Type*}
    [AddCommMonoid A₁] [Module K A₁] [AddCommMonoid A₂] [Module K A₂]
    [AddCommMonoid B₁] [Module K B₁] [AddCommMonoid B₂] [Module K B₂]
    [TauCeti.Comodule K (MonoidAlgebra K G) A₂]
    [Module (MonoidAlgebra K G) B₁] [IsScalarTower K (MonoidAlgebra K G) B₁]
    {g : G} {a₂ : A₂} (ha₂ : a₂ ∈ weightSpace K G A₂ g) (a₁ : A₁) (b₁ : B₁) (b₂ : B₂) :
    btMidSwap (K := K) (G := G)
      (BraidedTensor.btmul (BraidedTensor.btmul a₁ a₂) (BraidedTensor.btmul b₁ b₂)) =
      BraidedTensor.btmul (BraidedTensor.btmul a₁ (MonoidAlgebra.single g (1 : K) • b₁))
        (BraidedTensor.btmul a₂ b₂) := by
  simp only [btMidSwap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, btAssoc_btmul,
    btAssoc_symm_btmul, btMapLin_btmul, LinearMap.id_apply, btSwap_btmul_of_mem_weightSpace ha₂]

end TensorLinearOps

section BidegCoproduct

variable {K G M₁ M₂ : Type*} [Field K] [Group G]
variable [AddCommGroup M₁] [Module K M₁] [Module (MonoidAlgebra K G) M₁]
variable [IsScalarTower K (MonoidAlgebra K G) M₁] [TauCeti.Comodule K (MonoidAlgebra K G) M₁]
variable [YetterDrinfeldModule K G M₁]
variable [AddCommGroup M₂] [Module K M₂] [Module (MonoidAlgebra K G) M₂]
variable [IsScalarTower K (MonoidAlgebra K G) M₂] [TauCeti.Comodule K (MonoidAlgebra K G) M₂]
variable [YetterDrinfeldModule K G M₂]

variable (K G M₁ M₂) in
/-- Homogeneous `(p₁, q₁; p₂, q₂)`-bidegree projection on `B ⊗_c B` for `B = ℬ(M₁ × M₂)`. -/
noncomputable def bidegComp (p₁ q₁ p₂ q₂ : ℕ) :
    BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂)) →ₗ[K]
      BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂)) :=
  btMapLin (ydBidegProj K G M₁ M₂ p₁ q₁) (ydBidegProj K G M₁ M₂ p₂ q₂)

@[simp] theorem bidegComp_btmul (p₁ q₁ p₂ q₂ : ℕ) (a b : YDNicholsAlgebra K G (M₁ × M₂)) :
    bidegComp K G M₁ M₂ p₁ q₁ p₂ q₂ (BraidedTensor.btmul a b) =
      BraidedTensor.btmul (ydBidegProj K G M₁ M₂ p₁ q₁ a) (ydBidegProj K G M₁ M₂ p₂ q₂ b) := rfl

theorem ydComul_bidegSpace_sum {p q : ℕ} {x : YDNicholsAlgebra K G (M₁ × M₂)}
    (hx : x ∈ ydBidegSpace K G M₁ M₂ p q) :
    ydComul K G (M₁ × M₂) x =
      ∑ p₁ ∈ Finset.range (p + 1), ∑ q₁ ∈ Finset.range (q + 1),
        bidegComp K G M₁ M₂ p₁ q₁ (p - p₁) (q - q₁) (ydComul K G (M₁ × M₂) x) := by
  classical
  let B := YDNicholsAlgebra K G (M₁ × M₂)
  let S (a b : ℕ) : Submodule K (BraidedTensor K G B B) :=
    Submodule.span K {z | ∃ (p₁ q₁ p₂ q₂ : ℕ) (u v : B),
      p₁ + p₂ = a ∧ q₁ + q₂ = b ∧ u ∈ ydBidegSpace K G M₁ M₂ p₁ q₁ ∧
        v ∈ ydBidegSpace K G M₁ M₂ p₂ q₂ ∧ z = BraidedTensor.btmul u v}
  have hS_sum : ∀ (a b : ℕ) {z : BraidedTensor K G B B}, z ∈ S a b →
      z = ∑ p₁ ∈ Finset.range (a + 1), ∑ q₁ ∈ Finset.range (b + 1),
        bidegComp K G M₁ M₂ p₁ q₁ (a - p₁) (b - q₁) z := fun a b z hz ↦ by
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by
      simp only [map_add, Finset.sum_add_distrib, ← h₁, ← h₂]) (fun r _ _ h₁ ↦ by
      simp only [map_smul, ← Finset.smul_sum, ← h₁]) hz
    rintro _ ⟨p₁, q₁, p₂, q₂, u, v, hp, hq, hu, hv, rfl⟩
    rw [Finset.sum_eq_single p₁]
    · rw [Finset.sum_eq_single q₁]
      · have hp' : a - p₁ = p₂ := by omega
        have hq' : b - q₁ = q₂ := by omega
        rw [hp', hq', bidegComp_btmul, ydBidegProj_of_mem hu, ydBidegProj_of_mem hv]
      · intro k _ hkq
        rw [bidegComp_btmul, ydBidegProj_of_mem_of_ne (fun h ↦ hkq (congrArg Prod.snd h)) hu,
          BraidedTensor.zero_btmul]
      · intro hq1; exact absurd (Finset.mem_range.mpr (by omega)) hq1
    · intro k _ hkp
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [bidegComp_btmul, ydBidegProj_of_mem_of_ne (fun h ↦ hkp (congrArg Prod.fst h)) hu,
        BraidedTensor.zero_btmul]
    · intro hp1; exact absurd (Finset.mem_range.mpr (by omega)) hp1
  have hS_mul : ∀ {a₁ b₁ a₂ b₂ : ℕ} {z₁ z₂ : BraidedTensor K G B B},
      z₁ ∈ S a₁ b₁ → z₂ ∈ S a₂ b₂ → z₁ * z₂ ∈ S (a₁ + a₂) (b₁ + b₂) := by
    intro a₁ b₁ a₂ b₂ z₁ z₂ hz₁ hz₂
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by
      rw [add_mul]; exact Submodule.add_mem _ h₁ h₂) (fun r _ _ h₁ ↦ by
      rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h₁) hz₁
    rintro _ ⟨p₁, q₁, p₂, q₂, u₁, v₁, hp₁, hq₁, hu₁, hv₁, rfl⟩
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by
      rw [mul_add]; exact Submodule.add_mem _ h₁ h₂) (fun r _ _ h₁ ↦ by
      rw [mul_smul_comm]; exact Submodule.smul_mem _ r h₁) hz₂
    rintro _ ⟨r₁, s₁, r₂, s₂, u₂, v₂, hp₂, hq₂, hu₂, hv₂, rfl⟩
    rw [← weightDecomposition_sum (R := K) (G := G) v₁, Finsupp.sum, BraidedTensor.btmul_sum,
      Finset.sum_mul]
    refine Submodule.sum_mem _ fun g _ ↦ ?_
    rw [weightDecomposition_apply]
    have hv₁g := weightProj_mem_weightSpace (R := K) (G := G) g v₁
    rw [BraidedTensor.btmul_mul_btmul_of_mem_weightSpace hv₁g]
    exact Submodule.subset_span ⟨p₁ + r₁, q₁ + s₁, p₂ + r₂, q₂ + s₂, _, _, by omega, by omega,
      mul_mem_ydBidegSpace hu₁ (single_one_smul_mem_ydBidegSpace g hu₂),
      mul_mem_ydBidegSpace (weightProj_mem_ydBidegSpace g hv₁) hv₂, rfl⟩
  have hall : ∀ u : TensorAlgebra K (M₁ × M₂), ∀ a b,
      ydComul K G (M₁ × M₂) (ydBidegProj K G M₁ M₂ a b (ydMk K G (M₁ × M₂) u)) ∈ S a b := by
    intro u
    induction u using TensorAlgebra.induction with
    | algebraMap r =>
      intro a b
      have hr : ydMk K G (M₁ × M₂) (algebraMap K _ r) ∈ ydBidegSpace K G M₁ M₂ 0 0 := by
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r one_mem_ydBidegSpace
      by_cases hab : (a, b) = (0, 0)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
        rw [ydBidegProj_of_mem hr, AlgHom.commutes, AlgHom.commutes, BraidedTensor.algebraMap_apply]
        exact Submodule.subset_span ⟨0, 0, 0, 0, algebraMap K B r, 1, rfl, rfl, by
          rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r one_mem_ydBidegSpace,
          one_mem_ydBidegSpace, rfl⟩
      · rw [ydBidegProj_of_mem_of_ne hab hr, map_zero]; exact Submodule.zero_mem _
    | ι v =>
      intro a b
      have hsplit : v = (v.1, (0 : M₂)) + ((0 : M₁), v.2) := by ext <;> simp
      rw [ydMk_ι, hsplit, map_add, map_add, map_add]
      refine Submodule.add_mem _ ?_ ?_
      · by_cases hab : (a, b) = (1, 0)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
          rw [ydBidegProj_of_mem (ydι_inl_mem_ydBidegSpace v.1), ydComul_ι]
          exact Submodule.add_mem _
            (Submodule.subset_span ⟨1, 0, 0, 0, _, 1, rfl, rfl, ydι_inl_mem_ydBidegSpace v.1,
              one_mem_ydBidegSpace, rfl⟩)
            (Submodule.subset_span ⟨0, 0, 1, 0, 1, _, rfl, rfl, one_mem_ydBidegSpace,
              ydι_inl_mem_ydBidegSpace v.1, rfl⟩)
        · rw [ydBidegProj_of_mem_of_ne hab (ydι_inl_mem_ydBidegSpace v.1), map_zero]
          exact Submodule.zero_mem _
      · by_cases hab : (a, b) = (0, 1)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
          rw [ydBidegProj_of_mem (ydι_inr_mem_ydBidegSpace v.2), ydComul_ι]
          exact Submodule.add_mem _
            (Submodule.subset_span ⟨0, 1, 0, 0, _, 1, rfl, rfl, ydι_inr_mem_ydBidegSpace v.2,
              one_mem_ydBidegSpace, rfl⟩)
            (Submodule.subset_span ⟨0, 0, 0, 1, 1, _, rfl, rfl, one_mem_ydBidegSpace,
              ydι_inr_mem_ydBidegSpace v.2, rfl⟩)
        · rw [ydBidegProj_of_mem_of_ne hab (ydι_inr_mem_ydBidegSpace v.2), map_zero]
          exact Submodule.zero_mem _
    | add _ _ ihx ihy =>
      intro a b; rw [map_add, map_add, map_add]; exact Submodule.add_mem _ (ihx a b) (ihy a b)
    | mul x y ihx ihy =>
      intro a b
      rw [map_mul]
      obtain ⟨sx, _, hxsum⟩ := exists_finset_sum_ydBidegProj (ydMk K G (M₁ × M₂) x)
      obtain ⟨sy, _, hysum⟩ := exists_finset_sum_ydBidegProj (ydMk K G (M₁ × M₂) y)
      have hprod : ydBidegProj K G M₁ M₂ a b (ydMk K G (M₁ × M₂) x * ydMk K G (M₁ × M₂) y) =
          ∑ pq ∈ sx, ∑ rs ∈ sy, if (pq.1 + rs.1, pq.2 + rs.2) = (a, b) then
            ydBidegProj K G M₁ M₂ pq.1 pq.2 (ydMk K G (M₁ × M₂) x) *
              ydBidegProj K G M₁ M₂ rs.1 rs.2 (ydMk K G (M₁ × M₂) y) else 0 := by
        conv_lhs => rw [hxsum, hysum]
        rw [yd_sum_mul, map_sum]
        refine Finset.sum_congr rfl fun pq _ ↦ ?_
        rw [yd_mul_sum, map_sum]
        refine Finset.sum_congr rfl fun rs _ ↦ ?_
        have hmem := mul_mem_ydBidegSpace
          (ydBidegProj_mem pq.1 pq.2 (ydMk K G (M₁ × M₂) x))
          (ydBidegProj_mem rs.1 rs.2 (ydMk K G (M₁ × M₂) y))
        split_ifs with h
        · obtain ⟨h1, h2⟩ := Prod.mk.inj h
          rw [← h1, ← h2, ydBidegProj_of_mem hmem]
        · exact ydBidegProj_of_mem_of_ne (Ne.symm h) hmem
      rw [hprod, map_sum]
      refine Submodule.sum_mem _ fun pq _ ↦ ?_
      rw [map_sum]
      refine Submodule.sum_mem _ fun rs _ ↦ ?_
      split_ifs with h
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h
        rw [map_mul, ← h1, ← h2]
        exact hS_mul (ihx pq.1 pq.2) (ihy rs.1 rs.2)
      · rw [map_zero]; exact Submodule.zero_mem _
  obtain ⟨u, rfl⟩ := ydMk_surjective (K := K) (G := G) (V := M₁ × M₂) x
  exact hS_sum p q (by simpa [ydBidegProj_of_mem hx] using hall u p q)

end BidegCoproduct

end NicholsAlgebra
