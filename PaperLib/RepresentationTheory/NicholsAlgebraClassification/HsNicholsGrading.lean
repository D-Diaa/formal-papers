module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.NicholsComodule
public import TauCeti.Algebra.Coalgebra.Comodule.Product

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Yetter–Drinfeld Algebra Structure and Gradings on Nichols Algebras

Canonical `G`-Yetter–Drinfeld algebra structure on `YDNicholsAlgebra K G V`, canonical `ℕ`-grading
on `BraidedNicholsAlgebra K V`, and product YD module with `ℕ²`-grading on
`YDNicholsAlgebra K G (M₁ × M₂)`.

## Main declarations

- `NicholsAlgebra.IsYDAlgebra`, `NicholsAlgebra.ydNicholsModule`,
  `NicholsAlgebra.ydNicholsComodule`, `NicholsAlgebra.ydNicholsYetterDrinfeld`,
  `NicholsAlgebra.ydNicholsIsYDAlgebra`.
- `NicholsAlgebra.degComodule`, `NicholsAlgebra.degSpace`, `NicholsAlgebra.degProj`.
- `NicholsAlgebra.prodYDComodule`, `NicholsAlgebra.prodYetterDrinfeld`,
  `NicholsAlgebra.bidegComodule`, `NicholsAlgebra.bidegSpace`, `NicholsAlgebra.bidegProj`.

## Source correspondence

- Heckenberger–Schneider, *Proc. London Math. Soc.* (3) 101 (2010), 623–654, §2–§3.
-/

@[expose] public section

open scoped Quandles TensorProduct
open TauCeti.Comodule (weightSpace weightProj weightDecomposition weightDecomposition_sum
  weightDecomposition_apply weightProj_mem_weightSpace weightProj_of_mem weightProj_of_mem_of_ne
  mem_weightSpace coact_weightProj tmul_mem_weightSpace_tensor)

namespace NicholsAlgebra

/-! ### 2. Group Yetter–Drinfeld Algebra Structure on `YDNicholsAlgebra` -/

/-- A `K`-algebra equipped with a group Yetter–Drinfeld structure compatible with multiplication
and unit. -/
class IsYDAlgebra (K G A : Type*) [CommSemiring K] [Group G] [Semiring A] [Algebra K A]
    [Module (MonoidAlgebra K G) A] [IsScalarTower K (MonoidAlgebra K G) A]
    [TauCeti.Comodule K (MonoidAlgebra K G) A] [YetterDrinfeldModule K G A] : Prop where
  /-- The multiplicative identity has group degree `1`. -/
  one_mem_weightSpace : (1 : A) ∈ weightSpace K G A 1
  /-- Multiplication multiplies group degrees. -/
  mul_mem_weightSpace : ∀ {g h : G} {x y : A},
    x ∈ weightSpace K G A g → y ∈ weightSpace K G A h → x * y ∈ weightSpace K G A (g * h)
  /-- The group acts trivially on `1`. -/
  smul_one : ∀ g : G, MonoidAlgebra.single g (1 : K) • (1 : A) = 1
  /-- The group acts by algebra automorphisms. -/
  smul_mul : ∀ (g : G) (x y : A),
    MonoidAlgebra.single g (1 : K) • (x * y) =
      (MonoidAlgebra.single g (1 : K) • x) * (MonoidAlgebra.single g (1 : K) • y)

section YDNicholsAlgebraStructure

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
variable [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
variable [TauCeti.Comodule K (MonoidAlgebra K G) V] [YetterDrinfeldModule K G V]

/-- The Yetter–Drinfeld braiding on `V` preserves `G`-weights. -/
theorem isWeightPreservingBraiding_yd :
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
    IsWeightPreservingBraiding K G V := by
  intro _
  let _ := TauCeti.Comodule.tensor (R := K) (C := MonoidAlgebra K G) (M := V) (N := V)
  intro a b v w hv hw
  change ydBraid K G V (v ⊗ₜ[K] w) ∈ weightSpace K G (V ⊗[K] V) (a * b)
  rw [ydBraid_tmul_of_mem_weightSpace hv]
  have h := tmul_mem_weightSpace_tensor (ydAct_mem_weightSpace a b hw) hv
  simpa [conjAct_apply, inv_mul_cancel_right] using h

/-- Every group element acts as a braided linear automorphism of a Yetter–Drinfeld module. -/
theorem isBraidedLinearMap_ydActEquiv (g : G) :
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
    IsBraidedLinearMap K (ydActEquiv K G V g).toLinearMap := by
  intro _
  rw [isBraidedLinearMap_iff]
  refine tensor_ext_weight_left (G := G) fun h _ w hv ↦ ?_
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe, ydActEquiv_apply]
  change ydBraid K G V _ = TensorProduct.map (ydActEquiv K G V g).toLinearMap
    (ydActEquiv K G V g).toLinearMap (ydBraid K G V _)
  rw [ydBraid_tmul_of_mem_weightSpace (ydAct_mem_weightSpace g h hv),
    ydBraid_tmul_of_mem_weightSpace hv, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    ydActEquiv_apply, ydActEquiv_apply, ← mul_smul, ← mul_smul, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, one_mul, conjAct_apply, inv_mul_cancel_right]

variable (K G V) in
/-- Action of `G` by `K`-algebra automorphisms on `YDNicholsAlgebra K G V`. -/
noncomputable def ydNicholsActHom :
    G →* (YDNicholsAlgebra K G V ≃ₐ[K] YDNicholsAlgebra K G V) where
  toFun g :=
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
    BraidedNicholsAlgebra.mapEquiv (ydActEquiv K G V g) (isBraidedLinearMap_ydActEquiv g)
  map_one' := by
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
    ext b; obtain ⟨u, rfl⟩ := BraidedNicholsAlgebra.mk_surjective b
    change BraidedNicholsAlgebra.map (isBraidedLinearMap_ydActEquiv (K := K) (G := G) (V := V) 1)
      (BraidedNicholsAlgebra.mk K V u) = BraidedNicholsAlgebra.mk K V u
    induction u using TensorAlgebra.induction with
    | algebraMap _ => simp
    | ι v =>
      rw [BraidedNicholsAlgebra.mk_ι, BraidedNicholsAlgebra.map_ι, LinearEquiv.coe_coe,
        ydActEquiv_apply, single_one_one_smul]
    | mul _ _ ih₁ ih₂ => rw [map_mul, map_mul, ih₁, ih₂]
    | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
  map_mul' a b := by
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
    ext x; obtain ⟨u, rfl⟩ := BraidedNicholsAlgebra.mk_surjective x
    change BraidedNicholsAlgebra.map (isBraidedLinearMap_ydActEquiv (a * b))
      (BraidedNicholsAlgebra.mk K V u) =
      BraidedNicholsAlgebra.map (isBraidedLinearMap_ydActEquiv a)
        (BraidedNicholsAlgebra.map (isBraidedLinearMap_ydActEquiv b)
          (BraidedNicholsAlgebra.mk K V u))
    induction u using TensorAlgebra.induction with
    | algebraMap _ => simp
    | ι v =>
      simp [BraidedNicholsAlgebra.map_ι, ← mul_smul, MonoidAlgebra.single_mul_single]
    | mul _ _ ih₁ ih₂ => simp [map_mul, ih₁, ih₂]
    | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

/-- Representation `K[G] →ₐ[K] End_K(YDNicholsAlgebra K G V)` inducing `ydNicholsModule`. -/
noncomputable def ydNicholsRepAlgHom :
    MonoidAlgebra K G →ₐ[K] Module.End K (YDNicholsAlgebra K G V) :=
  MonoidAlgebra.lift K (Module.End K (YDNicholsAlgebra K G V)) G
    { toFun := fun g ↦ (ydNicholsActHom K G V g).toLinearMap
      map_one' := by ext x; simp
      map_mul' := fun a b ↦ by
        ext x; exact AlgEquiv.congr_fun (map_mul (ydNicholsActHom K G V) a b) x }

variable (K G V) in
/-- Canonical `MonoidAlgebra K G`-module structure on `YDNicholsAlgebra K G V`. -/
@[instance_reducible] noncomputable def ydNicholsModule :
    Module (MonoidAlgebra K G) (YDNicholsAlgebra K G V) :=
  Module.compHom (YDNicholsAlgebra K G V) (ydNicholsRepAlgHom (K := K) (G := G) (V := V)).toRingHom

theorem ydNichols_single_one_smul (g : G) (b : YDNicholsAlgebra K G V) :
    let _ := ydNicholsModule K G V
    MonoidAlgebra.single g (1 : K) • b = ydNicholsActHom K G V g b := by
  intro _
  change ydNicholsRepAlgHom (MonoidAlgebra.single g (1 : K)) b = _
  simp [ydNicholsRepAlgHom]

theorem ydNichols_smul_ι (g : G) (v : V) :
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
    let _ := ydNicholsModule K G V
    MonoidAlgebra.single g (1 : K) • BraidedNicholsAlgebra.ι K V v =
      BraidedNicholsAlgebra.ι K V (MonoidAlgebra.single g (1 : K) • v) := by
  intro _ _
  rw [ydNichols_single_one_smul]
  exact BraidedNicholsAlgebra.map_ι (isBraidedLinearMap_ydActEquiv g) v

variable (K G V) in
/-- `IsScalarTower K (MonoidAlgebra K G) (YDNicholsAlgebra K G V)`. -/
lemma ydNicholsIsScalarTower :
    let _ := ydNicholsModule K G V
    IsScalarTower K (MonoidAlgebra K G) (YDNicholsAlgebra K G V) := by
  intro _
  refine ⟨fun r a b ↦ ?_⟩
  change ydNicholsRepAlgHom (r • a) b = r • ydNicholsRepAlgHom a b
  rw [map_smul]; rfl

variable (K G V) in
/-- Canonical `TauCeti.Comodule K (MonoidAlgebra K G)` structure on `YDNicholsAlgebra K G V`. -/
@[instance_reducible] noncomputable def ydNicholsComodule :
    TauCeti.Comodule K (MonoidAlgebra K G) (YDNicholsAlgebra K G V) :=
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  nicholsComodule K G V (isWeightPreservingBraiding_yd (K := K) (G := G) (V := V))

variable (K G V) in
/-- `YDNicholsAlgebra K G V` is a group Yetter–Drinfeld module over `K[G]`. -/
lemma ydNicholsYetterDrinfeld :
    let _ := ydNicholsModule K G V
    let _ := ydNicholsIsScalarTower K G V
    let _ := ydNicholsComodule K G V
    YetterDrinfeldModule K G (YDNicholsAlgebra K G V) := by
  intro _ _ _
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  refine ⟨fun g h b hb ↦ ?_⟩
  let hwp := isWeightPreservingBraiding_yd (K := K) (G := G) (V := V)
  let conjAlg : MonoidAlgebra K G →ₐ[K] MonoidAlgebra K G :=
    MonoidAlgebra.mapDomainAlgHom K K
      { toFun := conjAct g
        map_one' := by simp [conjAct_apply]
        map_mul' := fun a c ↦ by simp [conjAct_apply] }
  let lhs : YDNicholsAlgebra K G V →ₐ[K] YDNicholsAlgebra K G V ⊗[K] MonoidAlgebra K G :=
    (nicholsCoact K G V hwp).comp (ydNicholsActHom K G V g).toAlgHom
  let rhs : YDNicholsAlgebra K G V →ₐ[K] YDNicholsAlgebra K G V ⊗[K] MonoidAlgebra K G :=
    (Algebra.TensorProduct.map (ydNicholsActHom K G V g).toAlgHom conjAlg).comp
      (nicholsCoact K G V hwp)
  have heq : lhs = rhs := by
    apply BraidedNicholsAlgebra.algHom_ext
    apply TensorAlgebra.hom_ext
    refine LinearMap.ext fun v ↦ ?_
    rw [← weightDecomposition_sum (R := K) (G := G) v, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [weightDecomposition_apply]
    have hv := weightProj_mem_weightSpace (R := K) (G := G) k v
    have hgv := ydAct_mem_weightSpace g k hv
    have hact : ydNicholsActHom K G V g (BraidedNicholsAlgebra.ι K V (weightProj K G V k v)) =
        BraidedNicholsAlgebra.ι K V (MonoidAlgebra.single g (1 : K) • weightProj K G V k v) :=
      BraidedNicholsAlgebra.map_ι (isBraidedLinearMap_ydActEquiv g) _
    change nicholsCoact K G V hwp
        (ydNicholsActHom K G V g (BraidedNicholsAlgebra.ι K V (weightProj K G V k v))) =
      Algebra.TensorProduct.map (ydNicholsActHom K G V g).toAlgHom conjAlg
        (nicholsCoact K G V hwp (BraidedNicholsAlgebra.ι K V (weightProj K G V k v)))
    rw [hact, nicholsCoact_ι_of_mem hwp hgv, nicholsCoact_ι_of_mem hwp hv,
      Algebra.TensorProduct.map_tmul]
    change _ = ydNicholsActHom K G V g _ ⊗ₜ[K] _
    rw [hact]
    congr 1
    simp [conjAlg, MonoidAlgebra.mapDomainAlgHom_apply]; rfl
  rw [mem_weightSpace] at hb ⊢
  rw [ydNichols_single_one_smul]
  change lhs b = _
  rw [heq]
  change Algebra.TensorProduct.map (ydNicholsActHom K G V g).toAlgHom conjAlg
    (TauCeti.Comodule.coact b) = _
  rw [hb, Algebra.TensorProduct.map_tmul]
  simp [conjAlg, MonoidAlgebra.mapDomainAlgHom_apply]; rfl

variable (K G V) in
/-- `YDNicholsAlgebra K G V` is a group Yetter–Drinfeld algebra over `K[G]`. -/
lemma ydNicholsIsYDAlgebra :
    let _ := ydNicholsModule K G V
    let _ := ydNicholsIsScalarTower K G V
    let _ := ydNicholsComodule K G V
    let _ := ydNicholsYetterDrinfeld K G V
    IsYDAlgebra K G (YDNicholsAlgebra K G V) := by
  intro _ _ _ _
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  let hwp := isWeightPreservingBraiding_yd (K := K) (G := G) (V := V)
  exact
    { one_mem_weightSpace := one_mem_weightSpace_nichols hwp
      mul_mem_weightSpace := fun hx hy ↦ mul_mem_weightSpace_nichols hwp hx hy
      smul_one := fun g ↦ by rw [ydNichols_single_one_smul, map_one]
      smul_mul := fun g x y ↦ by simp [ydNichols_single_one_smul] }

end YDNicholsAlgebraStructure

/-! ### 3. Canonical `ℕ`-Grading and Product `ℕ²`-Grading -/

section DegreeGrading

variable (K M V : Type*) [CommSemiring K] [Monoid M] [AddCommMonoid V] [Module K V]

/-- Constant-weight `K[M]`-comodule structure on `V` concentrated at weight `m₀ : M`. -/
@[instance_reducible] noncomputable def constWeightComodule (m₀ : M) :
    TauCeti.Comodule K (MonoidAlgebra K M) V where
  coact := (TensorProduct.mk K V (MonoidAlgebra K M)).flip (MonoidAlgebra.single m₀ (1 : K))
  coassoc := LinearMap.ext fun v ↦ by simp
  lTensor_counit_comp_coact := LinearMap.ext fun v ↦ by simp

omit [Monoid M] in
theorem mem_weightSpace_constWeight (m₀ : M) (v : V) :
    let _ := constWeightComodule K M V m₀
    v ∈ weightSpace K M V m₀ := by
  intro _; rw [mem_weightSpace]; rfl

omit [Monoid M] in
theorem weightSpace_constWeight_of_ne {m₀ m : M} (hne : m ≠ m₀) :
    let _ := constWeightComodule K M V m₀
    weightSpace K M V m = ⊥ := by
  intro _
  refine eq_bot_iff.mpr fun v hv ↦ ?_
  have h0 := weightProj_of_mem_of_ne hne (mem_weightSpace_constWeight K M V m₀ v)
  rwa [weightProj_of_mem hv] at h0

end DegreeGrading

section NatGrading

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [BraidedVectorSpace K V]

/-- The braiding on `V` preserves the constant degree-`1` grading. -/
theorem isWeightPreservingBraiding_deg :
    let _ := constWeightComodule K (Multiplicative ℤ) V (Multiplicative.ofAdd (1 : ℤ))
    IsWeightPreservingBraiding K (Multiplicative ℤ) V := by
  intro _
  let _ := TauCeti.Comodule.tensor (R := K) (C := MonoidAlgebra K (Multiplicative ℤ))
    (M := V) (N := V)
  intro a b v w hv hw
  by_cases ha : a = Multiplicative.ofAdd (1 : ℤ)
  · by_cases hb : b = Multiplicative.ofAdd (1 : ℤ)
    · subst ha hb
      induction BraidedVectorSpace.braid (v ⊗ₜ[K] w) using TensorProduct.inductionOn with
      | tmul x y =>
        exact tmul_mem_weightSpace_tensor
          (mem_weightSpace_constWeight K (Multiplicative ℤ) V _ x)
          (mem_weightSpace_constWeight K (Multiplicative ℤ) V _ y)
      | add _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
    · have hw0 : w = 0 := by
        rwa [weightSpace_constWeight_of_ne K (Multiplicative ℤ) V hb, Submodule.mem_bot] at hw
      simp [hw0]
  · have hv0 : v = 0 := by
      rwa [weightSpace_constWeight_of_ne K (Multiplicative ℤ) V ha, Submodule.mem_bot] at hv
    simp [hv0]

variable (K V) in
/-- Canonical `Multiplicative ℤ`-comodule encoding the `ℕ`-grading on
`BraidedNicholsAlgebra K V`. -/
@[instance_reducible] noncomputable def degComodule :
    TauCeti.Comodule K (MonoidAlgebra K (Multiplicative ℤ)) (BraidedNicholsAlgebra K V) :=
  let _ := constWeightComodule K (Multiplicative ℤ) V (Multiplicative.ofAdd (1 : ℤ))
  nicholsComodule K (Multiplicative ℤ) V (isWeightPreservingBraiding_deg (K := K) (V := V))

variable (K V) in
/-- Homogeneous degree-`n` subspace of `BraidedNicholsAlgebra K V`. -/
noncomputable def degSpace (n : ℕ) : Submodule K (BraidedNicholsAlgebra K V) :=
  let _ := degComodule K V
  weightSpace K (Multiplicative ℤ) (BraidedNicholsAlgebra K V) (Multiplicative.ofAdd (n : ℤ))

variable (K V) in
/-- Homogeneous degree-`n` projection on `BraidedNicholsAlgebra K V`. -/
noncomputable def degProj (n : ℕ) :
    BraidedNicholsAlgebra K V →ₗ[K] BraidedNicholsAlgebra K V :=
  let _ := degComodule K V
  weightProj K (Multiplicative ℤ) (BraidedNicholsAlgebra K V) (Multiplicative.ofAdd (n : ℤ))

theorem one_mem_degSpace : (1 : BraidedNicholsAlgebra K V) ∈ degSpace K V 0 := by
  let _ := constWeightComodule K (Multiplicative ℤ) V (Multiplicative.ofAdd (1 : ℤ))
  exact one_mem_weightSpace_nichols (isWeightPreservingBraiding_deg (K := K) (V := V))

theorem ι_mem_degSpace (v : V) : BraidedNicholsAlgebra.ι K V v ∈ degSpace K V 1 := by
  let _ := constWeightComodule K (Multiplicative ℤ) V (Multiplicative.ofAdd (1 : ℤ))
  exact ι_mem_weightSpace_nichols (isWeightPreservingBraiding_deg (K := K) (V := V))
    (mem_weightSpace_constWeight K (Multiplicative ℤ) V _ v)

theorem mul_mem_degSpace {m n : ℕ} {x y : BraidedNicholsAlgebra K V}
    (hx : x ∈ degSpace K V m) (hy : y ∈ degSpace K V n) :
    x * y ∈ degSpace K V (m + n) := by
  let _ := constWeightComodule K (Multiplicative ℤ) V (Multiplicative.ofAdd (1 : ℤ))
  have h := mul_mem_weightSpace_nichols (isWeightPreservingBraiding_deg (K := K) (V := V)) hx hy
  simpa [degSpace, ← ofAdd_add, Nat.cast_add] using h

theorem degProj_mem_degSpace (n : ℕ) (b : BraidedNicholsAlgebra K V) :
    degProj K V n b ∈ degSpace K V n := by
  let _ := degComodule K V
  exact weightProj_mem_weightSpace (R := K) (G := Multiplicative ℤ) _ b

@[simp] theorem degProj_of_mem {n : ℕ} {b : BraidedNicholsAlgebra K V}
    (hb : b ∈ degSpace K V n) : degProj K V n b = b := by
  let _ := degComodule K V
  exact weightProj_of_mem hb

theorem degProj_of_mem_of_ne {m n : ℕ} (hmn : m ≠ n) {b : BraidedNicholsAlgebra K V}
    (hb : b ∈ degSpace K V n) : degProj K V m b = 0 := by
  let _ := degComodule K V
  exact weightProj_of_mem_of_ne (fun h ↦ hmn (by
    have := congrArg Multiplicative.toAdd h; exact Int.ofNat.inj this)) hb

@[simp] theorem degProj_one_zero : degProj K V 0 (1 : BraidedNicholsAlgebra K V) = 1 :=
  degProj_of_mem one_mem_degSpace

@[simp] theorem degProj_ι_one (v : V) :
    degProj K V 1 (BraidedNicholsAlgebra.ι K V v) = BraidedNicholsAlgebra.ι K V v :=
  degProj_of_mem (ι_mem_degSpace v)

omit [BraidedVectorSpace K V] in
private theorem tensor_deg_decomposition (u : TensorAlgebra K V) :
    let _ := constWeightComodule K (Multiplicative ℤ) V (Multiplicative.ofAdd (1 : ℤ))
    let _ := tensorComodule K (Multiplicative ℤ) V
    ∃ (r : K) (v : V) (h : TensorAlgebra K V),
      (∀ z : ℤ, z < 2 → weightProj K (Multiplicative ℤ) (TensorAlgebra K V)
        (Multiplicative.ofAdd z) h = 0) ∧
      u = algebraMap K (TensorAlgebra K V) r + TensorAlgebra.ι K v + h := by
  intro _ _
  have hS : ∀ x y : TensorAlgebra K V,
      (∀ z : ℤ, z < 0 → weightProj K (Multiplicative ℤ) (TensorAlgebra K V)
        (Multiplicative.ofAdd z) x = 0) →
      (∀ z : ℤ, z < 0 → weightProj K (Multiplicative ℤ) (TensorAlgebra K V)
        (Multiplicative.ofAdd z) y = 0) →
      ∀ (k₁ k₂ : ℤ),
        (∀ z : ℤ, z < k₁ → weightProj K (Multiplicative ℤ) (TensorAlgebra K V)
          (Multiplicative.ofAdd z) x = 0) →
        (∀ z : ℤ, z < k₂ → weightProj K (Multiplicative ℤ) (TensorAlgebra K V)
          (Multiplicative.ofAdd z) y = 0) →
        ∀ z : ℤ, z < k₁ + k₂ → weightProj K (Multiplicative ℤ) (TensorAlgebra K V)
          (Multiplicative.ofAdd z) (x * y) = 0 := by
    intro x y _ _ k₁ k₂ hx hy z hz
    rw [← weightDecomposition_sum (R := K) (G := Multiplicative ℤ) x,
      ← weightDecomposition_sum (R := K) (G := Multiplicative ℤ) y,
      Finsupp.sum, Finsupp.sum, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    rw [weightDecomposition_apply, weightDecomposition_apply]
    have ha_ge : k₁ ≤ Multiplicative.toAdd a := by
      by_contra hlt; push Not at hlt
      exact Finsupp.mem_support_iff.mp ha (by
        rw [weightDecomposition_apply]; exact hx (Multiplicative.toAdd a) hlt)
    have hb_ge : k₂ ≤ Multiplicative.toAdd b := by
      by_contra hlt; push Not at hlt
      exact Finsupp.mem_support_iff.mp hb (by
        rw [weightDecomposition_apply]; exact hy (Multiplicative.toAdd b) hlt)
    refine weightProj_of_mem_of_ne (fun heq ↦ ?_)
      (mul_mem_weightSpace_tensor
        (weightProj_mem_weightSpace (R := K) (G := Multiplicative ℤ) a x)
        (weightProj_mem_weightSpace (R := K) (G := Multiplicative ℤ) b y))
    have hsum : z = Multiplicative.toAdd a + Multiplicative.toAdd b := by
      simpa [toAdd_mul] using congrArg Multiplicative.toAdd heq
    omega
  induction u using TensorAlgebra.induction with
  | algebraMap r => exact ⟨r, 0, 0, fun _ _ ↦ map_zero _, by simp⟩
  | ι v => exact ⟨0, v, 0, fun _ _ ↦ map_zero _, by simp⟩
  | add x y ihx ihy =>
    rcases ihx with ⟨r₁, v₁, h₁, hh₁, rfl⟩; rcases ihy with ⟨r₂, v₂, h₂, hh₂, rfl⟩
    refine ⟨r₁ + r₂, v₁ + v₂, h₁ + h₂, fun z hz ↦ by rw [map_add, hh₁ z hz, hh₂ z hz, add_zero],
      ?_⟩
    simp only [map_add]; abel
  | mul x y ihx ihy =>
    rcases ihx with ⟨r₁, v₁, h₁, hh₁, rfl⟩; rcases ihy with ⟨r₂, v₂, h₂, hh₂, rfl⟩
    have hge0 : ∀ {w : TensorAlgebra K V},
        (∀ z : ℤ, z < 2 → weightProj K (Multiplicative ℤ) (TensorAlgebra K V)
          (Multiplicative.ofAdd z) w = 0) →
        ∀ z : ℤ, z < 0 → weightProj K (Multiplicative ℤ) (TensorAlgebra K V)
          (Multiplicative.ofAdd z) w = 0 := fun hw z hz ↦ hw z (by omega)
    have hι_lt1 : ∀ (v : V) (z : ℤ), z < 1 →
        weightProj K (Multiplicative ℤ) (TensorAlgebra K V) (Multiplicative.ofAdd z)
          (TensorAlgebra.ι K v) = 0 := fun v z hz ↦
      weightProj_of_mem_of_ne (fun h ↦ by
        have h' : z = 1 := by simpa using congrArg Multiplicative.toAdd h
        omega)
        (ι_mem_weightSpace_tensor (mem_weightSpace_constWeight K (Multiplicative ℤ) V _ v))
    have hι_lt0 : ∀ (v : V) (z : ℤ), z < 0 →
        weightProj K (Multiplicative ℤ) (TensorAlgebra K V) (Multiplicative.ofAdd z)
          (TensorAlgebra.ι K v) = 0 := fun v z hz ↦ hι_lt1 v z (by omega)
    refine ⟨r₁ * r₂, r₁ • v₂ + r₂ • v₁,
      algebraMap K _ r₁ * h₂ + TensorAlgebra.ι K v₁ * TensorAlgebra.ι K v₂ +
        TensorAlgebra.ι K v₁ * h₂ + h₁ * algebraMap K _ r₂ + h₁ * TensorAlgebra.ι K v₂ + h₁ * h₂,
      fun z hz ↦ ?_, ?_⟩
    · simp only [map_add]
      have h_a : weightProj K (Multiplicative ℤ) (TensorAlgebra K V) (Multiplicative.ofAdd z)
          (algebraMap K _ r₁ * h₂) = 0 := by
        rw [← Algebra.smul_def, map_smul, hh₂ z hz, smul_zero]
      have h_b : weightProj K (Multiplicative ℤ) (TensorAlgebra K V) (Multiplicative.ofAdd z)
          (TensorAlgebra.ι K v₁ * TensorAlgebra.ι K v₂) = 0 :=
        hS _ _ (hι_lt0 v₁) (hι_lt0 v₂) 1 1 (hι_lt1 v₁) (hι_lt1 v₂) z hz
      have h_c : weightProj K (Multiplicative ℤ) (TensorAlgebra K V) (Multiplicative.ofAdd z)
          (TensorAlgebra.ι K v₁ * h₂) = 0 :=
        hS _ _ (hι_lt0 v₁) (hge0 hh₂) 1 2 (hι_lt1 v₁) hh₂ z (by omega)
      have h_d : weightProj K (Multiplicative ℤ) (TensorAlgebra K V) (Multiplicative.ofAdd z)
          (h₁ * algebraMap K _ r₂) = 0 := by
        rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, hh₁ z hz, smul_zero]
      have h_e : weightProj K (Multiplicative ℤ) (TensorAlgebra K V) (Multiplicative.ofAdd z)
          (h₁ * TensorAlgebra.ι K v₂) = 0 :=
        hS _ _ (hge0 hh₁) (hι_lt0 v₂) 2 1 hh₁ (hι_lt1 v₂) z (by omega)
      have h_f : weightProj K (Multiplicative ℤ) (TensorAlgebra K V) (Multiplicative.ofAdd z)
          (h₁ * h₂) = 0 :=
        hS _ _ (hge0 hh₁) (hge0 hh₂) 2 2 hh₁ hh₂ z (by omega)
      rw [h_a, h_b, h_c, h_d, h_e, h_f]; simp
    · simp only [map_mul, map_add, map_smul, add_mul, mul_add, Algebra.smul_def,
        Algebra.commutes (r := r₂)]
      abel

private theorem nichols_low_deg_decomposition (b : BraidedNicholsAlgebra K V) :
    let _ := degComodule K V
    ∃ (r : K) (v : V) (h : BraidedNicholsAlgebra K V),
      (∀ z : ℤ, z < 2 → weightProj K (Multiplicative ℤ) (BraidedNicholsAlgebra K V)
        (Multiplicative.ofAdd z) h = 0) ∧
      BraidedNicholsAlgebra.counit K V h = 0 ∧
      b = algebraMap K (BraidedNicholsAlgebra K V) r + BraidedNicholsAlgebra.ι K V v + h := by
  intro _
  let _ := constWeightComodule K (Multiplicative ℤ) V (Multiplicative.ofAdd (1 : ℤ))
  let _ := tensorComodule K (Multiplicative ℤ) V
  obtain ⟨u, rfl⟩ := BraidedNicholsAlgebra.mk_surjective b
  obtain ⟨r, v, h, hh, rfl⟩ := tensor_deg_decomposition (K := K) (V := V) u
  refine ⟨r, v, BraidedNicholsAlgebra.mk K V h, fun z hz ↦ ?_, ?_, by simp⟩
  · rw [← mk_weightProj_nichols (isWeightPreservingBraiding_deg (K := K) (V := V)), hh z hz,
      map_zero]
  · rw [BraidedNicholsAlgebra.counit_mk, ← (algebraMapInv_weightProj_tensor (1 : Multiplicative ℤ)
      h).1 rfl]
    change TensorAlgebra.algebraMapInv (weightProj K (Multiplicative ℤ) (TensorAlgebra K V)
      (Multiplicative.ofAdd (0 : ℤ)) h) = 0
    rw [hh 0 (by decide), map_zero]

theorem degProj_zero_eq_counit (b : BraidedNicholsAlgebra K V) :
    degProj K V 0 b =
      algebraMap K (BraidedNicholsAlgebra K V) (BraidedNicholsAlgebra.counit K V b) := by
  let _ := degComodule K V
  obtain ⟨r, v, h, hh, hε, rfl⟩ := nichols_low_deg_decomposition (K := K) (V := V) b
  have hr : algebraMap K (BraidedNicholsAlgebra K V) r ∈ degSpace K V 0 := by
    rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r one_mem_degSpace
  simp only [map_add, degProj_of_mem hr,
    degProj_of_mem_of_ne (m := 0) (by decide) (ι_mem_degSpace v),
    show degProj K V 0 h = 0 from hh 0 (by decide), add_zero,
    BraidedNicholsAlgebra.counit_algebraMap, BraidedNicholsAlgebra.counit_ι, hε]

theorem degSpace_one_eq_range_ι :
    degSpace K V 1 = LinearMap.range (BraidedNicholsAlgebra.ι K V) := by
  let _ := degComodule K V
  refine le_antisymm ?_ (LinearMap.range_le_iff_comap.mpr
    (eq_top_iff.mpr fun v _ ↦ ι_mem_degSpace v))
  intro b hb
  obtain ⟨r, v, h, hh, _, rfl⟩ := nichols_low_deg_decomposition (K := K) (V := V) b
  have hr : algebraMap K (BraidedNicholsAlgebra K V) r ∈ degSpace K V 0 := by
    rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r one_mem_degSpace
  refine ⟨v, ?_⟩
  have h1 := degProj_of_mem hb
  simp only [map_add, degProj_of_mem_of_ne (m := 1) (by decide) hr, degProj_ι_one,
    show degProj K V 1 h = 0 from hh 1 (by decide), zero_add, add_zero] at h1
  exact h1

theorem deg_weightProj_neg_eq_zero {z : ℤ} (hz : z < 0) (b : BraidedNicholsAlgebra K V) :
    let _ := degComodule K V
    weightProj K (Multiplicative ℤ) (BraidedNicholsAlgebra K V) (Multiplicative.ofAdd z) b = 0 := by
  intro _
  obtain ⟨r, v, h, hh, _, rfl⟩ := nichols_low_deg_decomposition (K := K) (V := V) b
  have hr : algebraMap K (BraidedNicholsAlgebra K V) r ∈ degSpace K V 0 := by
    rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r one_mem_degSpace
  have h0 : weightProj K (Multiplicative ℤ) (BraidedNicholsAlgebra K V) (Multiplicative.ofAdd z)
      (algebraMap K (BraidedNicholsAlgebra K V) r) = 0 :=
    weightProj_of_mem_of_ne (fun heq ↦ by
      have h' := congrArg Multiplicative.toAdd heq
      simp only [toAdd_ofAdd, Nat.cast_zero] at h'
      omega) hr
  have h1 : weightProj K (Multiplicative ℤ) (BraidedNicholsAlgebra K V) (Multiplicative.ofAdd z)
      (BraidedNicholsAlgebra.ι K V v) = 0 :=
    weightProj_of_mem_of_ne (fun heq ↦ by
      have h' := congrArg Multiplicative.toAdd heq
      simp only [toAdd_ofAdd, Nat.cast_one] at h'
      omega) (ι_mem_degSpace v)
  simp only [map_add, h0, h1, hh z (by omega), add_zero]

theorem exists_finset_sum_degProj (b : BraidedNicholsAlgebra K V) :
    ∃ s : Finset ℕ, (∀ n ∉ s, degProj K V n b = 0) ∧ b = ∑ n ∈ s, degProj K V n b := by
  classical
  let _ := degComodule K V
  let supp := (weightDecomposition K (Multiplicative ℤ) (BraidedNicholsAlgebra K V) b).support
  refine ⟨supp.image (fun m ↦ (Multiplicative.toAdd m).toNat), fun n hn ↦ ?_, ?_⟩
  · by_contra hne
    have hmem : Multiplicative.ofAdd (n : ℤ) ∈ supp :=
      Finsupp.mem_support_iff.mpr (by simpa [weightDecomposition_apply, degProj] using hne)
    exact hn (Finset.mem_image.mpr ⟨Multiplicative.ofAdd (n : ℤ), hmem, by simp⟩)
  · conv_lhs => rw [← weightDecomposition_sum (R := K) (G := Multiplicative ℤ) b, Finsupp.sum]
    have hnn : ∀ m ∈ supp, 0 ≤ Multiplicative.toAdd m := fun m hm ↦ by
      by_contra hlt; push Not at hlt
      exact Finsupp.mem_support_iff.mp hm (by
        rw [weightDecomposition_apply]
        exact deg_weightProj_neg_eq_zero hlt b)
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [weightDecomposition_apply]
      have hcast : ((Multiplicative.toAdd m).toNat : ℤ) = Multiplicative.toAdd m :=
        Int.toNat_of_nonneg (hnn m hm)
      have hm_eq : Multiplicative.ofAdd ((Multiplicative.toAdd m).toNat : ℤ) = m := by
        rw [hcast]; exact ofAdd_toAdd m
      change weightProj K (Multiplicative ℤ) (BraidedNicholsAlgebra K V) m b =
        weightProj K (Multiplicative ℤ) (BraidedNicholsAlgebra K V)
          (Multiplicative.ofAdd ((Multiplicative.toAdd m).toNat : ℤ)) b
      rw [hm_eq]
    · intro a ha b' hb' hab
      have h1 := Int.toNat_of_nonneg (hnn a ha)
      have h2 := Int.toNat_of_nonneg (hnn b' hb')
      dsimp at hab
      apply Multiplicative.toAdd.injective
      omega

end NatGrading

section ProductYDAndBideg

variable {K G M₁ M₂ : Type*} [Field K] [Group G]
variable [AddCommGroup M₁] [Module K M₁] [Module (MonoidAlgebra K G) M₁]
variable [IsScalarTower K (MonoidAlgebra K G) M₁] [TauCeti.Comodule K (MonoidAlgebra K G) M₁]
variable [YetterDrinfeldModule K G M₁]
variable [AddCommGroup M₂] [Module K M₂] [Module (MonoidAlgebra K G) M₂]
variable [IsScalarTower K (MonoidAlgebra K G) M₂] [TauCeti.Comodule K (MonoidAlgebra K G) M₂]
variable [YetterDrinfeldModule K G M₂]

variable (K G M₁ M₂) in
/-- Direct-sum `K[G]`-comodule structure on `M₁ × M₂`. -/
@[instance_reducible] noncomputable def prodYDComodule :
    TauCeti.Comodule K (MonoidAlgebra K G) (M₁ × M₂) :=
  TauCeti.Comodule.Prod

omit [Group G] [Module (MonoidAlgebra K G) M₁] [IsScalarTower K (MonoidAlgebra K G) M₁]
  [YetterDrinfeldModule K G M₁] [Module (MonoidAlgebra K G) M₂]
  [IsScalarTower K (MonoidAlgebra K G) M₂] [YetterDrinfeldModule K G M₂] in
theorem mem_weightSpace_prod_iff {g : G} {x : M₁ × M₂} :
    x ∈ (let _ := prodYDComodule K G M₁ M₂; weightSpace K G (M₁ × M₂) g) ↔
      x.1 ∈ weightSpace K G M₁ g ∧ x.2 ∈ weightSpace K G M₂ g := by
  let _ := prodYDComodule K G M₁ M₂
  constructor
  · intro hx
    exact ⟨(TauCeti.Comodule.prodFst (R := K) (C := MonoidAlgebra K G)
        (M := M₁) (N := M₂)).map_mem_weightSpace hx,
      (TauCeti.Comodule.prodSnd (R := K) (C := MonoidAlgebra K G)
        (M := M₁) (N := M₂)).map_mem_weightSpace hx⟩
  · rintro ⟨h1, h2⟩
    rw [mem_weightSpace]
    change TauCeti.Comodule.prodCoact x = _
    rw [TauCeti.Comodule.prodCoact_apply, mem_weightSpace.mp h1, mem_weightSpace.mp h2,
      TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply, ← TensorProduct.add_tmul]
    congr 1; ext <;> simp

variable (K G M₁ M₂) in
/-- Direct-sum `YetterDrinfeldModule K G` structure on `M₁ × M₂`. -/
lemma prodYetterDrinfeld :
    let _ := prodYDComodule K G M₁ M₂
    YetterDrinfeldModule K G (M₁ × M₂) := by
  intro _
  refine ⟨fun g h x hx ↦ ?_⟩
  rw [mem_weightSpace_prod_iff] at hx ⊢
  exact ⟨ydAct_mem_weightSpace g h hx.1, ydAct_mem_weightSpace g h hx.2⟩

omit [Group G] [Module (MonoidAlgebra K G) M₁] [IsScalarTower K (MonoidAlgebra K G) M₁]
  [TauCeti.Comodule K (MonoidAlgebra K G) M₁] [YetterDrinfeldModule K G M₁]
  [Module (MonoidAlgebra K G) M₂] [IsScalarTower K (MonoidAlgebra K G) M₂]
  [TauCeti.Comodule K (MonoidAlgebra K G) M₂] [YetterDrinfeldModule K G M₂] in
variable (K M₁ M₂) in
/-- Base `Multiplicative (ℤ × ℤ)`-comodule on `M₁ × M₂` placing `M₁` in `(1,0)` and `M₂` in
`(0,1)`. -/
@[instance_reducible] noncomputable def prodBidegComoduleBase :
    TauCeti.Comodule K (MonoidAlgebra K (Multiplicative (ℤ × ℤ))) (M₁ × M₂) :=
  let _ := constWeightComodule K (Multiplicative (ℤ × ℤ)) M₁ (Multiplicative.ofAdd (1, 0))
  let _ := constWeightComodule K (Multiplicative (ℤ × ℤ)) M₂ (Multiplicative.ofAdd (0, 1))
  TauCeti.Comodule.Prod

private theorem mem_weightSpace_prodBideg_iff {c : Multiplicative (ℤ × ℤ)} {u : M₁ × M₂} :
    u ∈ (let _ := prodBidegComoduleBase K M₁ M₂
      weightSpace K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) c) ↔
      (c ≠ Multiplicative.ofAdd (1, 0) → u.1 = 0) ∧
      (c ≠ Multiplicative.ofAdd (0, 1) → u.2 = 0) := by
  let _ := prodBidegComoduleBase K M₁ M₂
  let _ := constWeightComodule K (Multiplicative (ℤ × ℤ)) M₁ (Multiplicative.ofAdd (1, 0))
  let _ := constWeightComodule K (Multiplicative (ℤ × ℤ)) M₂ (Multiplicative.ofAdd (0, 1))
  constructor
  · intro hu
    have h1 := (TauCeti.Comodule.prodFst (R := K)
      (C := MonoidAlgebra K (Multiplicative (ℤ × ℤ))) (M := M₁) (N := M₂)).map_mem_weightSpace hu
    have h2 := (TauCeti.Comodule.prodSnd (R := K)
      (C := MonoidAlgebra K (Multiplicative (ℤ × ℤ))) (M := M₁) (N := M₂)).map_mem_weightSpace hu
    exact ⟨fun hc ↦ by rwa [weightSpace_constWeight_of_ne K _ M₁ hc, Submodule.mem_bot] at h1,
      fun hc ↦ by rwa [weightSpace_constWeight_of_ne K _ M₂ hc, Submodule.mem_bot] at h2⟩
  · rintro ⟨h1, h2⟩
    have hm1 : u.1 ∈ weightSpace K (Multiplicative (ℤ × ℤ)) M₁ c := by
      by_cases hc : c = Multiplicative.ofAdd (1, 0)
      · subst hc; exact mem_weightSpace_constWeight K _ M₁ _ _
      · rw [h1 hc]; exact Submodule.zero_mem _
    have hm2 : u.2 ∈ weightSpace K (Multiplicative (ℤ × ℤ)) M₂ c := by
      by_cases hc : c = Multiplicative.ofAdd (0, 1)
      · subst hc; exact mem_weightSpace_constWeight K _ M₂ _ _
      · rw [h2 hc]; exact Submodule.zero_mem _
    rw [mem_weightSpace]
    change TauCeti.Comodule.prodCoact u = _
    rw [TauCeti.Comodule.prodCoact_apply, mem_weightSpace.mp hm1, mem_weightSpace.mp hm2,
      TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply, ← TensorProduct.add_tmul]
    congr 1; ext <;> simp

/-- The Yetter–Drinfeld braiding on `M₁ × M₂` preserves the `(1,0) / (0,1)` bidegree weights. -/
theorem isWeightPreservingBraiding_bideg :
    let _ := prodYDComodule K G M₁ M₂
    let _ := prodYetterDrinfeld K G M₁ M₂
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G (M₁ × M₂)
    let _ := prodBidegComoduleBase K M₁ M₂
    IsWeightPreservingBraiding K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) := by
  intro _ _ _ _
  let _ := TauCeti.Comodule.tensor (R := K)
    (C := MonoidAlgebra K (Multiplicative (ℤ × ℤ))) (M := M₁ × M₂) (N := M₁ × M₂)
  intro a b v w hv hw
  rw [← weightDecomposition_sum (R := K) (G := G) v, Finsupp.sum, TensorProduct.sum_tmul, map_sum]
  refine Submodule.sum_mem _ fun g _ ↦ ?_
  rw [weightDecomposition_apply]
  have hvg := weightProj_mem_weightSpace (R := K) (G := G) g v
  have hvg_bi : weightProj K G (M₁ × M₂) g v ∈
      weightSpace K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) a := by
    rw [mem_weightSpace_prodBideg_iff] at hv ⊢
    have hp1 : (weightProj K G (M₁ × M₂) g v).1 = weightProj K G M₁ g v.1 :=
      (TauCeti.Comodule.prodFst (R := K) (C := MonoidAlgebra K G)
        (M := M₁) (N := M₂)).map_weightProj g v
    have hp2 : (weightProj K G (M₁ × M₂) g v).2 = weightProj K G M₂ g v.2 :=
      (TauCeti.Comodule.prodSnd (R := K) (C := MonoidAlgebra K G)
        (M := M₁) (N := M₂)).map_weightProj g v
    exact ⟨fun ha ↦ by rw [hp1, hv.1 ha, map_zero], fun ha ↦ by rw [hp2, hv.2 ha, map_zero]⟩
  have hgw_bi : MonoidAlgebra.single g (1 : K) • w ∈
      weightSpace K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) b := by
    rw [mem_weightSpace_prodBideg_iff] at hw ⊢
    exact ⟨fun hb ↦ by change MonoidAlgebra.single g (1 : K) • w.1 = 0; rw [hw.1 hb, smul_zero],
      fun hb ↦ by change MonoidAlgebra.single g (1 : K) • w.2 = 0; rw [hw.2 hb, smul_zero]⟩
  change ydBraid K G (M₁ × M₂) (weightProj K G (M₁ × M₂) g v ⊗ₜ[K] w) ∈ _
  rw [ydBraid_tmul_of_mem_weightSpace hvg]
  have htmul := tmul_mem_weightSpace_tensor hgw_bi hvg_bi
  rwa [mul_comm] at htmul

variable (K G M₁ M₂) in
/-- Canonical `Multiplicative (ℤ × ℤ)`-comodule encoding the `ℕ²`-grading on
`YDNicholsAlgebra K G (M₁ × M₂)`. -/
@[instance_reducible] noncomputable def bidegComodule :
    let _ := prodYDComodule K G M₁ M₂
    let _ := prodYetterDrinfeld K G M₁ M₂
    TauCeti.Comodule K (MonoidAlgebra K (Multiplicative (ℤ × ℤ)))
      (YDNicholsAlgebra K G (M₁ × M₂)) :=
  let _ := prodYDComodule K G M₁ M₂
  let _ := prodYetterDrinfeld K G M₁ M₂
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G (M₁ × M₂)
  let _ := prodBidegComoduleBase K M₁ M₂
  nicholsComodule K (Multiplicative (ℤ × ℤ)) (M₁ × M₂)
    (isWeightPreservingBraiding_bideg (K := K) (G := G) (M₁ := M₁) (M₂ := M₂))

variable (K G M₁ M₂) in
/-- Homogeneous bidegree-`(p, q)` subspace of `YDNicholsAlgebra K G (M₁ × M₂)`. -/
noncomputable def bidegSpace (p q : ℕ) :
    let _ := prodYDComodule K G M₁ M₂
    let _ := prodYetterDrinfeld K G M₁ M₂
    Submodule K (YDNicholsAlgebra K G (M₁ × M₂)) :=
  let _ := prodYDComodule K G M₁ M₂
  let _ := prodYetterDrinfeld K G M₁ M₂
  let _ := bidegComodule K G M₁ M₂
  weightSpace K (Multiplicative (ℤ × ℤ)) (YDNicholsAlgebra K G (M₁ × M₂))
    (Multiplicative.ofAdd ((p : ℤ), (q : ℤ)))

variable (K G M₁ M₂) in
/-- Homogeneous bidegree-`(p, q)` projection on `YDNicholsAlgebra K G (M₁ × M₂)`. -/
noncomputable def bidegProj (p q : ℕ) :
    let _ := prodYDComodule K G M₁ M₂
    let _ := prodYetterDrinfeld K G M₁ M₂
    YDNicholsAlgebra K G (M₁ × M₂) →ₗ[K] YDNicholsAlgebra K G (M₁ × M₂) :=
  let _ := prodYDComodule K G M₁ M₂
  let _ := prodYetterDrinfeld K G M₁ M₂
  let _ := bidegComodule K G M₁ M₂
  weightProj K (Multiplicative (ℤ × ℤ)) (YDNicholsAlgebra K G (M₁ × M₂))
    (Multiplicative.ofAdd ((p : ℤ), (q : ℤ)))

theorem bidegProj_mem_bidegSpace (p q : ℕ) :
    let _ := prodYDComodule K G M₁ M₂
    let _ := prodYetterDrinfeld K G M₁ M₂
    ∀ b : YDNicholsAlgebra K G (M₁ × M₂), bidegProj K G M₁ M₂ p q b ∈ bidegSpace K G M₁ M₂ p q := by
  intro _ _ b
  let _ := bidegComodule K G M₁ M₂
  exact weightProj_mem_weightSpace (R := K) (G := Multiplicative (ℤ × ℤ)) _ b

theorem bidegProj_of_mem {p q : ℕ} :
    let _ := prodYDComodule K G M₁ M₂
    let _ := prodYetterDrinfeld K G M₁ M₂
    ∀ {b : YDNicholsAlgebra K G (M₁ × M₂)},
      b ∈ bidegSpace K G M₁ M₂ p q → bidegProj K G M₁ M₂ p q b = b := by
  intro _ _ b hb
  let _ := bidegComodule K G M₁ M₂
  exact weightProj_of_mem hb

theorem bidegProj_of_mem_of_ne {p₁ q₁ p₂ q₂ : ℕ} (hne : (p₁, q₁) ≠ (p₂, q₂)) :
    let _ := prodYDComodule K G M₁ M₂
    let _ := prodYetterDrinfeld K G M₁ M₂
    ∀ {b : YDNicholsAlgebra K G (M₁ × M₂)},
      b ∈ bidegSpace K G M₁ M₂ p₂ q₂ → bidegProj K G M₁ M₂ p₁ q₁ b = 0 := by
  intro _ _ b hb
  let _ := bidegComodule K G M₁ M₂
  refine weightProj_of_mem_of_ne (fun h ↦ hne ?_) hb
  have h' := congrArg Multiplicative.toAdd h
  simp only [toAdd_ofAdd, Prod.mk.injEq, Nat.cast_inj] at h'
  exact Prod.ext h'.1 h'.2

theorem one_mem_bidegSpace :
    let _ := prodYDComodule K G M₁ M₂
    let _ := prodYetterDrinfeld K G M₁ M₂
    (1 : YDNicholsAlgebra K G (M₁ × M₂)) ∈ bidegSpace K G M₁ M₂ 0 0 := by
  intro _ _
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G (M₁ × M₂)
  let _ := prodBidegComoduleBase K M₁ M₂
  exact one_mem_weightSpace_nichols
    (isWeightPreservingBraiding_bideg (K := K) (G := G) (M₁ := M₁) (M₂ := M₂))

theorem ι_inl_mem_bidegSpace (x : M₁) :
    let _ := prodYDComodule K G M₁ M₂
    let _ := prodYetterDrinfeld K G M₁ M₂
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G (M₁ × M₂)
    BraidedNicholsAlgebra.ι K (M₁ × M₂) (x, 0) ∈ bidegSpace K G M₁ M₂ 1 0 := by
  intro _ _ _
  let _ := prodBidegComoduleBase K M₁ M₂
  refine ι_mem_weightSpace_nichols
    (isWeightPreservingBraiding_bideg (K := K) (G := G) (M₁ := M₁) (M₂ := M₂)) ?_
  rw [mem_weightSpace_prodBideg_iff]
  exact ⟨fun h ↦ absurd rfl h, fun _ ↦ rfl⟩

theorem ι_inr_mem_bidegSpace (y : M₂) :
    let _ := prodYDComodule K G M₁ M₂
    let _ := prodYetterDrinfeld K G M₁ M₂
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G (M₁ × M₂)
    BraidedNicholsAlgebra.ι K (M₁ × M₂) (0, y) ∈ bidegSpace K G M₁ M₂ 0 1 := by
  intro _ _ _
  let _ := prodBidegComoduleBase K M₁ M₂
  refine ι_mem_weightSpace_nichols
    (isWeightPreservingBraiding_bideg (K := K) (G := G) (M₁ := M₁) (M₂ := M₂)) ?_
  rw [mem_weightSpace_prodBideg_iff]
  exact ⟨fun _ ↦ rfl, fun h ↦ absurd rfl h⟩

theorem mul_mem_bidegSpace {p₁ q₁ p₂ q₂ : ℕ} :
    let _ := prodYDComodule K G M₁ M₂
    let _ := prodYetterDrinfeld K G M₁ M₂
    ∀ {x y : YDNicholsAlgebra K G (M₁ × M₂)},
      x ∈ bidegSpace K G M₁ M₂ p₁ q₁ → y ∈ bidegSpace K G M₁ M₂ p₂ q₂ →
      x * y ∈ bidegSpace K G M₁ M₂ (p₁ + p₂) (q₁ + q₂) := by
  intro _ _ x y hx hy
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G (M₁ × M₂)
  let _ := prodBidegComoduleBase K M₁ M₂
  have h := mul_mem_weightSpace_nichols
    (isWeightPreservingBraiding_bideg (K := K) (G := G) (M₁ := M₁) (M₂ := M₂)) hx hy
  simpa [bidegSpace, ← ofAdd_add, Prod.mk_add_mk, Nat.cast_add] using h

theorem bideg_weightProj_neg_eq_zero {a b : ℤ} (hab : a < 0 ∨ b < 0) :
    let _ := prodYDComodule K G M₁ M₂
    let _ := prodYetterDrinfeld K G M₁ M₂
    let _ := bidegComodule K G M₁ M₂
    ∀ x : YDNicholsAlgebra K G (M₁ × M₂),
      weightProj K (Multiplicative (ℤ × ℤ)) (YDNicholsAlgebra K G (M₁ × M₂))
        (Multiplicative.ofAdd (a, b)) x = 0 := by
  intro _ _ _ x
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G (M₁ × M₂)
  let _ := prodBidegComoduleBase K M₁ M₂
  let _ := tensorComodule K (Multiplicative (ℤ × ℤ)) (M₁ × M₂)
  obtain ⟨u, rfl⟩ := BraidedNicholsAlgebra.mk_surjective x
  rw [← mk_weightProj_nichols
    (isWeightPreservingBraiding_bideg (K := K) (G := G) (M₁ := M₁) (M₂ := M₂))]
  suffices h : ∀ (w : TensorAlgebra K (M₁ × M₂)) (a' b' : ℤ), (a' < 0 ∨ b' < 0) →
      weightProj K (Multiplicative (ℤ × ℤ)) (TensorAlgebra K (M₁ × M₂))
        (Multiplicative.ofAdd (a', b')) w = 0 by rw [h u a b hab, map_zero]
  intro w
  induction w using TensorAlgebra.induction with
  | algebraMap r =>
    intro a' b' h'
    have hr : algebraMap K (TensorAlgebra K (M₁ × M₂)) r ∈
        weightSpace K (Multiplicative (ℤ × ℤ)) (TensorAlgebra K (M₁ × M₂))
          (Multiplicative.ofAdd ((0 : ℤ), (0 : ℤ))) := by
      rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r one_mem_weightSpace_tensor
    refine weightProj_of_mem_of_ne (fun heq ↦ ?_) hr
    have h'' : a' = 0 ∧ b' = 0 := by simpa using congrArg Multiplicative.toAdd heq
    omega
  | ι v =>
    intro a' b' h'
    have hsplit : v = (v.1, (0 : M₂)) + ((0 : M₁), v.2) := by ext <;> simp
    rw [hsplit, map_add, map_add]
    have h1 : TensorAlgebra.ι K (v.1, (0 : M₂)) ∈
        weightSpace K (Multiplicative (ℤ × ℤ)) (TensorAlgebra K (M₁ × M₂))
          (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) := by
      refine ι_mem_weightSpace_tensor ?_; rw [mem_weightSpace_prodBideg_iff]
      exact ⟨fun h ↦ absurd rfl h, fun _ ↦ rfl⟩
    have h2 : TensorAlgebra.ι K ((0 : M₁), v.2) ∈
        weightSpace K (Multiplicative (ℤ × ℤ)) (TensorAlgebra K (M₁ × M₂))
          (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))) := by
      refine ι_mem_weightSpace_tensor ?_; rw [mem_weightSpace_prodBideg_iff]
      exact ⟨fun _ ↦ rfl, fun h ↦ absurd rfl h⟩
    rw [weightProj_of_mem_of_ne (fun heq ↦ by
        have h'' : a' = 1 ∧ b' = 0 := by simpa using congrArg Multiplicative.toAdd heq
        omega) h1,
      weightProj_of_mem_of_ne (fun heq ↦ by
        have h'' : a' = 0 ∧ b' = 1 := by simpa using congrArg Multiplicative.toAdd heq
        omega) h2, add_zero]
  | mul x y ihx ihy =>
    intro a' b' h'
    rw [← weightDecomposition_sum (R := K) (G := Multiplicative (ℤ × ℤ)) x,
      ← weightDecomposition_sum (R := K) (G := Multiplicative (ℤ × ℤ)) y,
      Finsupp.sum, Finsupp.sum, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    rw [weightDecomposition_apply, weightDecomposition_apply]
    have hc_nn : 0 ≤ (Multiplicative.toAdd c).1 ∧ 0 ≤ (Multiplicative.toAdd c).2 := by
      by_contra hlt; push Not at hlt
      exact Finsupp.mem_support_iff.mp hc (by
        rw [weightDecomposition_apply]
        have h' : (Multiplicative.toAdd c).1 < 0 ∨ (Multiplicative.toAdd c).2 < 0 := by
          by_cases h1 : 0 ≤ (Multiplicative.toAdd c).1
          · exact Or.inr (hlt h1)
          · exact Or.inl (lt_of_not_ge h1)
        simpa using ihx (Multiplicative.toAdd c).1 (Multiplicative.toAdd c).2 h')
    have hd_nn : 0 ≤ (Multiplicative.toAdd d).1 ∧ 0 ≤ (Multiplicative.toAdd d).2 := by
      by_contra hlt; push Not at hlt
      exact Finsupp.mem_support_iff.mp hd (by
        rw [weightDecomposition_apply]
        have h' : (Multiplicative.toAdd d).1 < 0 ∨ (Multiplicative.toAdd d).2 < 0 := by
          by_cases h1 : 0 ≤ (Multiplicative.toAdd d).1
          · exact Or.inr (hlt h1)
          · exact Or.inl (lt_of_not_ge h1)
        simpa using ihy (Multiplicative.toAdd d).1 (Multiplicative.toAdd d).2 h')
    refine weightProj_of_mem_of_ne (fun heq ↦ ?_)
      (mul_mem_weightSpace_tensor
        (weightProj_mem_weightSpace (R := K) (G := Multiplicative (ℤ × ℤ)) c x)
        (weightProj_mem_weightSpace (R := K) (G := Multiplicative (ℤ × ℤ)) d y))
    have hsum := congrArg Multiplicative.toAdd heq
    simp only [toAdd_ofAdd, toAdd_mul] at hsum
    have h1 := congrArg Prod.fst hsum; have h2 := congrArg Prod.snd hsum
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2
    omega
  | add _ _ ihx ihy => intro a' b' h'; rw [map_add, ihx a' b' h', ihy a' b' h', add_zero]

theorem exists_finset_sum_bidegProj :
    let _ := prodYDComodule K G M₁ M₂
    let _ := prodYetterDrinfeld K G M₁ M₂
    ∀ x : YDNicholsAlgebra K G (M₁ × M₂),
      ∃ s : Finset (ℕ × ℕ),
        (∀ pq ∉ s, bidegProj K G M₁ M₂ pq.1 pq.2 x = 0) ∧
        x = ∑ pq ∈ s, bidegProj K G M₁ M₂ pq.1 pq.2 x := by
  classical
  intro _ _ x
  let _ := bidegComodule K G M₁ M₂
  let supp := (weightDecomposition K (Multiplicative (ℤ × ℤ))
    (YDNicholsAlgebra K G (M₁ × M₂)) x).support
  refine ⟨supp.image (fun m ↦ ((Multiplicative.toAdd m).1.toNat,
      (Multiplicative.toAdd m).2.toNat)), fun pq hpq ↦ ?_, ?_⟩
  · by_contra hne
    have hmem : Multiplicative.ofAdd ((pq.1 : ℤ), (pq.2 : ℤ)) ∈ supp :=
      Finsupp.mem_support_iff.mpr (by simpa [weightDecomposition_apply, bidegProj] using hne)
    exact hpq (Finset.mem_image.mpr ⟨Multiplicative.ofAdd ((pq.1 : ℤ), (pq.2 : ℤ)), hmem, by simp⟩)
  · conv_lhs =>
      rw [← weightDecomposition_sum (R := K) (G := Multiplicative (ℤ × ℤ)) x, Finsupp.sum]
    have hnn : ∀ m ∈ supp, 0 ≤ (Multiplicative.toAdd m).1 ∧ 0 ≤ (Multiplicative.toAdd m).2 :=
      fun m hm ↦ by
        by_contra hlt; push Not at hlt
        exact Finsupp.mem_support_iff.mp hm (by
          rw [weightDecomposition_apply]
          have h' : (Multiplicative.toAdd m).1 < 0 ∨ (Multiplicative.toAdd m).2 < 0 := by
            by_cases h1 : 0 ≤ (Multiplicative.toAdd m).1
            · exact Or.inr (hlt h1)
            · exact Or.inl (lt_of_not_ge h1)
          simpa using bideg_weightProj_neg_eq_zero (K := K) (G := G) (M₁ := M₁) (M₂ := M₂) h' x)
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [weightDecomposition_apply]
      have h1 := Int.toNat_of_nonneg (hnn m hm).1
      have h2 := Int.toNat_of_nonneg (hnn m hm).2
      have hm_eq : Multiplicative.ofAdd (((Multiplicative.toAdd m).1.toNat : ℤ),
          ((Multiplicative.toAdd m).2.toNat : ℤ)) = m := by
        rw [h1, h2, Prod.mk.eta]; exact ofAdd_toAdd m
      change weightProj K (Multiplicative (ℤ × ℤ)) (YDNicholsAlgebra K G (M₁ × M₂)) m x =
        weightProj K (Multiplicative (ℤ × ℤ)) (YDNicholsAlgebra K G (M₁ × M₂))
          (Multiplicative.ofAdd (((Multiplicative.toAdd m).1.toNat : ℤ),
            ((Multiplicative.toAdd m).2.toNat : ℤ))) x
      rw [hm_eq]
    · intro a ha b' hb' hab
      have h1 := Int.toNat_of_nonneg (hnn a ha).1
      have h2 := Int.toNat_of_nonneg (hnn a ha).2
      have h3 := Int.toNat_of_nonneg (hnn b' hb').1
      have h4 := Int.toNat_of_nonneg (hnn b' hb').2
      dsimp at hab
      have hf := congrArg Prod.fst hab; have hs := congrArg Prod.snd hab
      apply Multiplicative.toAdd.injective
      ext <;> omega

theorem bidegSpace_le_degSpace (p q : ℕ) :
    let _ := prodYDComodule K G M₁ M₂
    let _ := prodYetterDrinfeld K G M₁ M₂
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G (M₁ × M₂)
    bidegSpace K G M₁ M₂ p q ≤ degSpace K (M₁ × M₂) (p + q) := by
  intro _ _ _ x hx
  let _ := prodBidegComoduleBase K M₁ M₂
  let _ := constWeightComodule K (Multiplicative ℤ) (M₁ × M₂) (Multiplicative.ofAdd (1 : ℤ))
  let _ := degComodule K (M₁ × M₂)
  let _ := bidegComodule K G M₁ M₂
  let sumHom : Multiplicative (ℤ × ℤ) →* Multiplicative ℤ :=
    { toFun := fun m ↦
        Multiplicative.ofAdd ((Multiplicative.toAdd m).1 + (Multiplicative.toAdd m).2)
      map_one' := rfl
      map_mul' := fun a b ↦ by
        apply Multiplicative.toAdd.injective; simp [toAdd_mul]; omega }
  let sumAlg : MonoidAlgebra K (Multiplicative (ℤ × ℤ)) →ₐ[K] MonoidAlgebra K (Multiplicative ℤ) :=
    MonoidAlgebra.mapDomainAlgHom K K sumHom
  let hwp_bi := isWeightPreservingBraiding_bideg (K := K) (G := G) (M₁ := M₁) (M₂ := M₂)
  let hwp_d := isWeightPreservingBraiding_deg (K := K) (V := M₁ × M₂)
  have heq : (Algebra.TensorProduct.map (AlgHom.id K (YDNicholsAlgebra K G (M₁ × M₂))) sumAlg).comp
      (nicholsCoact K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) hwp_bi) =
      nicholsCoact K (Multiplicative ℤ) (M₁ × M₂) hwp_d := by
    apply BraidedNicholsAlgebra.algHom_ext
    apply TensorAlgebra.hom_ext
    refine LinearMap.ext fun v ↦ ?_
    have hsplit : v = (v.1, (0 : M₂)) + ((0 : M₁), v.2) := by ext <;> simp
    rw [hsplit, map_add, map_add]
    have h1 : (v.1, (0 : M₂)) ∈ weightSpace K (Multiplicative (ℤ × ℤ)) (M₁ × M₂)
        (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) := by
      rw [mem_weightSpace_prodBideg_iff]; exact ⟨fun h ↦ absurd rfl h, fun _ ↦ rfl⟩
    have h2 : ((0 : M₁), v.2) ∈ weightSpace K (Multiplicative (ℤ × ℤ)) (M₁ × M₂)
        (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))) := by
      rw [mem_weightSpace_prodBideg_iff]; exact ⟨fun _ ↦ rfl, fun h ↦ absurd rfl h⟩
    have hstep : ∀ (u : M₁ × M₂) (c : Multiplicative (ℤ × ℤ)),
        u ∈ weightSpace K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) c →
        sumHom c = Multiplicative.ofAdd (1 : ℤ) →
        Algebra.TensorProduct.map (AlgHom.id K (YDNicholsAlgebra K G (M₁ × M₂))) sumAlg
          (nicholsCoact K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) hwp_bi
            (BraidedNicholsAlgebra.ι K (M₁ × M₂) u)) =
        nicholsCoact K (Multiplicative ℤ) (M₁ × M₂) hwp_d
          (BraidedNicholsAlgebra.ι K (M₁ × M₂) u) := by
      intro u c hu hc
      rw [nicholsCoact_ι_of_mem hwp_bi hu,
        nicholsCoact_ι_of_mem hwp_d (mem_weightSpace_constWeight K _ (M₁ × M₂) _ _),
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      simp [sumAlg, MonoidAlgebra.mapDomainAlgHom_apply, hc]
    change Algebra.TensorProduct.map (AlgHom.id K _) sumAlg
        (nicholsCoact K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) hwp_bi
          (BraidedNicholsAlgebra.ι K (M₁ × M₂) (v.1, 0))) +
      Algebra.TensorProduct.map (AlgHom.id K _) sumAlg
        (nicholsCoact K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) hwp_bi
          (BraidedNicholsAlgebra.ι K (M₁ × M₂) (0, v.2))) =
      nicholsCoact K (Multiplicative ℤ) (M₁ × M₂) hwp_d
        (BraidedNicholsAlgebra.ι K (M₁ × M₂) (v.1, 0)) +
      nicholsCoact K (Multiplicative ℤ) (M₁ × M₂) hwp_d
        (BraidedNicholsAlgebra.ι K (M₁ × M₂) (0, v.2))
    rw [hstep _ _ h1 (by simp [sumHom]), hstep _ _ h2 (by simp [sumHom])]
  have hco := AlgHom.congr_fun heq x
  rw [degSpace, mem_weightSpace]
  change nicholsCoact K (Multiplicative ℤ) (M₁ × M₂) hwp_d x = _
  rw [← hco, AlgHom.comp_apply]
  have hxb : nicholsCoact K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) hwp_bi x =
      x ⊗ₜ[K] MonoidAlgebra.single (Multiplicative.ofAdd ((p : ℤ), (q : ℤ))) (1 : K) :=
    mem_weightSpace.mp hx
  rw [hxb, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  simp [sumAlg, MonoidAlgebra.mapDomainAlgHom_apply, sumHom, Nat.cast_add]

theorem isYDSubmodule_bidegSpace (p q : ℕ) :
    let _ := prodYDComodule K G M₁ M₂
    let _ := prodYetterDrinfeld K G M₁ M₂
    let _ := ydNicholsModule K G (M₁ × M₂)
    let _ := ydNicholsComodule K G (M₁ × M₂)
    IsYDSubmodule K G (bidegSpace K G M₁ M₂ p q) := by
  intro _ _ _ _
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G (M₁ × M₂)
  let _ := prodBidegComoduleBase K M₁ M₂
  let _ := bidegComodule K G M₁ M₂
  let hwp_bi := isWeightPreservingBraiding_bideg (K := K) (G := G) (M₁ := M₁) (M₂ := M₂)
  let hwp_g := isWeightPreservingBraiding_yd (K := K) (G := G) (V := M₁ × M₂)
  constructor
  · intro g x hx
    have heq : (nicholsCoact K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) hwp_bi).comp
        (ydNicholsActHom K G (M₁ × M₂) g).toAlgHom =
        (Algebra.TensorProduct.map (ydNicholsActHom K G (M₁ × M₂) g).toAlgHom
          (AlgHom.id K (MonoidAlgebra K (Multiplicative (ℤ × ℤ))))).comp
          (nicholsCoact K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) hwp_bi) := by
      apply BraidedNicholsAlgebra.algHom_ext
      apply TensorAlgebra.hom_ext
      refine LinearMap.ext fun v ↦ ?_
      have hsplit : v = (v.1, (0 : M₂)) + ((0 : M₁), v.2) := by ext <;> simp
      rw [hsplit, map_add, map_add]
      have h1 : (v.1, (0 : M₂)) ∈ weightSpace K (Multiplicative (ℤ × ℤ)) (M₁ × M₂)
          (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) := by
        rw [mem_weightSpace_prodBideg_iff]; exact ⟨fun h ↦ absurd rfl h, fun _ ↦ rfl⟩
      have h2 : ((0 : M₁), v.2) ∈ weightSpace K (Multiplicative (ℤ × ℤ)) (M₁ × M₂)
          (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))) := by
        rw [mem_weightSpace_prodBideg_iff]; exact ⟨fun _ ↦ rfl, fun h ↦ absurd rfl h⟩
      have h1g : MonoidAlgebra.single g (1 : K) • (v.1, (0 : M₂)) ∈
          weightSpace K (Multiplicative (ℤ × ℤ)) (M₁ × M₂)
            (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) := by
        rw [mem_weightSpace_prodBideg_iff]
        exact ⟨fun h ↦ absurd rfl h, fun _ ↦ smul_zero _⟩
      have h2g : MonoidAlgebra.single g (1 : K) • ((0 : M₁), v.2) ∈
          weightSpace K (Multiplicative (ℤ × ℤ)) (M₁ × M₂)
            (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))) := by
        rw [mem_weightSpace_prodBideg_iff]
        exact ⟨fun _ ↦ smul_zero _, fun h ↦ absurd rfl h⟩
      have hact : ∀ u : M₁ × M₂,
          ydNicholsActHom K G (M₁ × M₂) g (BraidedNicholsAlgebra.ι K (M₁ × M₂) u) =
            BraidedNicholsAlgebra.ι K (M₁ × M₂) (MonoidAlgebra.single g (1 : K) • u) :=
        fun u ↦ BraidedNicholsAlgebra.map_ι (isBraidedLinearMap_ydActEquiv g) u
      have hstep : ∀ (u : M₁ × M₂) (c : Multiplicative (ℤ × ℤ)),
          u ∈ weightSpace K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) c →
          MonoidAlgebra.single g (1 : K) • u ∈
            weightSpace K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) c →
          nicholsCoact K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) hwp_bi
              (ydNicholsActHom K G (M₁ × M₂) g (BraidedNicholsAlgebra.ι K (M₁ × M₂) u)) =
            Algebra.TensorProduct.map (ydNicholsActHom K G (M₁ × M₂) g).toAlgHom
              (AlgHom.id K (MonoidAlgebra K (Multiplicative (ℤ × ℤ))))
              (nicholsCoact K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) hwp_bi
                (BraidedNicholsAlgebra.ι K (M₁ × M₂) u)) := by
        intro u c hu hug
        rw [hact, nicholsCoact_ι_of_mem hwp_bi hug, nicholsCoact_ι_of_mem hwp_bi hu,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
        change _ = ydNicholsActHom K G (M₁ × M₂) g _ ⊗ₜ[K] _
        rw [hact]
      change nicholsCoact K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) hwp_bi
          (ydNicholsActHom K G (M₁ × M₂) g (BraidedNicholsAlgebra.ι K (M₁ × M₂) (v.1, 0))) +
        nicholsCoact K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) hwp_bi
          (ydNicholsActHom K G (M₁ × M₂) g (BraidedNicholsAlgebra.ι K (M₁ × M₂) (0, v.2))) =
        Algebra.TensorProduct.map (ydNicholsActHom K G (M₁ × M₂) g).toAlgHom
          (AlgHom.id K (MonoidAlgebra K (Multiplicative (ℤ × ℤ))))
          (nicholsCoact K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) hwp_bi
            (BraidedNicholsAlgebra.ι K (M₁ × M₂) (v.1, 0))) +
        Algebra.TensorProduct.map (ydNicholsActHom K G (M₁ × M₂) g).toAlgHom
          (AlgHom.id K (MonoidAlgebra K (Multiplicative (ℤ × ℤ))))
          (nicholsCoact K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) hwp_bi
            (BraidedNicholsAlgebra.ι K (M₁ × M₂) (0, v.2)))
      rw [hstep _ _ h1 h1g, hstep _ _ h2 h2g]
    rw [bidegSpace, mem_weightSpace]
    change nicholsCoact K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) hwp_bi
      (MonoidAlgebra.single g (1 : K) • x) = _
    rw [ydNichols_single_one_smul]
    have hco := AlgHom.congr_fun heq x
    change nicholsCoact K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) hwp_bi
        (ydNicholsActHom K G (M₁ × M₂) g x) =
      Algebra.TensorProduct.map (ydNicholsActHom K G (M₁ × M₂) g).toAlgHom
        (AlgHom.id K (MonoidAlgebra K (Multiplicative (ℤ × ℤ))))
        (nicholsCoact K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) hwp_bi x) at hco
    have hxb : nicholsCoact K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) hwp_bi x =
        x ⊗ₜ[K] MonoidAlgebra.single (Multiplicative.ofAdd ((p : ℤ), (q : ℤ))) (1 : K) :=
      mem_weightSpace.mp hx
    rw [hco, hxb, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]; rfl
  · intro g x hx
    let B := YDNicholsAlgebra K G (M₁ × M₂)
    let Mbi := MonoidAlgebra K (Multiplicative (ℤ × ℤ))
    let MG := MonoidAlgebra K G
    have htmul_b : ∀ (b₁ b₂ : B) (a₁ a₂ : MG),
        (b₁ ⊗ₜ[K] a₁) * (b₂ ⊗ₜ[K] a₂) = (b₁ * b₂) ⊗ₜ[K] (a₁ * a₂) := by
      intro b₁ b₂ a₁ a₂
      obtain ⟨u₁, rfl⟩ := BraidedNicholsAlgebra.mk_surjective b₁
      obtain ⟨u₂, rfl⟩ := BraidedNicholsAlgebra.mk_surjective b₂
      have hm := map_mul (Algebra.TensorProduct.map (BraidedNicholsAlgebra.mk K (M₁ × M₂))
        (AlgHom.id K MG)) (u₁ ⊗ₜ[K] a₁) (u₂ ⊗ₜ[K] a₂)
      simpa [Algebra.TensorProduct.tmul_mul_tmul] using hm.symm
    let swap : (B ⊗[K] Mbi) ⊗[K] MG →ₐ[K] (B ⊗[K] MG) ⊗[K] Mbi :=
      Algebra.TensorProduct.lift
        (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft) (AlgHom.id K Mbi))
        (Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight)
        (fun a b ↦ by
          induction a using TensorProduct.inductionOn with
          | tmul b₀ c₀ =>
            simp only [Commute, SemiconjBy, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
              AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
              Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul]
            rw [htmul_b, htmul_b, mul_one, one_mul, mul_one, one_mul, mul_one, one_mul]
          | add _ _ h₁ h₂ => simp only [map_add]; exact h₁.add_left h₂)
    have hcomm2 :
        (nicholsCoact K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) hwp_bi).toLinearMap ∘ₗ
          weightProj K G B g =
        (weightProj K G B g).rTensor Mbi ∘ₗ
          (nicholsCoact K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) hwp_bi).toLinearMap := by
      let evG : MG →ₗ[K] K := TauCeti.Comodule.monoidCoeff K G g
      let lhsAlg : B →ₐ[K] (B ⊗[K] Mbi) ⊗[K] MG :=
        (Algebra.TensorProduct.map (nicholsCoact K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) hwp_bi)
          (AlgHom.id K MG)).comp (nicholsCoact K G (M₁ × M₂) hwp_g)
      let rhsAlg : B →ₐ[K] (B ⊗[K] MG) ⊗[K] Mbi :=
        (Algebra.TensorProduct.map (nicholsCoact K G (M₁ × M₂) hwp_g)
          (AlgHom.id K Mbi)).comp (nicholsCoact K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) hwp_bi)
      have hswap : swap.comp lhsAlg = rhsAlg := by
        apply BraidedNicholsAlgebra.algHom_ext
        apply TensorAlgebra.hom_ext
        refine LinearMap.ext fun v ↦ ?_
        have hsplit : v = (v.1, (0 : M₂)) + ((0 : M₁), v.2) := by ext <;> simp
        rw [hsplit, map_add, map_add]
        have hstep : ∀ (u : M₁ × M₂) (c : Multiplicative (ℤ × ℤ)),
            u ∈ weightSpace K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) c →
            swap (lhsAlg (BraidedNicholsAlgebra.ι K (M₁ × M₂) u)) =
              rhsAlg (BraidedNicholsAlgebra.ι K (M₁ × M₂) u) := by
          intro u c hu
          rw [← weightDecomposition_sum (R := K) (G := G) u, Finsupp.sum, map_sum, map_sum,
            map_sum, map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [weightDecomposition_apply]
          have huk := weightProj_mem_weightSpace (R := K) (G := G) k u
          have huk_bi : weightProj K G (M₁ × M₂) k u ∈
              weightSpace K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) c := by
            rw [mem_weightSpace_prodBideg_iff] at hu ⊢
            have hp1 : (weightProj K G (M₁ × M₂) k u).1 = weightProj K G M₁ k u.1 :=
              (TauCeti.Comodule.prodFst (R := K) (C := MonoidAlgebra K G)
                (M := M₁) (N := M₂)).map_weightProj k u
            have hp2 : (weightProj K G (M₁ × M₂) k u).2 = weightProj K G M₂ k u.2 :=
              (TauCeti.Comodule.prodSnd (R := K) (C := MonoidAlgebra K G)
                (M := M₁) (N := M₂)).map_weightProj k u
            exact ⟨fun hc ↦ by rw [hp1, hu.1 hc, map_zero],
              fun hc ↦ by rw [hp2, hu.2 hc, map_zero]⟩
          simp only [lhsAlg, rhsAlg, AlgHom.comp_apply,
            nicholsCoact_ι_of_mem hwp_g huk, nicholsCoact_ι_of_mem hwp_bi huk_bi,
            Algebra.TensorProduct.map_tmul, AlgHom.id_apply, swap,
            Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.includeLeft_apply,
            Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
          rw [htmul_b, mul_one, one_mul]
        have h1 : (v.1, (0 : M₂)) ∈ weightSpace K (Multiplicative (ℤ × ℤ)) (M₁ × M₂)
            (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) := by
          rw [mem_weightSpace_prodBideg_iff]; exact ⟨fun h ↦ absurd rfl h, fun _ ↦ rfl⟩
        have h2 : ((0 : M₁), v.2) ∈ weightSpace K (Multiplicative (ℤ × ℤ)) (M₁ × M₂)
            (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))) := by
          rw [mem_weightSpace_prodBideg_iff]; exact ⟨fun _ ↦ rfl, fun h ↦ absurd rfl h⟩
        change swap (lhsAlg (BraidedNicholsAlgebra.ι K (M₁ × M₂) (v.1, 0))) +
            swap (lhsAlg (BraidedNicholsAlgebra.ι K (M₁ × M₂) (0, v.2))) =
          rhsAlg (BraidedNicholsAlgebra.ι K (M₁ × M₂) (v.1, 0)) +
            rhsAlg (BraidedNicholsAlgebra.ι K (M₁ × M₂) (0, v.2))
        rw [hstep _ _ h1, hstep _ _ h2]
      refine LinearMap.ext fun y ↦ ?_
      have hy := congrArg (LinearMap.rTensor Mbi (LinearMap.tensorComponent evG))
        (AlgHom.congr_fun hswap y)
      have hL : ∀ ξ : (B ⊗[K] Mbi) ⊗[K] MG,
          LinearMap.rTensor Mbi (LinearMap.tensorComponent evG) (swap ξ) =
            LinearMap.tensorComponent evG ξ := fun ξ ↦ by
        induction ξ using TensorProduct.inductionOn with
        | tmul p a =>
          induction p using TensorProduct.inductionOn with
          | tmul b₀ c₀ =>
            simp only [swap, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.map_tmul,
              AlgHom.id_apply, AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
              Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
              mul_one, LinearMap.rTensor_tmul, LinearMap.tensorComponent_tmul]
            rw [htmul_b, mul_one, one_mul, LinearMap.tensorComponent_tmul,
              TensorProduct.smul_tmul']
          | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
        | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      have hL2 : ∀ ζ : B ⊗[K] MG,
          LinearMap.tensorComponent evG
            (Algebra.TensorProduct.map (nicholsCoact K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) hwp_bi)
              (AlgHom.id K MG) ζ) =
            nicholsCoact K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) hwp_bi
              (LinearMap.tensorComponent evG ζ) := fun ζ ↦ by
        induction ζ using TensorProduct.inductionOn with
        | tmul _ _ => simp [LinearMap.tensorComponent_tmul]
        | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      have hR2 : ∀ ζ : B ⊗[K] Mbi,
          LinearMap.rTensor Mbi (LinearMap.tensorComponent evG)
            (Algebra.TensorProduct.map (nicholsCoact K G (M₁ × M₂) hwp_g) (AlgHom.id K Mbi) ζ) =
            (weightProj K G B g).rTensor Mbi ζ := fun ζ ↦ by
        induction ζ using TensorProduct.inductionOn with
        | tmul b c =>
          simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, LinearMap.rTensor_tmul]
          congr 1; exact (TauCeti.Comodule.weightProj_apply g b).symm
        | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      simp only [AlgHom.comp_apply, lhsAlg, rhsAlg] at hy
      rw [hL, hL2, hR2] at hy
      have hwp_y : LinearMap.tensorComponent evG (nicholsCoact K G (M₁ × M₂) hwp_g y) =
          weightProj K G B g y := (TauCeti.Comodule.weightProj_apply g y).symm
      simpa [hwp_y] using hy
    have hx' := LinearMap.congr_fun hcomm2 x
    rw [bidegSpace, mem_weightSpace]
    change nicholsCoact K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) hwp_bi (weightProj K G B g x) = _
    have hxb : nicholsCoact K (Multiplicative (ℤ × ℤ)) (M₁ × M₂) hwp_bi x =
        x ⊗ₜ[K] MonoidAlgebra.single (Multiplicative.ofAdd ((p : ℤ), (q : ℤ))) (1 : K) :=
      mem_weightSpace.mp hx
    simpa [hxb] using hx'

end ProductYDAndBideg

end NicholsAlgebra
