module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.CoinvariantBialgebra

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Group

/-!
# Dual Yetter–Drinfeld Modules and Braided-Opposite Dual Algebra

For a finite group `G` and a Yetter–Drinfeld module `M`, this file equips `Module.Dual K M` with
its canonical `G`-Yetter–Drinfeld module structure, defines bilinear evaluation `btEval` on
`BraidedTensor`, and equips `YDDualHopf K G M₁` (a wrapper around `Module.Dual K (ℬ(M₁))`) with
its braided-opposite dual YD algebra structure:

1. **Dual YD module** on `Module.Dual K M`: `(g • φ)(v) = φ(g⁻¹ • v)` and
   `φ ∈ (M*)_x ↔ ∀ g ≠ x⁻¹, ∀ v ∈ M_g, φ v = 0`.
2. **Bilinear evaluation** `btEval` on `BraidedTensor K G A B`.
3. **Braided-opposite dual algebra** `YDDualHopf K G M₁`: for `f ∈ H_x`,
   `(f * g)(u) = ∑ f(u₁) (x • g)(u₂)`, unit `1_H = ydCounit K G M₁`, `Ring`, `Algebra K`,
   and `IsYDAlgebra K G`.

## Main declarations

- `NicholsAlgebra.ydSum_weightProj`, `NicholsAlgebra.ydSum_weightProj_inv`.
- `NicholsAlgebra.ydDualModule`, `NicholsAlgebra.ydDualComodule`,
  `NicholsAlgebra.ydDualYetterDrinfeld`, `NicholsAlgebra.mem_weightSpace_ydDual_iff`.
- `NicholsAlgebra.btEval`, `NicholsAlgebra.YDDualHopf`, `NicholsAlgebra.YDDualHopf.instIsYDAlgebra`.

## Source correspondence

- Heckenberger–Schneider, *Proc. London Math. Soc.* (3) 101 (2010), 623–654, §3.
-/

@[expose] public section

open scoped Quandles TensorProduct
open TauCeti.Comodule (weightSpace weightProj weightDecomposition weightDecomposition_sum
  weightDecomposition_apply weightProj_mem_weightSpace weightProj_of_mem weightProj_of_mem_of_ne
  mem_weightSpace)

namespace NicholsAlgebra

open scoped YDNichols

/-! ### 1. Weight-Projection Sum Helpers and Dual Yetter–Drinfeld Module -/

section WeightSum

variable {K G M : Type*} [CommSemiring K] [Group G] [Fintype G]
variable [AddCommMonoid M] [Module K M] [TauCeti.Comodule K (MonoidAlgebra K G) M]

omit [Group G] in
theorem ydSum_weightProj (v : M) : ∑ g : G, weightProj K G M g v = v := by
  conv_rhs => rw [← weightDecomposition_sum (R := K) (G := G) v, Finsupp.sum]
  simp_rw [weightDecomposition_apply]
  exact (Finset.sum_subset (Finset.subset_univ _) fun g _ hg ↦ by
    simpa [Finsupp.mem_support_iff, weightDecomposition_apply] using hg).symm

theorem ydSum_weightProj_inv (v : M) : ∑ g : G, weightProj K G M g⁻¹ v = v :=
  (Fintype.sum_equiv (Equiv.inv G) _ _ fun _ ↦ rfl).trans (ydSum_weightProj v)

end WeightSum

section DualYDModule

variable {K G M : Type*} [Field K] [Group G]
variable [AddCommMonoid M] [Module K M] [Module (MonoidAlgebra K G) M]
variable [IsScalarTower K (MonoidAlgebra K G) M]

variable (K G M) in
/-- Representation `K[G] →ₐ[K] End_K(M*)` acting by `(g • φ)(v) = φ(g⁻¹ • v)`. -/
noncomputable def ydDualRepAlgHom :
    MonoidAlgebra K G →ₐ[K] Module.End K (Module.Dual K M) :=
  MonoidAlgebra.lift K (Module.End K (Module.Dual K M)) G
    { toFun := fun g ↦ (ydActEquiv K G M g⁻¹).toLinearMap.dualMap
      map_one' := by ext φ v; simp
      map_mul' := fun a b ↦ by
        ext φ v
        simp only [mul_apply_eq_comp, LinearMap.dualMap_apply, LinearEquiv.coe_coe,
          ydActEquiv_apply, mul_inv_rev, ← mul_smul, MonoidAlgebra.single_mul_single, one_mul] }

@[simp] theorem ydDualRepAlgHom_single_one (g : G) (φ : Module.Dual K M) (v : M) :
    ydDualRepAlgHom K G M (MonoidAlgebra.single g (1 : K)) φ v =
      φ (MonoidAlgebra.single g⁻¹ (1 : K) • v) := by
  simp [ydDualRepAlgHom]

variable (K G M) in
/-- Canonical `MonoidAlgebra K G`-module structure on `Module.Dual K M`. -/
@[instance_reducible] noncomputable def ydDualModule :
    Module (MonoidAlgebra K G) (Module.Dual K M) :=
  Module.compHom (Module.Dual K M) (ydDualRepAlgHom K G M).toRingHom

theorem ydDual_single_one_smul (g : G) (φ : Module.Dual K M) (v : M) :
    let _ := ydDualModule K G M
    (MonoidAlgebra.single g (1 : K) • φ) v = φ (MonoidAlgebra.single g⁻¹ (1 : K) • v) :=
  ydDualRepAlgHom_single_one g φ v

variable (K G M) in
/-- `IsScalarTower K (MonoidAlgebra K G) (Module.Dual K M)`. -/
theorem ydDualIsScalarTower :
    let _ := ydDualModule K G M
    IsScalarTower K (MonoidAlgebra K G) (Module.Dual K M) := by
  let _ := ydDualModule K G M
  refine ⟨fun r a φ ↦ ?_⟩
  change ydDualRepAlgHom K G M (r • a) φ = r • ydDualRepAlgHom K G M a φ
  rw [map_smul]; rfl

variable [Fintype G] [TauCeti.Comodule K (MonoidAlgebra K G) M]

variable (K G M) in
/-- Right `K[G]`-coaction `φ ↦ ∑ g, (φ ∘ weightProj g⁻¹) ⊗ single g 1` on `Module.Dual K M`. -/
noncomputable def ydDualCoactLin :
    Module.Dual K M →ₗ[K] Module.Dual K M ⊗[K] MonoidAlgebra K G :=
  ∑ g : G, (TensorProduct.mk K (Module.Dual K M) (MonoidAlgebra K G)).flip
    (MonoidAlgebra.single g (1 : K)) ∘ₗ (weightProj K G M g⁻¹).dualMap

omit [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M] in
@[simp] theorem ydDualCoactLin_apply (φ : Module.Dual K M) :
    ydDualCoactLin K G M φ =
      ∑ g : G, (φ ∘ₗ weightProj K G M g⁻¹) ⊗ₜ[K] MonoidAlgebra.single g (1 : K) := by
  simp only [ydDualCoactLin, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

variable (K G M) in
/-- Canonical `TauCeti.Comodule K (MonoidAlgebra K G)` structure on `Module.Dual K M`. -/
@[instance_reducible] noncomputable def ydDualComodule :
    TauCeti.Comodule K (MonoidAlgebra K G) (Module.Dual K M) where
  coact := ydDualCoactLin K G M
  coassoc := by
    refine LinearMap.ext fun φ ↦ ?_
    simp only [LinearMap.comp_apply, ydDualCoactLin_apply, map_sum, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, TensorProduct.sum_tmul, MonoidAlgebra.comul_single,
      CommSemiring.comul_apply, TensorProduct.map_tmul, MonoidAlgebra.lsingle_apply]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.sum_eq_single g]
    · rw [LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul]
      congr 1
      ext v
      simp [weightProj_of_mem (weightProj_mem_weightSpace g⁻¹ v)]
    · intro h _ hhg
      have h0 : (φ ∘ₗ weightProj K G M g⁻¹) ∘ₗ weightProj K G M h⁻¹ = 0 := by
        ext v
        simp [weightProj_of_mem_of_ne (fun heq ↦ hhg (inv_injective heq).symm)
          (weightProj_mem_weightSpace h⁻¹ v)]
      rw [h0, TensorProduct.zero_tmul, TensorProduct.zero_tmul, map_zero]
    · intro hg; exact absurd (Finset.mem_univ g) hg
  lTensor_counit_comp_coact := by
    refine LinearMap.ext fun φ ↦ ?_
    simp only [LinearMap.comp_apply, ydDualCoactLin_apply, map_sum, LinearMap.lTensor_tmul,
      MonoidAlgebra.counit_single, CommSemiring.counit_apply, LinearMap.flip_apply,
      TensorProduct.mk_apply, ← TensorProduct.sum_tmul]
    congr 1
    ext v
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, ← map_sum, ydSum_weightProj_inv]

omit [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M] in
theorem ydDual_weightProj (g : G) (φ : Module.Dual K M) :
    let _ := ydDualComodule K G M
    weightProj K G (Module.Dual K M) g φ = φ ∘ₗ weightProj K G M g⁻¹ := by
  intro _
  rw [TauCeti.Comodule.weightProj_apply]
  change LinearMap.tensorComponent (TauCeti.Comodule.monoidCoeff K G g)
    (ydDualCoactLin K G M φ) = _
  rw [ydDualCoactLin_apply, map_sum, Finset.sum_eq_single g]
  · simp [LinearMap.tensorComponent_tmul, TauCeti.Comodule.monoidCoeff_apply]
  · intro h _ hhg
    simp [LinearMap.tensorComponent_tmul, TauCeti.Comodule.monoidCoeff_apply,
      MonoidAlgebra.coeff_single, hhg]
  · intro hg; exact absurd (Finset.mem_univ g) hg

omit [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M] in
theorem mem_weightSpace_ydDual_iff {x : G} {φ : Module.Dual K M} :
    let _ := ydDualComodule K G M
    φ ∈ weightSpace K G (Module.Dual K M) x ↔
      ∀ g : G, g ≠ x⁻¹ → ∀ v ∈ weightSpace K G M g, φ v = 0 := by
  let _ := ydDualComodule K G M
  constructor
  · intro hφ g hgx v hv
    have heq := weightProj_of_mem hφ
    rw [ydDual_weightProj] at heq
    rw [← heq, LinearMap.comp_apply, weightProj_of_mem_of_ne hgx.symm hv, map_zero]
  · intro h0
    have hproj : weightProj K G (Module.Dual K M) x φ = φ := by
      rw [ydDual_weightProj]
      ext v
      rw [LinearMap.comp_apply]
      conv_rhs => rw [← ydSum_weightProj_inv (K := K) (G := G) v, map_sum]
      rw [Finset.sum_eq_single x]
      · intro g _ hgx
        exact h0 g⁻¹ (fun heq ↦ hgx (inv_injective heq)) _ (weightProj_mem_weightSpace g⁻¹ v)
      · intro hx; exact absurd (Finset.mem_univ x) hx
    rw [← hproj]
    exact weightProj_mem_weightSpace x φ

omit [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M] in
theorem ydDual_apply_eq_zero_of_ne_inv {x g : G} {φ : Module.Dual K M} {v : M} :
    let _ := ydDualComodule K G M
    φ ∈ weightSpace K G (Module.Dual K M) x → v ∈ weightSpace K G M g → g ≠ x⁻¹ → φ v = 0 := by
  intro _ hφ hv hgx
  exact (mem_weightSpace_ydDual_iff.mp hφ) g hgx v hv

variable (K G M) in
/-- Canonical `YetterDrinfeldModule K G` structure on `Module.Dual K M`. -/
theorem ydDualYetterDrinfeld [YetterDrinfeldModule K G M] :
    let _ := ydDualModule K G M
    let _ := ydDualIsScalarTower K G M
    let _ := ydDualComodule K G M
    YetterDrinfeldModule K G (Module.Dual K M) := by
  let _ := ydDualModule K G M
  let _ := ydDualIsScalarTower K G M
  let _ := ydDualComodule K G M
  refine ⟨fun a x φ hφ ↦ mem_weightSpace_ydDual_iff.mpr fun g hgx v hv ↦ ?_⟩
  rw [ydDual_single_one_smul]
  have hv' := ydAct_mem_weightSpace a⁻¹ g hv
  refine ydDual_apply_eq_zero_of_ne_inv hφ hv' fun heq ↦ hgx ?_
  rw [conjAct_apply] at heq ⊢
  have h1 := congrArg (fun z ↦ a * z * a⁻¹) heq
  simpa [mul_assoc] using h1

end DualYDModule

namespace YDNichols

variable {K G M : Type*} [Field K] [Group G] [AddCommGroup M] [Module K M]
variable [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M]

/-- Scoped `MonoidAlgebra K G`-module instance on `Module.Dual K M`. -/
noncomputable scoped instance instModuleYDDual :
    Module (MonoidAlgebra K G) (Module.Dual K M) :=
  ydDualModule K G M

/-- Scoped `IsScalarTower K (MonoidAlgebra K G)` instance on `Module.Dual K M`. -/
scoped instance instIsScalarTowerYDDual :
    IsScalarTower K (MonoidAlgebra K G) (Module.Dual K M) :=
  ydDualIsScalarTower K G M

variable [Fintype G] [TauCeti.Comodule K (MonoidAlgebra K G) M]

/-- Scoped `TauCeti.Comodule K (MonoidAlgebra K G)` instance on `Module.Dual K M`. -/
noncomputable scoped instance instComoduleYDDual :
    TauCeti.Comodule K (MonoidAlgebra K G) (Module.Dual K M) :=
  ydDualComodule K G M

/-- Scoped `YetterDrinfeldModule K G` instance on `Module.Dual K M`. -/
scoped instance instYetterDrinfeldYDDual [YetterDrinfeldModule K G M] :
    YetterDrinfeldModule K G (Module.Dual K M) :=
  ydDualYetterDrinfeld K G M

end YDNichols

/-! ### 2. Bilinear Evaluation on `BraidedTensor` and Braided-Opposite Dual Algebra `YDDualHopf` -/

section BTEval

variable {K G A B : Type*} [Field K] [AddCommMonoid A] [Module K A]
variable [AddCommMonoid B] [Module K B]

variable (K G) in
/-- Bilinear evaluation `A* → B* → (A ⊗_c B) → K`, `(φ, ψ, a ⊗ b) ↦ φ a * ψ b`. -/
noncomputable def btEval :
    Module.Dual K A →ₗ[K] Module.Dual K B →ₗ[K] BraidedTensor K G A B →ₗ[K] K :=
  LinearMap.mk₂ K
    (fun φ ψ ↦ TensorProduct.lift (LinearMap.mk₂ K
      (fun (a : A) (b : B) ↦ φ a * ψ b)
      (fun _ _ _ ↦ by rw [map_add, add_mul])
      (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, mul_assoc]; rfl)
      (fun _ _ _ ↦ by rw [map_add, mul_add])
      (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, mul_left_comm]; rfl)) ∘ₗ
      (BraidedTensor.toTensorEquiv K G A B).toLinearMap)
    (fun φ₁ φ₂ ψ ↦ by
      refine LinearMap.ext fun z ↦ ?_
      induction z using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      | btmul_case a b => simp [add_mul])
    (fun c φ ψ ↦ by
      refine LinearMap.ext fun z ↦ ?_
      induction z using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      | btmul_case a b => simp [mul_assoc])
    (fun φ ψ₁ ψ₂ ↦ by
      refine LinearMap.ext fun z ↦ ?_
      induction z using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      | btmul_case a b => simp [mul_add])
    (fun c φ ψ ↦ by
      refine LinearMap.ext fun z ↦ ?_
      induction z using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      | btmul_case a b => simp [mul_left_comm])

@[simp] theorem btEval_btmul (φ : Module.Dual K A) (ψ : Module.Dual K B) (a : A) (b : B) :
    btEval K G φ ψ (BraidedTensor.btmul a b) = φ a * ψ b := rfl

end BTEval

/-- Wrapper around `Module.Dual K (YDNicholsAlgebra K G M₁)` carrying the braided-opposite dual
Hopf algebra structure `H = B₁*`. -/
@[ext]
structure YDDualHopf (K G M₁ : Type*) [Field K] [Group G]
    [AddCommGroup M₁] [Module K M₁] [Module (MonoidAlgebra K G) M₁]
    [IsScalarTower K (MonoidAlgebra K G) M₁] [TauCeti.Comodule K (MonoidAlgebra K G) M₁]
    [YetterDrinfeldModule K G M₁] where
  /-- Underlying `K`-linear functional on `YDNicholsAlgebra K G M₁`. -/
  toDual : Module.Dual K (YDNicholsAlgebra K G M₁)

namespace YDDualHopf

section LinearAndYD

variable {K G M₁ : Type*} [Field K] [Group G]
variable [AddCommGroup M₁] [Module K M₁] [Module (MonoidAlgebra K G) M₁]
variable [IsScalarTower K (MonoidAlgebra K G) M₁]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₁] [YetterDrinfeldModule K G M₁]

noncomputable instance instAddCommGroup : AddCommGroup (YDDualHopf K G M₁) where
  add f g := ⟨f.toDual + g.toDual⟩
  add_assoc f g h := YDDualHopf.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add f := YDDualHopf.ext (zero_add _)
  add_zero f := YDDualHopf.ext (add_zero _)
  nsmul n f := ⟨n • f.toDual⟩
  nsmul_zero f := YDDualHopf.ext (zero_nsmul _)
  nsmul_succ n f := YDDualHopf.ext (succ_nsmul _ _)
  neg f := ⟨-f.toDual⟩
  zsmul n f := ⟨n • f.toDual⟩
  zsmul_zero' f := YDDualHopf.ext (zero_zsmul _)
  zsmul_succ' n f := YDDualHopf.ext (SubNegMonoid.zsmul_succ' n f.toDual)
  zsmul_neg' n f := YDDualHopf.ext (SubNegMonoid.zsmul_neg' n f.toDual)
  neg_add_cancel f := YDDualHopf.ext (neg_add_cancel _)
  add_comm f g := YDDualHopf.ext (add_comm _ _)

noncomputable instance instModule : Module K (YDDualHopf K G M₁) where
  smul c f := ⟨c • f.toDual⟩
  one_smul f := YDDualHopf.ext (one_smul K f.toDual)
  mul_smul c d f := YDDualHopf.ext (mul_smul c d f.toDual)
  smul_zero c := YDDualHopf.ext (smul_zero c)
  smul_add c f g := YDDualHopf.ext (smul_add c f.toDual g.toDual)
  add_smul c d f := YDDualHopf.ext (add_smul c d f.toDual)
  zero_smul f := YDDualHopf.ext (zero_smul K f.toDual)

@[simp] theorem toDual_zero : (0 : YDDualHopf K G M₁).toDual = 0 := rfl

@[simp] theorem toDual_add (f g : YDDualHopf K G M₁) :
    (f + g).toDual = f.toDual + g.toDual := rfl

@[simp] theorem toDual_neg (f : YDDualHopf K G M₁) : (-f).toDual = -f.toDual := rfl

@[simp] theorem toDual_sub (f g : YDDualHopf K G M₁) :
    (f - g).toDual = f.toDual - g.toDual := by
  rw [sub_eq_add_neg, sub_eq_add_neg, toDual_add, toDual_neg]

@[simp] theorem toDual_smul (c : K) (f : YDDualHopf K G M₁) :
    (c • f).toDual = c • f.toDual := rfl

variable (K G M₁) in
/-- Canonical `K`-linear equivalence `YDDualHopf K G M₁ ≃ₗ[K] Module.Dual K B₁`. -/
noncomputable def toDualEquiv :
    YDDualHopf K G M₁ ≃ₗ[K] Module.Dual K (YDNicholsAlgebra K G M₁) where
  toFun := toDual
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem toDualEquiv_apply (f : YDDualHopf K G M₁) :
    toDualEquiv K G M₁ f = f.toDual := rfl

@[simp] theorem toDualEquiv_symm_apply (φ : Module.Dual K (YDNicholsAlgebra K G M₁)) :
    (toDualEquiv K G M₁).symm φ = ⟨φ⟩ := rfl

@[simp] theorem toDual_sum {ι : Type*} (s : Finset ι) (f : ι → YDDualHopf K G M₁) :
    (∑ i ∈ s, f i).toDual = ∑ i ∈ s, (f i).toDual :=
  map_sum (toDualEquiv K G M₁) f s

noncomputable instance instModuleMonoidAlgebra :
    Module (MonoidAlgebra K G) (YDDualHopf K G M₁) where
  smul a f := ⟨ydDualRepAlgHom K G (YDNicholsAlgebra K G M₁) a f.toDual⟩
  one_smul f := YDDualHopf.ext (by
    change ydDualRepAlgHom K G (YDNicholsAlgebra K G M₁) 1 f.toDual = f.toDual
    rw [map_one]; rfl)
  mul_smul a b f := YDDualHopf.ext (by
    change ydDualRepAlgHom K G (YDNicholsAlgebra K G M₁) (a * b) f.toDual =
      ydDualRepAlgHom K G (YDNicholsAlgebra K G M₁) a
        (ydDualRepAlgHom K G (YDNicholsAlgebra K G M₁) b f.toDual)
    rw [map_mul]; rfl)
  smul_zero a := YDDualHopf.ext (map_zero _)
  smul_add a f g := YDDualHopf.ext (map_add _ _ _)
  add_smul a b f := YDDualHopf.ext (by
    change ydDualRepAlgHom K G (YDNicholsAlgebra K G M₁) (a + b) f.toDual =
      ydDualRepAlgHom K G (YDNicholsAlgebra K G M₁) a f.toDual +
        ydDualRepAlgHom K G (YDNicholsAlgebra K G M₁) b f.toDual
    rw [map_add]; rfl)
  zero_smul f := YDDualHopf.ext (by
    change ydDualRepAlgHom K G (YDNicholsAlgebra K G M₁) 0 f.toDual = 0
    rw [map_zero]; rfl)

@[simp] theorem toDual_monoidSmul (a : MonoidAlgebra K G) (f : YDDualHopf K G M₁) :
    (a • f).toDual = ydDualRepAlgHom K G (YDNicholsAlgebra K G M₁) a f.toDual := rfl

theorem single_one_smul_apply (g : G) (f : YDDualHopf K G M₁) (u : YDNicholsAlgebra K G M₁) :
    (MonoidAlgebra.single g (1 : K) • f).toDual u =
      f.toDual (MonoidAlgebra.single g⁻¹ (1 : K) • u) :=
  ydDualRepAlgHom_single_one g f.toDual u

instance instIsScalarTower : IsScalarTower K (MonoidAlgebra K G) (YDDualHopf K G M₁) :=
  ⟨fun r a f ↦ YDDualHopf.ext (by
    change ydDualRepAlgHom K G (YDNicholsAlgebra K G M₁) (r • a) f.toDual =
      r • ydDualRepAlgHom K G (YDNicholsAlgebra K G M₁) a f.toDual
    rw [map_smul]; rfl)⟩

variable [Fintype G]

noncomputable instance instComodule :
    TauCeti.Comodule K (MonoidAlgebra K G) (YDDualHopf K G M₁) :=
  let _ := ydDualComodule K G (YDNicholsAlgebra K G M₁)
  ydTransportComodule K G (toDualEquiv K G M₁).symm

theorem toDual_weightProj (g : G) (f : YDDualHopf K G M₁) :
    (weightProj K G (YDDualHopf K G M₁) g f).toDual =
      f.toDual ∘ₗ weightProj K G (YDNicholsAlgebra K G M₁) g⁻¹ := by
  let _ := ydDualComodule K G (YDNicholsAlgebra K G M₁)
  have h := congrArg toDual
    (weightProj_ydTransport (K := K) (G := G) (toDualEquiv K G M₁).symm g f)
  simpa [ydDual_weightProj] using h

theorem mem_weightSpace_iff {x : G} {f : YDDualHopf K G M₁} :
    f ∈ weightSpace K G (YDDualHopf K G M₁) x ↔
      ∀ g : G, g ≠ x⁻¹ → ∀ u ∈ weightSpace K G (YDNicholsAlgebra K G M₁) g, f.toDual u = 0 := by
  constructor
  · intro hf g hgx u hu
    have heq := congrArg toDual (weightProj_of_mem hf)
    rw [toDual_weightProj] at heq
    rw [← heq, LinearMap.comp_apply, weightProj_of_mem_of_ne hgx.symm hu, map_zero]
  · intro h0
    have hproj : weightProj K G (YDDualHopf K G M₁) x f = f := by
      ext u
      rw [toDual_weightProj, LinearMap.comp_apply]
      conv_rhs => rw [← ydSum_weightProj_inv (K := K) (G := G) u, map_sum]
      rw [Finset.sum_eq_single x]
      · intro g _ hgx
        exact h0 g⁻¹ (fun heq ↦ hgx (inv_injective heq)) _ (weightProj_mem_weightSpace g⁻¹ u)
      · intro hx; exact absurd (Finset.mem_univ x) hx
    rw [← hproj]
    exact weightProj_mem_weightSpace x f

theorem toDual_eq_zero_of_ne_inv {x g : G} {f : YDDualHopf K G M₁}
    {u : YDNicholsAlgebra K G M₁} (hf : f ∈ weightSpace K G (YDDualHopf K G M₁) x)
    (hu : u ∈ weightSpace K G (YDNicholsAlgebra K G M₁) g) (hgx : g ≠ x⁻¹) :
    f.toDual u = 0 :=
  (mem_weightSpace_iff.mp hf) g hgx u hu

instance instYetterDrinfeldModule : YetterDrinfeldModule K G (YDDualHopf K G M₁) := by
  refine ⟨fun a x f hf ↦ mem_weightSpace_iff.mpr fun g hgx u hu ↦ ?_⟩
  rw [single_one_smul_apply]
  have hu' := ydAct_mem_weightSpace a⁻¹ g hu
  refine toDual_eq_zero_of_ne_inv hf hu' fun heq ↦ hgx ?_
  rw [conjAct_apply] at heq ⊢
  have h1 := congrArg (fun z ↦ a * z * a⁻¹) heq
  simpa [mul_assoc] using h1

/-! #### Braided-Opposite Dual Multiplication -/

/-- Braided-opposite dual multiplication: for `f ∈ H_x`, `(f * g)(u) = ∑ f(u₁) (x • g)(u₂)`. -/
private noncomputable def mulDef (f g : YDDualHopf K G M₁) : YDDualHopf K G M₁ :=
  ⟨∑ x : G, btEval K G (weightProj K G (YDDualHopf K G M₁) x f).toDual
    (MonoidAlgebra.single x (1 : K) • g).toDual ∘ₗ (ydComul K G M₁).toLinearMap⟩

/-- Multiplicative unit `1_H = ydCounit K G M₁`. -/
private noncomputable def oneDef : YDDualHopf K G M₁ := ⟨(ydCounit K G M₁).toLinearMap⟩

private theorem mulDef_toDual (f g : YDDualHopf K G M₁) (u : YDNicholsAlgebra K G M₁) :
    (mulDef f g).toDual u =
      ∑ x : G, btEval K G (weightProj K G (YDDualHopf K G M₁) x f).toDual
        (MonoidAlgebra.single x (1 : K) • g).toDual (ydComul K G M₁ u) := by
  simp [mulDef]

private theorem mulDef_toDual_of_mem_weightSpace {x : G} {f : YDDualHopf K G M₁}
    (hf : f ∈ weightSpace K G (YDDualHopf K G M₁) x) (g : YDDualHopf K G M₁)
    (u : YDNicholsAlgebra K G M₁) :
    (mulDef f g).toDual u =
      btEval K G f.toDual (MonoidAlgebra.single x (1 : K) • g).toDual (ydComul K G M₁ u) := by
  rw [mulDef_toDual, Finset.sum_eq_single x]
  · rw [weightProj_of_mem hf]
  · intro y _ hyx; rw [weightProj_of_mem_of_ne hyx hf, toDual_zero, map_zero, LinearMap.zero_apply,
      LinearMap.zero_apply]
  · intro hx; exact absurd (Finset.mem_univ x) hx

private theorem oneDef_mem_weightSpace : oneDef (K := K) (G := G) (M₁ := M₁) ∈
    weightSpace K G (YDDualHopf K G M₁) 1 := by
  refine mem_weightSpace_iff.mpr fun g hg u hu ↦ ?_
  rw [inv_one] at hg
  exact ydCounit_eq_zero_of_mem_weightSpace hg hu

omit [Fintype G] in
private theorem single_one_smul_oneDef (g : G) :
    MonoidAlgebra.single g (1 : K) • oneDef (K := K) (G := G) (M₁ := M₁) = oneDef := by
  ext u
  rw [single_one_smul_apply]
  exact ydCounit_single_one_smul g⁻¹ u

private theorem mulDef_mem_weightSpace {x y : G} {f g : YDDualHopf K G M₁}
    (hf : f ∈ weightSpace K G (YDDualHopf K G M₁) x)
    (hg : g ∈ weightSpace K G (YDDualHopf K G M₁) y) :
    mulDef f g ∈ weightSpace K G (YDDualHopf K G M₁) (x * y) := by
  refine mem_weightSpace_iff.mpr fun w hw u hu ↦ ?_
  rw [mulDef_toDual_of_mem_weightSpace hf g u]
  have hcom := ydComul_mem_weightSpace hu
  have hstep : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁),
      btEval K G f.toDual (MonoidAlgebra.single x (1 : K) • g).toDual
        (weightProj K G _ w z) = 0 := fun z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
    | btmul_case a b =>
      rw [← weightDecomposition_sum (R := K) (G := G) a, Finsupp.sum,
        BraidedTensor.sum_btmul, map_sum, map_sum]
      refine Finset.sum_eq_zero fun u₁ _ ↦ ?_
      rw [weightDecomposition_apply]
      rw [← weightDecomposition_sum (R := K) (G := G) b, Finsupp.sum,
        BraidedTensor.btmul_sum, map_sum, map_sum]
      refine Finset.sum_eq_zero fun u₂ _ ↦ ?_
      rw [weightDecomposition_apply]
      have ha := weightProj_mem_weightSpace (R := K) (G := G) u₁ a
      have hb := weightProj_mem_weightSpace (R := K) (G := G) u₂ b
      have hab := BraidedTensor.btmul_mem_weightSpace ha hb
      by_cases huw : u₁ * u₂ = w
      · rw [weightProj_of_mem (huw ▸ hab), btEval_btmul]
        by_cases hu1 : u₁ = x⁻¹
        · have hu2 : u₂ ≠ (conjAct x y)⁻¹ := by
            intro h2
            apply hw
            rw [← huw, hu1, h2, conjAct_apply, mul_inv_rev, mul_inv_rev, inv_inv]
            group
          rw [toDual_eq_zero_of_ne_inv (ydAct_mem_weightSpace x y hg) hb hu2, mul_zero]
        · rw [toDual_eq_zero_of_ne_inv hf ha hu1, zero_mul]
      · rw [weightProj_of_mem_of_ne (Ne.symm huw) hab, map_zero]
  rw [← weightProj_of_mem hcom]
  exact hstep _

private theorem single_one_smul_mulDef (k : G) (f g : YDDualHopf K G M₁) :
    MonoidAlgebra.single k (1 : K) • mulDef f g =
      mulDef (MonoidAlgebra.single k (1 : K) • f) (MonoidAlgebra.single k (1 : K) • g) := by
  have hhom : ∀ (x : G) {f₀ : YDDualHopf K G M₁},
      f₀ ∈ weightSpace K G (YDDualHopf K G M₁) x →
      MonoidAlgebra.single k (1 : K) • mulDef f₀ g =
        mulDef (MonoidAlgebra.single k (1 : K) • f₀) (MonoidAlgebra.single k (1 : K) • g) := by
    intro x f₀ hf₀
    ext u
    rw [single_one_smul_apply, mulDef_toDual_of_mem_weightSpace hf₀,
      mulDef_toDual_of_mem_weightSpace (ydAct_mem_weightSpace k x hf₀), ydComul_single_one_smul]
    induction ydComul K G M₁ u using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
    | btmul_case a b =>
      rw [BraidedTensor.single_one_smul_btmul, btEval_btmul, btEval_btmul, single_one_smul_apply,
        single_one_smul_apply, single_one_smul_apply, single_one_smul_apply, ← mul_smul,
        ← mul_smul, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul]
      have hgrp : x⁻¹ * k⁻¹ = k⁻¹ * (conjAct k x)⁻¹ := by rw [conjAct_apply]; group
      rw [hgrp]
  have hmul_sum : ∀ (s : Finset G) (F : G → YDDualHopf K G M₁) (h : YDDualHopf K G M₁),
      mulDef (∑ x ∈ s, F x) h = ∑ x ∈ s, mulDef (F x) h := fun s F h ↦ by
    ext u
    simp only [mulDef_toDual, toDual_sum, LinearMap.sum_apply, map_sum]
    exact Finset.sum_comm
  conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) f]
  conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) f]
  rw [hmul_sum, Finset.smul_sum, Finset.smul_sum, hmul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ hhom x (weightProj_mem_weightSpace x f)

private theorem mulDef_assoc_hom {x y : G} {f g : YDDualHopf K G M₁} (h : YDDualHopf K G M₁)
    (hf : f ∈ weightSpace K G (YDDualHopf K G M₁) x)
    (hg : g ∈ weightSpace K G (YDDualHopf K G M₁) y) :
    mulDef (mulDef f g) h = mulDef f (mulDef g h) := by
  ext u
  rw [mulDef_toDual_of_mem_weightSpace (mulDef_mem_weightSpace hf hg),
    mulDef_toDual_of_mem_weightSpace hf]
  let eval3 (φ₁ φ₂ φ₃ : Module.Dual K (YDNicholsAlgebra K G M₁)) :
      BraidedTensor K G (YDNicholsAlgebra K G M₁)
        (BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁)) →ₗ[K] K :=
    btEval K G φ₁ (btEval K G φ₂ φ₃)
  have hL : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁),
      btEval K G (mulDef f g).toDual (MonoidAlgebra.single (x * y) (1 : K) • h).toDual z =
      eval3 f.toDual (MonoidAlgebra.single x (1 : K) • g).toDual
        (MonoidAlgebra.single (x * y) (1 : K) • h).toDual
        (btAssoc K G _ _ _ (btMapLin (ydComul K G M₁).toLinearMap LinearMap.id z)) := fun z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | btmul_case a b =>
      rw [btEval_btmul, mulDef_toDual_of_mem_weightSpace hf g a, btMapLin_btmul, LinearMap.id_apply,
        AlgHom.toLinearMap_apply]
      induction ydComul K G M₁ a using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ =>
        simp only [BraidedTensor.add_btmul, map_add, add_mul, h₁, h₂]
      | btmul_case a₁ a₂ =>
        dsimp only [eval3]
        rw [btAssoc_btmul, btEval_btmul, btEval_btmul, btEval_btmul, mul_assoc]
  have hR : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁),
      btEval K G f.toDual (MonoidAlgebra.single x (1 : K) • mulDef g h).toDual z =
      eval3 f.toDual (MonoidAlgebra.single x (1 : K) • g).toDual
        (MonoidAlgebra.single (x * y) (1 : K) • h).toDual
        (btMapLin LinearMap.id (ydComul K G M₁).toLinearMap z) := fun z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | btmul_case a b =>
      rw [btEval_btmul, single_one_smul_mulDef,
        mulDef_toDual_of_mem_weightSpace (ydAct_mem_weightSpace x y hg), btMapLin_btmul,
        LinearMap.id_apply, AlgHom.toLinearMap_apply]
      have hxy : MonoidAlgebra.single (conjAct x y) (1 : K) •
          (MonoidAlgebra.single x (1 : K) • h) = MonoidAlgebra.single (x * y) (1 : K) • h := by
        rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul, conjAct_apply,
          inv_mul_cancel_right]
      rw [hxy]
      induction ydComul K G M₁ b using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [BraidedTensor.btmul_add, map_add, mul_add, h₁, h₂]
      | btmul_case b₁ b₂ =>
        dsimp only [eval3]
        rw [btEval_btmul, btEval_btmul, btEval_btmul]
  rw [hL, hR, btAssoc_btMapLin_ydComul]

noncomputable instance instRing : Ring (YDDualHopf K G M₁) where
  __ := instAddCommGroup
  mul f g := ⟨∑ x : G, btEval K G (weightProj K G (YDDualHopf K G M₁) x f).toDual
    (MonoidAlgebra.single x (1 : K) • g).toDual ∘ₗ (ydComul K G M₁).toLinearMap⟩
  one := ⟨(ydCounit K G M₁).toLinearMap⟩
  left_distrib f g h := by
    ext u
    change (mulDef f (g + h)).toDual u = (mulDef f g).toDual u + (mulDef f h).toDual u
    simp [mulDef_toDual, smul_add, map_add, Finset.sum_add_distrib]
  right_distrib f g h := by
    ext u
    change (mulDef (f + g) h).toDual u = (mulDef f h).toDual u + (mulDef g h).toDual u
    simp [mulDef_toDual, map_add, Finset.sum_add_distrib]
  zero_mul f := by
    ext u; change (mulDef 0 f).toDual u = 0; simp [mulDef_toDual]
  mul_zero f := by
    ext u; change (mulDef f 0).toDual u = 0; simp [mulDef_toDual]
  one_mul f := by
    ext u
    change (mulDef oneDef f).toDual u = f.toDual u
    rw [mulDef_toDual_of_mem_weightSpace oneDef_mem_weightSpace, single_one_one_smul]
    have hstep : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁),
        btEval K G (ydCounit K G M₁).toLinearMap f.toDual z =
        f.toDual (BraidedTensor.counitLeft (ydCounit K G M₁)
          (ydCounit_single_one_smul (K := K) (G := G)) z) := fun z ↦ by
      induction z using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      | btmul_case a b => simp
    change btEval K G (ydCounit K G M₁).toLinearMap f.toDual (ydComul K G M₁ u) = f.toDual u
    rw [hstep, counitLeft_ydComul]
  mul_one f := by
    ext u
    change (mulDef f oneDef).toDual u = f.toDual u
    rw [mulDef_toDual]
    have hstep : ∀ (x : G)
        (z : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁)),
        btEval K G (weightProj K G (YDDualHopf K G M₁) x f).toDual
          (MonoidAlgebra.single x (1 : K) • oneDef).toDual z =
        (weightProj K G (YDDualHopf K G M₁) x f).toDual
          (BraidedTensor.counitRight (ydCounit K G M₁)
            (fun _ _ hg hb ↦ ydCounit_eq_zero_of_mem_weightSpace hg hb) z) := fun x z ↦ by
      rw [single_one_smul_oneDef]
      induction z using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      | btmul_case a b => simp [oneDef, mul_comm]
    simp_rw [hstep, counitRight_ydComul]
    rw [← LinearMap.sum_apply, ← toDual_sum, ydSum_weightProj]
  mul_assoc f g h := by
    have hmul_sumL : ∀ (s : Finset G) (F : G → YDDualHopf K G M₁) (b : YDDualHopf K G M₁),
        mulDef (∑ x ∈ s, F x) b = ∑ x ∈ s, mulDef (F x) b := fun s F b ↦ by
      ext u
      simp only [mulDef_toDual, toDual_sum, LinearMap.sum_apply, map_sum]
      exact Finset.sum_comm
    have hmul_sumR : ∀ (a : YDDualHopf K G M₁) (s : Finset G) (F : G → YDDualHopf K G M₁),
        mulDef a (∑ x ∈ s, F x) = ∑ x ∈ s, mulDef a (F x) := fun a s F ↦ by
      ext u
      simp only [mulDef_toDual, toDual_sum, LinearMap.sum_apply, Finset.smul_sum, map_sum]
      exact Finset.sum_comm
    change mulDef (mulDef f g) h = mulDef f (mulDef g h)
    conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) f, ← ydSum_weightProj (K := K) (G := G) g]
    conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) f, ← ydSum_weightProj (K := K) (G := G) g]
    simp_rw [hmul_sumL, hmul_sumR, hmul_sumL]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
      mulDef_assoc_hom h (weightProj_mem_weightSpace x f) (weightProj_mem_weightSpace y g)

@[simp] theorem toDual_one (u : YDNicholsAlgebra K G M₁) :
    (1 : YDDualHopf K G M₁).toDual u = ydCounit K G M₁ u := rfl

theorem mul_toDual_apply (f g : YDDualHopf K G M₁) (u : YDNicholsAlgebra K G M₁) :
    (f * g).toDual u =
      ∑ x : G, btEval K G (weightProj K G (YDDualHopf K G M₁) x f).toDual
        (MonoidAlgebra.single x (1 : K) • g).toDual (ydComul K G M₁ u) :=
  mulDef_toDual f g u

theorem mul_toDual_of_mem_weightSpace {x : G} {f : YDDualHopf K G M₁}
    (hf : f ∈ weightSpace K G (YDDualHopf K G M₁) x) (g : YDDualHopf K G M₁)
    (u : YDNicholsAlgebra K G M₁) :
    (f * g).toDual u =
      btEval K G f.toDual (MonoidAlgebra.single x (1 : K) • g).toDual (ydComul K G M₁ u) :=
  mulDef_toDual_of_mem_weightSpace hf g u

noncomputable instance instAlgebra : Algebra K (YDDualHopf K G M₁) :=
  Algebra.ofModule
    (fun r f g ↦ by ext u; simp [mul_toDual_apply, Finset.mul_sum])
    (fun r f g ↦ by
      ext u
      simp only [mul_toDual_apply, toDual_smul, LinearMap.smul_apply, smul_eq_mul,
        single_one_smul_smul, map_smul, Finset.mul_sum])

instance instIsYDAlgebra : IsYDAlgebra K G (YDDualHopf K G M₁) where
  one_mem_weightSpace := oneDef_mem_weightSpace
  mul_mem_weightSpace hf hg := mulDef_mem_weightSpace hf hg
  smul_one g := single_one_smul_oneDef g
  smul_mul g f h := single_one_smul_mulDef g f h

end LinearAndYD

end YDDualHopf

end NicholsAlgebra
