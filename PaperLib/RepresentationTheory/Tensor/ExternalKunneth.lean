module

public import Mathlib.LinearAlgebra.FixedSubmodule
public import Mathlib.RepresentationTheory.Induced
public import TauCeti.RepresentationTheory.Tensor.External

import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.LinHom.Basic

/-!
# Künneth Formulas and Induction for External Tensor Products of Representations

Building on `TauCeti.RepresentationTheory.Tensor.External`, this module establishes the Künneth
isomorphisms for coinvariants, invariants, intertwining spaces, and endomorphism algebras of
external tensor products $\rho \boxtimes \sigma$, together with commutation of induction along
product group homomorphisms $\varphi \times \psi$:

1. **Coinvariant and invariant Künneth isomorphisms**:
   * $(V \otimes_k W)_{G \times H} \simeq_k V_G \otimes_k W_H$ over arbitrary commutative rings
     for monoid representations, natural in equivariant linear maps.
   * $V^G \otimes_k W^H \simeq_k (V \otimes_k W)^{G \times H}$ over arbitrary fields (with no
     finiteness assumptions on $G$, $H$, $V$, or $W$), formulated both for monoid fixed submodules
     $\bigcap_{g \in G} \mathrm{Fix}(\rho(g))$ and for group invariant submodules
     `Representation.invariants`, with guarded dimension multiplicativity.
2. **External Hom Künneth factorization and endomorphism algebra isomorphism**:
   * $\mathrm{Hom}_G(\rho_1, \rho_2) \otimes_k \mathrm{Hom}_H(\sigma_1, \sigma_2) \simeq_k
     \mathrm{Hom}_{G \times H}(\rho_1 \boxtimes \sigma_1, \rho_2 \boxtimes \sigma_2)$ over fields
     when $V_1$ and $W_1$ are finite-dimensional and $V_2$ and $W_2$ are arbitrary vector spaces,
     together with dimension multiplicativity when $V_2$ and $W_2$ are also finite-dimensional.
   * Unital $k$-algebra isomorphism
     $\mathrm{End}_G(\rho) \otimes_k \mathrm{End}_H(\sigma) \simeq_k
     \mathrm{End}_{G \times H}(\rho \boxtimes \sigma)$ for finite-dimensional group representations.
3. **Commutation of induction with external tensor products**:
   * Canonical $(G_2 \times H_2)$-equivariant $k$-linear isomorphism
     $\mathrm{Ind}_{\varphi \times \psi}(\rho \boxtimes \sigma) \simeq
     \mathrm{Ind}_\varphi(\rho) \boxtimes \mathrm{Ind}_\psi(\sigma)$ over arbitrary commutative
     rings, with explicit forward and inverse action on `IndV.mk` generators, naturality in both
     representations, and the bundled `Rep` isomorphism `Rep.indProdMapExternalTensorIso`.

## Main declarations

* `Representation.externalTensorCoinvariantsEquiv`,
  `Representation.externalTensorCoinvariantsEquiv_unique`,
  `Representation.externalTensorCoinvariantsEquiv_comp_map`,
  `Representation.externalTensorCoinvariantsEquiv_map_apply`: coinvariant Künneth isomorphism,
  uniqueness on classes of pure tensors, and naturality over commutative rings.
* `Representation.externalTensorFixedSubmoduleEquiv`,
  `Representation.finrank_fixedSubmodule_externalTensor`,
  `Representation.externalTensorInvariantsEquiv`,
  `Representation.finrank_invariants_externalTensor`: invariant Künneth isomorphisms and dimension
  formulas over fields for monoids and groups.
* `Representation.externalTensorIntertwiningEquiv`,
  `Representation.finrank_intertwiningMap_externalTensor`,
  `Representation.externalTensorEndAlgEquiv`: external Hom Künneth linear isomorphism, dimension
  formula, and endomorphism algebra isomorphism.
* `Representation.indProdMapExternalTensorEquiv`,
  `Representation.indProdMapExternalTensorEquiv_apply_mk`,
  `Representation.indProdMapExternalTensorEquiv_symm_apply_mk`,
  `Representation.indMapIntertwining`,
  `Representation.indProdMapExternalTensorEquiv_naturality`,
  `Rep.indProdMapExternalTensorIso`,
  `Rep.indProdMapExternalTensorIso_hom_hom_apply`,
  `Rep.indProdMapExternalTensorIso_inv_hom_apply`,
  `Rep.indProdMapExternalTensorIso_hom_naturality`: commutation of induction with external tensor
  products, generator evaluations, and naturality.
-/

public section

open CategoryTheory TensorProduct
open scoped MonoidAlgebra

universe u v v'

namespace Representation

/-! ### Künneth Isomorphisms for Coinvariants and Invariants -/

section Coinvariants

variable {k G H V W : Type*} [CommRing k] [Monoid G] [Monoid H]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (ρ : Representation k G V) (σ : Representation k H W)

private noncomputable def externalTensorToCoinvariants :
    Coinvariants (ρ.externalTensor σ) →ₗ[k] Coinvariants ρ ⊗[k] Coinvariants σ :=
  Coinvariants.lift _ (TensorProduct.map (Coinvariants.mk ρ) (Coinvariants.mk σ)) fun _ ↦
    TensorProduct.ext' fun _ _ ↦ by simp

private noncomputable def coinvariantsToExternalTensor :
    Coinvariants ρ ⊗[k] Coinvariants σ →ₗ[k] Coinvariants (ρ.externalTensor σ) :=
  TensorProduct.lift <| Coinvariants.lift ρ
    { toFun := fun v ↦ Coinvariants.lift σ
        ((Coinvariants.mk (ρ.externalTensor σ)).comp (TensorProduct.mk k V W v))
        fun h ↦ LinearMap.ext fun w ↦ by
          simpa using Coinvariants.mk_self_apply (ρ.externalTensor σ) (1, h) (v ⊗ₜ[k] w)
      map_add' := fun _ _ ↦ Coinvariants.hom_ext <| LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ Coinvariants.hom_ext <| LinearMap.ext fun _ ↦ by simp }
    fun g ↦ LinearMap.ext fun v ↦ Coinvariants.hom_ext <| LinearMap.ext fun w ↦ by
      simpa using Coinvariants.mk_self_apply (ρ.externalTensor σ) (g, 1) (v ⊗ₜ[k] w)

/-- Coinvariant Künneth isomorphism $(V \otimes_k W)_{G \times H} \xrightarrow{\sim}
V_G \otimes_k W_H$ for monoid representations over a commutative ring $k$. -/
noncomputable def externalTensorCoinvariantsEquiv :
    Coinvariants (ρ.externalTensor σ) ≃ₗ[k] Coinvariants ρ ⊗[k] Coinvariants σ :=
  LinearEquiv.ofLinearMap (externalTensorToCoinvariants ρ σ) (coinvariantsToExternalTensor ρ σ)
    (TensorProduct.ext' fun x y ↦ by
      induction x using Coinvariants.induction_on with
      | h v =>
        induction y using Coinvariants.induction_on with
        | h w => rfl)
    (Coinvariants.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl)

/-- Underlying `k`-linear map formula for `Representation.externalTensorCoinvariantsEquiv`. -/
theorem externalTensorCoinvariantsEquiv_def :
    (externalTensorCoinvariantsEquiv ρ σ).toLinearMap =
      Coinvariants.lift _ (TensorProduct.map (Coinvariants.mk ρ) (Coinvariants.mk σ))
        (fun _ ↦ TensorProduct.ext' fun _ _ ↦ by simp) := by
  rfl

/-- Forward formula for `Representation.externalTensorCoinvariantsEquiv` on the class of a pure
tensor `v ⊗ₜ[k] w`. -/
@[simp, grind =]
theorem externalTensorCoinvariantsEquiv_mk_tmul (v : V) (w : W) :
    externalTensorCoinvariantsEquiv ρ σ (Coinvariants.mk (ρ.externalTensor σ) (v ⊗ₜ[k] w)) =
      Coinvariants.mk ρ v ⊗ₜ[k] Coinvariants.mk σ w := by
  rfl

/-- Inverse formula for `Representation.externalTensorCoinvariantsEquiv` on a pure tensor of
coinvariant classes. -/
@[simp, grind =]
theorem externalTensorCoinvariantsEquiv_symm_tmul_mk (v : V) (w : W) :
    (externalTensorCoinvariantsEquiv ρ σ).symm (Coinvariants.mk ρ v ⊗ₜ[k] Coinvariants.mk σ w) =
      Coinvariants.mk (ρ.externalTensor σ) (v ⊗ₜ[k] w) := by
  rfl

/-- Uniqueness of the coinvariant Künneth isomorphism: any $k$-linear isomorphism
$e : (V \otimes_k W)_{G \times H} \xrightarrow{\sim} V_G \otimes_k W_H$ sending
$[v \otimes w] \mapsto [v] \otimes [w]$ on classes of pure tensors equals
`externalTensorCoinvariantsEquiv ρ σ`. -/
theorem externalTensorCoinvariantsEquiv_unique
    {e : Coinvariants (ρ.externalTensor σ) ≃ₗ[k] Coinvariants ρ ⊗[k] Coinvariants σ}
    (he : ∀ (v : V) (w : W),
      e (Coinvariants.mk (ρ.externalTensor σ) (v ⊗ₜ[k] w)) =
        Coinvariants.mk ρ v ⊗ₜ[k] Coinvariants.mk σ w) :
    e = externalTensorCoinvariantsEquiv ρ σ :=
  LinearEquiv.toLinearMap_injective <| Coinvariants.hom_ext <| TensorProduct.ext' fun v w ↦
    (he v w).trans (externalTensorCoinvariantsEquiv_mk_tmul ρ σ v w).symm

variable {ρ σ} {V' W' : Type*} [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']
  {ρ' : Representation k G V'} {σ' : Representation k H W'} in
/-- Naturality of `externalTensorCoinvariantsEquiv` with respect to intertwining maps
$f : \rho \to \rho'$ and $g : \sigma \to \sigma'$. -/
theorem externalTensorCoinvariantsEquiv_comp_map
    (f : IntertwiningMap ρ ρ') (g : IntertwiningMap σ σ') :
    (externalTensorCoinvariantsEquiv ρ' σ').toLinearMap ∘ₗ
        Coinvariants.map _ _ (f.externalTensor g) =
      TensorProduct.map (Coinvariants.map _ _ f) (Coinvariants.map _ _ g) ∘ₗ
        (externalTensorCoinvariantsEquiv ρ σ).toLinearMap :=
  Coinvariants.hom_ext <| TensorProduct.ext' fun _ _ ↦ by simp

variable {ρ σ} {V' W' : Type*} [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']
  {ρ' : Representation k G V'} {σ' : Representation k H W'} in
/-- Pointwise naturality of `externalTensorCoinvariantsEquiv` under `Coinvariants.map`. -/
@[simp, grind =]
theorem externalTensorCoinvariantsEquiv_map_apply
    (f : IntertwiningMap ρ ρ') (g : IntertwiningMap σ σ')
    (x : Coinvariants (ρ.externalTensor σ)) :
    externalTensorCoinvariantsEquiv ρ' σ' (Coinvariants.map _ _ (f.externalTensor g) x) =
      TensorProduct.map (Coinvariants.map _ _ f) (Coinvariants.map _ _ g)
        (externalTensorCoinvariantsEquiv ρ σ x) :=
  LinearMap.congr_fun (externalTensorCoinvariantsEquiv_comp_map f g) x

end Coinvariants

private theorem finrank_tensorProduct_of_equiv {k A B C : Type*} [Field k]
    [AddCommGroup A] [Module k A] [FiniteDimensional k A]
    [AddCommGroup B] [Module k B] [FiniteDimensional k B]
    [AddCommGroup C] [Module k C]
    (e : A ⊗[k] B ≃ₗ[k] C) :
    Module.finrank k C = Module.finrank k A * Module.finrank k B := by
  let b := (Module.finBasis k A).tensorProduct (Module.finBasis k B)
  rw [← e.finrank_eq, Module.finrank_eq_card_basis b, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

section Invariants

section Monoid

variable {k G H V W : Type*} [Field k] [Monoid G] [Monoid H]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

private noncomputable def fixedSubmoduleToExternalTensorMap
    (ρ : Representation k G V) (σ : Representation k H W) :
    (↥(⨅ g : G, (ρ g).fixedSubmodule)) ⊗[k] (↥(⨅ h : H, (σ h).fixedSubmodule)) →ₗ[k]
      ↥(⨅ p : G × H, (ρ.externalTensor σ p).fixedSubmodule) :=
  (TensorProduct.mapIncl (⨅ g : G, (ρ g).fixedSubmodule)
    (⨅ h : H, (σ h).fixedSubmodule)).codRestrict
    (⨅ p : G × H, (ρ.externalTensor σ p).fixedSubmodule) fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul x y =>
        rw [Submodule.mem_iInf]
        intro p
        rw [LinearMap.mem_fixedSubmodule_iff]
        have hx : ρ p.1 x.1 = x.1 :=
          LinearMap.mem_fixedSubmodule_iff.mp ((Submodule.mem_iInf _).mp x.2 p.1)
        have hy : σ p.2 y.1 = y.1 :=
          LinearMap.mem_fixedSubmodule_iff.mp ((Submodule.mem_iInf _).mp y.2 p.2)
        change (ρ.externalTensor σ p) ((x : V) ⊗ₜ[k] (y : W)) = (x : V) ⊗ₜ[k] (y : W)
        rw [externalTensor_apply_tmul, hx, hy]
      | add _ _ hx hy =>
        rw [map_add]
        exact Submodule.add_mem _ hx hy

private theorem surjective_fixedSubmoduleToExternalTensorMap
    (ρ : Representation k G V) (σ : Representation k H W) :
    Function.Surjective (fixedSubmoduleToExternalTensorMap ρ σ) := by
  rintro ⟨z, hz⟩
  let invV : Submodule k V := ⨅ g : G, (ρ g).fixedSubmodule
  let invW : Submodule k W := ⨅ h : H, (σ h).fixedSubmodule
  have hz' (p : G × H) : ρ.externalTensor σ p z = z :=
    LinearMap.mem_fixedSubmodule_iff.mp ((Submodule.mem_iInf _).mp hz p)
  have hz_range :
      z ∈ LinearMap.range (TensorProduct.map invV.subtype (LinearMap.id : W →ₗ[k] W)) :=
    (Submodule.tensor_mem_range_iff_forall_tensorComponent_mem invV z).mpr fun f ↦ by
      rw [Submodule.mem_iInf]
      intro g
      rw [LinearMap.mem_fixedSubmodule_iff, ← LinearMap.tensorComponent_rTensor]
      have hg : (ρ g).rTensor W z = z := by
        simpa [Module.End.one_eq_id, ← LinearMap.rTensor_def] using hz' (g, 1)
      rw [hg]
  obtain ⟨z₁, hz₁⟩ := hz_range
  have hz₁' : invV.subtype.rTensor W z₁ = z := by
    simpa [LinearMap.rTensor_def] using hz₁
  have hz₁_range : _root_.TensorProduct.comm k invV W z₁ ∈
      LinearMap.range (TensorProduct.map invW.subtype (LinearMap.id : invV →ₗ[k] invV)) :=
    (Submodule.tensor_mem_range_iff_forall_tensorComponent_mem invW _).mpr fun f ↦ by
      rw [Submodule.mem_iInf]
      intro h
      rw [LinearMap.mem_fixedSubmodule_iff, ← LinearMap.tensorComponent_rTensor]
      have hh : (σ h).lTensor V z = z := by
        simpa [Module.End.one_eq_id, ← LinearMap.lTensor_def] using hz' (1, h)
      have hz₁_h : (σ h).lTensor invV z₁ = z₁ := by
        apply Module.Flat.rTensor_preserves_injective_linearMap invV.subtype invV.injective_subtype
        rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
          ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, hz₁', hh]
      rw [LinearMap.rTensor_comm, hz₁_h]
  obtain ⟨z₀', hz₀'⟩ := hz₁_range
  refine ⟨_root_.TensorProduct.comm k invW invV z₀', Subtype.ext ?_⟩
  change TensorProduct.mapIncl invV invW (_root_.TensorProduct.comm k invW invV z₀') = z
  have hz₀ : invW.subtype.lTensor invV (_root_.TensorProduct.comm k invW invV z₀') = z₁ := by
    rw [LinearMap.lTensor_comm, LinearMap.rTensor_def, hz₀',
      ← _root_.TensorProduct.comm_symm, LinearEquiv.symm_apply_apply]
  rw [TensorProduct.mapIncl, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hz₀, hz₁']

/-- Invariant Künneth isomorphism over a field $k$ for monoid representations $\rho$ and $\sigma$
(with no finiteness assumptions on $G$, $H$, $V$, or $W$): tensoring the inclusions of the fixed
submodules $V^G = \bigcap_{g \in G} \mathrm{Fix}(\rho(g))$ and
$W^H = \bigcap_{h \in H} \mathrm{Fix}(\sigma(h))$ induces a canonical $k$-linear isomorphism
$V^G \otimes_k W^H \xrightarrow{\sim} (V \otimes_k W)^{G \times H}$. -/
noncomputable def externalTensorFixedSubmoduleEquiv
    (ρ : Representation k G V) (σ : Representation k H W) :
    (↥(⨅ g : G, (ρ g).fixedSubmodule)) ⊗[k] (↥(⨅ h : H, (σ h).fixedSubmodule)) ≃ₗ[k]
      ↥(⨅ p : G × H, (ρ.externalTensor σ p).fixedSubmodule) :=
  LinearEquiv.ofBijective (fixedSubmoduleToExternalTensorMap ρ σ)
    ⟨fun _ _ hxy ↦
      Module.Flat.tensorProduct_mapIncl_injective_of_left
        (⨅ g : G, (ρ g).fixedSubmodule) (⨅ h : H, (σ h).fixedSubmodule) (congrArg Subtype.val hxy),
      surjective_fixedSubmoduleToExternalTensorMap ρ σ⟩

/-- Underlying inclusion formula for `Representation.externalTensorFixedSubmoduleEquiv`. -/
theorem externalTensorFixedSubmoduleEquiv_def
    (ρ : Representation k G V) (σ : Representation k H W)
    (z : (↥(⨅ g : G, (ρ g).fixedSubmodule)) ⊗[k] (↥(⨅ h : H, (σ h).fixedSubmodule))) :
    (externalTensorFixedSubmoduleEquiv ρ σ z : V ⊗[k] W) =
      TensorProduct.mapIncl (⨅ g : G, (ρ g).fixedSubmodule) (⨅ h : H, (σ h).fixedSubmodule) z := by
  rfl

/-- Evaluation of `Representation.externalTensorFixedSubmoduleEquiv` on a pure tensor of fixed
vectors. -/
@[simp, grind =]
theorem coe_externalTensorFixedSubmoduleEquiv_tmul
    (ρ : Representation k G V) (σ : Representation k H W)
    (x : ↥(⨅ g : G, (ρ g).fixedSubmodule)) (y : ↥(⨅ h : H, (σ h).fixedSubmodule)) :
    (externalTensorFixedSubmoduleEquiv ρ σ (x ⊗ₜ[k] y) : V ⊗[k] W) =
      (x : V) ⊗ₜ[k] (y : W) := by
  rfl

/-- For monoid representations over a field $k$, whenever the invariant subspaces $V^G$ and $W^H$
are finite-dimensional, $\dim_k (V \otimes_k W)^{G \times H} = (\dim_k V^G)(\dim_k W^H)$. -/
@[simp]
theorem finrank_fixedSubmodule_externalTensor
    (ρ : Representation k G V) (σ : Representation k H W)
    [FiniteDimensional k ↥(⨅ g : G, (ρ g).fixedSubmodule)]
    [FiniteDimensional k ↥(⨅ h : H, (σ h).fixedSubmodule)] :
    Module.finrank k ↥(⨅ p : G × H, (ρ.externalTensor σ p).fixedSubmodule) =
      Module.finrank k ↥(⨅ g : G, (ρ g).fixedSubmodule) *
        Module.finrank k ↥(⨅ h : H, (σ h).fixedSubmodule) :=
  finrank_tensorProduct_of_equiv (externalTensorFixedSubmoduleEquiv ρ σ)

end Monoid

section Group

variable {k G H V W : Type*} [Field k] [Group G] [Group H]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

private lemma iInf_fixedSubmodule_eq_invariants {Γ U : Type*} [Group Γ]
    [AddCommGroup U] [Module k U] (τ : Representation k Γ U) :
    (⨅ γ : Γ, (τ γ).fixedSubmodule) = τ.invariants := by
  ext u
  simp [Submodule.mem_iInf]

/-- Invariant Künneth isomorphism over an arbitrary field $k$ for group representations $\rho$ and
$\sigma$ (with no finiteness assumptions on $G$, $H$, $V$, or $W$): tensoring the invariant
inclusions induces $V^G \otimes_k W^H \xrightarrow{\sim} (V \otimes_k W)^{G \times H}$,
$x \otimes y \mapsto x \otimes y$. -/
noncomputable def externalTensorInvariantsEquiv
    (ρ : Representation k G V) (σ : Representation k H W) :
    ρ.invariants ⊗[k] σ.invariants ≃ₗ[k] (ρ.externalTensor σ).invariants :=
  (_root_.TensorProduct.congr
      (LinearEquiv.ofEq _ _ (iInf_fixedSubmodule_eq_invariants ρ).symm)
      (LinearEquiv.ofEq _ _ (iInf_fixedSubmodule_eq_invariants σ).symm) ≪≫ₗ
    externalTensorFixedSubmoduleEquiv ρ σ) ≪≫ₗ
    LinearEquiv.ofEq _ _ (iInf_fixedSubmodule_eq_invariants (ρ.externalTensor σ))

/-- Underlying inclusion formula for `Representation.externalTensorInvariantsEquiv`. -/
theorem externalTensorInvariantsEquiv_def
    (ρ : Representation k G V) (σ : Representation k H W)
    (z : ρ.invariants ⊗[k] σ.invariants) :
    (externalTensorInvariantsEquiv ρ σ z : V ⊗[k] W) =
      TensorProduct.mapIncl ρ.invariants σ.invariants z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ hx hy => rw [map_add, Submodule.coe_add, map_add, hx, hy]

/-- Evaluation of `Representation.externalTensorInvariantsEquiv` on a pure tensor of invariant
vectors. -/
@[simp, grind =]
theorem coe_externalTensorInvariantsEquiv_tmul
    (ρ : Representation k G V) (σ : Representation k H W)
    (x : ρ.invariants) (y : σ.invariants) :
    (externalTensorInvariantsEquiv ρ σ (x ⊗ₜ[k] y) : V ⊗[k] W) =
      (x : V) ⊗ₜ[k] (y : W) := by
  rfl

/-- Whenever $V^G$ and $W^H$ are finite-dimensional over $k$,
$\dim_k (V \otimes_k W)^{G \times H} = (\dim_k V^G) \cdot (\dim_k W^H)$. -/
@[simp]
theorem finrank_invariants_externalTensor
    (ρ : Representation k G V) (σ : Representation k H W)
    [FiniteDimensional k ρ.invariants] [FiniteDimensional k σ.invariants] :
    Module.finrank k (ρ.externalTensor σ).invariants =
      Module.finrank k ρ.invariants * Module.finrank k σ.invariants :=
  finrank_tensorProduct_of_equiv (externalTensorInvariantsEquiv ρ σ)

end Group

end Invariants

/-! ### External Hom Künneth Factorization and Endomorphism Algebra Isomorphism -/

section HomKunneth

variable {k G H : Type*} [Field k] [Group G] [Group H]

private noncomputable def externalTensorTensorComm
    {A B C D : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]
    (ρA : Representation k G A) (ρB : Representation k G B)
    (σC : Representation k H C) (σD : Representation k H D) :
    ((ρA.externalTensor σC).tprod (ρB.externalTensor σD)).Equiv
      ((ρA.tprod ρB).externalTensor (σC.tprod σD)) :=
  Equiv.mk (_root_.TensorProduct.tensorTensorTensorComm k A C B D) fun p ↦ by
    simpa [tprod_apply, externalTensor_apply] using
      _root_.TensorProduct.tensorTensorTensorComm_comp_map (f := ρA p.1) (g := σC p.2)
        (h := ρB p.1) (j := σD p.2)

section Intertwining

variable {V₁ V₂ W₁ W₂ : Type*}
  [AddCommGroup V₁] [Module k V₁] [FiniteDimensional k V₁]
  [AddCommGroup V₂] [Module k V₂]
  [AddCommGroup W₁] [Module k W₁] [FiniteDimensional k W₁]
  [AddCommGroup W₂] [Module k W₂]

private noncomputable def linHomExternalTensorEquiv
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    (σ₁ : Representation k H W₁) (σ₂ : Representation k H W₂) :
    ((linHom ρ₁ ρ₂).externalTensor (linHom σ₁ σ₂)).Equiv
      (linHom (ρ₁.externalTensor σ₁) (ρ₂.externalTensor σ₂)) :=
  (((Equiv.dualTensorHomOfProjective ρ₁ ρ₂).symm.externalTensor
      (Equiv.dualTensorHomOfProjective σ₁ σ₂).symm).trans
    (externalTensorTensorComm ρ₁.dual ρ₂ σ₁.dual σ₂).symm).trans
    (((ρ₁.externalTensorDual σ₁).tprod (Equiv.refl (ρ₂.externalTensor σ₂))).trans
      (Equiv.dualTensorHomOfProjective (ρ₁.externalTensor σ₁) (ρ₂.externalTensor σ₂)))

private theorem linHomExternalTensorEquiv_tmul
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    (σ₁ : Representation k H W₁) (σ₂ : Representation k H W₂)
    (f : V₁ →ₗ[k] V₂) (g : W₁ →ₗ[k] W₂) :
    linHomExternalTensorEquiv ρ₁ ρ₂ σ₁ σ₂ (f ⊗ₜ[k] g) = TensorProduct.map f g := by
  have hsurj₁ : Function.Surjective (Equiv.dualTensorHomOfProjective ρ₁ ρ₂) :=
    (Equiv.dualTensorHomOfProjective ρ₁ ρ₂).toLinearEquiv.surjective
  have hsurj₂ : Function.Surjective (Equiv.dualTensorHomOfProjective σ₁ σ₂) :=
    (Equiv.dualTensorHomOfProjective σ₁ σ₂).toLinearEquiv.surjective
  obtain ⟨x, rfl⟩ := hsurj₁ f
  obtain ⟨y, rfl⟩ := hsurj₂ g
  induction x using TensorProduct.inductionOn with
  | tmul α v₂ =>
    induction y using TensorProduct.inductionOn with
    | tmul β w₂ =>
      refine TensorProduct.ext' fun v₁ w₁ ↦ ?_
      simp only [linHomExternalTensorEquiv, Equiv.trans_apply, Equiv.externalTensor_tmul,
        Equiv.symm_apply_apply]
      have hcomm : (externalTensorTensorComm ρ₁.dual ρ₂ σ₁.dual σ₂).symm
          ((α ⊗ₜ[k] v₂) ⊗ₜ[k] (β ⊗ₜ[k] w₂)) = (α ⊗ₜ[k] β) ⊗ₜ[k] (v₂ ⊗ₜ[k] w₂) := by
        simp [externalTensorTensorComm]
      rw [hcomm, Equiv.tprod_tmul, Equiv.refl_apply, Equiv.dualTensorHomOfProjective_apply]
      simp [TensorProduct.smul_tmul, smul_smul, mul_comm]
    | add _ _ hy₁ hy₂ =>
      rw [map_add, TensorProduct.tmul_add, map_add, TensorProduct.map_add_right, hy₁, hy₂]
  | add _ _ hx₁ hx₂ =>
    rw [map_add, TensorProduct.add_tmul, map_add, TensorProduct.map_add_left, hx₁, hx₂]

/-- External Hom Künneth factorization: for group representations over a field $k$ with
$V_1$ and $W_1$ finite-dimensional and $V_2$ and $W_2$ arbitrary $k$-vector spaces, external
tensor product of intertwining maps induces
$\mathrm{Hom}_G(\rho_1, \rho_2) \otimes_k \mathrm{Hom}_H(\sigma_1, \sigma_2) \xrightarrow{\sim}
\mathrm{Hom}_{G \times H}(\rho_1 \boxtimes \sigma_1, \rho_2 \boxtimes \sigma_2)$,
$f \otimes g \mapsto f \boxtimes g$. -/
noncomputable def externalTensorIntertwiningEquiv
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    (σ₁ : Representation k H W₁) (σ₂ : Representation k H W₂) :
    (ρ₁.IntertwiningMap ρ₂) ⊗[k] (σ₁.IntertwiningMap σ₂) ≃ₗ[k]
      (ρ₁.externalTensor σ₁).IntertwiningMap (ρ₂.externalTensor σ₂) :=
  (_root_.TensorProduct.congr (invariantsEquivIntertwiningMap ρ₁ ρ₂).symm
    (invariantsEquivIntertwiningMap σ₁ σ₂).symm ≪≫ₗ
    externalTensorInvariantsEquiv (linHom ρ₁ ρ₂) (linHom σ₁ σ₂)) ≪≫ₗ
    ((linHomExternalTensorEquiv ρ₁ ρ₂ σ₁ σ₂).invariantsLinearEquiv ≪≫ₗ
      invariantsEquivIntertwiningMap (ρ₁.externalTensor σ₁) (ρ₂.externalTensor σ₂))

/-- Underlying `k`-linear map formula for `Representation.externalTensorIntertwiningEquiv` on a
pure tensor of intertwining maps. -/
theorem externalTensorIntertwiningEquiv_def
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    (σ₁ : Representation k H W₁) (σ₂ : Representation k H W₂)
    (f : ρ₁.IntertwiningMap ρ₂) (g : σ₁.IntertwiningMap σ₂) :
    (externalTensorIntertwiningEquiv ρ₁ ρ₂ σ₁ σ₂ (f ⊗ₜ[k] g)).toLinearMap =
      TensorProduct.map f.toLinearMap g.toLinearMap := by
  have h1 : (invariantsEquivIntertwiningMap (ρ₁.externalTensor σ₁) (ρ₂.externalTensor σ₂)
      ((linHomExternalTensorEquiv ρ₁ ρ₂ σ₁ σ₂).invariantsLinearEquiv
        (externalTensorInvariantsEquiv (linHom ρ₁ ρ₂) (linHom σ₁ σ₂)
          ((invariantsEquivIntertwiningMap ρ₁ ρ₂).symm f ⊗ₜ[k]
            (invariantsEquivIntertwiningMap σ₁ σ₂).symm g)))).toLinearMap =
      ((linHomExternalTensorEquiv ρ₁ ρ₂ σ₁ σ₂).invariantsLinearEquiv
        (externalTensorInvariantsEquiv (linHom ρ₁ ρ₂) (linHom σ₁ σ₂)
          ((invariantsEquivIntertwiningMap ρ₁ ρ₂).symm f ⊗ₜ[k]
            (invariantsEquivIntertwiningMap σ₁ σ₂).symm g))).1 := rfl
  simp only [externalTensorIntertwiningEquiv, LinearEquiv.trans_apply,
    _root_.TensorProduct.congr_tmul]
  rw [h1, Equiv.coe_invariantsLinearEquiv_apply, coe_externalTensorInvariantsEquiv_tmul]
  exact linHomExternalTensorEquiv_tmul ρ₁ ρ₂ σ₁ σ₂ f.toLinearMap g.toLinearMap

/-- Evaluation of `Representation.externalTensorIntertwiningEquiv` on a pure tensor of intertwining
maps. -/
@[simp, grind =]
theorem externalTensorIntertwiningEquiv_tmul
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    (σ₁ : Representation k H W₁) (σ₂ : Representation k H W₂)
    (f : ρ₁.IntertwiningMap ρ₂) (g : σ₁.IntertwiningMap σ₂) :
    externalTensorIntertwiningEquiv ρ₁ ρ₂ σ₁ σ₂ (f ⊗ₜ[k] g) = f.externalTensor g := by
  refine IntertwiningMap.ext (TensorProduct.ext' fun v₁ w₁ ↦ ?_)
  exact (LinearMap.congr_fun
    (externalTensorIntertwiningEquiv_def ρ₁ ρ₂ σ₁ σ₂ f g) (v₁ ⊗ₜ[k] w₁)).trans (by simp)

/-- When $V_1, V_2, W_1, W_2$ are finite-dimensional over $k$,
$\dim_k \mathrm{Hom}_{G \times H}(\rho_1 \boxtimes \sigma_1, \rho_2 \boxtimes \sigma_2) =
\dim_k \mathrm{Hom}_G(\rho_1, \rho_2) \cdot \dim_k \mathrm{Hom}_H(\sigma_1, \sigma_2)$. -/
@[simp]
theorem finrank_intertwiningMap_externalTensor
    [FiniteDimensional k V₂] [FiniteDimensional k W₂]
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    (σ₁ : Representation k H W₁) (σ₂ : Representation k H W₂) :
    Module.finrank k ((ρ₁.externalTensor σ₁).IntertwiningMap (ρ₂.externalTensor σ₂)) =
      Module.finrank k (ρ₁.IntertwiningMap ρ₂) * Module.finrank k (σ₁.IntertwiningMap σ₂) := by
  have : FiniteDimensional k (ρ₁.IntertwiningMap ρ₂) :=
    Module.Finite.equiv (invariantsEquivIntertwiningMap ρ₁ ρ₂)
  have : FiniteDimensional k (σ₁.IntertwiningMap σ₂) :=
    Module.Finite.equiv (invariantsEquivIntertwiningMap σ₁ σ₂)
  exact finrank_tensorProduct_of_equiv (externalTensorIntertwiningEquiv ρ₁ ρ₂ σ₁ σ₂)

end Intertwining

section EndAlg

variable {V W : Type*}
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- For finite-dimensional group representations $\rho$ and $\sigma$ over a field $k$, external
tensor product of intertwining endomorphisms defines an isomorphism of unital $k$-algebras
$\mathrm{End}_G(\rho) \otimes_k \mathrm{End}_H(\sigma) \xrightarrow{\sim}
\mathrm{End}_{G \times H}(\rho \boxtimes \sigma)$. -/
noncomputable def externalTensorEndAlgEquiv
    (ρ : Representation k G V) (σ : Representation k H W) :
    (ρ.IntertwiningMap ρ) ⊗[k] (σ.IntertwiningMap σ) ≃ₐ[k]
      (ρ.externalTensor σ).IntertwiningMap (ρ.externalTensor σ) :=
  AlgEquiv.ofLinearEquiv (externalTensorIntertwiningEquiv ρ ρ σ σ)
    (by
      change externalTensorIntertwiningEquiv ρ ρ σ σ
        ((IntertwiningMap.id ρ) ⊗ₜ[k] (IntertwiningMap.id σ)) =
        IntertwiningMap.id (ρ.externalTensor σ)
      rw [externalTensorIntertwiningEquiv_tmul, IntertwiningMap.externalTensor_id])
    (fun x y ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul f₁ g₁ =>
        induction y using TensorProduct.inductionOn with
        | tmul f₂ g₂ =>
          rw [Algebra.TensorProduct.tmul_mul_tmul, externalTensorIntertwiningEquiv_tmul,
            externalTensorIntertwiningEquiv_tmul, externalTensorIntertwiningEquiv_tmul]
          exact IntertwiningMap.externalTensor_comp f₁ f₂ g₁ g₂
        | add _ _ hy₁ hy₂ => rw [mul_add, map_add, map_add, mul_add, hy₁, hy₂]
      | add _ _ hx₁ hx₂ => rw [add_mul, map_add, map_add, add_mul, hx₁, hx₂])

/-- Underlying $k$-linear equivalence of `Representation.externalTensorEndAlgEquiv`. -/
theorem externalTensorEndAlgEquiv_def
    (ρ : Representation k G V) (σ : Representation k H W) :
    (externalTensorEndAlgEquiv ρ σ).toLinearEquiv =
      externalTensorIntertwiningEquiv ρ ρ σ σ := by
  rfl

/-- Evaluation of `Representation.externalTensorEndAlgEquiv` on a pure tensor of intertwining
endomorphisms. -/
@[simp, grind =]
theorem externalTensorEndAlgEquiv_tmul
    (ρ : Representation k G V) (σ : Representation k H W)
    (f : ρ.IntertwiningMap ρ) (g : σ.IntertwiningMap σ) :
    externalTensorEndAlgEquiv ρ σ (f ⊗ₜ[k] g) = f.externalTensor g :=
  externalTensorIntertwiningEquiv_tmul ρ ρ σ σ f g

end EndAlg

end HomKunneth

/-! ### Commutation of Induction with External Tensor Products -/

section Induction

variable {k G₁ G₂ H₁ H₂ V V' W W' : Type*} [CommRing k]
  [Group G₁] [Group G₂] [Group H₁] [Group H₂]
  [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
  [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']
  (φ : G₁ →* G₂) (ψ : H₁ →* H₂)
  (ρ : Representation k G₁ V) (ρ' : Representation k G₁ V')
  (σ : Representation k H₁ W) (σ' : Representation k H₁ W')

private noncomputable def indProdMapExternalTensorHom :
    IndV (φ.prodMap ψ) (ρ.externalTensor σ) →ₗ[k] IndV φ ρ ⊗[k] IndV ψ σ :=
  Coinvariants.lift _ (TensorProduct.lift <|
    (Finsupp.lift _ k (G₂ × H₂) fun p ↦ TensorProduct.map (IndV.mk φ ρ p.1) (IndV.mk ψ σ p.2)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) fun gh ↦ by
    ext ⟨g₂, h₂⟩ v w
    have h₁ := Coinvariants.mk_self_apply (tprod ((leftRegular k G₂).comp φ) ρ) gh.1
      (MonoidAlgebra.single g₂ 1 ⊗ₜ[k] v)
    have h₂' := Coinvariants.mk_self_apply (tprod ((leftRegular k H₂).comp ψ) σ) gh.2
      (MonoidAlgebra.single h₂ 1 ⊗ₜ[k] w)
    simpa using congrArg₂ (· ⊗ₜ[k] ·) h₁ h₂'

private theorem indProdMapExternalTensorHom_apply_mk (g₂ : G₂) (h₂ : H₂) (v : V) (w : W) :
    indProdMapExternalTensorHom φ ψ ρ σ
      (IndV.mk (φ.prodMap ψ) (ρ.externalTensor σ) (g₂, h₂) (v ⊗ₜ[k] w)) =
      IndV.mk φ ρ g₂ v ⊗ₜ[k] IndV.mk ψ σ h₂ w := by
  simp [indProdMapExternalTensorHom]

private noncomputable def indProdMapExternalTensorInvAux (h₂ : H₂) :
    IndV φ ρ →ₗ[k] W →ₗ[k] IndV (φ.prodMap ψ) (ρ.externalTensor σ) :=
  Coinvariants.lift _ (TensorProduct.lift <|
    (Finsupp.lift _ k G₂ fun g₂ ↦
      (TensorProduct.mk k V W).compr₂ (IndV.mk (φ.prodMap ψ) (ρ.externalTensor σ) (g₂, h₂))) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) fun g₁ ↦ by
    ext g₂ v w
    simpa using Coinvariants.mk_self_apply
      (tprod ((leftRegular k (G₂ × H₂)).comp (φ.prodMap ψ)) (ρ.externalTensor σ)) (g₁, 1)
      (MonoidAlgebra.single (g₂, h₂) 1 ⊗ₜ[k] (v ⊗ₜ[k] w))

private noncomputable def indProdMapExternalTensorInv :
    IndV φ ρ ⊗[k] IndV ψ σ →ₗ[k] IndV (φ.prodMap ψ) (ρ.externalTensor σ) :=
  TensorProduct.lift <| LinearMap.flip <|
    Coinvariants.lift _ (TensorProduct.lift <|
      (Finsupp.lift _ k H₂ fun h₂ ↦ (indProdMapExternalTensorInvAux φ ψ ρ σ h₂).flip) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) fun h₁ ↦ by
      ext h₂ w g₂ v
      simpa [indProdMapExternalTensorInvAux] using Coinvariants.mk_self_apply
        (tprod ((leftRegular k (G₂ × H₂)).comp (φ.prodMap ψ)) (ρ.externalTensor σ)) (1, h₁)
        (MonoidAlgebra.single (g₂, h₂) 1 ⊗ₜ[k] (v ⊗ₜ[k] w))

private theorem indProdMapExternalTensorInv_apply_mk (g₂ : G₂) (h₂ : H₂) (v : V) (w : W) :
    indProdMapExternalTensorInv φ ψ ρ σ (IndV.mk φ ρ g₂ v ⊗ₜ[k] IndV.mk ψ σ h₂ w) =
      IndV.mk (φ.prodMap ψ) (ρ.externalTensor σ) (g₂, h₂) (v ⊗ₜ[k] w) := by
  simp [indProdMapExternalTensorInv, indProdMapExternalTensorInvAux]

private noncomputable def indProdMapExternalTensorLEquiv :
    IndV (φ.prodMap ψ) (ρ.externalTensor σ) ≃ₗ[k] IndV φ ρ ⊗[k] IndV ψ σ :=
  LinearEquiv.ofLinearMap (indProdMapExternalTensorHom φ ψ ρ σ)
    (indProdMapExternalTensorInv φ ψ ρ σ)
    (TensorProduct.ext <| IndV.hom_ext φ ρ fun g₂ ↦ LinearMap.ext fun v ↦
      IndV.hom_ext ψ σ fun h₂ ↦ LinearMap.ext fun w ↦
        (congrArg (indProdMapExternalTensorHom φ ψ ρ σ)
          (indProdMapExternalTensorInv_apply_mk φ ψ ρ σ g₂ h₂ v w)).trans
          (indProdMapExternalTensorHom_apply_mk φ ψ ρ σ g₂ h₂ v w))
    (IndV.hom_ext (φ.prodMap ψ) (ρ.externalTensor σ) fun ⟨g₂, h₂⟩ ↦
      TensorProduct.ext' fun v w ↦
        (congrArg (indProdMapExternalTensorInv φ ψ ρ σ)
          (indProdMapExternalTensorHom_apply_mk φ ψ ρ σ g₂ h₂ v w)).trans
          (indProdMapExternalTensorInv_apply_mk φ ψ ρ σ g₂ h₂ v w))

/-- Commutation of induction with external tensor products over a commutative ring $k$:
$\mathrm{Ind}_{\varphi \times \psi}(\rho \boxtimes \sigma) \xrightarrow{\sim}
\mathrm{Ind}_\varphi(\rho) \boxtimes \mathrm{Ind}_\psi(\sigma)$ over $G_2 \times H_2$. -/
noncomputable def indProdMapExternalTensorEquiv :
    (Representation.ind (φ.prodMap ψ) (ρ.externalTensor σ)).Equiv
      ((Representation.ind φ ρ).externalTensor (Representation.ind ψ σ)) :=
  Representation.Equiv.mk (indProdMapExternalTensorLEquiv φ ψ ρ σ) fun ⟨x, y⟩ ↦
    IndV.hom_ext (φ.prodMap ψ) (ρ.externalTensor σ) fun ⟨g₂, h₂⟩ ↦
      TensorProduct.ext' fun v w ↦ by
        conv_lhs => rw [LinearMap.comp_apply, LinearMap.comp_apply]
        conv_rhs => rw [LinearMap.comp_apply, LinearMap.comp_apply]
        change indProdMapExternalTensorHom φ ψ ρ σ
            (Representation.ind (φ.prodMap ψ) (ρ.externalTensor σ) (x, y)
              (IndV.mk (φ.prodMap ψ) (ρ.externalTensor σ) (g₂, h₂) (v ⊗ₜ[k] w))) =
          ((Representation.ind φ ρ).externalTensor (Representation.ind ψ σ) (x, y))
            (indProdMapExternalTensorHom φ ψ ρ σ
              (IndV.mk (φ.prodMap ψ) (ρ.externalTensor σ) (g₂, h₂) (v ⊗ₜ[k] w)))
        rw [Representation.ind_mk, indProdMapExternalTensorHom_apply_mk,
          indProdMapExternalTensorHom_apply_mk, externalTensor_apply_tmul,
          Representation.ind_mk, Representation.ind_mk]
        rfl

/-- Forward generator formula for `indProdMapExternalTensorEquiv`:
$[(g_2, h_2) \otimes (v \otimes w)] \mapsto [g_2 \otimes v] \otimes [h_2 \otimes w]$. -/
theorem indProdMapExternalTensorEquiv_apply_mk (g₂ : G₂) (h₂ : H₂) (v : V) (w : W) :
    indProdMapExternalTensorEquiv φ ψ ρ σ
      (IndV.mk (φ.prodMap ψ) (ρ.externalTensor σ) (g₂, h₂) (v ⊗ₜ[k] w)) =
      IndV.mk φ ρ g₂ v ⊗ₜ[k] IndV.mk ψ σ h₂ w :=
  indProdMapExternalTensorHom_apply_mk φ ψ ρ σ g₂ h₂ v w

/-- Inverse generator formula for `indProdMapExternalTensorEquiv`:
$[g_2 \otimes v] \otimes [h_2 \otimes w] \mapsto [(g_2, h_2) \otimes (v \otimes w)]$. -/
theorem indProdMapExternalTensorEquiv_symm_apply_mk (g₂ : G₂) (h₂ : H₂) (v : V) (w : W) :
    (indProdMapExternalTensorEquiv φ ψ ρ σ).symm
      (IndV.mk φ ρ g₂ v ⊗ₜ[k] IndV.mk ψ σ h₂ w) =
      IndV.mk (φ.prodMap ψ) (ρ.externalTensor σ) (g₂, h₂) (v ⊗ₜ[k] w) :=
  indProdMapExternalTensorInv_apply_mk φ ψ ρ σ g₂ h₂ v w

/-- Functorial action of `Representation.ind φ` on an intertwining map $f : \rho \to \rho'$. -/
noncomputable def indMapIntertwining (φ : G₁ →* G₂) {ρ : Representation k G₁ V}
    {ρ' : Representation k G₁ V'} (f : ρ.IntertwiningMap ρ') :
    (Representation.ind φ ρ).IntertwiningMap (Representation.ind φ ρ') where
  toLinearMap := Coinvariants.map _ _
    ⟨f.toLinearMap.lTensor _, fun _ ↦ by ext; simp [f.isIntertwining]⟩
  isIntertwining' _ := by ext; simp

/-- Action of `Representation.indMapIntertwining` on an induced coinvariant generator
`IndV.mk φ ρ g₂ v`. -/
theorem indMapIntertwining_apply_mk {ρ : Representation k G₁ V}
    {ρ' : Representation k G₁ V'} (f : ρ.IntertwiningMap ρ') (g₂ : G₂) (v : V) :
    indMapIntertwining φ f (IndV.mk φ ρ g₂ v) = IndV.mk φ ρ' g₂ (f v) := by
  simp [indMapIntertwining]

variable {ρ ρ' σ σ'} in
/-- Naturality of `indProdMapExternalTensorEquiv` in both representations $\rho$ and $\sigma$. -/
theorem indProdMapExternalTensorEquiv_naturality
    (f : ρ.IntertwiningMap ρ') (g : σ.IntertwiningMap σ') :
    (indProdMapExternalTensorEquiv φ ψ ρ' σ').toIntertwiningMap.comp
      (indMapIntertwining (φ.prodMap ψ) (f.externalTensor g)) =
      ((indMapIntertwining φ f).externalTensor (indMapIntertwining ψ g)).comp
        (indProdMapExternalTensorEquiv φ ψ ρ σ).toIntertwiningMap := by
  refine IntertwiningMap.ext (IndV.hom_ext (φ.prodMap ψ) (ρ.externalTensor σ) fun ⟨g₂, h₂⟩ ↦
    TensorProduct.ext' fun v w ↦ ?_)
  have hmap : indMapIntertwining (φ.prodMap ψ) (f.externalTensor g)
      (IndV.mk (φ.prodMap ψ) (ρ.externalTensor σ) (g₂, h₂) (v ⊗ₜ[k] w)) =
      IndV.mk (φ.prodMap ψ) (ρ'.externalTensor σ') (g₂, h₂) (f v ⊗ₜ[k] g w) := by
    simp [indMapIntertwining]
  conv_lhs => rw [LinearMap.comp_apply]
  conv_rhs => rw [LinearMap.comp_apply]
  simp only [IntertwiningMap.toLinearMap_apply, IntertwiningMap.comp_apply,
    Equiv.coe_toIntertwiningMap]
  rw [hmap, indProdMapExternalTensorEquiv_apply_mk, indProdMapExternalTensorEquiv_apply_mk,
    IntertwiningMap.externalTensor_tmul]
  exact congrArg₂ (· ⊗ₜ[k] ·) (indMapIntertwining_apply_mk φ f g₂ v).symm
    (indMapIntertwining_apply_mk ψ g h₂ w).symm

end Induction

end Representation

namespace Rep

variable {k : Type u} {G₁ : Type v} {G₂ : Type u} {H₁ : Type v'} {H₂ : Type u}
  [CommRing k] [Group G₁] [Group G₂] [Group H₁] [Group H₂]
  (φ : G₁ →* G₂) (ψ : H₁ →* H₂)

/-- Bundled isomorphism $\mathrm{Ind}_{\varphi \times \psi}(A \boxtimes B) \cong
\mathrm{Ind}_\varphi(A) \boxtimes \mathrm{Ind}_\psi(B)$ in $\mathrm{Rep}_k(G_2 \times H_2)$. -/
noncomputable def indProdMapExternalTensorIso (A : Rep.{u} k G₁) (B : Rep.{u} k H₁) :
    Rep.ind (φ.prodMap ψ) (Rep.of (A.ρ.externalTensor B.ρ)) ≅
      Rep.of ((Rep.ind φ A).ρ.externalTensor (Rep.ind ψ B).ρ) :=
  Rep.mkIso (Representation.indProdMapExternalTensorEquiv φ ψ A.ρ B.ρ)

/-- Forward action of `Rep.indProdMapExternalTensorIso` on induced coinvariant generators. -/
theorem indProdMapExternalTensorIso_hom_hom_apply (A : Rep.{u} k G₁) (B : Rep.{u} k H₁)
    (g₂ : G₂) (h₂ : H₂) (a : A) (b : B) :
    (indProdMapExternalTensorIso φ ψ A B).hom.hom
      (Representation.IndV.mk (φ.prodMap ψ) (A.ρ.externalTensor B.ρ) (g₂, h₂) (a ⊗ₜ[k] b)) =
      Representation.IndV.mk φ A.ρ g₂ a ⊗ₜ[k] Representation.IndV.mk ψ B.ρ h₂ b :=
  Representation.indProdMapExternalTensorEquiv_apply_mk φ ψ A.ρ B.ρ g₂ h₂ a b

/-- Inverse action of `Rep.indProdMapExternalTensorIso` on pure tensors of induced coinvariant
generators. -/
theorem indProdMapExternalTensorIso_inv_hom_apply (A : Rep.{u} k G₁) (B : Rep.{u} k H₁)
    (g₂ : G₂) (h₂ : H₂) (a : A) (b : B) :
    (indProdMapExternalTensorIso φ ψ A B).inv.hom
      (Representation.IndV.mk φ A.ρ g₂ a ⊗ₜ[k] Representation.IndV.mk ψ B.ρ h₂ b) =
      Representation.IndV.mk (φ.prodMap ψ) (A.ρ.externalTensor B.ρ) (g₂, h₂) (a ⊗ₜ[k] b) :=
  Representation.indProdMapExternalTensorEquiv_symm_apply_mk φ ψ A.ρ B.ρ g₂ h₂ a b

/-- Naturality of `Rep.indProdMapExternalTensorIso` in $A \in \mathrm{Rep}_k(G_1)$ and
$B \in \mathrm{Rep}_k(H_1)$. -/
theorem indProdMapExternalTensorIso_hom_naturality {A A' : Rep.{u} k G₁} {B B' : Rep.{u} k H₁}
    (f : A ⟶ A') (g : B ⟶ B') :
    Rep.indMap (φ.prodMap ψ) (Rep.ofHom (f.hom.externalTensor g.hom)) ≫
      (indProdMapExternalTensorIso φ ψ A' B').hom =
      (indProdMapExternalTensorIso φ ψ A B).hom ≫
        Rep.ofHom ((Rep.indMap φ f).hom.externalTensor (Rep.indMap ψ g).hom) := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
  exact congrArg Representation.IntertwiningMap.toLinearMap
    (Representation.indProdMapExternalTensorEquiv_naturality φ ψ f.hom g.hom)

end Rep
