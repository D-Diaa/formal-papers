module

public import TauCeti.LinearAlgebra.RootSystem.Flip
public import TauCeti.LinearAlgebra.RootSystem.Weyl.BasedAut

import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.WeylGroup

/-!
# Dual Based Root Data, L-Group Extensions, and Langlands Parameters

The algebraic architecture of the Langlands program associates to a based root datum `(P, b)` its
dual based root datum `(P.flip, b.flip)`, transports group actions on `(P, b)` via the
contragredient automorphism isomorphism `RootPairing.Equiv.autFlip`, and assembles a dual group `H`
with a Galois or Weil group `Γ` into the semidirect `L`-group `H ⋊[φ] Γ`. Admissible homomorphisms
into `H ⋊[φ] Γ` over `π : W →* Γ` are governed by crossed `1`-cocycles `W → H`, with `H`-conjugacy
matching crossed cohomology and `L`-morphisms inducing functorial transfer of parameters.

## Main declarations

* `RootPairing.map_autFlip_weylGroup`, `RootPairing.weylGroupFlip`: contragredient isomorphism
  `P.weylGroup ≃* P.flip.weylGroup` restricting `RootPairing.Equiv.autFlip P`.
* `RootPairing.Base.mem_basedAut_autFlip_iff`, `RootPairing.Base.map_autFlip_basedAut`,
  `RootPairing.Base.basedAutFlip`, `RootPairing.Base.dualBasedAction`: contragredient isomorphism
  `b.basedAut ≃* b.flip.basedAut` and dual based action `Γ →* b.flip.basedAut`.
* `RootPairing.Base.weylGroupFlip_conjWeylGroup`, `RootPairing.Base.weylBasedSemidirectFlip`,
  `RootPairing.Base.autFlip_semidirectProductMulEquiv`: conjugation equivariance, semidirect
  duality isomorphism, and compatibility square with `b.semidirectProductMulEquiv`.
* `SemidirectProduct.IsLHom`, `SemidirectProduct.IsCrossedCocycle`,
  `SemidirectProduct.cocycleOfLHom`, `SemidirectProduct.lHomOfCocycle`,
  `SemidirectProduct.lHomEquivCocycle`, `SemidirectProduct.lHomOneEquivMonoidHom`:
  `L`-homomorphisms, crossed `1`-cocycles, Borel's bijection, and its `φ = 1` specialization.
* `SemidirectProduct.AreDualConjugate`, `SemidirectProduct.AreCrossedCohomologous`,
  `SemidirectProduct.areDualConjugate_lHomOfCocycle_iff`,
  `SemidirectProduct.areCrossedCohomologous_cocycleOfLHom_iff`: `H`-conjugacy, crossed cohomology,
  equivalence-relation laws, and exact correspondence.
* `SemidirectProduct.dualGroupHomOfLMorphism`,
  `SemidirectProduct.existsUnique_dualGroupHomOfLMorphism`,
  `SemidirectProduct.IsLHom.comp_of_lMorphism`,
  `SemidirectProduct.AreDualConjugate.comp_of_lMorphism`: functoriality along `L`-morphisms.
* `SemidirectProduct.exists_nontrivial_isCrossedCocycle_and_not_isCrossedCocycle`,
  `SemidirectProduct.exists_nontrivial_isLHom_and_not_isLHom`,
  `SemidirectProduct.exists_nontrivial_isLHom_not_areDualConjugate`,
  `RootPairing.exists_nontrivial_weylGroupFlip`: domain-authentic nontrivial witnesses.
-/

public section

/-! ### Contragredient Weyl groups, dual based automorphisms, and semidirect duality -/

namespace RootPairing

section WeylFlip

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

/-- Applying `RootPairing.Equiv.autFlip` twice returns the original automorphism. -/
@[grind =]
theorem Equiv.autFlip_autFlip (f : P.Aut) : Equiv.autFlip P.flip (Equiv.autFlip P f) = f := by
  rw [Equiv.autFlip_apply, ← Equiv.autFlip_symm_apply, MulEquiv.symm_apply_apply]

/-- The inverse of `RootPairing.Equiv.autFlip P` is `RootPairing.Equiv.autFlip P.flip`. -/
theorem Equiv.autFlip_symm : (Equiv.autFlip P).symm = Equiv.autFlip P.flip :=
  MulEquiv.ext fun g ↦ ((Equiv.autFlip P).symm_apply_eq).mpr (Equiv.autFlip_autFlip P.flip g).symm

/-- `RootPairing.Equiv.autFlip P` carries `P.weylGroup` onto `P.flip.weylGroup`. -/
@[simp]
theorem map_autFlip_weylGroup :
    P.weylGroup.map (Equiv.autFlip P : P.Aut →* P.flip.Aut) = P.flip.weylGroup := by
  have hcomp : ((Equiv.autFlip P : P.Aut →* P.flip.Aut) ∘ Equiv.reflection P) =
      Equiv.reflection P.flip := funext fun i ↦ Equiv.autFlip_reflection i
  rw [weylGroup, MonoidHom.map_closure, ← Set.range_comp, hcomp, weylGroup]

/-- **The dual Weyl group isomorphism** restricting `RootPairing.Equiv.autFlip P` from `P.Aut` to
`P.weylGroup ≃* P.flip.weylGroup`. -/
noncomputable def weylGroupFlip : P.weylGroup ≃* P.flip.weylGroup :=
  (MulEquiv.subgroupMap (Equiv.autFlip P) P.weylGroup).trans
    (MulEquiv.subgroupCongr P.map_autFlip_weylGroup)

@[simp, grind =] theorem coe_weylGroupFlip (w : P.weylGroup) :
    (P.weylGroupFlip w : P.flip.Aut) = Equiv.autFlip P (w : P.Aut) := (rfl)

@[simp, grind =] theorem coe_weylGroupFlip_symm (w : P.flip.weylGroup) :
    (P.weylGroupFlip.symm w : P.Aut) = (Equiv.autFlip P).symm (w : P.flip.Aut) := (rfl)

/-- `RootPairing.weylGroupFlip` sends each reflection `sᵢ` of `P` to the dual reflection `sᵢ^∨`. -/
@[simp, grind =]
theorem weylGroupFlip_ofIdx (i : ι) :
    P.weylGroupFlip (weylGroup.ofIdx P i) = weylGroup.ofIdx P.flip i :=
  Subtype.ext (Equiv.autFlip_reflection i)

@[simp, grind =] theorem weylGroupFlip_symm_ofIdx (i : ι) :
    P.weylGroupFlip.symm (weylGroup.ofIdx P.flip i) = weylGroup.ofIdx P i :=
  P.weylGroupFlip.injective (by simp)

/-- `RootPairing.weylGroupFlip` induces the identical root-index permutation on `ι` as `w`. -/
theorem weylGroupToPerm_weylGroupFlip (w : P.weylGroup) :
    P.flip.weylGroupToPerm (P.weylGroupFlip w) = P.weylGroupToPerm w :=
  _root_.Equiv.ext fun i ↦ by
    change (P.weylGroupFlip w : P.flip.Aut).indexEquiv i = (w : P.Aut).indexEquiv i
    rw [coe_weylGroupFlip, Equiv.indexEquiv_autFlip]

/-- Applying `RootPairing.weylGroupFlip` twice returns the original Weyl-group element. -/
@[grind =]
theorem weylGroupFlip_weylGroupFlip (w : P.weylGroup) :
    P.flip.weylGroupFlip (P.weylGroupFlip w) = w :=
  Subtype.ext <| by rw [coe_weylGroupFlip, coe_weylGroupFlip, Equiv.autFlip_autFlip]

/-- The inverse of `P.weylGroupFlip` is `P.flip.weylGroupFlip`. -/
theorem weylGroupFlip_symm : P.weylGroupFlip.symm = P.flip.weylGroupFlip :=
  MulEquiv.ext fun w ↦
    (P.weylGroupFlip.symm_apply_eq).mpr (weylGroupFlip_weylGroupFlip P.flip w).symm

/-- A Weyl-group element acting on weights and its image under `P.weylGroupFlip` acting on
coweights preserve the bilinear pairing of `P`. -/
theorem toLinearMap_smul_weylGroupFlip (w : P.weylGroup) (x : M) (y : N) :
    P.toLinearMap (w • x) (P.weylGroupFlip w • y) = P.toLinearMap x y := by
  change P.toLinearMap ((w : P.Aut).weightEquiv x)
      ((P.weylGroupFlip w : P.flip.Aut).weightEquiv y) = P.toLinearMap x y
  rw [coe_weylGroupFlip, Equiv.toLinearMap_weightEquiv_autFlip]

end WeylFlip

namespace Base

section BasedAutFlip

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} (b : P.Base)

/-- `g : P.Aut` maps into `b.flip.basedAut` under `Equiv.autFlip P` iff `g ∈ b.basedAut`. -/
@[grind =]
theorem mem_basedAut_autFlip_iff {g : P.Aut} :
    Equiv.autFlip P g ∈ b.flip.basedAut ↔ g ∈ b.basedAut := by
  rw [mem_basedAut_iff, mem_basedAut_iff, Equiv.indexEquiv_autFlip, b.flip_support]

/-- `RootPairing.Equiv.autFlip P` maps `b.basedAut` onto `b.flip.basedAut`. -/
@[simp]
theorem map_autFlip_basedAut :
    b.basedAut.map (Equiv.autFlip P : P.Aut →* P.flip.Aut) = b.flip.basedAut := by
  ext g
  simp only [Subgroup.mem_map]
  refine ⟨?_, fun hg ↦ ⟨(Equiv.autFlip P).symm g, ?_, (Equiv.autFlip P).apply_symm_apply g⟩⟩
  · rintro ⟨f, hf, rfl⟩
    exact b.mem_basedAut_autFlip_iff.mpr hf
  · rwa [← b.mem_basedAut_autFlip_iff, MulEquiv.apply_symm_apply]

/-- **The dual based automorphism isomorphism** restricting `RootPairing.Equiv.autFlip P` to
`b.basedAut ≃* b.flip.basedAut`. -/
noncomputable def basedAutFlip : b.basedAut ≃* b.flip.basedAut :=
  (MulEquiv.subgroupMap (Equiv.autFlip P) b.basedAut).trans
    (MulEquiv.subgroupCongr b.map_autFlip_basedAut)

@[simp, grind =] theorem coe_basedAutFlip (δ : b.basedAut) :
    (b.basedAutFlip δ : P.flip.Aut) = Equiv.autFlip P (δ : P.Aut) := (rfl)

@[simp, grind =] theorem coe_basedAutFlip_symm (δ : b.flip.basedAut) :
    (b.basedAutFlip.symm δ : P.Aut) = (Equiv.autFlip P).symm (δ : P.flip.Aut) := (rfl)

/-- Applying `RootPairing.Base.basedAutFlip` twice returns the original based automorphism. -/
@[grind =]
theorem basedAutFlip_basedAutFlip (δ : b.basedAut) :
    b.flip.basedAutFlip (b.basedAutFlip δ) = δ :=
  Subtype.ext <| by rw [coe_basedAutFlip, coe_basedAutFlip, Equiv.autFlip_autFlip]

/-- The inverse of `b.basedAutFlip` is `b.flip.basedAutFlip`. -/
theorem basedAutFlip_symm : b.basedAutFlip.symm = b.flip.basedAutFlip :=
  MulEquiv.ext fun δ ↦ (b.basedAutFlip.symm_apply_eq).mpr (basedAutFlip_basedAutFlip b.flip δ).symm

/-- **The dual based action** transporting `α : Γ →* b.basedAut` on `(P, b)` to
`Γ →* b.flip.basedAut` via `b.basedAutFlip`. -/
noncomputable def dualBasedAction {Γ : Type*} [Monoid Γ] (α : Γ →* b.basedAut) :
    Γ →* b.flip.basedAut :=
  (b.basedAutFlip : b.basedAut →* b.flip.basedAut).comp α

@[simp, grind =] theorem dualBasedAction_apply {Γ : Type*} [Monoid Γ]
    (α : Γ →* b.basedAut) (γ : Γ) : b.dualBasedAction α γ = b.basedAutFlip (α γ) := (rfl)

/-- Taking the dual based action twice returns the original action `α : Γ →* b.basedAut`. -/
@[simp, grind =]
theorem dualBasedAction_dualBasedAction {Γ : Type*} [Monoid Γ] (α : Γ →* b.basedAut) :
    b.flip.dualBasedAction (b.dualBasedAction α) = α :=
  DFunLike.ext _ _ fun γ ↦ b.basedAutFlip_basedAutFlip (α γ)

/-- **Conjugation equivariance of contragredient duality**: `P.weylGroupFlip` and `b.basedAutFlip`
intertwine `b.conjWeylGroup` and `b.flip.conjWeylGroup`. -/
@[simp, grind =]
theorem weylGroupFlip_conjWeylGroup (δ : b.basedAut) (w : P.weylGroup) :
    P.weylGroupFlip (b.conjWeylGroup δ w) =
      b.flip.conjWeylGroup (b.basedAutFlip δ) (P.weylGroupFlip w) := by
  apply Subtype.ext
  rw [coe_weylGroupFlip, coe_conjWeylGroup_apply, coe_conjWeylGroup_apply,
    map_mul, map_mul, map_inv, coe_basedAutFlip, coe_weylGroupFlip]

/-- `MulEquiv` form of `RootPairing.Base.weylGroupFlip_conjWeylGroup` for
`SemidirectProduct.congr`. -/
theorem conjWeylGroup_trans_weylGroupFlip (δ : b.basedAut) :
    (b.conjWeylGroup δ).trans P.weylGroupFlip =
      P.weylGroupFlip.trans (b.flip.conjWeylGroup (b.basedAutFlip δ)) :=
  MulEquiv.ext (b.weylGroupFlip_conjWeylGroup δ)

/-- **Semidirect isomorphism between Weyl--based-automorphism groups** of `(P, b)` and
`(P.flip, b.flip)` assembled from `P.weylGroupFlip` and `b.basedAutFlip`. -/
noncomputable def weylBasedSemidirectFlip :
    P.weylGroup ⋊[b.conjWeylGroup] b.basedAut ≃*
      P.flip.weylGroup ⋊[b.flip.conjWeylGroup] b.flip.basedAut :=
  SemidirectProduct.congr P.weylGroupFlip b.basedAutFlip b.conjWeylGroup_trans_weylGroupFlip

@[simp, grind =] theorem weylBasedSemidirectFlip_left
    (x : P.weylGroup ⋊[b.conjWeylGroup] b.basedAut) :
    (b.weylBasedSemidirectFlip x).left = P.weylGroupFlip x.left := (rfl)

@[simp, grind =] theorem weylBasedSemidirectFlip_right
    (x : P.weylGroup ⋊[b.conjWeylGroup] b.basedAut) :
    (b.weylBasedSemidirectFlip x).right = b.basedAutFlip x.right := (rfl)

@[simp, grind =] theorem weylBasedSemidirectFlip_symm_left
    (x : P.flip.weylGroup ⋊[b.flip.conjWeylGroup] b.flip.basedAut) :
    (b.weylBasedSemidirectFlip.symm x).left = P.weylGroupFlip.symm x.left := (rfl)

@[simp, grind =] theorem weylBasedSemidirectFlip_symm_right
    (x : P.flip.weylGroup ⋊[b.flip.conjWeylGroup] b.flip.basedAut) :
    (b.weylBasedSemidirectFlip.symm x).right = b.basedAutFlip.symm x.right := (rfl)

@[simp, grind =] theorem weylBasedSemidirectFlip_inl (w : P.weylGroup) :
    b.weylBasedSemidirectFlip (SemidirectProduct.inl w) =
      SemidirectProduct.inl (P.weylGroupFlip w) :=
  SemidirectProduct.ext (by simp) (by simp)

@[simp, grind =] theorem weylBasedSemidirectFlip_inr (δ : b.basedAut) :
    b.weylBasedSemidirectFlip (SemidirectProduct.inr δ) =
      SemidirectProduct.inr (b.basedAutFlip δ) :=
  SemidirectProduct.ext (by simp) (by simp)

/-- Applying `RootPairing.Base.weylBasedSemidirectFlip` twice returns the original element. -/
@[grind =]
theorem weylBasedSemidirectFlip_weylBasedSemidirectFlip
    (x : P.weylGroup ⋊[b.conjWeylGroup] b.basedAut) :
    b.flip.weylBasedSemidirectFlip (b.weylBasedSemidirectFlip x) = x :=
  SemidirectProduct.ext (P.weylGroupFlip_weylGroupFlip x.left) (b.basedAutFlip_basedAutFlip x.right)

/-- The inverse of `b.weylBasedSemidirectFlip` is `b.flip.weylBasedSemidirectFlip`. -/
theorem weylBasedSemidirectFlip_symm :
    b.weylBasedSemidirectFlip.symm = b.flip.weylBasedSemidirectFlip :=
  MulEquiv.ext fun x ↦ (b.weylBasedSemidirectFlip.symm_apply_eq).mpr
    (weylBasedSemidirectFlip_weylBasedSemidirectFlip b.flip x).symm

end BasedAutFlip

section SemidirectSquare

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N}
  [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic] [P.IsReduced] [P.flip.IsReduced]
  (b : P.Base)

/-- **Contragredient compatibility of the Weyl--based-automorphism semidirect splitting**:
`RootPairing.Equiv.autFlip P` intertwines `b.semidirectProductMulEquiv` and
`b.flip.semidirectProductMulEquiv` along `b.weylBasedSemidirectFlip`. -/
theorem autFlip_semidirectProductMulEquiv (x : P.weylGroup ⋊[b.conjWeylGroup] b.basedAut) :
    Equiv.autFlip P (b.semidirectProductMulEquiv x) =
      b.flip.semidirectProductMulEquiv (b.weylBasedSemidirectFlip x) := by
  rw [semidirectProductMulEquiv_apply, semidirectProductMulEquiv_apply, map_mul,
    weylBasedSemidirectFlip_left, weylBasedSemidirectFlip_right,
    coe_weylGroupFlip, coe_basedAutFlip]

/-- Bundled `MulEquiv.trans` form of `RootPairing.Base.autFlip_semidirectProductMulEquiv`. -/
theorem semidirectProductMulEquiv_trans_autFlip :
    b.semidirectProductMulEquiv.trans (Equiv.autFlip P) =
      b.weylBasedSemidirectFlip.trans b.flip.semidirectProductMulEquiv :=
  MulEquiv.ext b.autFlip_semidirectProductMulEquiv

end SemidirectSquare

end Base

end RootPairing

/-! ### L-homomorphisms, crossed 1-cocycles, dual conjugacy, and L-morphism functoriality -/

namespace SemidirectProduct

section LHomAndCocycle

variable {H Γ W : Type*} [Group H] [Group Γ] [Group W] {φ : Γ →* MulAut H} {π : W →* Γ}

/-- A group homomorphism `ξ : W →* H ⋊[φ] Γ` is an **`L`-homomorphism over `π : W →* Γ`** if
`rightHom.comp ξ = π`. When `W = H₁ ⋊[φ₁] Γ` and `π = rightHom`, `ξ` is an **`L`-morphism**. -/
def IsLHom (π : W →* Γ) (ξ : W →* H ⋊[φ] Γ) : Prop := rightHom.comp ξ = π

@[simp, grind =] theorem isLHom_iff {ξ : W →* H ⋊[φ] Γ} :
    IsLHom π ξ ↔ ∀ w : W, (ξ w).right = π w := DFunLike.ext_iff

/-- An `L`-homomorphism `ξ` over `π` projects to `π w` on the right factor at every `w : W`. -/
theorem IsLHom.right_eq {ξ : W →* H ⋊[φ] Γ} (hξ : IsLHom π ξ) (w : W) : (ξ w).right = π w :=
  isLHom_iff.mp hξ w

/-- Composing an `L`-homomorphism `ξ` over `π` with `rightHom` recovers `π`. -/
theorem IsLHom.rightHom_comp {ξ : W →* H ⋊[φ] Γ} (hξ : IsLHom π ξ) : rightHom.comp ξ = π := hξ

/-- Decomposition of `ξ w` into its `H`-component and `π w` for an `L`-homomorphism `ξ`. -/
theorem IsLHom.inl_left_mul_inr_pi {ξ : W →* H ⋊[φ] Γ} (hξ : IsLHom π ξ) (w : W) :
    inl (ξ w).left * inr (π w) = ξ w := by rw [← hξ.right_eq w, inl_left_mul_inr_right]

/-- Composing `inr : Γ →* H ⋊[φ] Γ` with `π : W →* Γ` yields the basepoint `L`-homomorphism. -/
theorem isLHom_inr_comp (π : W →* Γ) : IsLHom (φ := φ) π (inr.comp π) := by simp

/-- The identity homomorphism on `H ⋊[φ] Γ` is an `L`-morphism over `rightHom`. -/
theorem isLHom_id : IsLHom (rightHom : H ⋊[φ] Γ →* Γ) (MonoidHom.id (H ⋊[φ] Γ)) := by simp

/-- A map `c : W → H` is a **crossed `1`-cocycle** for `(φ, π)` if
`c (w₁ * w₂) = c w₁ * φ (π w₁) (c w₂)` for all `w₁, w₂ : W`. -/
def IsCrossedCocycle (φ : Γ →* MulAut H) (π : W →* Γ) (c : W → H) : Prop :=
  ∀ w₁ w₂ : W, c (w₁ * w₂) = c w₁ * φ (π w₁) (c w₂)

@[simp, grind =] theorem isCrossedCocycle_iff {c : W → H} :
    IsCrossedCocycle φ π c ↔ ∀ w₁ w₂ : W, c (w₁ * w₂) = c w₁ * φ (π w₁) (c w₂) := Iff.rfl

/-- Multiplicative `1`-cocycle expansion of `c (w₁ * w₂)` for a crossed `1`-cocycle `c`. -/
theorem IsCrossedCocycle.map_mul {c : W → H} (hc : IsCrossedCocycle φ π c) (w₁ w₂ : W) :
    c (w₁ * w₂) = c w₁ * φ (π w₁) (c w₂) := hc w₁ w₂

/-- Every crossed `1`-cocycle sends `1 : W` to `1 : H`. -/
theorem IsCrossedCocycle.map_one {c : W → H} (hc : IsCrossedCocycle φ π c) : c 1 = 1 := by
  have h := hc 1 1
  simp only [mul_one, _root_.map_one, MulAut.one_apply] at h
  exact mul_left_cancel (h.symm.trans (mul_one (c 1)).symm)

/-- Value of a crossed `1`-cocycle on an inverse element `w⁻¹`. -/
theorem IsCrossedCocycle.map_inv {c : W → H} (hc : IsCrossedCocycle φ π c) (w : W) :
    c w⁻¹ = φ (π w⁻¹) (c w)⁻¹ := by
  have h := hc w⁻¹ w
  rw [inv_mul_cancel, hc.map_one] at h
  exact (eq_inv_of_mul_eq_one_left h.symm).trans (_root_.map_inv (φ (π w⁻¹)) (c w)).symm

/-- The constant map `1 : W → H` is a crossed `1`-cocycle for any `(φ, π)`. -/
theorem isCrossedCocycle_const_one (φ : Γ →* MulAut H) (π : W →* Γ) :
    IsCrossedCocycle φ π (fun _ ↦ 1) := by simp

/-- **The `H`-component map** `W → H` extracted from `ξ : W →* H ⋊[φ] Γ`, which is a crossed
`1`-cocycle whenever `ξ` is an `L`-homomorphism over `π`. -/
def cocycleOfLHom (ξ : W →* H ⋊[φ] Γ) : W → H := fun w ↦ (ξ w).left

@[simp, grind =]
theorem cocycleOfLHom_apply (ξ : W →* H ⋊[φ] Γ) (w : W) : cocycleOfLHom ξ w = (ξ w).left := (rfl)

/-- If `ξ : W →* H ⋊[φ] Γ` is an `L`-homomorphism over `π`, then `cocycleOfLHom ξ` is a crossed
`1`-cocycle for `(φ, π)`. -/
theorem IsLHom.isCrossedCocycle_cocycleOfLHom {ξ : W →* H ⋊[φ] Γ} (hξ : IsLHom π ξ) :
    IsCrossedCocycle φ π (cocycleOfLHom ξ) := fun w₁ w₂ ↦ by
  have hmul := congrArg SemidirectProduct.left (ξ.map_mul w₁ w₂)
  simpa only [cocycleOfLHom_apply, mul_left, hξ.right_eq w₁] using hmul

/-- **The `L`-homomorphism over `π` associated to a crossed `1`-cocycle** `c : W → H`, sending
`w` to `⟨c w, π w⟩`. -/
def lHomOfCocycle {c : W → H} (hc : IsCrossedCocycle φ π c) : W →* H ⋊[φ] Γ where
  toFun w := ⟨c w, π w⟩
  map_one' := by ext <;> simp [hc.map_one]
  map_mul' w₁ w₂ := by ext <;> simp [hc.map_mul]

@[simp, grind =] theorem left_lHomOfCocycle {c : W → H} (hc : IsCrossedCocycle φ π c) (w : W) :
    (lHomOfCocycle hc w).left = c w := (rfl)

@[simp, grind =] theorem right_lHomOfCocycle {c : W → H} (hc : IsCrossedCocycle φ π c) (w : W) :
    (lHomOfCocycle hc w).right = π w := (rfl)

/-- Decomposition of `lHomOfCocycle hc w` as `inl (c w) * inr (π w)`. -/
theorem lHomOfCocycle_apply {c : W → H} (hc : IsCrossedCocycle φ π c) (w : W) :
    lHomOfCocycle hc w = inl (c w) * inr (π w) := by ext <;> simp

/-- `SemidirectProduct.lHomOfCocycle hc` is an `L`-homomorphism over `π`. -/
theorem isLHom_lHomOfCocycle {c : W → H} (hc : IsCrossedCocycle φ π c) :
    IsLHom π (lHomOfCocycle hc) := by simp

@[simp, grind =] theorem cocycleOfLHom_lHomOfCocycle {c : W → H} (hc : IsCrossedCocycle φ π c) :
    cocycleOfLHom (lHomOfCocycle hc) = c := (rfl)

/-- Reconstructing the `L`-homomorphism from `cocycleOfLHom ξ` recovers `ξ`. -/
theorem lHomOfCocycle_cocycleOfLHom {ξ : W →* H ⋊[φ] Γ} (hξ : IsLHom π ξ) :
    lHomOfCocycle hξ.isCrossedCocycle_cocycleOfLHom = ξ :=
  DFunLike.ext _ _ fun w ↦ SemidirectProduct.ext rfl (hξ.right_eq w).symm

/-- **Borel's `1`-cocycle parametrization**: `cocycleOfLHom` and `lHomOfCocycle` form mutually
inverse bijections between `L`-homomorphisms `W →* H ⋊[φ] Γ` over `π` and crossed `1`-cocycles
`W → H` for `(φ, π)`. -/
def lHomEquivCocycle (φ : Γ →* MulAut H) (π : W →* Γ) :
    {ξ : W →* H ⋊[φ] Γ // IsLHom π ξ} ≃ {c : W → H // IsCrossedCocycle φ π c} where
  toFun ξ := ⟨cocycleOfLHom ξ.1, ξ.2.isCrossedCocycle_cocycleOfLHom⟩
  invFun c := ⟨lHomOfCocycle c.2, isLHom_lHomOfCocycle c.2⟩
  left_inv ξ := Subtype.ext (lHomOfCocycle_cocycleOfLHom ξ.2)
  right_inv c := Subtype.ext (cocycleOfLHom_lHomOfCocycle c.2)

@[simp, grind =] theorem coe_lHomEquivCocycle_apply (φ : Γ →* MulAut H) (π : W →* Γ)
    (ξ : {ξ : W →* H ⋊[φ] Γ // IsLHom π ξ}) :
    (lHomEquivCocycle φ π ξ : W → H) = cocycleOfLHom ξ.1 := (rfl)

@[simp, grind =] theorem coe_lHomEquivCocycle_symm_apply (φ : Γ →* MulAut H) (π : W →* Γ)
    (c : {c : W → H // IsCrossedCocycle φ π c}) :
    ((lHomEquivCocycle φ π).symm c : W →* H ⋊[φ] Γ) = lHomOfCocycle c.2 := (rfl)

/-- When `φ = 1`, the crossed `1`-cocycle law reduces to `∀ w₁ w₂, c (w₁ * w₂) = c w₁ * c w₂`. -/
theorem isCrossedCocycle_one_iff (π : W →* Γ) (c : W → H) :
    IsCrossedCocycle (1 : Γ →* MulAut H) π c ↔
      ∀ w₁ w₂ : W, c (w₁ * w₂) = c w₁ * c w₂ := by simp

end LHomAndCocycle

section TrivialAction

/-- **Trivial-action specialization of Borel's parametrization**: when `φ = 1`, `L`-homomorphisms
`W →* H ⋊[1] Γ` over `π` correspond bijectively to group homomorphisms `W →* H`. -/
def lHomOneEquivMonoidHom (H : Type*) [Group H] {Γ W : Type*} [Group Γ] [Group W]
    (π : W →* Γ) : {ξ : W →* H ⋊[1] Γ // IsLHom π ξ} ≃ (W →* H) where
  toFun ξ :=
    { toFun := cocycleOfLHom ξ.1
      map_one' := ξ.2.isCrossedCocycle_cocycleOfLHom.map_one
      map_mul' := fun _ _ ↦ by simp }
  invFun f := ⟨lHomOfCocycle (φ := 1) (π := π) (c := f) (fun _ _ ↦ by simp [map_mul]),
    isLHom_lHomOfCocycle _⟩
  left_inv ξ := Subtype.ext <| DFunLike.ext _ _ fun w ↦
    SemidirectProduct.ext rfl (ξ.2.right_eq w).symm
  right_inv _ := by ext; rfl

@[simp, grind =]
theorem lHomOneEquivMonoidHom_apply (H : Type*) [Group H] {Γ W : Type*} [Group Γ] [Group W]
    (π : W →* Γ) (ξ : {ξ : W →* H ⋊[1] Γ // IsLHom π ξ}) (w : W) :
    lHomOneEquivMonoidHom H π ξ w = (ξ.1 w).left := (rfl)

@[simp, grind =]
theorem left_lHomOneEquivMonoidHom_symm_apply (H : Type*) [Group H] {Γ W : Type*}
    [Group Γ] [Group W] (π : W →* Γ) (f : W →* H) (w : W) :
    (((lHomOneEquivMonoidHom H π).symm f : W →* H ⋊[1] Γ) w).left = f w := (rfl)

@[simp, grind =]
theorem right_lHomOneEquivMonoidHom_symm_apply (H : Type*) [Group H] {Γ W : Type*}
    [Group Γ] [Group W] (π : W →* Γ) (f : W →* H) (w : W) :
    (((lHomOneEquivMonoidHom H π).symm f : W →* H ⋊[1] Γ) w).right = π w := (rfl)

end TrivialAction

section DualConjugacy

variable {H Γ W : Type*} [Group H] [Group Γ] [Group W] {φ : Γ →* MulAut H} {π : W →* Γ}

/-- Two homomorphisms `ξ₁, ξ₂ : W →* H ⋊[φ] Γ` are **`H`-conjugate** (**dual-conjugate**) if
there exists `h : H` conjugating `ξ₁` into `ξ₂` via `inl h = ⟨h, 1⟩`. -/
def AreDualConjugate (ξ₁ ξ₂ : W →* H ⋊[φ] Γ) : Prop :=
  ∃ h : H, ∀ w : W, ξ₂ w = inl h * ξ₁ w * (inl h)⁻¹

@[simp, grind =] theorem areDualConjugate_iff {ξ₁ ξ₂ : W →* H ⋊[φ] Γ} :
    AreDualConjugate ξ₁ ξ₂ ↔ ∃ h : H, ∀ w : W, ξ₂ w = inl h * ξ₁ w * (inl h)⁻¹ := Iff.rfl

/-- Reflexivity of `SemidirectProduct.AreDualConjugate`. -/
theorem AreDualConjugate.refl (ξ : W →* H ⋊[φ] Γ) : AreDualConjugate ξ ξ := ⟨1, fun _ ↦ by simp⟩

/-- Symmetry of `SemidirectProduct.AreDualConjugate`. -/
theorem AreDualConjugate.symm {ξ₁ ξ₂ : W →* H ⋊[φ] Γ} (h : AreDualConjugate ξ₁ ξ₂) :
    AreDualConjugate ξ₂ ξ₁ := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x⁻¹, fun w ↦ ?_⟩
  rw [hx w, map_inv]
  group

/-- Transitivity of `SemidirectProduct.AreDualConjugate`. -/
theorem AreDualConjugate.trans {ξ₁ ξ₂ ξ₃ : W →* H ⋊[φ] Γ}
    (h₁₂ : AreDualConjugate ξ₁ ξ₂) (h₂₃ : AreDualConjugate ξ₂ ξ₃) : AreDualConjugate ξ₁ ξ₃ := by
  obtain ⟨x, hx⟩ := h₁₂
  obtain ⟨y, hy⟩ := h₂₃
  refine ⟨y * x, fun w ↦ ?_⟩
  rw [hy w, hx w, map_mul]
  group

variable (W) in
/-- `SemidirectProduct.AreDualConjugate` is an equivalence relation on `W →* H ⋊[φ] Γ`. -/
theorem equivalence_areDualConjugate (φ : Γ →* MulAut H) :
    Equivalence (AreDualConjugate (W := W) (φ := φ)) :=
  ⟨AreDualConjugate.refl, AreDualConjugate.symm, AreDualConjugate.trans⟩

/-- Two `H`-conjugate homomorphisms `W →* H ⋊[φ] Γ` have identical `Γ`-projections. -/
theorem AreDualConjugate.right_eq {ξ₁ ξ₂ : W →* H ⋊[φ] Γ}
    (h : AreDualConjugate ξ₁ ξ₂) (w : W) : (ξ₁ w).right = (ξ₂ w).right := by
  obtain ⟨x, hx⟩ := h
  have hw := congrArg SemidirectProduct.right (hx w)
  simpa only [mul_right, inv_right, right_inl, one_mul, inv_one, mul_one] using hw.symm

/-- `H`-conjugacy preserves the property of being an `L`-homomorphism over `π`. -/
theorem AreDualConjugate.isLHom_iff {ξ₁ ξ₂ : W →* H ⋊[φ] Γ} (h : AreDualConjugate ξ₁ ξ₂) :
    IsLHom π ξ₁ ↔ IsLHom π ξ₂ := by
  rw [SemidirectProduct.isLHom_iff, SemidirectProduct.isLHom_iff]
  exact forall_congr' fun w ↦ by rw [h.right_eq w]

/-- Two maps `c₁, c₂ : W → H` are **crossed-cohomologous** for `(φ, π)` if there exists `h : H`
such that `c₂ w = h * c₁ w * (φ (π w) h)⁻¹` for all `w : W`. -/
def AreCrossedCohomologous (φ : Γ →* MulAut H) (π : W →* Γ) (c₁ c₂ : W → H) : Prop :=
  ∃ h : H, ∀ w : W, c₂ w = h * c₁ w * (φ (π w) h)⁻¹

@[simp, grind =] theorem areCrossedCohomologous_iff {c₁ c₂ : W → H} :
    AreCrossedCohomologous φ π c₁ c₂ ↔
      ∃ h : H, ∀ w : W, c₂ w = h * c₁ w * (φ (π w) h)⁻¹ := Iff.rfl

/-- Reflexivity of `SemidirectProduct.AreCrossedCohomologous`. -/
theorem AreCrossedCohomologous.refl (φ : Γ →* MulAut H) (π : W →* Γ) (c : W → H) :
    AreCrossedCohomologous φ π c c := ⟨1, fun _ ↦ by simp⟩

/-- Symmetry of `SemidirectProduct.AreCrossedCohomologous`. -/
theorem AreCrossedCohomologous.symm {c₁ c₂ : W → H} (h : AreCrossedCohomologous φ π c₁ c₂) :
    AreCrossedCohomologous φ π c₂ c₁ := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x⁻¹, fun w ↦ ?_⟩
  rw [hx w, map_inv, inv_inv]
  group

/-- Transitivity of `SemidirectProduct.AreCrossedCohomologous`. -/
theorem AreCrossedCohomologous.trans {c₁ c₂ c₃ : W → H}
    (h₁₂ : AreCrossedCohomologous φ π c₁ c₂) (h₂₃ : AreCrossedCohomologous φ π c₂ c₃) :
    AreCrossedCohomologous φ π c₁ c₃ := by
  obtain ⟨x, hx⟩ := h₁₂
  obtain ⟨y, hy⟩ := h₂₃
  refine ⟨y * x, fun w ↦ ?_⟩
  rw [hy w, hx w, map_mul]
  group

/-- `SemidirectProduct.AreCrossedCohomologous` is an equivalence relation on `W → H`. -/
theorem equivalence_areCrossedCohomologous (φ : Γ →* MulAut H) (π : W →* Γ) :
    Equivalence (AreCrossedCohomologous φ π) :=
  ⟨AreCrossedCohomologous.refl φ π, AreCrossedCohomologous.symm, AreCrossedCohomologous.trans⟩

/-- Crossed cohomology preserves the crossed `1`-cocycle property. -/
theorem AreCrossedCohomologous.isCrossedCocycle_iff {c₁ c₂ : W → H}
    (h : AreCrossedCohomologous φ π c₁ c₂) :
    IsCrossedCocycle φ π c₁ ↔ IsCrossedCocycle φ π c₂ := by
  have aux : ∀ {d₁ d₂ : W → H}, AreCrossedCohomologous φ π d₁ d₂ →
      IsCrossedCocycle φ π d₁ → IsCrossedCocycle φ π d₂ := by
    rintro d₁ d₂ ⟨x, hx⟩ hd₁ w₁ w₂
    rw [hx (w₁ * w₂), hx w₁, hx w₂, hd₁.map_mul w₁ w₂, map_mul π, map_mul φ,
      MulAut.mul_apply, map_mul, map_mul, map_inv]
    group
  exact ⟨aux h, aux h.symm⟩

/-- **Exact equivalence of `H`-conjugacy and crossed cohomology on cocycle-induced
`L`-homomorphisms**: `lHomOfCocycle hc₁` and `lHomOfCocycle hc₂` are `H`-conjugate if and only
if `c₁` and `c₂` are crossed-cohomologous for `(φ, π)`. -/
theorem areDualConjugate_lHomOfCocycle_iff {c₁ c₂ : W → H}
    (hc₁ : IsCrossedCocycle φ π c₁) (hc₂ : IsCrossedCocycle φ π c₂) :
    AreDualConjugate (lHomOfCocycle hc₁) (lHomOfCocycle hc₂) ↔
      AreCrossedCohomologous φ π c₁ c₂ := by
  refine exists_congr fun h ↦ forall_congr' fun w ↦ ?_
  rw [SemidirectProduct.ext_iff]
  simp only [left_lHomOfCocycle, right_lHomOfCocycle, mul_left, mul_right,
    left_inl, right_inl, inv_left, inv_right, inv_one, map_one, MulAut.one_apply,
    one_mul, mul_one, map_inv, and_true]

/-- **Exact equivalence of crossed cohomology and `H`-conjugacy for `L`-homomorphisms**:
for `L`-homomorphisms `ξ₁, ξ₂` over `π`, their extracted cocycles are crossed-cohomologous if
and only if `ξ₁` and `ξ₂` are `H`-conjugate. -/
theorem areCrossedCohomologous_cocycleOfLHom_iff {ξ₁ ξ₂ : W →* H ⋊[φ] Γ}
    (hξ₁ : IsLHom π ξ₁) (hξ₂ : IsLHom π ξ₂) :
    AreCrossedCohomologous φ π (cocycleOfLHom ξ₁) (cocycleOfLHom ξ₂) ↔
      AreDualConjugate ξ₁ ξ₂ := by
  rw [← areDualConjugate_lHomOfCocycle_iff
    hξ₁.isCrossedCocycle_cocycleOfLHom hξ₂.isCrossedCocycle_cocycleOfLHom,
    lHomOfCocycle_cocycleOfLHom hξ₁, lHomOfCocycle_cocycleOfLHom hξ₂]

end DualConjugacy

section LMorphismFunctoriality

variable {H₁ H₂ Γ W : Type*} [Group H₁] [Group H₂] [Group Γ] [Group W]
  {φ₁ : Γ →* MulAut H₁} {φ₂ : Γ →* MulAut H₂} {η : H₁ ⋊[φ₁] Γ →* H₂ ⋊[φ₂] Γ}

/-- **The dual-group homomorphism induced by an `L`-morphism**: any `L`-morphism
`η : H₁ ⋊[φ₁] Γ →* H₂ ⋊[φ₂] Γ` over `rightHom` restricts on `H₁` to a unique group
homomorphism `H₁ →* H₂` satisfying `inl (f h₁) = η (inl h₁)`. -/
def dualGroupHomOfLMorphism (hη : IsLHom (rightHom : H₁ ⋊[φ₁] Γ →* Γ) η) : H₁ →* H₂ where
  toFun h₁ := (η (inl h₁)).left
  map_one' := by simp
  map_mul' a b := by simp [map_mul, hη.right_eq (inl a)]

/-- Pointwise evaluation of `dualGroupHomOfLMorphism hη` as the left factor of `η (inl h₁)`. -/
@[simp, grind =]
theorem dualGroupHomOfLMorphism_apply (hη : IsLHom (rightHom : H₁ ⋊[φ₁] Γ →* Γ) η) (h₁ : H₁) :
    dualGroupHomOfLMorphism hη h₁ = (η (inl h₁)).left := (rfl)

/-- Embedding `dualGroupHomOfLMorphism hη h₁` into `H₂ ⋊[φ₂] Γ` recovers `η (inl h₁)`. -/
@[grind =] theorem inl_dualGroupHomOfLMorphism
    (hη : IsLHom (rightHom : H₁ ⋊[φ₁] Γ →* Γ) η) (h₁ : H₁) :
    inl (dualGroupHomOfLMorphism hη h₁) = η (inl h₁) := by
  ext <;> simp [hη.right_eq (inl h₁)]

/-- Uniqueness characterization of `SemidirectProduct.dualGroupHomOfLMorphism`. -/
theorem eq_dualGroupHomOfLMorphism_of_inl_eq (hη : IsLHom (rightHom : H₁ ⋊[φ₁] Γ →* Γ) η)
    {f : H₁ →* H₂} (hf : ∀ h₁ : H₁, η (inl h₁) = inl (f h₁)) :
    f = dualGroupHomOfLMorphism hη :=
  DFunLike.ext _ _ fun h₁ ↦ inl_injective (G := Γ) (φ := φ₂) <|
    (hf h₁).symm.trans (inl_dualGroupHomOfLMorphism hη h₁).symm

/-- **Existence and uniqueness of the dual-group homomorphism** `f : H₁ →* H₂` induced on
kernels by an `L`-morphism `η : H₁ ⋊[φ₁] Γ →* H₂ ⋊[φ₂] Γ`. -/
theorem existsUnique_dualGroupHomOfLMorphism (hη : IsLHom (rightHom : H₁ ⋊[φ₁] Γ →* Γ) η) :
    ∃! f : H₁ →* H₂, ∀ h₁ : H₁, η (inl h₁) = inl (f h₁) :=
  ⟨dualGroupHomOfLMorphism hη, fun h₁ ↦ (inl_dualGroupHomOfLMorphism hη h₁).symm,
    fun _ hf ↦ eq_dualGroupHomOfLMorphism_of_inl_eq hη hf⟩

/-- **Functoriality of `L`-homomorphisms along `L`-morphisms**: postcomposing an
`L`-homomorphism `ξ : W →* H₁ ⋊[φ₁] Γ` over `π` with an `L`-morphism `η` yields an
`L`-homomorphism `η.comp ξ` over `π`. -/
theorem IsLHom.comp_of_lMorphism (hη : IsLHom (rightHom : H₁ ⋊[φ₁] Γ →* Γ) η)
    {π : W →* Γ} {ξ : W →* H₁ ⋊[φ₁] Γ} (hξ : IsLHom π ξ) : IsLHom π (η.comp ξ) :=
  isLHom_iff.mpr fun w ↦ (hη.right_eq (ξ w)).trans (hξ.right_eq w)

/-- An `L`-morphism `η` transports conjugation by `inl h₁` to conjugation by
`inl (dualGroupHomOfLMorphism hη h₁)`. -/
theorem conj_dualGroupHomOfLMorphism (hη : IsLHom (rightHom : H₁ ⋊[φ₁] Γ →* Γ) η)
    (h₁ : H₁) (x : H₁ ⋊[φ₁] Γ) :
    η (inl h₁ * x * (inl h₁)⁻¹) =
      inl (dualGroupHomOfLMorphism hη h₁) * η x * (inl (dualGroupHomOfLMorphism hη h₁))⁻¹ := by
  rw [map_mul, map_mul, map_inv, inl_dualGroupHomOfLMorphism]

/-- **Functoriality of `H`-conjugacy along `L`-morphisms**: if `ξ₁, ξ₂ : W →* H₁ ⋊[φ₁] Γ` are
`H₁`-conjugate, then `η.comp ξ₁` and `η.comp ξ₂` are `H₂`-conjugate for every `L`-morphism `η`. -/
theorem AreDualConjugate.comp_of_lMorphism (hη : IsLHom (rightHom : H₁ ⋊[φ₁] Γ →* Γ) η)
    {ξ₁ ξ₂ : W →* H₁ ⋊[φ₁] Γ} (h : AreDualConjugate ξ₁ ξ₂) :
    AreDualConjugate (η.comp ξ₁) (η.comp ξ₂) := by
  obtain ⟨h₁, hh₁⟩ := h
  exact ⟨dualGroupHomOfLMorphism hη h₁, fun w ↦ by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hh₁ w, conj_dualGroupHomOfLMorphism]⟩

end LMorphismFunctoriality

/-! ### Nonabelian dihedral L-group witnesses -/

section Witnesses

private instance instNontrivialIntUnits : Nontrivial ℤˣ := ⟨⟨1, -1, by decide⟩⟩

private def intUnitsInvAut : ℤˣ →* MulAut (Multiplicative ℤ) where
  toFun u :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((u : ℤ) * Multiplicative.toAdd x)
      invFun := fun x ↦ Multiplicative.ofAdd (((u⁻¹ : ℤˣ) : ℤ) * Multiplicative.toAdd x)
      left_inv := fun x ↦ by
        simp only [toAdd_ofAdd, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, one_mul, ofAdd_toAdd]
      right_inv := fun x ↦ by
        simp only [toAdd_ofAdd, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
          Units.val_one, one_mul, ofAdd_toAdd]
      map_mul' := fun x y ↦ by simp only [toAdd_mul, mul_add, ofAdd_add] }
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_assoc]

@[simp] private theorem toAdd_intUnitsInvAut_apply (u : ℤˣ) (x : Multiplicative ℤ) :
    Multiplicative.toAdd (intUnitsInvAut u x) = (u : ℤ) * Multiplicative.toAdd x := (rfl)

private theorem noncomm_dihedralLGroup :
    ∃ a b : Multiplicative ℤ ⋊[intUnitsInvAut] ℤˣ, a * b ≠ b * a := by
  refine ⟨inl (Multiplicative.ofAdd 1), inr (-1), fun h ↦ ?_⟩
  have hleft := congrArg (fun z ↦ Multiplicative.toAdd z.left) h
  simp only [mul_left, left_inl, right_inl, left_inr, right_inr, map_one,
    mul_one, one_mul, toAdd_intUnitsInvAut_apply, toAdd_ofAdd,
    Units.val_neg, Units.val_one] at hleft
  omega

private def dihedralCocycle (k : ℤ) (u : ℤˣ) : Multiplicative ℤ :=
  Multiplicative.ofAdd (if u = 1 then 0 else k)

private theorem isCrossedCocycle_dihedralCocycle (k : ℤ) :
    IsCrossedCocycle intUnitsInvAut (MonoidHom.id ℤˣ) (dihedralCocycle k) := by
  intro u v
  apply Multiplicative.toAdd.injective
  simp only [dihedralCocycle, MonoidHom.id_apply, toAdd_mul, toAdd_intUnitsInvAut_apply,
    toAdd_ofAdd]
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> simp

private theorem not_areCrossedCohomologous_dihedralCocycle_one :
    ¬ AreCrossedCohomologous intUnitsInvAut (MonoidHom.id ℤˣ) (fun _ ↦ 1) (dihedralCocycle 1) := by
  rintro ⟨h, hh⟩
  have hm1 := congrArg Multiplicative.toAdd (hh (-1))
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  simp only [dihedralCocycle, hne, ↓reduceIte, MonoidHom.id_apply, toAdd_mul, toAdd_inv,
    toAdd_intUnitsInvAut_apply, toAdd_one, toAdd_ofAdd, Units.val_neg, Units.val_one] at hm1
  omega

private theorem dihedralLHom_ne_of_ne {k₁ k₂ : ℤ} (hne_k : k₁ ≠ k₂) :
    lHomOfCocycle (isCrossedCocycle_dihedralCocycle k₁) ≠
      lHomOfCocycle (isCrossedCocycle_dihedralCocycle k₂) := by
  intro h
  have hm1 := congrArg (fun f : ℤˣ →* Multiplicative ℤ ⋊[intUnitsInvAut] ℤˣ ↦
    Multiplicative.toAdd (f (-1)).left) h
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  simp only [left_lHomOfCocycle, dihedralCocycle, hne, ↓reduceIte, toAdd_ofAdd] at hm1
  exact hne_k hm1

/-- Nontrivial witness for `SemidirectProduct.IsCrossedCocycle` and
`SemidirectProduct.AreCrossedCohomologous` on a nonabelian `[Nontrivial]` `L`-group: exhibits a
crossed `1`-cocycle that is not cohomologous to the trivial cocycle alongside a map that fails
the crossed `1`-cocycle law. -/
theorem exists_nontrivial_isCrossedCocycle_and_not_isCrossedCocycle :
    ∃ (H Γ W : Type) (_ : Group H) (_ : Group Γ) (_ : Group W)
      (_ : Nontrivial H) (_ : Nontrivial Γ) (_ : Nontrivial W)
      (φ : Γ →* MulAut H) (π : W →* Γ) (c c_bad : W → H),
      (∃ a b : H ⋊[φ] Γ, a * b ≠ b * a) ∧ IsCrossedCocycle φ π c ∧
      ¬ AreCrossedCohomologous φ π (fun _ ↦ 1) c ∧ ¬ IsCrossedCocycle φ π c_bad := by
  refine ⟨Multiplicative ℤ, ℤˣ, ℤˣ, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    intUnitsInvAut, MonoidHom.id ℤˣ, dihedralCocycle 1, fun _ ↦ Multiplicative.ofAdd 1,
    noncomm_dihedralLGroup, isCrossedCocycle_dihedralCocycle 1,
    not_areCrossedCohomologous_dihedralCocycle_one, fun hbad ↦ ?_⟩
  have h1 := congrArg Multiplicative.toAdd hbad.map_one
  simp at h1

/-- Nontrivial positive and negative witness for `SemidirectProduct.IsLHom` on a nonabelian
`[Nontrivial]` `L`-group: exhibits an `L`-homomorphism distinct from `inr.comp π` alongside a
group homomorphism that is not an `L`-homomorphism over `π`. -/
theorem exists_nontrivial_isLHom_and_not_isLHom :
    ∃ (H Γ W : Type) (_ : Group H) (_ : Group Γ) (_ : Group W)
      (_ : Nontrivial H) (_ : Nontrivial Γ) (_ : Nontrivial W)
      (φ : Γ →* MulAut H) (π : W →* Γ) (ξ ξ_bad : W →* H ⋊[φ] Γ),
      (∃ a b : H ⋊[φ] Γ, a * b ≠ b * a) ∧
      IsLHom π ξ ∧ ξ ≠ inr.comp π ∧ ¬ IsLHom π ξ_bad := by
  refine ⟨Multiplicative ℤ, ℤˣ, ℤˣ, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    intUnitsInvAut, MonoidHom.id ℤˣ, lHomOfCocycle (isCrossedCocycle_dihedralCocycle 1), 1,
    noncomm_dihedralLGroup, isLHom_lHomOfCocycle _, ?_, ?_⟩
  · have h0 : lHomOfCocycle (isCrossedCocycle_dihedralCocycle 0) = inr.comp (MonoidHom.id ℤˣ) := by
      ext u <;> simp [dihedralCocycle]
    rw [← h0]
    exact dihedralLHom_ne_of_ne (by decide)
  · rw [isLHom_iff]
    intro h
    have hm1 := h (-1)
    simp only [MonoidHom.one_apply, one_right, MonoidHom.id_apply] at hm1
    exact absurd hm1.symm (by decide)

/-- Non-tautology witness for `SemidirectProduct.AreDualConjugate`: over the same projection `π`
into a nonabelian `[Nontrivial]` `L`-group, exhibits `L`-homomorphisms `ξ₀, ξ₁, ξ₂` such that
`ξ₀` and `ξ₁` are not `H`-conjugate while `ξ₀` and `ξ₂` are distinct yet `H`-conjugate. -/
theorem exists_nontrivial_isLHom_not_areDualConjugate :
    ∃ (H Γ W : Type) (_ : Group H) (_ : Group Γ) (_ : Group W)
      (_ : Nontrivial H) (_ : Nontrivial Γ) (_ : Nontrivial W)
      (φ : Γ →* MulAut H) (π : W →* Γ) (ξ₀ ξ₁ ξ₂ : W →* H ⋊[φ] Γ),
      (∃ a b : H ⋊[φ] Γ, a * b ≠ b * a) ∧
      IsLHom π ξ₀ ∧ IsLHom π ξ₁ ∧ IsLHom π ξ₂ ∧
      ¬ AreDualConjugate ξ₀ ξ₁ ∧ ξ₀ ≠ ξ₂ ∧ AreDualConjugate ξ₀ ξ₂ := by
  let hc0 := isCrossedCocycle_dihedralCocycle 0
  let hc1 := isCrossedCocycle_dihedralCocycle 1
  let hc2 := isCrossedCocycle_dihedralCocycle 2
  refine ⟨Multiplicative ℤ, ℤˣ, ℤˣ, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    intUnitsInvAut, MonoidHom.id ℤˣ,
    lHomOfCocycle hc0, lHomOfCocycle hc1, lHomOfCocycle hc2,
    noncomm_dihedralLGroup,
    isLHom_lHomOfCocycle hc0, isLHom_lHomOfCocycle hc1, isLHom_lHomOfCocycle hc2,
    ?_, dihedralLHom_ne_of_ne (by decide), ?_⟩
  · rw [areDualConjugate_lHomOfCocycle_iff hc0 hc1]
    have h0 : dihedralCocycle 0 = fun _ ↦ (1 : Multiplicative ℤ) := by
      ext u; simp [dihedralCocycle]
    rw [h0]
    exact not_areCrossedCohomologous_dihedralCocycle_one
  · rw [areDualConjugate_lHomOfCocycle_iff hc0 hc2]
    refine ⟨Multiplicative.ofAdd 1, fun w ↦ ?_⟩
    apply Multiplicative.toAdd.injective
    rcases Int.units_eq_one_or w with rfl | rfl
    · simp [dihedralCocycle]
    · have hne : (-1 : ℤˣ) ≠ 1 := by decide
      simp [dihedralCocycle, hne]

end Witnesses

end SemidirectProduct

/-! ### Nontrivial root-datum witness for `RootPairing.weylGroupFlip` -/

namespace RootPairing

section Witnesses

/-- Nontrivial root-datum witness for `RootPairing.weylGroupFlip`: on the rank-two split-torus
coordinate root datum `TauCeti.SplitTorus.coordinateRootDatum (Fin 2)` (of type `GL₂`), both
`P.weylGroup` and `P.flip.weylGroup` are nontrivial and `P.weylGroupFlip` sends the non-identity
coordinate reflection to a non-identity dual reflection. -/
theorem exists_nontrivial_weylGroupFlip :
    ∃ (ι M N : Type) (_ : AddCommGroup M) (_ : Module ℤ M)
      (_ : AddCommGroup N) (_ : Module ℤ N)
      (P : RootPairing ι ℤ M N) (w : P.weylGroup),
      Nontrivial P.weylGroup ∧ Nontrivial P.flip.weylGroup ∧
      w ≠ 1 ∧ P.weylGroupFlip w ≠ 1 := by
  let P := TauCeti.SplitTorus.coordinateRootDatum (Fin 2)
  let p₀ : TauCeti.SplitTorus.CoordinateRootIndex (Fin 2) := ⟨(0, 1), by decide⟩
  let s : P.weylGroup := weylGroup.ofIdx P p₀
  have hs : s ≠ 1 := by
    intro h
    have hswap :
        (TauCeti.SplitTorus.coordinatePermMulEquivWeylGroup (σ := Fin 2)).symm s = 1 := by
      rw [h, map_one]
    rw [TauCeti.SplitTorus.coordinatePermMulEquivWeylGroup_symm_ofIdx] at hswap
    have h0 := congrArg (fun e : _root_.Equiv.Perm (Fin 2) ↦ e 0) hswap
    exact absurd h0 (by decide)
  have hfs : P.weylGroupFlip s ≠ 1 := by
    intro h
    exact hs (P.weylGroupFlip.injective (h.trans (map_one P.weylGroupFlip).symm))
  exact ⟨TauCeti.SplitTorus.CoordinateRootIndex (Fin 2), Fin 2 →₀ ℤ, Fin 2 → ℤ,
    inferInstance, inferInstance, inferInstance, inferInstance,
    P, s, ⟨⟨s, 1, hs⟩⟩, ⟨⟨P.weylGroupFlip s, 1, hfs⟩⟩, hs, hfs⟩

end Witnesses

end RootPairing
