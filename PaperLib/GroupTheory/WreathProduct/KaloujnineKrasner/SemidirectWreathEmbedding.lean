module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.GroupExtension.Defs
public import Mathlib.GroupTheory.RegularWreathProduct
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Sylow
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
public import TauCeti.GroupTheory.Perm.WreathProduct.Regular

import Mathlib.Algebra.Group.Support
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

/-!
# Permutational Wreath Products, Kaloujnine–Krasner Embedding, and Sylow $p$-Subgroups

This module develops unrestricted and finitely supported (restricted) permutational wreath products,
imprimitive actions and wreath-product associativity along $X \times Y$, the universal
Kaloujnine–Krasner embedding of any group extension into a wreath product, and Kaloujnine's
explicit Sylow $p$-subgroup embedding of iterated cyclic wreath products into $\mathrm{Perm}(p^k)$.

All constructions and proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`,
and `Quot.sound`) and build on canonical carriers from `Mathlib` and `TauCeti`.

## Main definitions and results

1. **Unrestricted and restricted permutational wreath products**:
   - `WreathProd`: unrestricted permutational wreath product `(X → H) ⋊ G`
     (`TauCeti.PermutationWreathProduct`).
   - `wreathProdInl`, `wreathProdInr`, `wreathProdRightHom`, `wreathProdExtension`,
     `wreathProdMapBase`, `wreathProdCongrIndex`, `regularWreathProdMulEquiv`,
     and `wreathProd_card`.
   - `FinSuppBase`, `restrictedShiftAction`, `RestrictedWreathProd`, `restrictedToWreathProd`,
     `restrictedWreathProdEquiv`, `restrictedWreathProd_card`, and the infinite-index strictness
     witness `not_surjective_restrictedToWreathProd_int_zmod_two`.
2. **Imprimitive action and associativity along `X × Y`**:
   - `imprimitiveMulAction`, `imprimitivePermHom`, and `imprimitivePermHom_injective`.
   - `wreathProdAssoc` equating `WreathProd (WreathProd H G X) K Y` with
     `WreathProd H (WreathProd G K Y) (X × Y)`.
3. **Kaloujnine–Krasner universal embedding theorem**:
   - `kaloujnineKrasnerOfSection` and `kaloujnineKrasner_extension_embedding`.
   - Normal-subgroup specialization `kaloujnineKrasnerSubgroup` and non-split witness for
     `0 → ℤ/2ℤ → ℤ/4ℤ → ℤ/2ℤ → 0`.
4. **Iterated cyclic wreath product and Sylow $p$-subgroups**:
   - `IteratedCpWreath`, `iteratedCpWreathToPerm`, `iteratedCpWreathToPerm_injective`,
     `iteratedCpWreath_card`, `iteratedCpWreathSylow`, `iteratedCpWreath_isSylow`, and the
     `p = 2, k = 2` witness in `Equiv.Perm (Fin 4)`.
-/

public section

namespace GroupTheory.InverseWreathCohom

universe u u' v w w' w''

/-! ### 1. Unrestricted and Restricted Permutational Wreath Products -/

section UnrestrictedWreathProd

/-- The unrestricted permutational wreath product of `H` by `G` acting on `X`, given by
`(X → H) ⋊[mulAutArrow] G`. -/
abbrev WreathProd (H : Type u) [Group H] (G : Type v) [Group G] (X : Type w) [MulAction G X] :=
  TauCeti.PermutationWreathProduct H G X

variable {H : Type u} [Group H] {G : Type v} [Group G] {X : Type w} [MulAction G X]

/-- Multiplication in `WreathProd H G X` on base coordinates. -/
theorem wreathProd_mul_left (a b : WreathProd H G X) (x : X) :
    (a * b).left x = a.left x * b.left (a.right⁻¹ • x) :=
  TauCeti.PermutationWreathProduct.mul_left a b x

/-- Multiplication in `WreathProd H G X` on the top group coordinate. -/
theorem wreathProd_mul_right (a b : WreathProd H G X) :
    (a * b).right = a.right * b.right :=
  SemidirectProduct.mul_right a b

/-- Inversion in `WreathProd H G X` on base coordinates. -/
theorem wreathProd_inv_left (a : WreathProd H G X) (x : X) :
    a⁻¹.left x = (a.left (a.right • x))⁻¹ :=
  TauCeti.PermutationWreathProduct.inv_left a x

/-- Inversion in `WreathProd H G X` on the top group coordinate. -/
theorem wreathProd_inv_right (a : WreathProd H G X) :
    a⁻¹.right = a.right⁻¹ :=
  SemidirectProduct.inv_right a

/-- Cardinality of `WreathProd H G X` over a finite index set `X`. -/
theorem wreathProd_card [Finite X] :
    Nat.card (WreathProd H G X) = Nat.card H ^ Nat.card X * Nat.card G :=
  TauCeti.PermutationWreathProduct.card

variable (H G X) in
/-- Canonical inclusion of the base function group `X → H` into `WreathProd H G X`. -/
def wreathProdInl : (X → H) →* WreathProd H G X :=
  SemidirectProduct.inl

/-- Definitional equality for `wreathProdInl`. -/
theorem wreathProdInl_def :
    (wreathProdInl H G X : (X → H) →* WreathProd H G X) = SemidirectProduct.inl := by
  rfl

@[simp]
theorem wreathProdInl_left (f : X → H) : (wreathProdInl H G X f).left = f := by
  rfl

@[simp]
theorem wreathProdInl_right (f : X → H) : (wreathProdInl H G X f).right = 1 := by
  rfl

/-- `wreathProdInl` is injective. -/
theorem wreathProdInl_injective : Function.Injective (wreathProdInl H G X) :=
  SemidirectProduct.inl_injective

variable (H G X) in
/-- Canonical inclusion of the acting group `G` into `WreathProd H G X`. -/
def wreathProdInr : G →* WreathProd H G X :=
  SemidirectProduct.inr

/-- Definitional equality for `wreathProdInr`. -/
theorem wreathProdInr_def :
    (wreathProdInr H G X : G →* WreathProd H G X) = SemidirectProduct.inr := by
  rfl

@[simp]
theorem wreathProdInr_left (g : G) : (wreathProdInr H G X g).left = 1 := by
  rfl

@[simp]
theorem wreathProdInr_right (g : G) : (wreathProdInr H G X g).right = g := by
  rfl

/-- `wreathProdInr` is injective. -/
theorem wreathProdInr_injective : Function.Injective (wreathProdInr H G X) :=
  SemidirectProduct.inr_injective

variable (H G X) in
/-- Canonical quotient projection from `WreathProd H G X` onto `G`. -/
def wreathProdRightHom : WreathProd H G X →* G :=
  SemidirectProduct.rightHom

/-- Definitional equality for `wreathProdRightHom`. -/
theorem wreathProdRightHom_def :
    (wreathProdRightHom H G X : WreathProd H G X →* G) = SemidirectProduct.rightHom := by
  rfl

@[simp]
theorem wreathProdRightHom_apply (w : WreathProd H G X) :
    wreathProdRightHom H G X w = w.right := by
  rfl

@[simp]
theorem wreathProdRightHom_comp_inl :
    (wreathProdRightHom H G X).comp (wreathProdInl H G X) = 1 :=
  SemidirectProduct.rightHom_comp_inl

@[simp]
theorem wreathProdRightHom_comp_inr :
    (wreathProdRightHom H G X).comp (wreathProdInr H G X) = MonoidHom.id G :=
  SemidirectProduct.rightHom_comp_inr

/-- `wreathProdRightHom` is surjective. -/
theorem wreathProdRightHom_surjective : Function.Surjective (wreathProdRightHom H G X) :=
  SemidirectProduct.rightHom_surjective

/-- The range of `wreathProdInl` equals the kernel of `wreathProdRightHom`. -/
theorem range_wreathProdInl_eq_ker_wreathProdRightHom :
    (wreathProdInl H G X).range = (wreathProdRightHom H G X).ker :=
  SemidirectProduct.range_inl_eq_ker_rightHom

variable (H G X) in
/-- The canonical split short exact sequence `1 → (X → H) → WreathProd H G X → G → 1`. -/
def wreathProdExtension : GroupExtension (X → H) (WreathProd H G X) G where
  inl := wreathProdInl H G X
  rightHom := wreathProdRightHom H G X
  inl_injective := wreathProdInl_injective
  range_inl_eq_ker_rightHom := range_wreathProdInl_eq_ker_wreathProdRightHom
  rightHom_surjective := wreathProdRightHom_surjective

@[simp]
theorem wreathProdExtension_inl :
    (wreathProdExtension H G X).inl = wreathProdInl H G X := by
  rfl

@[simp]
theorem wreathProdExtension_rightHom :
    (wreathProdExtension H G X).rightHom = wreathProdRightHom H G X := by
  rfl

variable (H G X) in
/-- Canonical splitting of `wreathProdExtension H G X` given by `wreathProdInr`. -/
def wreathProdExtensionSplitting : (wreathProdExtension H G X).Splitting where
  __ := wreathProdInr H G X
  rightInverse_rightHom _ := rfl

section Functoriality

/-- Functoriality of `WreathProd` in the base group along `f : H →* H'`. -/
def wreathProdMapBase {H' : Type u'} [Group H'] (f : H →* H') :
    WreathProd H G X →* WreathProd H' G X :=
  SemidirectProduct.map (MonoidHom.piMap fun _ ↦ f) (MonoidHom.id G) fun _ ↦ by
    ext b x
    rfl

@[simp]
theorem wreathProdMapBase_left {H' : Type u'} [Group H'] (f : H →* H')
    (w : WreathProd H G X) (x : X) :
    (wreathProdMapBase f w).left x = f (w.left x) := by
  rfl

@[simp]
theorem wreathProdMapBase_right {H' : Type u'} [Group H'] (f : H →* H')
    (w : WreathProd H G X) :
    (wreathProdMapBase f w).right = w.right := by
  rfl

@[simp]
theorem wreathProdRightHom_comp_wreathProdMapBase {H' : Type u'} [Group H'] (f : H →* H') :
    (wreathProdRightHom H' G X).comp (wreathProdMapBase f) = wreathProdRightHom H G X := by
  rfl

@[simp]
theorem wreathProdMapBase_id :
    wreathProdMapBase (G := G) (X := X) (MonoidHom.id H) = MonoidHom.id (WreathProd H G X) := by
  ext w <;> simp

@[simp]
theorem wreathProdMapBase_comp {H' : Type u'} [Group H'] {H'' : Type*} [Group H'']
    (g : H' →* H'') (f : H →* H') :
    wreathProdMapBase (G := G) (X := X) (g.comp f) =
      (wreathProdMapBase g).comp (wreathProdMapBase f) := by
  ext w <;> simp

/-- `wreathProdMapBase f` is injective whenever `f` is injective. -/
theorem wreathProdMapBase_injective {H' : Type u'} [Group H'] {f : H →* H'}
    (hf : Function.Injective f) :
    Function.Injective (wreathProdMapBase (G := G) (X := X) f) := by
  intro w₁ w₂ h
  refine SemidirectProduct.ext (funext fun x ↦ hf ?_) ?_
  · simpa only [wreathProdMapBase_left] using congrArg (fun u : WreathProd H' G X ↦ u.left x) h
  · simpa only [wreathProdMapBase_right] using congrArg SemidirectProduct.right h

end Functoriality

section IndexTransport

/-- Index transport isomorphism `WreathProd H G X ≃* WreathProd H G Y` induced by a
`G`-equivariant bijection `e : X ≃ Y`. -/
def wreathProdCongrIndex {Y : Type w'} [MulAction G Y]
    (e : X ≃ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    WreathProd H G X ≃* WreathProd H G Y :=
  SemidirectProduct.congr (MulEquiv.arrowCongr e (MulEquiv.refl H)) (MulEquiv.refl G)
    fun g ↦ by
      ext f y
      have hy : e (g⁻¹ • e.symm y) = g⁻¹ • y := by
        rw [he, e.apply_symm_apply]
      have hxy : g⁻¹ • e.symm y = e.symm (g⁻¹ • y) :=
        e.injective (hy.trans (e.apply_symm_apply _).symm)
      change f (g⁻¹ • e.symm y) = f (e.symm (g⁻¹ • y))
      rw [hxy]

@[simp]
theorem wreathProdCongrIndex_left {Y : Type w'} [MulAction G Y]
    (e : X ≃ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x)
    (w : WreathProd H G X) (y : Y) :
    (wreathProdCongrIndex (H := H) e he w).left y = w.left (e.symm y) := by
  rfl

@[simp]
theorem wreathProdCongrIndex_right {Y : Type w'} [MulAction G Y]
    (e : X ≃ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x)
    (w : WreathProd H G X) :
    (wreathProdCongrIndex (H := H) e he w).right = w.right := by
  rfl

@[simp]
theorem wreathProdCongrIndex_symm_left {Y : Type w'} [MulAction G Y]
    (e : X ≃ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x)
    (w : WreathProd H G Y) (x : X) :
    ((wreathProdCongrIndex (H := H) e he).symm w).left x = w.left (e x) := by
  rfl

@[simp]
theorem wreathProdCongrIndex_symm_right {Y : Type w'} [MulAction G Y]
    (e : X ≃ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x)
    (w : WreathProd H G Y) :
    ((wreathProdCongrIndex (H := H) e he).symm w).right = w.right := by
  rfl

@[simp]
theorem wreathProdCongrIndex_refl :
    wreathProdCongrIndex (H := H) (G := G) (Equiv.refl X) (fun _ _ ↦ rfl) =
      MulEquiv.refl (WreathProd H G X) := by
  ext w
  · exact wreathProdCongrIndex_left (H := H) (Equiv.refl X) (fun _ _ ↦ rfl) w _
  · exact wreathProdCongrIndex_right (H := H) (Equiv.refl X) (fun _ _ ↦ rfl) w

theorem wreathProdCongrIndex_trans {Y : Type w'} {Z : Type w''}
    [MulAction G Y] [MulAction G Z]
    (e₁ : X ≃ Y) (he₁ : ∀ (g : G) (x : X), e₁ (g • x) = g • e₁ x)
    (e₂ : Y ≃ Z) (he₂ : ∀ (g : G) (y : Y), e₂ (g • y) = g • e₂ y) :
    (wreathProdCongrIndex (H := H) e₁ he₁).trans (wreathProdCongrIndex (H := H) e₂ he₂) =
      wreathProdCongrIndex (H := H) (e₁.trans e₂)
        (fun g x ↦ by simp [he₁, he₂]) := by
  ext w <;> simp

end IndexTransport

section RegularEquiv

variable (H G) in
/-- Isomorphism between the permutational wreath product `WreathProd H G G` (for left
translation) and Mathlib's `RegularWreathProduct` `H ≀ᵣ G`. -/
def regularWreathProdMulEquiv : WreathProd H G G ≃* (H ≀ᵣ G) :=
  TauCeti.permutationWreathProductEquivRegular H G

@[simp]
theorem regularWreathProdMulEquiv_left (w : WreathProd H G G) :
    (regularWreathProdMulEquiv H G w).left = w.left := by
  rw [regularWreathProdMulEquiv, TauCeti.permutationWreathProductEquivRegular_apply]

@[simp]
theorem regularWreathProdMulEquiv_right (w : WreathProd H G G) :
    (regularWreathProdMulEquiv H G w).right = w.right := by
  rw [regularWreathProdMulEquiv, TauCeti.permutationWreathProductEquivRegular_apply]

@[simp]
theorem regularWreathProdMulEquiv_symm_left (w : H ≀ᵣ G) :
    ((regularWreathProdMulEquiv H G).symm w).left = w.left := by
  rw [regularWreathProdMulEquiv, TauCeti.permutationWreathProductEquivRegular_symm_apply]

@[simp]
theorem regularWreathProdMulEquiv_symm_right (w : H ≀ᵣ G) :
    ((regularWreathProdMulEquiv H G).symm w).right = w.right := by
  rw [regularWreathProdMulEquiv, TauCeti.permutationWreathProductEquivRegular_symm_apply]

end RegularEquiv

end UnrestrictedWreathProd

section RestrictedWreathProd

/-- The subgroup of finitely supported functions `X → H`, i.e. functions whose multiplicative
support `{ x : X | f x ≠ 1 }` is finite. -/
def FinSuppBase (H : Type u) [Group H] (X : Type w) : Subgroup (X → H) where
  carrier := { f : X → H | (Function.mulSupport f).Finite }
  one_mem' := by simp
  mul_mem' {f₁ f₂} hf₁ hf₂ := (hf₁.union hf₂).subset (Function.mulSupport_mul f₁ f₂)
  inv_mem' {f} hf := by simpa using hf

/-- Carrier equation for `FinSuppBase H X`. -/
theorem finSuppBase_def (H : Type u) [Group H] (X : Type w) :
    (FinSuppBase H X : Set (X → H)) = { f : X → H | (Function.mulSupport f).Finite } := by
  rfl

@[simp]
theorem mem_finSuppBase_iff {H : Type u} [Group H] {X : Type w} {f : X → H} :
    f ∈ FinSuppBase H X ↔ (Function.mulSupport f).Finite :=
  Iff.rfl

private lemma mulSupport_inv_smul_eq {H : Type u} [Group H] {G : Type v} [Group G]
    {X : Type w} [MulAction G X] (g : G) (f : X → H) :
    Function.mulSupport (fun x : X ↦ f (g⁻¹ • x)) = (g • ·) '' Function.mulSupport f := by
  ext x
  simp only [Function.mem_mulSupport, Set.mem_image]
  refine ⟨fun hx ↦ ⟨g⁻¹ • x, hx, smul_inv_smul g x⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  simpa [inv_smul_smul] using hy

/-- The left shift automorphism action of `G` on `FinSuppBase H X`, sending `g` to the
automorphism `f ↦ (x ↦ f (g⁻¹ • x))`. -/
def restrictedShiftAction {H : Type u} [Group H] {G : Type v} [Group G]
    {X : Type w} [MulAction G X] :
    G →* MulAut (FinSuppBase H X) where
  toFun g :=
    { toFun f := ⟨fun x ↦ (f : X → H) (g⁻¹ • x), by
        rw [mem_finSuppBase_iff, mulSupport_inv_smul_eq]
        exact f.2.image _⟩
      invFun f := ⟨fun x ↦ (f : X → H) (g • x), by
        have h := mulSupport_inv_smul_eq g⁻¹ (f : X → H)
        rw [inv_inv] at h
        rw [mem_finSuppBase_iff, h]
        exact f.2.image _⟩
      left_inv f := Subtype.ext (funext fun x ↦ by simp [inv_smul_smul])
      right_inv f := Subtype.ext (funext fun x ↦ by simp [smul_inv_smul])
      map_mul' _ _ := Subtype.ext rfl }
  map_one' := by
    ext f x
    simp
  map_mul' g₁ g₂ := by
    ext f x
    simp [mul_inv_rev, mul_smul]

@[simp]
theorem restrictedShiftAction_apply {H : Type u} [Group H] {G : Type v} [Group G]
    {X : Type w} [MulAction G X] (g : G) (f : FinSuppBase H X) (x : X) :
    ((restrictedShiftAction g f : FinSuppBase H X) : X → H) x = (f : X → H) (g⁻¹ • x) := by
  rfl

@[simp]
theorem restrictedShiftAction_symm_apply {H : Type u} [Group H] {G : Type v} [Group G]
    {X : Type w} [MulAction G X] (g : G) (f : FinSuppBase H X) (x : X) :
    (((restrictedShiftAction g).symm f : FinSuppBase H X) : X → H) x = (f : X → H) (g • x) := by
  rfl

/-- The finitely supported (restricted) permutational wreath product
`FinSuppBase H X ⋊[restrictedShiftAction] G`. -/
abbrev RestrictedWreathProd (H : Type u) [Group H] (G : Type v) [Group G]
    (X : Type w) [MulAction G X] :=
  SemidirectProduct (FinSuppBase H X) G restrictedShiftAction

section RestrictedAPI

variable {H : Type u} [Group H] {G : Type v} [Group G] {X : Type w} [MulAction G X]

/-- Canonical injective inclusion of the restricted wreath product into the unrestricted
permutational wreath product. -/
def restrictedToWreathProd : RestrictedWreathProd H G X →* WreathProd H G X :=
  SemidirectProduct.map (FinSuppBase H X).subtype (MonoidHom.id G) fun _ ↦ by
    ext f x
    rfl

@[simp]
theorem restrictedToWreathProd_left (w : RestrictedWreathProd H G X) :
    (restrictedToWreathProd w).left = (w.left : X → H) := by
  rfl

@[simp]
theorem restrictedToWreathProd_right (w : RestrictedWreathProd H G X) :
    (restrictedToWreathProd w).right = w.right := by
  rfl

/-- `restrictedToWreathProd` is injective. -/
theorem restrictedToWreathProd_injective :
    Function.Injective (restrictedToWreathProd (H := H) (G := G) (X := X)) := by
  intro w₁ w₂ h
  refine SemidirectProduct.ext (Subtype.ext ?_) ?_
  · simpa only [restrictedToWreathProd_left] using congrArg SemidirectProduct.left h
  · simpa only [restrictedToWreathProd_right] using congrArg SemidirectProduct.right h

private def finSuppBaseEquivFun [Finite X] :
    FinSuppBase H X ≃* (X → H) where
  toFun f := f.1
  invFun f := ⟨f, Set.toFinite _⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Over a finite index set `X`, the restricted and unrestricted permutational wreath products are
canonically isomorphic. -/
def restrictedWreathProdEquiv [Finite X] :
    RestrictedWreathProd H G X ≃* WreathProd H G X :=
  SemidirectProduct.congr (finSuppBaseEquivFun (H := H) (X := X)) (MulEquiv.refl G) fun _ ↦ by
    ext f x
    rfl

@[simp]
theorem restrictedWreathProdEquiv_left [Finite X] (w : RestrictedWreathProd H G X) :
    (restrictedWreathProdEquiv w).left = (w.left : X → H) := by
  rfl

@[simp]
theorem restrictedWreathProdEquiv_right [Finite X] (w : RestrictedWreathProd H G X) :
    (restrictedWreathProdEquiv w).right = w.right := by
  rfl

@[simp]
theorem restrictedWreathProdEquiv_symm_left_coe [Finite X] (w : WreathProd H G X) :
    ((restrictedWreathProdEquiv.symm w).left : X → H) = w.left := by
  rfl

@[simp]
theorem restrictedWreathProdEquiv_symm_right [Finite X] (w : WreathProd H G X) :
    (restrictedWreathProdEquiv.symm w).right = w.right := by
  rfl

/-- Over a finite index set `X`, `Nat.card (RestrictedWreathProd H G X)` equals
`Nat.card H ^ Nat.card X * Nat.card G`. -/
theorem restrictedWreathProd_card [Finite X] :
    Nat.card (RestrictedWreathProd H G X) = Nat.card H ^ Nat.card X * Nat.card G := by
  rw [Nat.card_congr (restrictedWreathProdEquiv (H := H) (G := G) (X := X)).toEquiv,
    wreathProd_card]

/-- Over any infinite index type `X` with nontrivial base group `H`, `restrictedToWreathProd` is
strictly non-surjective. -/
theorem not_surjective_restrictedToWreathProd_of_infinite
    [Nontrivial H] [Infinite X] :
    ¬ Function.Surjective (restrictedToWreathProd (H := H) (G := G) (X := X)) := by
  intro hsurj
  obtain ⟨h₀, hh₀⟩ := exists_ne (1 : H)
  obtain ⟨w, hw⟩ := hsurj (wreathProdInl H G X fun _ ↦ h₀)
  have hfun : (w.left : X → H) = fun _ ↦ h₀ := congrArg SemidirectProduct.left hw
  have hsupp : Function.mulSupport (w.left : X → H) = Set.univ := by
    ext x
    simp [hfun, hh₀]
  have hfin : (Set.univ : Set X).Finite := hsupp ▸ w.left.2
  exact Set.infinite_univ hfin

/-- Strictness witness on the infinite index set `X = ℤ` with base `H = Multiplicative (ZMod 2)`
and regular `G = Multiplicative ℤ` acting by translation: the constant nontrivial function lies in
`WreathProd` outside the image of `RestrictedWreathProd`. -/
theorem not_surjective_restrictedToWreathProd_int_zmod_two :
    ¬ Function.Surjective
      (restrictedToWreathProd (H := Multiplicative (ZMod 2)) (G := Multiplicative ℤ) (X := ℤ)) :=
  not_surjective_restrictedToWreathProd_of_infinite

end RestrictedAPI

end RestrictedWreathProd

/-! ### 2. Imprimitive Action and Associativity along `X × Y` -/

section ImprimitiveAndAssoc

section Imprimitive

variable (G : Type v) [Group G] (K : Type u') [Group K]
  (X : Type w) [MulAction G X] (Y : Type w') [MulAction K Y]

/-- The imprimitive left action of `WreathProd G K Y` on `X × Y`, defined explicitly as a
`MulAction` (avoiding global instances on `SemidirectProduct`) by
`w • (x, y) = (w.left (w.right • y) • x, w.right • y)`. -/
@[instance_reducible] def imprimitiveMulAction : MulAction (WreathProd G K Y) (X × Y) where
  smul w p := (w.left (w.right • p.2) • p.1, w.right • p.2)
  one_smul p := by
    change ((1 : WreathProd G K Y).left ((1 : K) • p.2) • p.1, (1 : K) • p.2) = p
    simp
  mul_smul u v p := by
    change ((u * v).left ((u * v).right • p.2) • p.1, (u * v).right • p.2) =
      (u.left (u.right • (v.right • p.2)) • (v.left (v.right • p.2) • p.1),
        u.right • (v.right • p.2))
    ext
    · simp [mul_smul]
    · simp [mul_smul]

/-- Evaluation formula for `imprimitiveMulAction`. -/
theorem imprimitiveMulAction_smul (w : WreathProd G K Y) (p : X × Y) :
    let _ := imprimitiveMulAction G K X Y
    w • p = (w.left (w.right • p.2) • p.1, w.right • p.2) := by
  rfl

/-- The imprimitive permutation representation `WreathProd G K Y →* Equiv.Perm (X × Y)`. -/
def imprimitivePermHom : WreathProd G K Y →* Equiv.Perm (X × Y) :=
  @MulAction.toPermHom (WreathProd G K Y) (X × Y) _ (imprimitiveMulAction G K X Y)

@[simp]
theorem imprimitivePermHom_apply (w : WreathProd G K Y) (p : X × Y) :
    imprimitivePermHom G K X Y w p = (w.left (w.right • p.2) • p.1, w.right • p.2) := by
  rfl

/-- Faithfulness of `imprimitiveMulAction` when `X` is nonempty and both component actions are
faithful. -/
theorem imprimitiveMulAction_faithful [Nonempty X] [FaithfulSMul G X] [FaithfulSMul K Y] :
    @FaithfulSMul (WreathProd G K Y) (X × Y) (imprimitiveMulAction G K X Y).toSMul := by
  let _ := imprimitiveMulAction G K X Y
  refine ⟨fun {u v} h ↦ ?_⟩
  have hright : u.right = v.right := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    refine eq_of_smul_eq_smul (α := Y) fun y ↦ ?_
    exact congrArg Prod.snd (h (x₀, y))
  refine SemidirectProduct.ext (funext fun y ↦ ?_) hright
  refine eq_of_smul_eq_smul (α := X) fun x ↦ ?_
  have heq := congrArg Prod.fst (h (x, u.right⁻¹ • y))
  change u.left (u.right • (u.right⁻¹ • y)) • x =
    v.left (v.right • (u.right⁻¹ • y)) • x at heq
  simpa only [smul_inv_smul, hright] using heq

/-- **Imprimitive Faithfulness Theorem**: `imprimitivePermHom G K X Y` is injective whenever `X`
is nonempty and the actions of `G` on `X` and `K` on `Y` are faithful. -/
theorem imprimitivePermHom_injective [Nonempty X] [FaithfulSMul G X] [FaithfulSMul K Y] :
    Function.Injective (imprimitivePermHom G K X Y) := by
  intro u v h
  have hfa := imprimitiveMulAction_faithful G K X Y
  exact @FaithfulSMul.eq_of_smul_eq_smul _ _ _ hfa u v fun p ↦ Equiv.congr_fun h p

/-- Sharpness witness for `imprimitivePermHom_injective`: if `X = Empty`, `imprimitivePermHom` is
not injective for nontrivial `G` (here `G = Multiplicative (ZMod 2)`, `K = PUnit`, `Y = PUnit`). -/
theorem imprimitivePermHom_not_injective_of_empty :
    ∃ (inst : MulAction (Multiplicative (ZMod 2)) Empty),
      let _ := inst
      ¬ Function.Injective
        (imprimitivePermHom (Multiplicative (ZMod 2)) PUnit.{1} Empty PUnit.{1}) := by
  let inst : MulAction (Multiplicative (ZMod 2)) Empty :=
    { smul := fun _ x ↦ x.elim
      one_smul := fun x ↦ x.elim
      mul_smul := fun _ _ x ↦ x.elim }
  refine ⟨inst, fun hinj ↦ ?_⟩
  let _ := inst
  let w : WreathProd (Multiplicative (ZMod 2)) PUnit.{1} PUnit.{1} :=
    wreathProdInl (Multiplicative (ZMod 2)) PUnit.{1} PUnit.{1} fun _ ↦ Multiplicative.ofAdd 1
  have hw : imprimitivePermHom (Multiplicative (ZMod 2)) PUnit.{1} Empty PUnit.{1} w =
      imprimitivePermHom (Multiplicative (ZMod 2)) PUnit.{1} Empty PUnit.{1} 1 := by
    ext p
    exact p.1.elim
  have heq := hinj hw
  have h1 := congrArg (fun u : WreathProd (Multiplicative (ZMod 2)) PUnit.{1} PUnit.{1} ↦
    Multiplicative.toAdd (u.left PUnit.unit)) heq
  revert h1
  decide

end Imprimitive

section Associativity

variable (H : Type u) [Group H] (G : Type v) [Group G] (K : Type u') [Group K]
  (X : Type w) [MulAction G X] (Y : Type w') [MulAction K Y]

/-- **Associativity of Permutational Wreath Products along `X × Y`**:
`WreathProd (WreathProd H G X) K Y ≃* WreathProd H (WreathProd G K Y) (X × Y)`, where
`WreathProd G K Y` acts on `X × Y` via `imprimitiveMulAction G K X Y`. -/
def wreathProdAssoc :
    let _ := imprimitiveMulAction G K X Y
    WreathProd (WreathProd H G X) K Y ≃* WreathProd H (WreathProd G K Y) (X × Y) :=
  let _ := imprimitiveMulAction G K X Y
  { toFun w := ⟨fun p ↦ (w.left p.2).left p.1, ⟨fun y ↦ (w.left y).right, w.right⟩⟩
    invFun z := ⟨fun y ↦ ⟨fun x ↦ z.left (x, y), z.right.left y⟩, z.right.right⟩
    left_inv w := by
      apply SemidirectProduct.ext
      · funext y
        exact SemidirectProduct.ext rfl rfl
      · rfl
    right_inv z := by
      apply SemidirectProduct.ext
      · funext p
        rfl
      · exact SemidirectProduct.ext rfl rfl
    map_mul' u v := by
      apply SemidirectProduct.ext
      · funext p
        rcases p with ⟨x, y⟩
        have hsmul : (⟨fun y' ↦ (u.left y').right, u.right⟩ : WreathProd G K Y)⁻¹ • (x, y) =
            ((u.left y).right⁻¹ • x, u.right⁻¹ • y) := by
          change ((⟨fun y' ↦ (u.left y').right, u.right⟩ : WreathProd G K Y)⁻¹.left
              (u.right⁻¹ • y) • x,
            u.right⁻¹ • y) = ((u.left y).right⁻¹ • x, u.right⁻¹ • y)
          simp
        change ((u * v).left y).left x =
          (u.left y).left x *
            (v.left ((⟨fun y' ↦ (u.left y').right, u.right⟩ : WreathProd G K Y)⁻¹ • (x,
              y)).2).left
              ((⟨fun y' ↦ (u.left y').right, u.right⟩ : WreathProd G K Y)⁻¹ • (x, y)).1
        rw [hsmul, wreathProd_mul_left, wreathProd_mul_left]
      · apply SemidirectProduct.ext
        · funext y
          change ((u * v).left y).right =
            (u.left y).right * (v.left (u.right⁻¹ • y)).right
          rw [wreathProd_mul_left, wreathProd_mul_right]
        · rfl }

@[simp]
theorem wreathProdAssoc_left (w : WreathProd (WreathProd H G X) K Y) (p : X × Y) :
    (wreathProdAssoc H G K X Y w).left p = (w.left p.2).left p.1 := by
  rfl

@[simp]
theorem wreathProdAssoc_right_left (w : WreathProd (WreathProd H G X) K Y) (y : Y) :
    (wreathProdAssoc H G K X Y w).right.left y = (w.left y).right := by
  rfl

@[simp]
theorem wreathProdAssoc_right_right (w : WreathProd (WreathProd H G X) K Y) :
    (wreathProdAssoc H G K X Y w).right.right = w.right := by
  rfl

@[simp]
theorem wreathProdAssoc_symm_left_left
    (z : let _ := imprimitiveMulAction G K X Y; WreathProd H (WreathProd G K Y) (X × Y))
    (y : Y) (x : X) :
    (((wreathProdAssoc H G K X Y).symm z).left y).left x = z.left (x, y) := by
  rfl

@[simp]
theorem wreathProdAssoc_symm_left_right
    (z : let _ := imprimitiveMulAction G K X Y; WreathProd H (WreathProd G K Y) (X × Y))
    (y : Y) :
    (((wreathProdAssoc H G K X Y).symm z).left y).right = z.right.left y := by
  rfl

@[simp]
theorem wreathProdAssoc_symm_right
    (z : let _ := imprimitiveMulAction G K X Y; WreathProd H (WreathProd G K Y) (X × Y)) :
    ((wreathProdAssoc H G K X Y).symm z).right = z.right.right := by
  rfl

/-- Compatibility of `wreathProdAssoc` with `wreathProdRightHom`: projecting out the outer
`WreathProd G K Y` agrees with mapping the base by `wreathProdRightHom`. -/
theorem wreathProdRightHom_comp_wreathProdAssoc :
    let _ := imprimitiveMulAction G K X Y
    (wreathProdRightHom H (WreathProd G K Y) (X × Y)).comp
        (wreathProdAssoc H G K X Y).toMonoidHom =
      wreathProdMapBase (wreathProdRightHom H G X) := by
  let _ := imprimitiveMulAction G K X Y
  ext w <;> rfl

/-- Projecting `wreathProdAssoc` all the way to `K` recovers `wreathProdRightHom`. -/
theorem wreathProdRightHom_wreathProdRightHom_comp_wreathProdAssoc :
    let _ := imprimitiveMulAction G K X Y
    (wreathProdRightHom G K Y).comp
        ((wreathProdRightHom H (WreathProd G K Y) (X × Y)).comp
          (wreathProdAssoc H G K X Y).toMonoidHom) =
      wreathProdRightHom (WreathProd H G X) K Y := by
  rfl

end Associativity

end ImprimitiveAndAssoc

/-! ### 3. Kaloujnine–Krasner Universal Embedding Theorem -/

section KaloujnineKrasner

section GeneralExtension

variable {N : Type u} {E : Type v} {Q : Type w} [Group N] [Group E] [Group Q]

private lemma section_cocycle_mem_range (S : GroupExtension N E Q) (σ : S.Section)
    (e : E) (q : Q) :
    (σ q)⁻¹ * e * σ ((S.rightHom e)⁻¹ * q) ∈ Set.range S.inl := by
  change (σ q)⁻¹ * e * σ ((S.rightHom e)⁻¹ * q) ∈ S.inl.range
  rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_mul, map_inv,
    σ.rightHom_section, σ.rightHom_section]
  group

/-- The explicit **Kaloujnine–Krasner homomorphism** `E →* WreathProd N Q Q` induced by a
section `σ : S.Section` of a group extension `S : GroupExtension N E Q`. -/
noncomputable def kaloujnineKrasnerOfSection (S : GroupExtension N E Q) (σ : S.Section) :
    E →* WreathProd N Q Q where
  toFun e :=
    ⟨fun q ↦ Function.invFun S.inl ((σ q)⁻¹ * e * σ ((S.rightHom e)⁻¹ * q)), S.rightHom e⟩
  map_one' := by
    apply SemidirectProduct.ext
    · funext q
      apply S.inl_injective
      have h1 := Function.invFun_eq (section_cocycle_mem_range S σ 1 q)
      dsimp only
      rw [map_one]
      simpa using h1
    · simp
  map_mul' e₁ e₂ := by
    apply SemidirectProduct.ext
    · funext q
      apply S.inl_injective
      have h12 := Function.invFun_eq (section_cocycle_mem_range S σ (e₁ * e₂) q)
      have h1 := Function.invFun_eq (section_cocycle_mem_range S σ e₁ q)
      have h2 := Function.invFun_eq (section_cocycle_mem_range S σ e₂ ((S.rightHom e₁)⁻¹ * q))
      rw [wreathProd_mul_left, S.inl.map_mul]
      simp only [smul_eq_mul]
      rw [h12, h1, h2]
      simp only [map_mul, mul_inv_rev, mul_assoc]
      rw [← mul_assoc (σ ((S.rightHom e₁)⁻¹ * q)), mul_inv_cancel, one_mul]
    · simp

/-- Evaluating `S.inl` on the base coordinate of `kaloujnineKrasnerOfSection S σ e` at `q` recovers
the section cocycle `(σ q)⁻¹ * e * σ ((S.rightHom e)⁻¹ * q)`. -/
@[simp]
theorem inl_kaloujnineKrasnerOfSection_left (S : GroupExtension N E Q) (σ : S.Section)
    (e : E) (q : Q) :
    S.inl ((kaloujnineKrasnerOfSection S σ e).left q) =
      (σ q)⁻¹ * e * σ ((S.rightHom e)⁻¹ * q) :=
  Function.invFun_eq (section_cocycle_mem_range S σ e q)

@[simp]
theorem kaloujnineKrasnerOfSection_right (S : GroupExtension N E Q) (σ : S.Section)
    (e : E) :
    (kaloujnineKrasnerOfSection S σ e).right = S.rightHom e := by
  rfl

@[simp]
theorem rightHom_comp_kaloujnineKrasnerOfSection (S : GroupExtension N E Q) (σ : S.Section) :
    SemidirectProduct.rightHom.comp (kaloujnineKrasnerOfSection S σ) = S.rightHom := by
  ext e
  rfl

theorem kaloujnineKrasnerOfSection_inl_right (S : GroupExtension N E Q) (σ : S.Section)
    (n : N) :
    (kaloujnineKrasnerOfSection S σ (S.inl n)).right = 1 :=
  S.rightHom_inl n

/-- `kaloujnineKrasnerOfSection S σ` is always injective. -/
theorem kaloujnineKrasnerOfSection_injective (S : GroupExtension N E Q) (σ : S.Section) :
    Function.Injective (kaloujnineKrasnerOfSection S σ) := by
  intro e₁ e₂ h
  have hright : S.rightHom e₁ = S.rightHom e₂ :=
    congrArg SemidirectProduct.right h
  have hleft :
      S.inl ((kaloujnineKrasnerOfSection S σ e₁).left 1) =
        S.inl ((kaloujnineKrasnerOfSection S σ e₂).left 1) :=
    congrArg (fun w : WreathProd N Q Q ↦ S.inl (w.left 1)) h
  rw [inl_kaloujnineKrasnerOfSection_left, inl_kaloujnineKrasnerOfSection_left, hright] at hleft
  exact mul_left_cancel (mul_right_cancel hleft)

/-- **Kaloujnine–Krasner Universal Embedding Theorem**: every group extension
`S : GroupExtension N E Q` admits an injective homomorphism `φ : E →* WreathProd N Q Q`
intertwining `SemidirectProduct.rightHom` with `S.rightHom` (and mapping `S.inl n` into the
base subgroup). -/
theorem kaloujnineKrasner_extension_embedding (S : GroupExtension N E Q) :
    ∃ φ : E →* WreathProd N Q Q,
      Function.Injective φ ∧
        SemidirectProduct.rightHom.comp φ = S.rightHom ∧
        ∀ n : N, (φ (S.inl n)).right = 1 :=
  ⟨kaloujnineKrasnerOfSection S S.surjInvRightHom,
    kaloujnineKrasnerOfSection_injective S S.surjInvRightHom,
    rightHom_comp_kaloujnineKrasnerOfSection S S.surjInvRightHom,
    fun n ↦ kaloujnineKrasnerOfSection_inl_right S S.surjInvRightHom n⟩

end GeneralExtension

section NormalSubgroup

variable {E : Type v} [Group E]

/-- The canonical group extension `1 → N → E → E ⧸ N → 1` associated to a normal subgroup
`N ≤ E`. -/
def normalSubgroupExtension (N : Subgroup E) [N.Normal] : GroupExtension N E (E ⧸ N) where
  inl := N.subtype
  rightHom := QuotientGroup.mk' N
  inl_injective := N.subtype_injective
  range_inl_eq_ker_rightHom := by rw [Subgroup.range_subtype, QuotientGroup.ker_mk']
  rightHom_surjective := QuotientGroup.mk'_surjective N

/-- Kaloujnine–Krasner embedding of a group `E` with a normal subgroup `N` into
`WreathProd N (E ⧸ N) (E ⧸ N)`. -/
noncomputable def kaloujnineKrasnerSubgroup (N : Subgroup E) [N.Normal] :
    E →* WreathProd N (E ⧸ N) (E ⧸ N) :=
  kaloujnineKrasnerOfSection (normalSubgroupExtension N)
    (normalSubgroupExtension N).surjInvRightHom

/-- `kaloujnineKrasnerSubgroup N` is injective. -/
theorem kaloujnineKrasnerSubgroup_injective (N : Subgroup E) [N.Normal] :
    Function.Injective (kaloujnineKrasnerSubgroup N) :=
  kaloujnineKrasnerOfSection_injective (normalSubgroupExtension N)
    (normalSubgroupExtension N).surjInvRightHom

@[simp]
theorem rightHom_comp_kaloujnineKrasnerSubgroup (N : Subgroup E) [N.Normal] :
    SemidirectProduct.rightHom.comp (kaloujnineKrasnerSubgroup N) = QuotientGroup.mk' N :=
  rightHom_comp_kaloujnineKrasnerOfSection (normalSubgroupExtension N)
    (normalSubgroupExtension N).surjInvRightHom

end NormalSubgroup

section NonSplitWitness

private def zmodTwoToFourAdd : ZMod 2 →+ ZMod 4 where
  toFun x := if x = 0 then 0 else 2
  map_zero' := rfl
  map_add' := by decide

private def zmodFourToTwoAdd : ZMod 4 →+ ZMod 2 :=
  (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)).toAddMonoidHom

private def zmodTwoFourTwoExtension :
    GroupExtension (Multiplicative (ZMod 2)) (Multiplicative (ZMod 4))
      (Multiplicative (ZMod 2)) where
  inl := AddMonoidHom.toMultiplicative zmodTwoToFourAdd
  rightHom := AddMonoidHom.toMultiplicative zmodFourToTwoAdd
  inl_injective := by
    intro a b h
    have h' : zmodTwoToFourAdd (Multiplicative.toAdd a) =
        zmodTwoToFourAdd (Multiplicative.toAdd b) :=
      congrArg Multiplicative.toAdd h
    have hinj : Function.Injective zmodTwoToFourAdd := by decide
    exact Multiplicative.toAdd.injective (hinj h')
  range_inl_eq_ker_rightHom := by
    ext x
    simp only [MonoidHom.mem_range, MonoidHom.mem_ker]
    change (∃ y : ZMod 2, zmodTwoToFourAdd y = Multiplicative.toAdd x) ↔
      zmodFourToTwoAdd (Multiplicative.toAdd x) = 0
    generalize Multiplicative.toAdd x = z
    decide +revert
  rightHom_surjective := by
    intro y
    refine ⟨Multiplicative.ofAdd (ZMod.val (Multiplicative.toAdd y) : ZMod 4), ?_⟩
    apply Multiplicative.toAdd.injective
    change zmodFourToTwoAdd ((Multiplicative.toAdd y).val : ZMod 4) = Multiplicative.toAdd y
    generalize Multiplicative.toAdd y = z
    decide +revert

/-- Non-split witness for the Kaloujnine–Krasner theorem: the non-split central extension
`0 → ℤ/2ℤ → ℤ/4ℤ → ℤ/2ℤ → 0` has no splitting, yet embeds injectively into
`WreathProd (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))` of
order `8`. -/
theorem nonSplit_zmodFour_kaloujnineKrasner_witness :
    ∃ (S : GroupExtension (Multiplicative (ZMod 2)) (Multiplicative (ZMod 4))
        (Multiplicative (ZMod 2))),
      IsEmpty S.Splitting ∧
      ∃ φ : Multiplicative (ZMod 4) →*
          WreathProd (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
            (Multiplicative (ZMod 2)),
        Function.Injective φ ∧
        SemidirectProduct.rightHom.comp φ = S.rightHom ∧
        Nat.card (WreathProd (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
          (Multiplicative (ZMod 2))) = 8 := by
  refine ⟨zmodTwoFourTwoExtension, ⟨fun s ↦ ?_⟩, ?_⟩
  · have h1 := s.rightHom_splitting (Multiplicative.ofAdd (1 : ZMod 2))
    have hsq : s (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by
      rw [← map_pow]
      have h2 : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by
        apply Multiplicative.toAdd.injective
        decide
      rw [h2, map_one]
    have hx : Multiplicative.toAdd (s (Multiplicative.ofAdd (1 : ZMod 2))) +
        Multiplicative.toAdd (s (Multiplicative.ofAdd (1 : ZMod 2))) = 0 := by
      simpa [two_smul] using congrArg Multiplicative.toAdd hsq
    have hcast : zmodFourToTwoAdd
        (Multiplicative.toAdd (s (Multiplicative.ofAdd (1 : ZMod 2)))) = 1 :=
      congrArg Multiplicative.toAdd h1
    have himp : ∀ z : ZMod 4, z + z = 0 → zmodFourToTwoAdd z ≠ 1 := by decide
    exact himp _ hx hcast
  · obtain ⟨φ, hinj, hright, _⟩ := kaloujnineKrasner_extension_embedding zmodTwoFourTwoExtension
    refine ⟨φ, hinj, hright, ?_⟩
    rw [wreathProd_card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    norm_num

end NonSplitWitness

end KaloujnineKrasner

/-! ### 4. Iterated Wreath Product and Kaloujnine's Sylow $p$-Subgroup Theorem -/

section IteratedSylow

/-- Recursive helper bundling the `k`-fold iterated cyclic wreath product and its `Group`
structure. -/
@[expose] def iteratedCpWreathAux (p : ℕ) : ℕ → Σ G : Type, Group G
  | 0 => ⟨PUnit, inferInstance⟩
  | k + 1 =>
    let ih := iteratedCpWreathAux p k
    let _ : Group ih.1 := ih.2
    ⟨WreathProd ih.1 (Multiplicative (ZMod p)) (ZMod p), inferInstance⟩

/-- The `k`-fold iterated cyclic permutational wreath product `W_{p, k}`, defined recursively by
`IteratedCpWreath p 0 = PUnit` and
`IteratedCpWreath p (k + 1) = WreathProd (IteratedCpWreath p k) (Multiplicative (ZMod p)) (ZMod p)`
using the left regular action of `Multiplicative (ZMod p)` on `ZMod p`. -/
@[expose] def IteratedCpWreath (p : ℕ) (k : ℕ) : Type :=
  (iteratedCpWreathAux p k).1

/-- Group structure on `IteratedCpWreath p k`. -/
instance instGroupIteratedCpWreath (p : ℕ) (k : ℕ) : Group (IteratedCpWreath p k) :=
  (iteratedCpWreathAux p k).2

/-- At depth `0`, `IteratedCpWreath p 0` is `PUnit`. -/
theorem iteratedCpWreath_zero (p : ℕ) : IteratedCpWreath p 0 = PUnit :=
  rfl

/-- At depth `k + 1`, `IteratedCpWreath p (k + 1)` is
`WreathProd (IteratedCpWreath p k) (Multiplicative (ZMod p)) (ZMod p)`. -/
theorem iteratedCpWreath_succ (p : ℕ) (k : ℕ) :
    IteratedCpWreath p (k + 1) =
      WreathProd (IteratedCpWreath p k) (Multiplicative (ZMod p)) (ZMod p) :=
  rfl

/-- Finiteness of `IteratedCpWreath p k` when `p` is prime. -/
instance instFiniteIteratedCpWreath (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Finite (IteratedCpWreath p k) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  induction k with
  | zero => exact (inferInstance : Finite PUnit.{1})
  | succ k ih =>
    change Finite (WreathProd (IteratedCpWreath p k) (Multiplicative (ZMod p)) (ZMod p))
    exact Finite.of_equiv _ SemidirectProduct.equivProd.symm

private lemma faithfulSMul_multiplicative_zmod (p : ℕ) :
    FaithfulSMul (Multiplicative (ZMod p)) (ZMod p) :=
  ⟨fun {q₁ q₂} h ↦ Multiplicative.toAdd.injective (by
    have h0 : Multiplicative.toAdd q₁ + (0 : ZMod p) = Multiplicative.toAdd q₂ + 0 := h 0
    simpa using h0)⟩

/-- Canonical block-radix equivalence `Fin (p ^ k) × ZMod p ≃ Fin (p ^ (k + 1))`. -/
def finPowSuccEquiv (p : ℕ) [NeZero p] (k : ℕ) :
    Fin (p ^ k) × ZMod p ≃ Fin (p ^ (k + 1)) :=
  ((Equiv.refl (Fin (p ^ k))).prodCongr (ZMod.finEquiv p).toEquiv.symm).trans
    (finProdFinEquiv.trans (finCongr (pow_succ p k).symm))

/-- Faithful imprimitive permutation representation
`IteratedCpWreath p k →* Equiv.Perm (Fin (p ^ k))`. -/
def iteratedCpWreathToPerm (p : ℕ) [Fact p.Prime] :
    (k : ℕ) → IteratedCpWreath p k →* Equiv.Perm (Fin (p ^ k))
  | 0 => 1
  | k + 1 =>
    let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    let _ : MulAction (IteratedCpWreath p k) (Fin (p ^ k)) :=
      MulAction.compHom (Fin (p ^ k)) (iteratedCpWreathToPerm p k)
    (Equiv.permCongrHom (finPowSuccEquiv p k)).toMonoidHom.comp
      (imprimitivePermHom (IteratedCpWreath p k) (Multiplicative (ZMod p))
        (Fin (p ^ k)) (ZMod p))

@[simp]
theorem iteratedCpWreathToPerm_zero (p : ℕ) [Fact p.Prime] :
    iteratedCpWreathToPerm p 0 = (1 : IteratedCpWreath p 0 →* Equiv.Perm (Fin (p ^ 0))) := by
  rfl

theorem iteratedCpWreathToPerm_succ (p : ℕ) [Fact p.Prime] (k : ℕ) :
    iteratedCpWreathToPerm p (k + 1) =
      let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
      let _ : MulAction (IteratedCpWreath p k) (Fin (p ^ k)) :=
        MulAction.compHom (Fin (p ^ k)) (iteratedCpWreathToPerm p k)
      (Equiv.permCongrHom (finPowSuccEquiv p k)).toMonoidHom.comp
        (imprimitivePermHom (IteratedCpWreath p k) (Multiplicative (ZMod p))
          (Fin (p ^ k)) (ZMod p)) := by
  rfl

/-- `iteratedCpWreathToPerm p k` is injective for every prime `p` and `k : ℕ`. -/
theorem iteratedCpWreathToPerm_injective (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Function.Injective (iteratedCpWreathToPerm p k) := by
  induction k with
  | zero =>
    intro a b _
    exact Subsingleton.elim (α := PUnit) a b
  | succ k ih =>
    let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    let _ : MulAction (IteratedCpWreath p k) (Fin (p ^ k)) :=
      MulAction.compHom (Fin (p ^ k)) (iteratedCpWreathToPerm p k)
    have _ : FaithfulSMul (IteratedCpWreath p k) (Fin (p ^ k)) :=
      ⟨fun h ↦ ih (Equiv.ext h)⟩
    have _ : FaithfulSMul (Multiplicative (ZMod p)) (ZMod p) :=
      faithfulSMul_multiplicative_zmod p
    have _ : Nonempty (Fin (p ^ k)) := ⟨⟨0, Nat.pow_pos (Fact.out : p.Prime).pos⟩⟩
    rw [iteratedCpWreathToPerm_succ]
    exact (Equiv.permCongrHom (finPowSuccEquiv p k)).injective.comp
      (imprimitivePermHom_injective (IteratedCpWreath p k) (Multiplicative (ZMod p))
        (Fin (p ^ k)) (ZMod p))

/-- Exact cardinality of the iterated cyclic wreath product `IteratedCpWreath p k`:
`Nat.card (IteratedCpWreath p k) = p ^ (∑ i ∈ Finset.range k, p ^ i)`. -/
theorem iteratedCpWreath_card (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Nat.card (IteratedCpWreath p k) = p ^ (∑ i ∈ Finset.range k, p ^ i) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  induction k with
  | zero => simp [iteratedCpWreath_zero]
  | succ k ih =>
    have hcard : Nat.card (IteratedCpWreath p (k + 1)) =
        Nat.card (IteratedCpWreath p k) ^ p * p := by
      rw [iteratedCpWreath_succ, wreathProd_card, Nat.card_zmod,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hsum : (∑ i ∈ Finset.range k, p ^ i) * p + 1 =
        ∑ i ∈ Finset.range (k + 1), p ^ i := by
      rw [Finset.sum_range_succ' _ k, Finset.sum_mul]
      simp [pow_succ]
    rw [hcard, ih, ← pow_mul, ← pow_succ, hsum]

/-- Inductive Legendre formula for the `p`-adic valuation of `(p ^ k)!`:
`(Nat.factorial (p ^ k)).factorization p = ∑ i ∈ Finset.range k, p ^ i`. -/
theorem factorization_factorial_pow_prime (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    (Nat.factorial (p ^ k)).factorization p = ∑ i ∈ Finset.range k, p ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Nat.factorization_factorial_mul hp.out, ih, Finset.sum_range_succ]

/-- Cardinality of `IteratedCpWreath p k` equals
`p ^ ((Nat.factorial (p ^ k)).factorization p)`. -/
theorem iteratedCpWreath_card_eq_pow_factorization_factorial (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Nat.card (IteratedCpWreath p k) = p ^ ((Nat.factorial (p ^ k)).factorization p) := by
  rw [iteratedCpWreath_card, factorization_factorial_pow_prime]

/-- Explicit `Sylow p (Equiv.Perm (Fin (p ^ k)))` subgroup given by the image of
`iteratedCpWreathToPerm p k`. -/
def iteratedCpWreathSylow (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Sylow p (Equiv.Perm (Fin (p ^ k))) :=
  Sylow.ofCard (iteratedCpWreathToPerm p k).range <| by
    have heq := (MonoidHom.ofInjective (iteratedCpWreathToPerm_injective p k)).toEquiv
    rw [← Nat.card_congr heq, iteratedCpWreath_card_eq_pow_factorization_factorial,
      Nat.card_perm, Nat.card_fin]

@[simp, norm_cast]
theorem coe_iteratedCpWreathSylow (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (iteratedCpWreathSylow p k : Subgroup (Equiv.Perm (Fin (p ^ k)))) =
      (iteratedCpWreathToPerm p k).range := by
  rfl

/-- Canonical isomorphism `IteratedCpWreath p k ≃* iteratedCpWreathSylow p k`. -/
noncomputable def iteratedCpWreathMulEquivSylow (p : ℕ) [Fact p.Prime] (k : ℕ) :
    IteratedCpWreath p k ≃* iteratedCpWreathSylow p k :=
  MonoidHom.ofInjective (iteratedCpWreathToPerm_injective p k)

/-- **Kaloujnine's Sylow $p$-Subgroup Theorem for $S_{p^k}$**: `(iteratedCpWreathToPerm p k).range`
is a Sylow $p$-subgroup of `Equiv.Perm (Fin (p ^ k))` and is isomorphic to
`IteratedCpWreath p k`. -/
theorem iteratedCpWreath_isSylow (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ∃ P : Sylow p (Equiv.Perm (Fin (p ^ k))),
      (P : Subgroup (Equiv.Perm (Fin (p ^ k)))) = (iteratedCpWreathToPerm p k).range ∧
      Nonempty (IteratedCpWreath p k ≃* P) :=
  ⟨iteratedCpWreathSylow p k, rfl, ⟨iteratedCpWreathMulEquivSylow p k⟩⟩

/-- Concrete witness for `p = 2, k = 2`: `IteratedCpWreath 2 2` embeds as a Sylow `2`-subgroup
of `Equiv.Perm (Fin 4)` of order `8`. -/
theorem iteratedCpWreath_two_two_sylow_witness :
    let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
    ∃ P : Sylow 2 (Equiv.Perm (Fin 4)),
      (P : Subgroup (Equiv.Perm (Fin 4))) = (iteratedCpWreathToPerm 2 2).range ∧
      Nat.card P = 8 ∧
      Nonempty (IteratedCpWreath 2 2 ≃* P) := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨P, hP, ⟨e⟩⟩ := iteratedCpWreath_isSylow 2 2
  refine ⟨P, hP, ?_, ⟨e⟩⟩
  exact (Nat.card_congr e.symm.toEquiv).trans (by rw [iteratedCpWreath_card]; norm_num)

end IteratedSylow

end GroupTheory.InverseWreathCohom
