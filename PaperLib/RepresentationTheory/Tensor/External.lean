module

public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Tensor.External

import TauCeti.Data.ZMod.Two
import TauCeti.RepresentationTheory.FDRep.Basic

/-!
# External Tensor Bifunctors, Character Coproducts, and Projective Scalar Kernels

For a commutative semiring $k$, monoids $G$ and $H$, and $k$-linear representations
$\rho : G \to \mathrm{End}_k(V)$ and $\sigma : H \to \mathrm{End}_k(W)$, the external tensor
product $\rho \boxtimes \sigma : G \times H \to \mathrm{End}_k(V \otimes_k W)$ acts on pure
tensors by $(\rho \boxtimes \sigma)(g, h)(v \otimes w) = \rho(g)(v) \otimes \sigma(h)(w)$.

Building on `TauCeti.RepresentationTheory.Tensor.External`, this module develops:

1. Compatibility of $\rho \boxtimes \sigma$ with product monoid homomorphisms
   $\varphi \times \psi : G' \times H' \to G \times H$ and the linear character coproduct
   equivalence $k_\chi \boxtimes k_\psi \simeq k_{\chi \cdot \psi}$.
2. The categorical external tensor product and curried bifunctors on $\mathrm{Rep}_k$ and
   $\mathrm{FDRep}_k$, diagonal restriction comparisons along $\Delta_G : G \to G \times G$ to the
   internal monoidal tensor product, dimension multiplicativity, and character product formulas.
3. The projective scalar kernel formula for $\ker(\rho \boxtimes \sigma)$ over fields on
   nontrivial spaces, coordinate kernel recovery along $\mathrm{inl}$ and $\mathrm{inr}$, and an
   explicit strict inclusion witness
   $\ker \mathbb{Q}_\varepsilon \times \ker \mathbb{Q}_\varepsilon <
   \ker(\mathbb{Q}_\varepsilon \boxtimes \mathbb{Q}_\varepsilon)$ on $C_2 \times C_2$.

## Main declarations

* `Representation.externalTensor_comp_prodMap`: pullback identity
  $(\rho \boxtimes \sigma) \circ (\varphi \times \psi) =
  (\rho \circ \varphi) \boxtimes (\sigma \circ \psi)$.
* `Representation.externalTensorOfLinearCharacterEquiv`: $(G \times H)$-equivariant isomorphism
  $k_\chi \boxtimes k_\psi \simeq k_{\chi \cdot \psi}$ for linear characters
  $\chi : G \to k^\times$ and $\psi : H \to k^\times$.
* `Rep.externalTensor`, `Rep.externalTensorMap`, `Rep.externalTensorFunctor`,
  `Rep.resDiagExternalTensorIso`: categorical external tensor product, morphism action, curried
  bifunctor, and diagonal restriction isomorphism on `Rep`.
* `FDRep.externalTensor`, `FDRep.externalTensorMap`, `FDRep.externalTensorFunctor`,
  `FDRep.actionResDiagExternalTensorIso`, `FDRep.finrank_externalTensor`,
  `FDRep.char_externalTensor`: external tensor bifunctor, diagonal restriction isomorphism, rank
  multiplicativity, and character product formula on `FDRep`.
* `Representation.prod_ker_le_ker_externalTensor`, `Representation.mem_ker_externalTensor_iff`,
  `Representation.comap_inl_ker_externalTensor`, `Representation.comap_inr_ker_externalTensor`:
  projective scalar kernel characterization and coordinate kernel recovery.
* `Representation.zmodTwoSignCharacterRat`,
  `Representation.mem_ker_externalTensor_zmodTwoSignCharacterRat`,
  `Representation.not_mem_prod_ker_zmodTwoSignCharacterRat`,
  `Representation.prod_ker_lt_ker_externalTensor_zmodTwoSignCharacterRat`: sign linear character
  on $C_2 = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ over $\mathbb{Q}$ witnessing strict
  subgroup inclusion $\ker \rho \times \ker \sigma < \ker(\rho \boxtimes \sigma)$.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct

universe w u v v'

namespace Representation

/-! ### Pullback along Product Homomorphisms and Linear Character Coproducts -/

section PullbackAndLinearCharacter

variable {k G H G' H' V W : Type*} [CommSemiring k]
  [Monoid G] [Monoid H] [Monoid G'] [Monoid H']
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

/-- Pulling an external tensor product $\rho \boxtimes \sigma$ back along a product monoid
homomorphism $\varphi \times \psi : G' \times H' \to G \times H$ coincides with the external
tensor product $(\rho \circ \varphi) \boxtimes (\sigma \circ \psi)$ of the pullbacks. -/
@[simp, grind =]
theorem externalTensor_comp_prodMap (ρ : Representation k G V) (σ : Representation k H W)
    (φ : G' →* G) (ψ : H' →* H) :
    (ρ.externalTensor σ).comp (φ.prodMap ψ) = externalTensor (ρ.comp φ) (σ.comp ψ) := by
  ext p : 1
  exact TensorProduct.ext' fun _ _ ↦ by simp

/-- For multiplicative linear characters $\chi : G \to k^\times$ and $\psi : H \to k^\times$ over
a commutative semiring $k$, left scalar multiplication $k \otimes_k k \xrightarrow{\sim} k$,
$a \otimes b \mapsto a b$, defines an equivalence of $(G \times H)$-representations
$k_\chi \boxtimes k_\psi \simeq k_{\chi \cdot \psi}$. -/
noncomputable def externalTensorOfLinearCharacterEquiv (χ : G →* kˣ) (ψ : H →* kˣ) :
    ((ofLinearCharacter χ).externalTensor (ofLinearCharacter ψ)).Equiv
      (ofLinearCharacter (χ.coprod ψ)) :=
  .mk (_root_.TensorProduct.lid k k) fun _ ↦ TensorProduct.ext' fun _ _ ↦ by
    simp [mul_assoc, mul_left_comm, mul_comm]

/-- Underlying $k$-linear equivalence of `Representation.externalTensorOfLinearCharacterEquiv`. -/
theorem externalTensorOfLinearCharacterEquiv_def (χ : G →* kˣ) (ψ : H →* kˣ) :
    (externalTensorOfLinearCharacterEquiv χ ψ).toLinearEquiv = _root_.TensorProduct.lid k k := by
  rfl

/-- Evaluation of `Representation.externalTensorOfLinearCharacterEquiv` on a pure tensor
$a \otimes b$. -/
@[simp, grind =]
theorem externalTensorOfLinearCharacterEquiv_tmul (χ : G →* kˣ) (ψ : H →* kˣ) (a b : k) :
    externalTensorOfLinearCharacterEquiv χ ψ (a ⊗ₜ[k] b) = a * b :=
  _root_.TensorProduct.lid_tmul b a

/-- Evaluation of the inverse of `Representation.externalTensorOfLinearCharacterEquiv` on a scalar
$c \in k$. -/
@[simp, grind =]
theorem externalTensorOfLinearCharacterEquiv_symm_apply (χ : G →* kˣ) (ψ : H →* kˣ) (c : k) :
    (externalTensorOfLinearCharacterEquiv χ ψ).symm c = 1 ⊗ₜ[k] c := by
  rfl

end PullbackAndLinearCharacter

end Representation

/-! ### Categorical External Tensor Bifunctors on `Rep` and `FDRep` -/

namespace Rep

variable {k : Type u} {G : Type v} {H : Type v'} [CommRing k] [Monoid G] [Monoid H]

/-- The external tensor product $A \boxtimes B \in \mathrm{Rep}_k(G \times H)$ of two bundled
representations $A \in \mathrm{Rep}_k(G)$ and $B \in \mathrm{Rep}_k(H)$. -/
@[expose] noncomputable def externalTensor (A : Rep.{w} k G) (B : Rep.{w} k H) :
    Rep.{w} k (G × H) :=
  Rep.of (A.ρ.externalTensor B.ρ)

/-- Definitional equation for `Rep.externalTensor`. -/
theorem externalTensor_def (A : Rep.{w} k G) (B : Rep.{w} k H) :
    A.externalTensor B = Rep.of (A.ρ.externalTensor B.ρ) :=
  rfl

/-- Underlying module of the external tensor product `A.externalTensor B`. -/
@[simp, grind =]
theorem externalTensor_V (A : Rep.{w} k G) (B : Rep.{w} k H) :
    (A.externalTensor B).V = (A.V ⊗[k] B.V) :=
  rfl

/-- Underlying representation of the external tensor product `A.externalTensor B`. -/
@[simp, grind =]
theorem externalTensor_ρ (A : Rep.{w} k G) (B : Rep.{w} k H) :
    (A.externalTensor B).ρ = A.ρ.externalTensor B.ρ :=
  rfl

/-- The morphism $f \boxtimes g : A \boxtimes B \longrightarrow A' \boxtimes B'$ in
$\mathrm{Rep}_k(G \times H)$ induced by morphisms $f : A \longrightarrow A'$ and
$g : B \longrightarrow B'$. -/
@[expose] noncomputable def externalTensorMap {A A' : Rep.{w} k G} {B B' : Rep.{w} k H}
    (f : A ⟶ A') (g : B ⟶ B') : A.externalTensor B ⟶ A'.externalTensor B' :=
  Rep.ofHom (f.hom.externalTensor g.hom)

/-- Definitional equation for `Rep.externalTensorMap`. -/
theorem externalTensorMap_def {A A' : Rep.{w} k G} {B B' : Rep.{w} k H}
    (f : A ⟶ A') (g : B ⟶ B') :
    externalTensorMap f g = Rep.ofHom (f.hom.externalTensor g.hom) :=
  rfl

/-- Underlying intertwining map of `Rep.externalTensorMap`. -/
@[simp, grind =]
theorem externalTensorMap_hom {A A' : Rep.{w} k G} {B B' : Rep.{w} k H}
    (f : A ⟶ A') (g : B ⟶ B') :
    (externalTensorMap f g).hom = f.hom.externalTensor g.hom :=
  rfl

/-- Evaluation of `Rep.externalTensorMap` on a pure tensor. -/
@[simp, grind =]
theorem externalTensorMap_hom_tmul {A A' : Rep.{w} k G} {B B' : Rep.{w} k H}
    (f : A ⟶ A') (g : B ⟶ B') (a : A) (b : B) :
    (dsimp% (externalTensorMap f g).hom (a ⊗ₜ[k] b)) = f.hom a ⊗ₜ[k] g.hom b :=
  Representation.IntertwiningMap.externalTensor_tmul f.hom g.hom a b

/-- `Rep.externalTensorMap` preserves identity morphisms. -/
@[simp, grind =]
theorem externalTensorMap_id (A : Rep.{w} k G) (B : Rep.{w} k H) :
    externalTensorMap (𝟙 A) (𝟙 B) = 𝟙 (A.externalTensor B) :=
  Rep.hom_ext Representation.IntertwiningMap.externalTensor_id

/-- `Rep.externalTensorMap` preserves composition in both arguments. -/
theorem externalTensorMap_comp {A₁ A₂ A₃ : Rep.{w} k G} {B₁ B₂ B₃ : Rep.{w} k H}
    (f₁ : A₁ ⟶ A₂) (f₂ : A₂ ⟶ A₃) (g₁ : B₁ ⟶ B₂) (g₂ : B₂ ⟶ B₃) :
    externalTensorMap (f₁ ≫ f₂) (g₁ ≫ g₂) =
      externalTensorMap f₁ g₁ ≫ externalTensorMap f₂ g₂ :=
  Rep.hom_ext (Representation.IntertwiningMap.externalTensor_comp f₂.hom f₁.hom g₂.hom g₁.hom)

/-- The curried external tensor product bifunctor from $\mathrm{Rep}_k(G)$ to
$\mathrm{Fun}(\mathrm{Rep}_k(H), \mathrm{Rep}_k(G \times H))$. -/
@[expose] noncomputable def externalTensorFunctor :
    Rep.{w} k G ⥤ Rep.{w} k H ⥤ Rep.{w} k (G × H) where
  obj A :=
    { obj := fun B ↦ A.externalTensor B
      map := fun g ↦ externalTensorMap (𝟙 A) g
      map_id := fun B ↦ externalTensorMap_id A B
      map_comp := fun g₁ g₂ ↦ by rw [← externalTensorMap_comp, Category.id_comp] }
  map f :=
    { app := fun B ↦ externalTensorMap f (𝟙 B)
      naturality := fun _ _ g ↦ by
        change externalTensorMap (𝟙 _) g ≫ externalTensorMap f (𝟙 _) =
          externalTensorMap f (𝟙 _) ≫ externalTensorMap (𝟙 _) g
        rw [← externalTensorMap_comp, ← externalTensorMap_comp, Category.id_comp,
          Category.comp_id, Category.id_comp, Category.comp_id] }
  map_id A := NatTrans.ext (funext fun B ↦ externalTensorMap_id A B)
  map_comp f₁ f₂ := NatTrans.ext (funext fun B ↦ by
    change externalTensorMap (f₁ ≫ f₂) (𝟙 B) =
      externalTensorMap f₁ (𝟙 B) ≫ externalTensorMap f₂ (𝟙 B)
    rw [← externalTensorMap_comp, Category.id_comp])

/-- Object action of `Rep.externalTensorFunctor`. -/
@[simp, grind =]
theorem externalTensorFunctor_obj_obj (A : Rep.{w} k G) (B : Rep.{w} k H) :
    (externalTensorFunctor.obj A).obj B = A.externalTensor B :=
  rfl

/-- Right-argument morphism action of `Rep.externalTensorFunctor`. -/
@[simp, grind =]
theorem externalTensorFunctor_obj_map (A : Rep.{w} k G) {B B' : Rep.{w} k H} (g : B ⟶ B') :
    (externalTensorFunctor.obj A).map g = externalTensorMap (𝟙 A) g :=
  rfl

/-- Left-argument natural-transformation component of `Rep.externalTensorFunctor`. -/
@[simp, grind =]
theorem externalTensorFunctor_map_app {A A' : Rep.{w} k G} (f : A ⟶ A') (B : Rep.{w} k H) :
    (externalTensorFunctor.map f).app B = externalTensorMap f (𝟙 B) :=
  rfl

/-- Restricting the external tensor product $A \boxtimes B \in \mathrm{Rep}_k(G \times G)$ along
the diagonal homomorphism $\Delta_G : G \to G \times G$ recovers the internal monoidal tensor
product $A \otimes B \in \mathrm{Rep}_k(G)$. -/
noncomputable def resDiagExternalTensorIso (A B : Rep.{u} k G) :
    Rep.res ((MonoidHom.id G).prod (MonoidHom.id G)) (A.externalTensor B) ≅ A ⊗ B :=
  Rep.mkIso (.mk (LinearEquiv.refl k (A.V ⊗[k] B.V)) fun g ↦ by
    change LinearMap.id ∘ₗ
        ((A.ρ.externalTensor B.ρ).comp ((MonoidHom.id G).prod (MonoidHom.id G))) g =
      (A ⊗ B).ρ g ∘ₗ LinearMap.id
    rw [LinearMap.id_comp, LinearMap.comp_id, Representation.externalTensor_comp_diag]
    rfl)

/-- Forward action of `Rep.resDiagExternalTensorIso` on elements of `A.V ⊗[k] B.V`. -/
@[simp, grind =]
theorem resDiagExternalTensorIso_hom_hom_apply (A B : Rep.{u} k G) (x : A.V ⊗[k] B.V) :
    (dsimp% (resDiagExternalTensorIso A B).hom.hom x) = x := by
  rfl

/-- Inverse action of `Rep.resDiagExternalTensorIso` on elements of `A.V ⊗[k] B.V`. -/
@[simp, grind =]
theorem resDiagExternalTensorIso_inv_hom_apply (A B : Rep.{u} k G) (x : A.V ⊗[k] B.V) :
    (dsimp% (resDiagExternalTensorIso A B).inv.hom x) = x := by
  rfl

end Rep

namespace FDRep

variable {k : Type u} {G : Type v} {H : Type v'}

section CommRing

variable [CommRing k] [Monoid G] [Monoid H]

/-- The external tensor product $V \boxtimes W \in \mathrm{FDRep}_k(G \times H)$ of two finitely
generated representations $V \in \mathrm{FDRep}_k(G)$ and $W \in \mathrm{FDRep}_k(H)$. -/
@[expose] noncomputable def externalTensor (V : FDRep k G) (W : FDRep k H) : FDRep k (G × H) :=
  FDRep.of (Representation.externalTensor V.ρ W.ρ)

/-- Definitional equation for `FDRep.externalTensor`. -/
theorem externalTensor_def (V : FDRep k G) (W : FDRep k H) :
    V.externalTensor W = FDRep.of (Representation.externalTensor V.ρ W.ρ) :=
  rfl

/-- Underlying representation of the external tensor product `V.externalTensor W`. -/
@[simp, grind =]
theorem externalTensor_ρ (V : FDRep k G) (W : FDRep k H) :
    (V.externalTensor W).ρ = Representation.externalTensor V.ρ W.ρ :=
  rfl

/-- The rank of the external tensor product $V \boxtimes W$ of two free finitely generated
representations is the product of their ranks. -/
@[simp]
theorem finrank_externalTensor [StrongRankCondition k] (V : FDRep k G) (W : FDRep k H)
    [Module.Free k V] [Module.Free k W] :
    Module.finrank k (V.externalTensor W) = Module.finrank k V * Module.finrank k W :=
  Module.finrank_tensorProduct

/-- The morphism $f \boxtimes g : V_1 \boxtimes W_1 \longrightarrow V_2 \boxtimes W_2$ in
$\mathrm{FDRep}_k(G \times H)$ induced by morphisms $f : V_1 \longrightarrow V_2$ and
$g : W_1 \longrightarrow W_2$. -/
@[expose] noncomputable def externalTensorMap {V₁ V₂ : FDRep k G} {W₁ W₂ : FDRep k H}
    (f : V₁ ⟶ V₂) (g : W₁ ⟶ W₂) : V₁.externalTensor W₁ ⟶ V₂.externalTensor W₂ where
  hom := FGModuleCat.ofHom (TensorProduct.map f.hom.hom.hom g.hom.hom.hom)
  comm p := FGModuleCat.hom_ext <| TensorProduct.ext' fun v w ↦ by
    have hf := LinearMap.congr_fun (hom_hom_hom_comm f p.1) v
    have hg := LinearMap.congr_fun (hom_hom_hom_comm g p.2) w
    change (TensorProduct.map f.hom.hom.hom g.hom.hom.hom)
        ((Representation.externalTensor V₁.ρ W₁.ρ p) (v ⊗ₜ[k] w)) =
      (Representation.externalTensor V₂.ρ W₂.ρ p) (f.hom.hom.hom v ⊗ₜ[k] g.hom.hom.hom w)
    rw [Representation.externalTensor_apply_tmul, Representation.externalTensor_apply_tmul,
      TensorProduct.map_tmul]
    exact congrArg₂ (· ⊗ₜ[k] ·) hf hg

/-- Underlying $k$-linear map formula for `FDRep.externalTensorMap`. -/
theorem externalTensorMap_def {V₁ V₂ : FDRep k G} {W₁ W₂ : FDRep k H}
    (f : V₁ ⟶ V₂) (g : W₁ ⟶ W₂) :
    (externalTensorMap f g).hom.hom.hom = TensorProduct.map f.hom.hom.hom g.hom.hom.hom :=
  rfl

/-- Evaluation of `FDRep.externalTensorMap` on a pure tensor. -/
@[simp, grind =]
theorem externalTensorMap_hom_tmul {V₁ V₂ : FDRep k G} {W₁ W₂ : FDRep k H}
    (f : V₁ ⟶ V₂) (g : W₁ ⟶ W₂) (v : V₁) (w : W₁) :
    (externalTensorMap f g).hom.hom.hom (v ⊗ₜ[k] w) = f.hom.hom.hom v ⊗ₜ[k] g.hom.hom.hom w :=
  rfl

/-- `FDRep.externalTensorMap` preserves identity morphisms. -/
@[simp, grind =]
theorem externalTensorMap_id (V : FDRep k G) (W : FDRep k H) :
    externalTensorMap (𝟙 V) (𝟙 W) = 𝟙 (V.externalTensor W) := by
  ext : 1
  exact FGModuleCat.hom_ext TensorProduct.map_id

/-- `FDRep.externalTensorMap` preserves composition in both arguments. -/
theorem externalTensorMap_comp {V₁ V₂ V₃ : FDRep k G} {W₁ W₂ W₃ : FDRep k H}
    (f₁ : V₁ ⟶ V₂) (f₂ : V₂ ⟶ V₃) (g₁ : W₁ ⟶ W₂) (g₂ : W₂ ⟶ W₃) :
    externalTensorMap (f₁ ≫ f₂) (g₁ ≫ g₂) =
      externalTensorMap f₁ g₁ ≫ externalTensorMap f₂ g₂ := by
  ext : 1
  exact FGModuleCat.hom_ext (TensorProduct.map_comp _ _ _ _)

/-- The curried external tensor product bifunctor from $\mathrm{FDRep}_k(G)$ to
$\mathrm{Fun}(\mathrm{FDRep}_k(H), \mathrm{FDRep}_k(G \times H))$. -/
@[expose] noncomputable def externalTensorFunctor :
    FDRep k G ⥤ FDRep k H ⥤ FDRep k (G × H) where
  obj V :=
    { obj := fun W ↦ V.externalTensor W
      map := fun g ↦ externalTensorMap (𝟙 V) g
      map_id := fun W ↦ externalTensorMap_id V W
      map_comp := fun g₁ g₂ ↦ by rw [← externalTensorMap_comp, Category.id_comp] }
  map f :=
    { app := fun W ↦ externalTensorMap f (𝟙 W)
      naturality := fun _ _ g ↦ by
        change externalTensorMap (𝟙 _) g ≫ externalTensorMap f (𝟙 _) =
          externalTensorMap f (𝟙 _) ≫ externalTensorMap (𝟙 _) g
        rw [← externalTensorMap_comp, ← externalTensorMap_comp, Category.id_comp,
          Category.comp_id, Category.id_comp, Category.comp_id] }
  map_id V := NatTrans.ext (funext fun W ↦ externalTensorMap_id V W)
  map_comp f₁ f₂ := NatTrans.ext (funext fun W ↦ by
    change externalTensorMap (f₁ ≫ f₂) (𝟙 W) =
      externalTensorMap f₁ (𝟙 W) ≫ externalTensorMap f₂ (𝟙 W)
    rw [← externalTensorMap_comp, Category.id_comp])

/-- Object action of `FDRep.externalTensorFunctor`. -/
@[simp, grind =]
theorem externalTensorFunctor_obj_obj (V : FDRep k G) (W : FDRep k H) :
    (externalTensorFunctor.obj V).obj W = V.externalTensor W :=
  rfl

/-- Right-argument morphism action of `FDRep.externalTensorFunctor`. -/
@[simp, grind =]
theorem externalTensorFunctor_obj_map (V : FDRep k G) {W W' : FDRep k H} (g : W ⟶ W') :
    (externalTensorFunctor.obj V).map g = externalTensorMap (𝟙 V) g :=
  rfl

/-- Left-argument natural-transformation component of `FDRep.externalTensorFunctor`. -/
@[simp, grind =]
theorem externalTensorFunctor_map_app {V V' : FDRep k G} (f : V ⟶ V') (W : FDRep k H) :
    (externalTensorFunctor.map f).app W = externalTensorMap f (𝟙 W) :=
  rfl

/-- Restricting the external tensor product $V \boxtimes W \in \mathrm{FDRep}_k(G \times G)$ along
the diagonal homomorphism $\Delta_G : G \to G \times G$ is canonically isomorphic to the internal
monoidal tensor product $V \otimes W \in \mathrm{FDRep}_k(G)$. -/
noncomputable def actionResDiagExternalTensorIso (V W : FDRep k G) :
    (Action.res (FGModuleCat k) ((MonoidHom.id G).prod (MonoidHom.id G))).obj
      (V.externalTensor W) ≅ V ⊗ W :=
  Action.mkIso (Iso.refl _) fun g ↦ FGModuleCat.hom_ext <| by
    change ((Representation.externalTensor V.ρ W.ρ).comp
      ((MonoidHom.id G).prod (MonoidHom.id G))) g = (V ⊗ W).ρ g
    rw [Representation.externalTensor_comp_diag, tensor_ρ, Representation.tprod_apply]

/-- Forward action of `FDRep.actionResDiagExternalTensorIso` on elements of `V ⊗[k] W`. -/
@[simp, grind =]
theorem actionResDiagExternalTensorIso_hom_apply (V W : FDRep k G) (x : V ⊗[k] W) :
    (dsimp% (actionResDiagExternalTensorIso V W).hom.hom.hom.hom x) = x := by
  rfl

/-- Inverse action of `FDRep.actionResDiagExternalTensorIso` on elements of `V ⊗[k] W`. -/
@[simp, grind =]
theorem actionResDiagExternalTensorIso_inv_apply (V W : FDRep k G) (x : V ⊗[k] W) :
    (dsimp% (actionResDiagExternalTensorIso V W).inv.hom.hom.hom x) = x := by
  rfl

end CommRing

section Field

variable [Field k] [Monoid G] [Monoid H]

/-- Over a field $k$, the character of $V \boxtimes W$ at $(g, h) \in G \times H$ is the product
of the characters of $V$ at $g$ and $W$ at $h$. -/
@[simp, grind =]
theorem char_externalTensor (V : FDRep k G) (W : FDRep k H) (p : G × H) :
    (V.externalTensor W).character p = V.character p.1 * W.character p.2 := by
  rw [externalTensor_def, character_of, Representation.char_externalTensor, character_ρ,
    character_ρ]

end Field

end FDRep

namespace Representation

/-! ### Projective Scalar Kernel Formula and Separation Witness -/

section Kernel

variable {k G H V W : Type*}

section CommSemiring

variable [CommSemiring k] [Group G] [Group H]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

/-- For group representations $\rho$ of $G$ on $V$ and $\sigma$ of $H$ on $W$ over a commutative
semiring $k$, the product subgroup $\ker \rho \times \ker \sigma$ is contained in
$\ker(\rho \boxtimes \sigma)$. -/
theorem prod_ker_le_ker_externalTensor (ρ : Representation k G V) (σ : Representation k H W) :
    ρ.ker.prod σ.ker ≤ (ρ.externalTensor σ).ker := by
  rintro ⟨g, h⟩ hp
  rw [Subgroup.mem_prod, MonoidHom.mem_ker, MonoidHom.mem_ker] at hp
  rw [MonoidHom.mem_ker, externalTensor_apply, hp.1, hp.2, Module.End.one_eq_id,
    Module.End.one_eq_id, Module.End.one_eq_id, TensorProduct.map_id]

end CommSemiring

section Field

variable [Field k] [Group G] [Group H]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Over a field $k$ on nontrivial representation spaces $V \ne 0$ and $W \ne 0$, a pair
$p = (g, h) \in G \times H$ lies in $\ker(\rho \boxtimes \sigma)$ if and only if there exists a
nonzero scalar $c \in k^\times$ such that $\rho(g) = c \cdot \mathrm{id}_V$ and
$\sigma(h) = c^{-1} \cdot \mathrm{id}_W$. -/
theorem mem_ker_externalTensor_iff [Nontrivial V] [Nontrivial W]
    (ρ : Representation k G V) (σ : Representation k H W) (p : G × H) :
    p ∈ (ρ.externalTensor σ).ker ↔
      ∃ c : kˣ, ρ p.1 = (c : k) • LinearMap.id ∧ σ p.2 = ((c⁻¹ : kˣ) : k) • LinearMap.id := by
  refine ⟨fun hp ↦ ?_, fun ⟨c, hc₁, hc₂⟩ ↦ ?_⟩
  · rw [MonoidHom.mem_ker] at hp
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
    obtain ⟨α, hα⟩ := Module.Projective.exists_dual_eq_one k hv₀
    obtain ⟨β, hβ⟩ := Module.Projective.exists_dual_eq_one k hw₀
    have htmul (v : V) (w : W) : ρ p.1 v ⊗ₜ[k] σ p.2 w = v ⊗ₜ[k] w := by
      simpa using LinearMap.congr_fun hp (v ⊗ₜ[k] w)
    have hcontract_right (v : V) : β (σ p.2 w₀) • ρ p.1 v = v := by
      simpa [hβ] using congrArg ((_root_.TensorProduct.rid k V).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id β) (htmul v w₀)
    have hd_ne : β (σ p.2 w₀) ≠ 0 := fun hd0 ↦ hv₀ <| by
      have h := hcontract_right v₀
      rwa [hd0, zero_smul, eq_comm] at h
    let c : kˣ := (Units.mk0 (β (σ p.2 w₀)) hd_ne)⁻¹
    have hρ (v : V) : ρ p.1 v = (c : k) • v := by
      simpa [c, smul_smul, inv_mul_cancel₀ hd_ne] using
        congrArg ((c : k) • ·) (hcontract_right v)
    have hcontract_left (w : W) : (c : k) • σ p.2 w = w := by
      simpa [hρ v₀, hα] using congrArg ((_root_.TensorProduct.lid k W).toLinearMap ∘ₗ
        TensorProduct.map α LinearMap.id) (htmul v₀ w)
    have hσ (w : W) : σ p.2 w = ((c⁻¹ : kˣ) : k) • w := by
      simpa [smul_smul] using congrArg (((c⁻¹ : kˣ) : k) • ·) (hcontract_left w)
    exact ⟨c, LinearMap.ext hρ, LinearMap.ext hσ⟩
  · rw [MonoidHom.mem_ker, externalTensor_apply, hc₁, hc₂]
    exact TensorProduct.ext' fun _ _ ↦ by simp [TensorProduct.smul_tmul, smul_smul]

/-- When $W$ is nontrivial over a field $k$, pulling $\ker(\rho \boxtimes \sigma)$ back along the
left coordinate inclusion $\mathrm{inl} : G \to G \times H$, $g \mapsto (g, 1)$, recovers
$\ker \rho$. -/
@[simp, grind =]
theorem comap_inl_ker_externalTensor [Nontrivial W]
    (ρ : Representation k G V) (σ : Representation k H W) :
    ((ρ.externalTensor σ).ker).comap (MonoidHom.inl G H) = ρ.ker := by
  by_cases hV : Nontrivial V
  · ext g
    rw [Subgroup.mem_comap, MonoidHom.inl_apply, mem_ker_externalTensor_iff, MonoidHom.mem_ker]
    refine ⟨fun ⟨c, hc₁, hc₂⟩ ↦ ?_, fun hg ↦ ⟨1, by simp [hg, Module.End.one_eq_id],
      by simp [Module.End.one_eq_id]⟩⟩
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
    have hcinv : ((c⁻¹ : kˣ) : k) = 1 :=
      smul_left_injective k hw₀ (by simpa using (LinearMap.congr_fun hc₂ w₀).symm)
    simpa [inv_eq_one.mp (Units.ext hcinv), ← Module.End.one_eq_id] using hc₁
  · rw [not_nontrivial_iff_subsingleton] at hV
    ext g
    simp [MonoidHom.mem_ker, Subsingleton.elim (ρ g) 1]

/-- When $V$ is nontrivial over a field $k$, pulling $\ker(\rho \boxtimes \sigma)$ back along the
right coordinate inclusion $\mathrm{inr} : H \to G \times H$, $h \mapsto (1, h)$, recovers
$\ker \sigma$. -/
@[simp, grind =]
theorem comap_inr_ker_externalTensor [Nontrivial V]
    (ρ : Representation k G V) (σ : Representation k H W) :
    ((ρ.externalTensor σ).ker).comap (MonoidHom.inr G H) = σ.ker := by
  by_cases hW : Nontrivial W
  · ext h
    rw [Subgroup.mem_comap, MonoidHom.inr_apply, mem_ker_externalTensor_iff, MonoidHom.mem_ker]
    refine ⟨fun ⟨c, hc₁, hc₂⟩ ↦ ?_, fun hh ↦ ⟨1, by simp [Module.End.one_eq_id],
      by simp [hh, Module.End.one_eq_id]⟩⟩
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    have hc : c = 1 := Units.ext <|
      smul_left_injective k hv₀ (by simpa using (LinearMap.congr_fun hc₁ v₀).symm)
    simpa [hc, ← Module.End.one_eq_id] using hc₂
  · rw [not_nontrivial_iff_subsingleton] at hW
    ext h
    simp [MonoidHom.mem_ker, Subsingleton.elim (σ h) 1]

end Field

section SeparationWitness

/-- The nontrivial sign linear character $\varepsilon : C_2 \to \mathbb{Q}^\times$ on
$C_2 = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ sending $\mathrm{ofAdd}(1)$ to $-1$. -/
def zmodTwoSignCharacterRat : Multiplicative (ZMod 2) →* ℚˣ where
  toFun g := if g.toAdd = 0 then 1 else -1
  map_one' := rfl
  map_mul' g h := by
    rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl <;>
      rcases h.eq_one_or_eq_ofAdd_one with rfl | rfl <;>
      simp
    rfl

/-- Definitional equation for `Representation.zmodTwoSignCharacterRat`. -/
theorem zmodTwoSignCharacterRat_def (g : Multiplicative (ZMod 2)) :
    zmodTwoSignCharacterRat g = if g.toAdd = 0 then 1 else -1 := by
  rfl

/-- Value of `Representation.zmodTwoSignCharacterRat` at the identity element. -/
@[simp, grind =]
theorem zmodTwoSignCharacterRat_one : zmodTwoSignCharacterRat 1 = 1 := by
  rfl

/-- Value of `Representation.zmodTwoSignCharacterRat` at `Multiplicative.ofAdd 0`. -/
theorem zmodTwoSignCharacterRat_ofAdd_zero :
    zmodTwoSignCharacterRat (Multiplicative.ofAdd 0) = 1 := by
  rfl

/-- Value of `Representation.zmodTwoSignCharacterRat` at the generator `Multiplicative.ofAdd 1`. -/
@[simp, grind =]
theorem zmodTwoSignCharacterRat_ofAdd_one :
    zmodTwoSignCharacterRat (Multiplicative.ofAdd 1) = -1 := by
  rfl

/-- For the sign character $\varepsilon : C_2 \to \mathbb{Q}^\times$, the pair
$(\mathrm{ofAdd}(1), \mathrm{ofAdd}(1))$ lies in
$\ker(\mathbb{Q}_\varepsilon \boxtimes \mathbb{Q}_\varepsilon)$. -/
theorem mem_ker_externalTensor_zmodTwoSignCharacterRat :
    (Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2)) ∈
      ((ofLinearCharacter zmodTwoSignCharacterRat).externalTensor
        (ofLinearCharacter zmodTwoSignCharacterRat)).ker := by
  rw [MonoidHom.mem_ker]
  exact TensorProduct.ext' fun _ _ ↦ by
    simp [zmodTwoSignCharacterRat_ofAdd_one, TensorProduct.tmul_neg, TensorProduct.neg_tmul]

/-- For the sign character $\varepsilon : C_2 \to \mathbb{Q}^\times$, the pair
$(\mathrm{ofAdd}(1), \mathrm{ofAdd}(1))$ does not lie in
$\ker \mathbb{Q}_\varepsilon \times \ker \mathbb{Q}_\varepsilon$. -/
theorem not_mem_prod_ker_zmodTwoSignCharacterRat :
    (Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2)) ∉
      (ofLinearCharacter zmodTwoSignCharacterRat).ker.prod
        (ofLinearCharacter zmodTwoSignCharacterRat).ker := by
  rw [Subgroup.mem_prod, MonoidHom.mem_ker]
  rintro ⟨h, -⟩
  have h1 := LinearMap.congr_fun h (1 : ℚ)
  norm_num [ofLinearCharacter_apply, zmodTwoSignCharacterRat_ofAdd_one] at h1

/-- Explicit separation witness showing strict subgroup inclusion
$\ker \mathbb{Q}_\varepsilon \times \ker \mathbb{Q}_\varepsilon <
\ker(\mathbb{Q}_\varepsilon \boxtimes \mathbb{Q}_\varepsilon)$ on $\mathbb{Q}$. -/
theorem prod_ker_lt_ker_externalTensor_zmodTwoSignCharacterRat :
    (ofLinearCharacter zmodTwoSignCharacterRat).ker.prod
        (ofLinearCharacter zmodTwoSignCharacterRat).ker <
      ((ofLinearCharacter zmodTwoSignCharacterRat).externalTensor
        (ofLinearCharacter zmodTwoSignCharacterRat)).ker :=
  lt_of_le_of_ne (prod_ker_le_ker_externalTensor _ _)
    (fun h ↦ not_mem_prod_ker_zmodTwoSignCharacterRat
      (h ▸ mem_ker_externalTensor_zmodTwoSignCharacterRat))

end SeparationWitness

end Kernel

end Representation
