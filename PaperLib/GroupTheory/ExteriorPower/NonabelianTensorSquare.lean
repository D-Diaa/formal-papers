module

public import PaperLib.GroupTheory.GroupAction.CrossedModule.Basic
public import PaperLib.GroupTheory.ExteriorPower.MillerIsomorphism
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.Data.ZMod.Basic

/-!
# The Non-Abelian Tensor Square of a Group

This module constructs the **Brown–Loday–Johnson–Robertson non-abelian tensor square**
$G \otimes G$ of an arbitrary group $G$, obtained from `NonabelianExteriorSquare` by omitting the
diagonal relators $g \otimes g = 1$:

1. **Crossed-bilinear maps and universal presentation** (`IsCrossedBilinear`,
   `NonabelianTensorSquare`, `NonabelianTensorSquare.tprod`, `NonabelianTensorSquare.lift`,
   `NonabelianTensorSquare.liftEquiv`): universal group presentation
   $\mathrm{FreeGroup}(G \times G) / N_{\otimes}(G)$, functoriality `map`/`mapEquiv`,
   conjugation automorphisms `conjAut`, and commutator homomorphism
   $\kappa_G : G \otimes G \to_* G$ with image $[G, G]$.
2. **Crossed-module structure, swap involution, and Brown–Johnson–Robertson calculus**:
   $\kappa_G : G \otimes G \to_* G$ is a crossed module with $J_2(G) := \ker(\kappa_G) \le
   Z(G \otimes G)$, the swap involution `swapAut` sending $g \otimes h \mapsto (h \otimes g)^{-1}$
   gives $g \otimes h = 1 \iff h \otimes g = 1$, and the BJR identities
   $[x, h] \otimes y = (x \otimes h)(y \cdot (x \otimes h)^{-1})$,
   $y \otimes [x, h] = (y \cdot (x \otimes h))(x \otimes h)^{-1}$,
   $y \cdot (x \otimes x) = x \otimes x$, $[u, v] = \kappa_G(u) \otimes \kappa_G(v)$, and
   commuting-power multiplicativity $(x^m) \otimes (y^n) = (x \otimes y)^{mn}$ hold
   unconditionally.
3. **Diagonal subgroup $\nabla(G)$, exterior quotient, finiteness, and commutative equivalence**:
   $\nabla(G) := \langle g \otimes g \mid g \in G \rangle \le Z(G \otimes G)$ satisfies
   $(G \otimes G) / \nabla(G) \simeq_* G \wedge G$; if $N \trianglelefteq G$ satisfies
   $n \otimes g = 1$ for all $n \in N, g \in G$ then $G \otimes G \to (G/N) \otimes (G/N)$ is an
   isomorphism; for perfect $G$, $\nabla(G) = 1$, $G \otimes G \simeq_* G \wedge G$, and
   $\kappa_G$ is a universal central extension; for finite $G$, $G \otimes G$ is finite of order
   $|G \wedge G| \cdot |\nabla(G)|$; and for commutative $G$, $G \otimes G$ is commutative and
   isomorphic to $G_{\mathrm{add}} \otimes_{\mathbb{Z}} G_{\mathrm{add}}$.

## Main declarations

- `IsCrossedBilinear`, `IsCrossedAlternating.isCrossedBilinear`, `NonabelianTensorSquare`,
  `NonabelianTensorSquare.tprod`, `NonabelianTensorSquare.lift`,
  `NonabelianTensorSquare.liftEquiv`, `NonabelianTensorSquare.map`,
  `NonabelianTensorSquare.mapEquiv`, `NonabelianTensorSquare.conjAut`,
  `NonabelianTensorSquare.commutatorHom`.
- `NonabelianTensorSquare.instIsCrossedModuleCommutatorHom`,
  `NonabelianTensorSquare.ker_commutatorHom_le_center`,
  `NonabelianTensorSquare.swapAut`, `NonabelianTensorSquare.tprod_eq_one_iff_swap`,
  `NonabelianTensorSquare.tprod_commutatorElement_left`,
  `NonabelianTensorSquare.tprod_commutatorElement_right`,
  `NonabelianTensorSquare.commutatorElement_tprod_tprod`,
  `NonabelianTensorSquare.tprod_commutatorHom_eq_commutatorElement`,
  `NonabelianTensorSquare.tprod_self_mem_commutator_eq_one`,
  `NonabelianTensorSquare.tprod_zpow_zpow_of_commute`.
- `NonabelianTensorSquare.nablaSubgroup`,
  `NonabelianTensorSquare.quotientNablaEquivExteriorSquare`,
  `NonabelianTensorSquare.ker_map_quotientMk_of_forall_tprod_eq_one`,
  `NonabelianTensorSquare.nablaSubgroup_eq_bot_of_isPerfect`,
  `NonabelianTensorSquare.isUniversalCentralExtension_commutatorHom`,
  `NonabelianTensorSquare.instFinite`,
  `NonabelianTensorSquare.natCard_eq_mul_nablaSubgroup`,
  `NonabelianTensorSquare.mulEquivTensorProduct`,
  `NonabelianTensorSquare.addEquivTensorProduct`.
-/

public section

open Subgroup
open scoped commutatorElement TensorProduct

universe u w

/-! ### 1. Crossed-Bilinear Maps and Universal Presentation -/

section CrossedBilinear

variable {G Q : Type*} [Group G] [Group Q]

/-- A binary map $f : G \to G \to Q$ from a group $G$ into a group $Q$ is *crossed-bilinear* if it
satisfies the conjugated left and right derivation identities
$f(g_1 g_2, h) = f(g_1 g_2 g_1^{-1}, g_1 h g_1^{-1})\, f(g_1, h)$ and
$f(g, h_1 h_2) = f(g, h_1)\, f(h_1 g h_1^{-1}, h_1 h_2 h_1^{-1})$. -/
def IsCrossedBilinear (f : G → G → Q) : Prop :=
  (∀ g₁ g₂ h, f (g₁ * g₂) h = f (g₁ * g₂ * g₁⁻¹) (g₁ * h * g₁⁻¹) * f g₁ h) ∧
    (∀ g h₁ h₂, f g (h₁ * h₂) = f g h₁ * f (h₁ * g * h₁⁻¹) (h₁ * h₂ * h₁⁻¹))

/-- Definitional equality for `IsCrossedBilinear`. -/
lemma isCrossedBilinear_def (f : G → G → Q) :
    IsCrossedBilinear f =
      ((∀ g₁ g₂ h, f (g₁ * g₂) h = f (g₁ * g₂ * g₁⁻¹) (g₁ * h * g₁⁻¹) * f g₁ h) ∧
        (∀ g h₁ h₂, f g (h₁ * h₂) = f g h₁ * f (h₁ * g * h₁⁻¹) (h₁ * h₂ * h₁⁻¹))) := by
  rfl

/-- Unfolding equivalence characterizing `IsCrossedBilinear f`. -/
@[simp, grind =]
theorem isCrossedBilinear_iff {f : G → G → Q} :
    IsCrossedBilinear f ↔
      (∀ g₁ g₂ h, f (g₁ * g₂) h = f (g₁ * g₂ * g₁⁻¹) (g₁ * h * g₁⁻¹) * f g₁ h) ∧
        (∀ g h₁ h₂, f g (h₁ * h₂) = f g h₁ * f (h₁ * g * h₁⁻¹) (h₁ * h₂ * h₁⁻¹)) := by
  rfl

/-- Every crossed-alternating map is crossed-bilinear. -/
theorem IsCrossedAlternating.isCrossedBilinear {f : G → G → Q} (hf : IsCrossedAlternating f) :
    IsCrossedBilinear f :=
  ⟨hf.1, hf.2.1⟩

/-- Left conjugated-derivation law for a crossed-bilinear map $f : G \to G \to Q$. -/
theorem IsCrossedBilinear.map_mul_left {f : G → G → Q} (hf : IsCrossedBilinear f)
    (g₁ g₂ h : G) :
    f (g₁ * g₂) h = f (g₁ * g₂ * g₁⁻¹) (g₁ * h * g₁⁻¹) * f g₁ h :=
  hf.1 g₁ g₂ h

/-- Right conjugated-derivation law for a crossed-bilinear map $f : G \to G \to Q$. -/
theorem IsCrossedBilinear.map_mul_right {f : G → G → Q} (hf : IsCrossedBilinear f)
    (g h₁ h₂ : G) :
    f g (h₁ * h₂) = f g h₁ * f (h₁ * g * h₁⁻¹) (h₁ * h₂ * h₁⁻¹) :=
  hf.2 g h₁ h₂

/-- A crossed-bilinear map evaluates to $1$ when its first argument is $1$. -/
theorem IsCrossedBilinear.map_one_left {f : G → G → Q} (hf : IsCrossedBilinear f) (h : G) :
    f 1 h = 1 := by
  have h1 := hf.map_mul_left 1 1 h
  simp only [mul_one, inv_one, one_mul] at h1
  exact left_eq_mul.mp h1

/-- A crossed-bilinear map evaluates to $1$ when its second argument is $1$. -/
theorem IsCrossedBilinear.map_one_right {f : G → G → Q} (hf : IsCrossedBilinear f) (g : G) :
    f g 1 = 1 := by
  have h1 := hf.map_mul_right g 1 1
  simp only [mul_one, inv_one, one_mul] at h1
  exact left_eq_mul.mp h1

/-- Left-inverse rule $f(g^{-1}, h) = f(g, g^{-1} h g)^{-1}$ for a crossed-bilinear map. -/
theorem IsCrossedBilinear.map_inv_left {f : G → G → Q} (hf : IsCrossedBilinear f) (g h : G) :
    f g⁻¹ h = (f g (g⁻¹ * h * g))⁻¹ := by
  have h1 := hf.map_mul_left g g⁻¹ (g⁻¹ * h * g)
  have hconj : g * (g⁻¹ * h * g) * g⁻¹ = h := by group
  rw [mul_inv_cancel, hf.map_one_left, one_mul, hconj] at h1
  exact eq_inv_of_mul_eq_one_left h1.symm

/-- Right-inverse rule $f(g, h^{-1}) = f(h^{-1} g h, h)^{-1}$ for a crossed-bilinear map. -/
theorem IsCrossedBilinear.map_inv_right {f : G → G → Q} (hf : IsCrossedBilinear f) (g h : G) :
    f g h⁻¹ = (f (h⁻¹ * g * h) h)⁻¹ := by
  have h1 := hf.map_mul_right (h⁻¹ * g * h) h h⁻¹
  have hconj : h * (h⁻¹ * g * h) * h⁻¹ = g := by group
  rw [mul_inv_cancel, hf.map_one_right, one_mul, hconj] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

end CrossedBilinear

section Presentation

/-- Generating set of relators in $\mathrm{FreeGroup}(G \times G)$ defining the non-abelian
tensor square $G \otimes G$: left and right crossed-derivation relators. -/
@[expose]
def nonabelianTensorRelSet (G : Type*) [Group G] : Set (FreeGroup (G × G)) :=
  {x | ∃ g₁ g₂ h : G,
      x = FreeGroup.of (g₁ * g₂, h) *
        (FreeGroup.of (g₁ * g₂ * g₁⁻¹, g₁ * h * g₁⁻¹) * FreeGroup.of (g₁, h))⁻¹} ∪
    {x | ∃ g h₁ h₂ : G,
      x = FreeGroup.of (g, h₁ * h₂) *
        (FreeGroup.of (g, h₁) * FreeGroup.of (h₁ * g * h₁⁻¹, h₁ * h₂ * h₁⁻¹))⁻¹}

/-- Definitional equality for `nonabelianTensorRelSet`. -/
lemma nonabelianTensorRelSet_def (G : Type*) [Group G] :
    nonabelianTensorRelSet G =
      ({x | ∃ g₁ g₂ h : G,
          x = FreeGroup.of (g₁ * g₂, h) *
            (FreeGroup.of (g₁ * g₂ * g₁⁻¹, g₁ * h * g₁⁻¹) * FreeGroup.of (g₁, h))⁻¹} ∪
        {x | ∃ g h₁ h₂ : G,
          x = FreeGroup.of (g, h₁ * h₂) *
            (FreeGroup.of (g, h₁) * FreeGroup.of (h₁ * g * h₁⁻¹, h₁ * h₂ * h₁⁻¹))⁻¹}) := by
  rfl

/-- Membership characterization for `nonabelianTensorRelSet G`. -/
@[simp, grind =]
theorem mem_nonabelianTensorRelSet_iff {G : Type*} [Group G] {x : FreeGroup (G × G)} :
    x ∈ nonabelianTensorRelSet G ↔
      (∃ g₁ g₂ h : G,
        x = FreeGroup.of (g₁ * g₂, h) *
          (FreeGroup.of (g₁ * g₂ * g₁⁻¹, g₁ * h * g₁⁻¹) * FreeGroup.of (g₁, h))⁻¹) ∨
      (∃ g h₁ h₂ : G,
        x = FreeGroup.of (g, h₁ * h₂) *
          (FreeGroup.of (g, h₁) * FreeGroup.of (h₁ * g * h₁⁻¹, h₁ * h₂ * h₁⁻¹))⁻¹) := by
  rfl

/-- The normal subgroup of $\mathrm{FreeGroup}(G \times G)$ generated by
`nonabelianTensorRelSet G`. -/
@[expose]
def nonabelianTensorRelSubgroup (G : Type*) [Group G] : Subgroup (FreeGroup (G × G)) :=
  Subgroup.normalClosure (nonabelianTensorRelSet G)

/-- Definitional equality for `nonabelianTensorRelSubgroup`. -/
lemma nonabelianTensorRelSubgroup_def (G : Type*) [Group G] :
    nonabelianTensorRelSubgroup G = Subgroup.normalClosure (nonabelianTensorRelSet G) := by
  rfl

/-- Normality of `nonabelianTensorRelSubgroup G` in $\mathrm{FreeGroup}(G \times G)$. -/
instance NonabelianTensorSquare.instNormalRelSubgroup (G : Type*) [Group G] :
    (nonabelianTensorRelSubgroup G).Normal :=
  Subgroup.normalClosure_normal

/-- The **Brown–Loday–Johnson–Robertson non-abelian tensor square** $G \otimes G$ of a group $G$,
constructed as the quotient of $\mathrm{FreeGroup}(G \times G)$ by the normal closure of the
crossed-bilinearity relations. -/
@[expose]
def NonabelianTensorSquare (G : Type*) [Group G] : Type _ :=
  FreeGroup (G × G) ⧸ nonabelianTensorRelSubgroup G
deriving Group

end Presentation

namespace NonabelianTensorSquare

open PaperLib
open scoped IsPrecrossedModule IsCrossedModule

section Universal

variable {G Q : Type*} [Group G] [Group Q]

/-- The canonical quotient group homomorphism $\mathrm{FreeGroup}(G \times G) \to_* G \otimes G$.
-/
def mkHom : FreeGroup (G × G) →* NonabelianTensorSquare G :=
  QuotientGroup.mk' (nonabelianTensorRelSubgroup G)

/-- Pure tensor generator $g \otimes h \in G \otimes G$ associated to $g, h \in G$. -/
def tprod (g h : G) : NonabelianTensorSquare G :=
  QuotientGroup.mk (s := nonabelianTensorRelSubgroup G) (FreeGroup.of (g, h))

@[simp, grind =]
theorem mkHom_of (g h : G) : mkHom (FreeGroup.of (g, h)) = tprod g h := by
  rfl

/-- Left crossed-derivation identity $(g_1 g_2) \otimes h =
(g_1 g_2 g_1^{-1} \otimes g_1 h g_1^{-1})\, (g_1 \otimes h)$ in $G \otimes G$. -/
theorem tprod_mul_left (g₁ g₂ h : G) :
    tprod (g₁ * g₂) h = tprod (g₁ * g₂ * g₁⁻¹) (g₁ * h * g₁⁻¹) * tprod g₁ h := by
  apply mul_inv_eq_one.mp
  change QuotientGroup.mk (s := nonabelianTensorRelSubgroup G)
    (FreeGroup.of (g₁ * g₂, h) *
      (FreeGroup.of (g₁ * g₂ * g₁⁻¹, g₁ * h * g₁⁻¹) * FreeGroup.of (g₁, h))⁻¹) = 1
  exact (QuotientGroup.eq_one_iff _).mpr
    (Subgroup.subset_normalClosure (Or.inl ⟨g₁, g₂, h, rfl⟩))

/-- Right crossed-derivation identity $g \otimes (h_1 h_2) =
(g \otimes h_1)\, (h_1 g h_1^{-1} \otimes h_1 h_2 h_1^{-1})$ in $G \otimes G$. -/
theorem tprod_mul_right (g h₁ h₂ : G) :
    tprod g (h₁ * h₂) = tprod g h₁ * tprod (h₁ * g * h₁⁻¹) (h₁ * h₂ * h₁⁻¹) := by
  apply mul_inv_eq_one.mp
  change QuotientGroup.mk (s := nonabelianTensorRelSubgroup G)
    (FreeGroup.of (g, h₁ * h₂) *
      (FreeGroup.of (g, h₁) * FreeGroup.of (h₁ * g * h₁⁻¹, h₁ * h₂ * h₁⁻¹))⁻¹) = 1
  exact (QuotientGroup.eq_one_iff _).mpr
    (Subgroup.subset_normalClosure (Or.inr ⟨g, h₁, h₂, rfl⟩))

/-- The canonical pairing `tprod : G → G → NonabelianTensorSquare G` is crossed-bilinear. -/
theorem isCrossedBilinear_tprod : IsCrossedBilinear (tprod (G := G)) :=
  ⟨tprod_mul_left, tprod_mul_right⟩

@[simp, grind =]
theorem tprod_one_left (h : G) : tprod (1 : G) h = 1 :=
  isCrossedBilinear_tprod.map_one_left h

@[simp, grind =]
theorem tprod_one_right (g : G) : tprod g (1 : G) = 1 :=
  isCrossedBilinear_tprod.map_one_right g

/-- Left-inverse expansion $g^{-1} \otimes h = (g \otimes g^{-1} h g)^{-1}$ in $G \otimes G$. -/
theorem tprod_inv_left (g h : G) : tprod g⁻¹ h = (tprod g (g⁻¹ * h * g))⁻¹ :=
  isCrossedBilinear_tprod.map_inv_left g h

/-- Right-inverse expansion $g \otimes h^{-1} = (h^{-1} g h \otimes h)^{-1}$ in $G \otimes G$. -/
theorem tprod_inv_right (g h : G) : tprod g h⁻¹ = (tprod (h⁻¹ * g * h) h)⁻¹ :=
  isCrossedBilinear_tprod.map_inv_right g h

private theorem relSubgroup_le_ker_lift {f : G → G → Q} (hf : IsCrossedBilinear f) :
    nonabelianTensorRelSubgroup G ≤ (FreeGroup.lift (fun p : G × G ↦ f p.1 p.2)).ker := by
  apply Subgroup.normalClosure_le_normal
  rintro x (⟨g₁, g₂, h, rfl⟩ | ⟨g, h₁, h₂, rfl⟩)
  · change FreeGroup.lift (fun p : G × G ↦ f p.1 p.2) _ = 1
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    exact mul_inv_eq_one.mpr (hf.map_mul_left g₁ g₂ h)
  · change FreeGroup.lift (fun p : G × G ↦ f p.1 p.2) _ = 1
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    exact mul_inv_eq_one.mpr (hf.map_mul_right g h₁ h₂)

/-- Universal property of the non-abelian tensor square: any crossed-bilinear map
$f : G \to G \to Q$ descends to a group homomorphism $(G \otimes G) \to_* Q$. -/
def lift (f : G → G → Q) (hf : IsCrossedBilinear f) : NonabelianTensorSquare G →* Q :=
  QuotientGroup.lift (nonabelianTensorRelSubgroup G)
    (FreeGroup.lift (fun p : G × G ↦ f p.1 p.2)) (relSubgroup_le_ker_lift hf)

@[simp, grind =]
theorem lift_tprod (f : G → G → Q) (hf : IsCrossedBilinear f) (g h : G) :
    lift f hf (tprod g h) = f g h := by
  change QuotientGroup.lift (nonabelianTensorRelSubgroup G)
    (FreeGroup.lift (fun p : G × G ↦ f p.1 p.2)) (relSubgroup_le_ker_lift hf)
    (QuotientGroup.mk (FreeGroup.of (g, h))) = f g h
  rw [QuotientGroup.lift_mk, FreeGroup.lift_apply_of]

/-- Two group homomorphisms out of $G \otimes G$ are equal if they agree on all generators
$g_1 \otimes g_2$. -/
@[ext]
theorem hom_ext {Φ Ψ : NonabelianTensorSquare G →* Q}
    (h : ∀ g₁ g₂ : G, Φ (tprod g₁ g₂) = Ψ (tprod g₁ g₂)) : Φ = Ψ := by
  ext x
  refine QuotientGroup.induction_on x fun z ↦ ?_
  exact DFunLike.congr_fun
    (FreeGroup.ext_hom (Φ.comp mkHom) (Ψ.comp mkHom) fun p ↦ h p.1 p.2) z

/-- Group homomorphisms out of $G \otimes G$ agree iff they agree on all generators. -/
theorem hom_eq_iff {Φ Ψ : NonabelianTensorSquare G →* Q} :
    Φ = Ψ ↔ ∀ g₁ g₂ : G, Φ (tprod g₁ g₂) = Ψ (tprod g₁ g₂) :=
  ⟨fun h g₁ g₂ ↦ by rw [h], hom_ext⟩

/-- Uniqueness in the universal property of $G \otimes G$. -/
theorem lift_unique {f : G → G → Q} (hf : IsCrossedBilinear f)
    {Φ : NonabelianTensorSquare G →* Q} (hΦ : ∀ g h : G, Φ (tprod g h) = f g h) :
    Φ = lift f hf :=
  hom_ext fun g h ↦ by rw [hΦ, lift_tprod]

private theorem isCrossedBilinear_comp_tprod (Φ : NonabelianTensorSquare G →* Q) :
    IsCrossedBilinear (fun g h : G ↦ Φ (tprod g h)) :=
  ⟨fun g₁ g₂ h ↦ by dsimp only; rw [tprod_mul_left, map_mul],
    fun g h₁ h₂ ↦ by dsimp only; rw [tprod_mul_right, map_mul]⟩

/-- Equivalence between group homomorphisms $(G \otimes G) \to_* Q$ and crossed-bilinear maps
$G \to G \to Q$. -/
def liftEquiv :
    (NonabelianTensorSquare G →* Q) ≃ {f : G → G → Q // IsCrossedBilinear f} where
  toFun Φ := ⟨fun g h ↦ Φ (tprod g h), isCrossedBilinear_comp_tprod Φ⟩
  invFun f := lift f.1 f.2
  left_inv Φ := (lift_unique (isCrossedBilinear_comp_tprod Φ) fun _ _ ↦ rfl).symm
  right_inv f := Subtype.ext <| funext₂ fun g h ↦ lift_tprod f.1 f.2 g h

@[simp, grind =]
theorem liftEquiv_apply_coe (Φ : NonabelianTensorSquare G →* Q) (g h : G) :
    (liftEquiv Φ : G → G → Q) g h = Φ (tprod g h) := by rfl

@[simp, grind =]
theorem liftEquiv_symm_apply (f : {f : G → G → Q // IsCrossedBilinear f}) :
    liftEquiv.symm f = lift f.1 f.2 := by rfl

end Universal

section Functoriality

variable {G H K : Type*} [Group G] [Group H] [Group K]

private theorem isCrossedBilinear_tprod_comp (φ : G →* H) :
    IsCrossedBilinear (fun g h : G ↦ tprod (φ g) (φ h)) := by
  refine ⟨fun g₁ g₂ h ↦ ?_, fun g h₁ h₂ ↦ ?_⟩
  · dsimp only; rw [map_mul, tprod_mul_left]; simp only [map_mul, map_inv]
  · dsimp only; rw [map_mul, tprod_mul_right]; simp only [map_mul, map_inv]

/-- Functorial group homomorphism $(G \otimes G) \to_* (H \otimes H)$ induced by a group
homomorphism $\varphi : G \to_* H$, sending $g \otimes h \mapsto \varphi(g) \otimes \varphi(h)$.
-/
def map (φ : G →* H) : NonabelianTensorSquare G →* NonabelianTensorSquare H :=
  lift (fun g h ↦ tprod (φ g) (φ h)) (isCrossedBilinear_tprod_comp φ)

@[simp, grind =]
theorem map_tprod (φ : G →* H) (g h : G) :
    map φ (tprod g h) = tprod (φ g) (φ h) :=
  lift_tprod _ _ g h

@[simp]
theorem map_id :
    map (MonoidHom.id G) = MonoidHom.id (NonabelianTensorSquare G) := by
  ext g h; simp

/-- Functoriality of `map` with respect to composition of group homomorphisms. -/
theorem map_comp (ψ : H →* K) (φ : G →* H) :
    map (ψ.comp φ) = (map ψ).comp (map φ) := by
  ext g h; simp

@[simp]
theorem map_comp_apply (ψ : H →* K) (φ : G →* H) (x : NonabelianTensorSquare G) :
    map ψ (map φ x) = map (ψ.comp φ) x :=
  (DFunLike.congr_fun (map_comp ψ φ) x).symm

/-- A surjective group homomorphism $\varphi : G \to_* H$ induces a surjective homomorphism
$G \otimes G \to_* H \otimes H$. -/
theorem map_surjective {φ : G →* H} (hφ : Function.Surjective φ) :
    Function.Surjective (map φ) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff]
  rintro y -
  refine QuotientGroup.induction_on y fun z ↦ ?_
  change mkHom z ∈ (map φ).range
  refine FreeGroup.induction_on z ?_ ?_ ?_ ?_
  · rw [map_one]; exact (map φ).range.one_mem
  · rintro ⟨h₁, h₂⟩
    obtain ⟨g₁, rfl⟩ := hφ h₁
    obtain ⟨g₂, rfl⟩ := hφ h₂
    exact ⟨tprod g₁ g₂, map_tprod φ g₁ g₂⟩
  · rintro ⟨h₁, h₂⟩ ih
    rw [map_inv]; exact (map φ).range.inv_mem ih
  · intro z₁ z₂ ih₁ ih₂
    rw [map_mul]; exact (map φ).range.mul_mem ih₁ ih₂

/-- Group isomorphism $(G \otimes G) \simeq_* (H \otimes H)$ induced by $e : G \simeq_* H$. -/
def mapEquiv (e : G ≃* H) : NonabelianTensorSquare G ≃* NonabelianTensorSquare H :=
  { map e.toMonoidHom with
    invFun := map e.symm.toMonoidHom
    left_inv := fun x ↦ by simp
    right_inv := fun y ↦ by simp }

@[simp, grind =]
theorem mapEquiv_apply (e : G ≃* H) (x : NonabelianTensorSquare G) :
    mapEquiv e x = map e.toMonoidHom x := by rfl

@[simp]
theorem mapEquiv_symm (e : G ≃* H) : (mapEquiv e).symm = mapEquiv e.symm := by rfl

@[simp]
theorem mapEquiv_refl :
    mapEquiv (MulEquiv.refl G) = MulEquiv.refl (NonabelianTensorSquare G) := by
  ext x; change map (MonoidHom.id G) x = x; simp

/-- Transitivity of `mapEquiv` under composition of group isomorphisms. -/
theorem mapEquiv_trans (e₁ : G ≃* H) (e₂ : H ≃* K) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁).trans (mapEquiv e₂) := by
  ext x; simp

/-- Left conjugation action of $G$ on $G \otimes G$ as a group homomorphism
$G \to_* \mathrm{MulAut}(G \otimes G)$. -/
def conjAut : G →* MulAut (NonabelianTensorSquare G) where
  toFun x := mapEquiv (MulAut.conj x)
  map_one' := by rw [map_one, MulAut.one_def, mapEquiv_refl, ← MulAut.one_def]
  map_mul' x y := by rw [map_mul, MulAut.mul_def, MulAut.mul_def, mapEquiv_trans]

/-- Action of `conjAut x` on a pure generator $g \otimes h$. -/
@[simp, grind =]
theorem conjAut_apply_tprod (x g h : G) :
    conjAut x (tprod g h) = tprod (x * g * x⁻¹) (x * h * x⁻¹) := by
  simp [conjAut, MulAut.conj_apply]

end Functoriality

section Commutator

variable {G H : Type*} [Group G] [Group H]

/-- The canonical commutator homomorphism $\kappa_G : (G \otimes G) \to_* G$ sending each
generator $g \otimes h$ to $[g, h] = g h g^{-1} h^{-1}$. -/
def commutatorHom : NonabelianTensorSquare G →* G :=
  lift (fun g h ↦ ⁅g, h⁆) isCrossedAlternating_commutator.isCrossedBilinear

@[simp, grind =]
theorem commutatorHom_tprod (g h : G) :
    commutatorHom (tprod g h) = ⁅g, h⁆ :=
  lift_tprod _ _ g h

/-- Naturality of `commutatorHom` with respect to any homomorphism $\varphi : G \to_* H$. -/
theorem map_comp_commutatorHom (φ : G →* H) :
    φ.comp commutatorHom = commutatorHom.comp (map φ) := by
  ext g h; simp

/-- The image of $\kappa_G : (G \otimes G) \to_* G$ equals the commutator subgroup $[G, G]$. -/
theorem range_commutatorHom : (commutatorHom (G := G)).range = commutator G := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    refine QuotientGroup.induction_on x fun z ↦ ?_
    change commutatorHom (mkHom z) ∈ commutator G
    refine FreeGroup.induction_on z ?_ ?_ ?_ ?_
    · rw [map_one, map_one]; exact (commutator G).one_mem
    · rintro ⟨g, h⟩
      rw [mkHom_of, commutatorHom_tprod, _root_.commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)
    · rintro ⟨g, h⟩ ih
      rw [map_inv, map_inv]; exact (commutator G).inv_mem ih
    · intro z₁ z₂ ih₁ ih₂
      rw [map_mul, map_mul]; exact (commutator G).mul_mem ih₁ ih₂
  · rw [_root_.commutator_def, Subgroup.commutator_le]
    rintro g₁ - g₂ -
    exact ⟨tprod g₁ g₂, commutatorHom_tprod g₁ g₂⟩

/-- When $G$ is perfect, $\kappa_G : (G \otimes G) \to_* G$ is surjective. -/
theorem commutatorHom_surjective_of_isPerfect [Group.IsPerfect G] :
    Function.Surjective (commutatorHom (G := G)) := by
  rw [← MonoidHom.range_eq_top, range_commutatorHom, Group.IsPerfect.commutator_eq_top]

end Commutator

/-! ### 2. Crossed Module Structure, Swap Involution, and BJR Calculus -/

section CrossedModuleAndBJR

variable {G : Type*} [Group G]

/-- Canonical conjugation action of $G$ on `NonabelianTensorSquare G` via `conjAut`. -/
instance instMulDistribMulAction : MulDistribMulAction G (NonabelianTensorSquare G) where
  smul g x := conjAut g x
  one_smul x := by change conjAut (1 : G) x = x; rw [map_one, MulAut.one_apply]
  mul_smul g₁ g₂ x := by
    change conjAut (g₁ * g₂) x = conjAut g₁ (conjAut g₂ x); rw [map_mul, MulAut.mul_apply]
  smul_one g := map_one (conjAut g)
  smul_mul g x y := map_mul (conjAut g) x y

/-- Scalar multiplication by $g : G$ on `NonabelianTensorSquare G` is `conjAut g`. -/
theorem smul_def (g : G) (x : NonabelianTensorSquare G) : g • x = conjAut g x := by rfl

/-- Action of $g : G$ on `tprod x y` conjugates both factors by $g$. -/
@[simp, grind =]
theorem smul_tprod (g x y : G) :
    g • tprod x y = tprod (g * x * g⁻¹) (g * y * g⁻¹) :=
  conjAut_apply_tprod g x y

/-- `commutatorHom : NonabelianTensorSquare G →* G` is a precrossed module under conjugation. -/
instance instIsPrecrossedModuleCommutatorHom : IsPrecrossedModule (commutatorHom (G := G)) where
  bdy_smul g t := DFunLike.congr_fun (hom_ext fun x y ↦ by
    change commutatorHom (conjAut g (tprod x y)) = g * commutatorHom (tprod x y) * g⁻¹
    rw [conjAut_apply_tprod, commutatorHom_tprod, commutatorHom_tprod,
      conjugate_commutatorElement] :
    commutatorHom.comp (conjAut g).toMonoidHom = (MulAut.conj g).toMonoidHom.comp commutatorHom) t

private lemma tprod_mul_left_smul (g₁ g₂ h : G) :
    tprod (g₁ * g₂) h = (g₁ • tprod g₂ h) * tprod g₁ h := by rw [tprod_mul_left, smul_tprod]

private lemma tprod_mul_right_smul (g h₁ h₂ : G) :
    tprod g (h₁ * h₂) = tprod g h₁ * (h₁ • tprod g h₂) := by rw [tprod_mul_right, smul_tprod]

/-- Double-conjugation identity in $G \otimes G$:
$((x y) \cdot (a \otimes b))(x \otimes y) = (x \otimes y)((y x) \cdot (a \otimes b))$. -/
theorem smul_tprod_mul_tprod_eq (x y a b : G) :
    ((x * y) • tprod a b) * tprod x y = tprod x y * ((y * x) • tprod a b) := by
  refine mul_left_cancel (a := x • tprod a y) (mul_right_cancel (b := y • tprod x b) ?_)
  calc (x • tprod a y) * (((x * y) • tprod a b) * tprod x y) * (y • tprod x b)
      = ((x • tprod a y) * (x • y • tprod a b)) * (tprod x y * (y • tprod x b)) := by
        rw [mul_smul]; group
    _ = (x • tprod a (y * b)) * tprod x (y * b) := by
        rw [← smul_mul', ← tprod_mul_right_smul a y b, ← tprod_mul_right_smul x y b]
    _ = tprod (x * a) y * (y • tprod (x * a) b) := by
        rw [← tprod_mul_left_smul x a (y * b), tprod_mul_right_smul (x * a) y b]
    _ = ((x • tprod a y) * tprod x y) * (((y * x) • tprod a b) * (y • tprod x b)) := by
        rw [tprod_mul_left_smul x a y, tprod_mul_left_smul x a b, smul_mul', smul_smul]
    _ = (x • tprod a y) * (tprod x y * ((y * x) • tprod a b)) * (y • tprod x b) := by group

private lemma peiffer_tprod_tprod (x y u v : G) :
    commutatorHom (tprod x y) • tprod u v = tprod x y * tprod u v * (tprod x y)⁻¹ := by
  have h1 := smul_tprod_mul_tprod_eq x y ((y * x)⁻¹ * u * (y * x)) ((y * x)⁻¹ * v * (y * x))
  have ht : tprod ((y * x)⁻¹ * u * (y * x)) ((y * x)⁻¹ * v * (y * x)) =
      (y * x)⁻¹ • tprod u v := by rw [smul_tprod, inv_inv]
  have hcomm : (x * y) * (y * x)⁻¹ = commutatorHom (tprod x y) := by
    rw [commutatorHom_tprod, commutatorElement_def]; group
  rw [ht, smul_inv_smul, smul_smul, hcomm] at h1
  exact eq_mul_inv_of_mul_eq h1

/-- Brown–Loday theorem: `commutatorHom : NonabelianTensorSquare G →* G` is a crossed module. -/
instance instIsCrossedModuleCommutatorHom : IsCrossedModule (commutatorHom (G := G)) where
  peiffer t s := DFunLike.congr_fun (DFunLike.congr_fun
    (hom_ext fun x y ↦ MulEquiv.ext fun w ↦ DFunLike.congr_fun
      (hom_ext (G := G) fun u v ↦ peiffer_tprod_tprod x y u v :
        (conjAut (commutatorHom (tprod x y))).toMonoidHom =
          (MulAut.conj (tprod x y)).toMonoidHom) w :
      conjAut.comp (commutatorHom (G := G)) = MulAut.conj (G := NonabelianTensorSquare G)) t) s

/-- The kernel $J_2(G) = \ker(\kappa_G)$ is central in $G \otimes G$. -/
theorem ker_commutatorHom_le_center :
    (commutatorHom (G := G)).ker ≤ Subgroup.center (NonabelianTensorSquare G) :=
  IsCrossedModule.ker_le_center

/-- Canonical isomorphism $\pi_1(\kappa_G) \simeq_* G^{\mathrm{ab}}$. -/
def piOneCommutatorHomMulEquiv :
    IsPrecrossedModule.PiOne (commutatorHom (G := G)) ≃* Group.Abelianization G :=
  QuotientGroup.quotientMulEquivOfEq (range_commutatorHom (G := G))

private lemma isCrossedBilinear_swap :
    IsCrossedBilinear (fun g h : G ↦ (tprod h g)⁻¹) :=
  ⟨fun g₁ g₂ h ↦ by dsimp only; rw [tprod_mul_right, mul_inv_rev],
   fun g h₁ h₂ ↦ by dsimp only; rw [tprod_mul_left, mul_inv_rev]⟩

/-- The involutive swap automorphism $\sigma : G \otimes G \xrightarrow{\sim} G \otimes G$
sending $g \otimes h \mapsto (h \otimes g)^{-1}$. -/
def swapAut : NonabelianTensorSquare G ≃* NonabelianTensorSquare G :=
  let φ : NonabelianTensorSquare G →* NonabelianTensorSquare G :=
    lift (fun g h ↦ (tprod h g)⁻¹) isCrossedBilinear_swap
  { φ with
    invFun := φ
    left_inv := fun x ↦ by
      change (φ.comp φ) x = x
      have hid : φ.comp φ = MonoidHom.id (NonabelianTensorSquare G) := by
        ext g h
        dsimp only [MonoidHom.comp_apply, MonoidHom.id_apply, φ]
        rw [lift_tprod, map_inv, lift_tprod, inv_inv]
      exact DFunLike.congr_fun hid x
    right_inv := fun x ↦ by
      change (φ.comp φ) x = x
      have hid : φ.comp φ = MonoidHom.id (NonabelianTensorSquare G) := by
        ext g h
        dsimp only [MonoidHom.comp_apply, MonoidHom.id_apply, φ]
        rw [lift_tprod, map_inv, lift_tprod, inv_inv]
      exact DFunLike.congr_fun hid x }

@[simp, grind =]
theorem swapAut_tprod (g h : G) : swapAut (tprod g h) = (tprod h g)⁻¹ :=
  lift_tprod (fun g h ↦ (tprod h g)⁻¹) isCrossedBilinear_swap g h

/-- Vanishing symmetry in $G \otimes G$: $g \otimes h = 1$ if and only if $h \otimes g = 1$. -/
theorem tprod_eq_one_iff_swap (g h : G) : tprod g h = 1 ↔ tprod h g = 1 := by
  constructor <;> intro eq1
  · have h2 := congrArg swapAut eq1
    simpa [swapAut_tprod] using h2
  · have h2 := congrArg swapAut eq1
    simpa [swapAut_tprod] using h2

/-- BJR inverse rule: $x \cdot (x^{-1} \otimes h) = (x \otimes h)^{-1}$. -/
theorem tprod_inv_left_smul (x h : G) : x • tprod x⁻¹ h = (tprod x h)⁻¹ := by
  have h1 : x * x⁻¹ * x⁻¹ = x⁻¹ := by group
  have h2 : x⁻¹ * (x * h * x⁻¹) * x = h := by group
  rw [smul_tprod, h1, tprod_inv_left, h2]

/-- BJR inverse rule: $h \cdot (x \otimes h^{-1}) = (x \otimes h)^{-1}$. -/
theorem tprod_inv_right_smul (x h : G) : h • tprod x h⁻¹ = (tprod x h)⁻¹ := by
  have h1 : h * h⁻¹ * h⁻¹ = h⁻¹ := by group
  have h2 : h⁻¹ * (h * x * h⁻¹) * h = x := by group
  rw [smul_tprod, h1, tprod_inv_right, h2]

/-- BJR commutator-left rule: $[x, h] \otimes y = (x \otimes h)(y \cdot (x \otimes h)^{-1})$. -/
theorem tprod_commutatorElement_left (x h y : G) :
    tprod ⁅x, h⁆ y = tprod x h * (y • (tprod x h)⁻¹) := by
  have hA : tprod x (y * h) = tprod x y * (y • tprod x h) := tprod_mul_right_smul x y h
  have hB : tprod x (y * h) = tprod x h * tprod (h * x * h⁻¹) y := by
    have hyh : y * h = h * (h⁻¹ * y * h) := by group
    rw [hyh, tprod_mul_right_smul, smul_tprod]
    have hconj : h * (h⁻¹ * y * h) * h⁻¹ = y := by group
    rw [hconj]
  have hAB := hB.symm.trans hA
  have hsolve : tprod x h * (y • (tprod x h)⁻¹) =
      (tprod x h * (tprod (h * x * h⁻¹) y)⁻¹ * (tprod x h)⁻¹) * tprod x y := by
    rw [smul_inv']
    symm
    apply eq_of_mul_inv_eq_one
    calc (tprod x h * (tprod (h * x * h⁻¹) y)⁻¹ * (tprod x h)⁻¹) * tprod x y *
          (tprod x h * (y • tprod x h)⁻¹)⁻¹
        = (tprod x h * (tprod (h * x * h⁻¹) y)⁻¹ * (tprod x h)⁻¹) * tprod x y *
            (y • tprod x h) * (tprod x h)⁻¹ := by group
      _ = tprod x h * (tprod (h * x * h⁻¹) y)⁻¹ * (tprod x h)⁻¹ * (tprod x h *
            tprod (h * x * h⁻¹) y) * (tprod x h)⁻¹ := by rw [hAB]; group
      _ = 1 := by group
  have hpeiff : tprod x h * (tprod (h * x * h⁻¹) y)⁻¹ * (tprod x h)⁻¹ =
      x • tprod (h * x⁻¹ * h⁻¹) y := by
    have hp := IsCrossedModule.peiffer (bdy := commutatorHom)
      (tprod x h) (tprod (h * x * h⁻¹) y)⁻¹
    rw [commutatorHom_tprod] at hp
    have hinv : (tprod (h * x * h⁻¹) y)⁻¹ =
        (h * x * h⁻¹) • tprod (h * x⁻¹ * h⁻¹) y := by
      have hi := tprod_inv_left_smul (h * x * h⁻¹) y
      have hheq : (h * x * h⁻¹)⁻¹ = h * x⁻¹ * h⁻¹ := by group
      rw [hheq] at hi
      exact hi.symm
    rw [← hp, hinv, smul_smul]
    have hmul : ⁅x, h⁆ * (h * x * h⁻¹) = x := by rw [commutatorElement_def]; group
    rw [hmul]
  rw [hsolve, hpeiff, ← tprod_mul_left_smul]
  have hcomm : x * (h * x⁻¹ * h⁻¹) = ⁅x, h⁆ := by rw [commutatorElement_def]; group
  rw [hcomm]

/-- BJR commutator-right rule: $y \otimes [x, h] = (y \cdot (x \otimes h))(x \otimes h)^{-1}$. -/
theorem tprod_commutatorElement_right (y x h : G) :
    tprod y ⁅x, h⁆ = (y • tprod x h) * (tprod x h)⁻¹ := by
  have hA : tprod (y * x) h = (y • tprod x h) * tprod y h := tprod_mul_left_smul y x h
  have hB : tprod (y * x) h = tprod y (x * h * x⁻¹) * tprod x h := by
    have hyx : y * x = x * (x⁻¹ * y * x) := by group
    rw [hyx, tprod_mul_left_smul, smul_tprod]
    have hconj : x * (x⁻¹ * y * x) * x⁻¹ = y := by group
    rw [hconj]
  have hAB := hB.symm.trans hA
  have hsolve : (y • tprod x h) * (tprod x h)⁻¹ =
      tprod y (x * h * x⁻¹) * (tprod x h * (tprod y h)⁻¹ * (tprod x h)⁻¹) := by
    calc (y • tprod x h) * (tprod x h)⁻¹
        = ((y • tprod x h) * tprod y h) * (tprod y h)⁻¹ * (tprod x h)⁻¹ := by group
      _ = (tprod y (x * h * x⁻¹) * tprod x h) * (tprod y h)⁻¹ * (tprod x h)⁻¹ := by rw [hAB]
      _ = tprod y (x * h * x⁻¹) * (tprod x h * (tprod y h)⁻¹ * (tprod x h)⁻¹) := by group
  have hpeiff : tprod x h * (tprod y h)⁻¹ * (tprod x h)⁻¹ =
      (x * h * x⁻¹) • tprod y h⁻¹ := by
    have hp := IsCrossedModule.peiffer (bdy := commutatorHom) (tprod x h) (tprod y h)⁻¹
    rw [commutatorHom_tprod] at hp
    have hinv : (tprod y h)⁻¹ = h • tprod y h⁻¹ := (tprod_inv_right_smul y h).symm
    rw [← hp, hinv, smul_smul]
    have hmul : ⁅x, h⁆ * h = x * h * x⁻¹ := by rw [commutatorElement_def]; group
    rw [hmul]
  rw [hsolve, hpeiff, ← tprod_mul_right_smul]
  have hcomm : (x * h * x⁻¹) * h⁻¹ = ⁅x, h⁆ := by rw [commutatorElement_def]
  rw [hcomm]

/-- Diagonal elements $x \otimes x$ are invariant under the conjugation action of $G$. -/
theorem smul_tprod_self (y x : G) : y • tprod x x = tprod x x := by
  have h := tprod_commutatorElement_left x x y
  rw [commutatorElement_self, tprod_one_left] at h
  have hinv : (y • (tprod x x)⁻¹) = (tprod x x)⁻¹ := eq_inv_of_mul_eq_one_right h.symm
  rw [smul_inv'] at hinv
  exact inv_inj.mp hinv

/-- BJR commutator formula on pure generators:
$[x \otimes h, y \otimes k] = [x, h] \otimes [y, k]$. -/
theorem commutatorElement_tprod_tprod (x h y k : G) :
    ⁅tprod x h, tprod y k⁆ = tprod ⁅x, h⁆ ⁅y, k⁆ := by
  have hp := IsCrossedModule.peiffer (bdy := commutatorHom) (tprod x h) (tprod y k)
  rw [commutatorHom_tprod] at hp
  calc ⁅tprod x h, tprod y k⁆
      = (tprod x h * tprod y k * (tprod x h)⁻¹) * (tprod y k)⁻¹ := by
        rw [commutatorElement_def]
    _ = (⁅x, h⁆ • tprod y k) * (tprod y k)⁻¹ := by rw [hp]
    _ = tprod ⁅x, h⁆ ⁅y, k⁆ := (tprod_commutatorElement_right ⁅x, h⁆ y k).symm

/-- For all elements $u, v \in G \otimes G$, $[u, v] = \kappa_G(u) \otimes \kappa_G(v)$. -/
theorem tprod_commutatorHom_eq_commutatorElement (u v : NonabelianTensorSquare G) :
    tprod (commutatorHom u) (commutatorHom v) = ⁅u, v⁆ := by
  have step1 : ∀ (x h : G) (v : NonabelianTensorSquare G),
      tprod (commutatorHom (tprod x h)) (commutatorHom v) = ⁅tprod x h, v⁆ := by
    intro x h v
    refine QuotientGroup.induction_on v fun z ↦ ?_
    change tprod (commutatorHom (tprod x h)) (commutatorHom (mkHom z)) = ⁅tprod x h, mkHom z⁆
    refine FreeGroup.induction_on z ?_ ?_ ?_ ?_
    · simp
    · rintro ⟨y, k⟩
      rw [mkHom_of, commutatorHom_tprod, commutatorHom_tprod, commutatorElement_tprod_tprod]
    · rintro ⟨y, k⟩ _
      rw [map_inv, map_inv, commutatorHom_tprod]
      have hp2 := IsCrossedModule.peiffer (bdy := commutatorHom) (tprod x h) (tprod y k)⁻¹
      rw [commutatorHom_tprod] at hp2
      have hc : ⁅tprod x h, (tprod y k)⁻¹⁆ = (⁅x, h⁆ • (tprod y k)⁻¹) * tprod y k := by
        rw [commutatorElement_def, inv_inv, ← hp2]
      rw [mkHom_of, commutatorHom_tprod, hc]
      calc tprod ⁅x, h⁆ ⁅y, k⁆⁻¹
          = (tprod (⁅y, k⁆⁻¹ * ⁅x, h⁆ * ⁅y, k⁆) ⁅y, k⁆)⁻¹ := tprod_inv_right ⁅x, h⁆ ⁅y, k⁆
        _ = (((⁅y, k⁆⁻¹ * ⁅x, h⁆ * ⁅y, k⁆) • tprod y k) * (tprod y k)⁻¹)⁻¹ := by
            rw [tprod_commutatorElement_right]
        _ = tprod y k * ((⁅y, k⁆⁻¹ * ⁅x, h⁆ * ⁅y, k⁆) • tprod y k)⁻¹ := by group
        _ = tprod y k * (⁅y, k⁆⁻¹ • (⁅x, h⁆ • (⁅y, k⁆ • tprod y k))⁻¹) := by
            rw [← smul_inv', ← smul_smul, ← smul_smul, smul_inv', smul_inv']
        _ = tprod y k * (⁅y, k⁆⁻¹ • (⁅x, h⁆ • tprod y k)⁻¹) := by
            have hfix : ⁅y, k⁆ • tprod y k = tprod y k := by
              have hpi := IsCrossedModule.peiffer (bdy := commutatorHom) (tprod y k) (tprod y k)
              rw [commutatorHom_tprod] at hpi
              rw [hpi]; group
            rw [hfix]
        _ = tprod y k * ((tprod y k)⁻¹ * (⁅x, h⁆ • tprod y k)⁻¹ * tprod y k) := by
            have hbi := IsCrossedModule.bdy_inv_smul (bdy := commutatorHom)
              (tprod y k) (⁅x, h⁆ • tprod y k)⁻¹
            rw [commutatorHom_tprod] at hbi
            rw [hbi]
        _ = (⁅x, h⁆ • tprod y k)⁻¹ * tprod y k := by group
        _ = (⁅x, h⁆ • (tprod y k)⁻¹) * tprod y k := by rw [smul_inv']
    · intro z₁ z₂ ih₁ ih₂
      rw [map_mul, map_mul, tprod_mul_right]
      have hright : tprod (commutatorHom (mkHom z₁) * commutatorHom (tprod x h) *
            (commutatorHom (mkHom z₁))⁻¹) (commutatorHom (mkHom z₁) * commutatorHom (mkHom z₂) *
            (commutatorHom (mkHom z₁))⁻¹) =
          commutatorHom (mkHom z₁) • tprod (commutatorHom (tprod x h))
            (commutatorHom (mkHom z₂)) := by
        rw [smul_tprod]
      rw [hright, ih₁, ih₂]
      have hp := IsCrossedModule.peiffer (bdy := commutatorHom) (mkHom z₁) ⁅tprod x h, mkHom z₂⁆
      rw [hp]
      simp only [commutatorElement_def]
      group
  refine QuotientGroup.induction_on u fun z ↦ ?_
  change tprod (commutatorHom (mkHom z)) (commutatorHom v) = ⁅mkHom z, v⁆
  refine FreeGroup.induction_on z ?_ ?_ ?_ ?_
  · simp
  · rintro ⟨x, h⟩
    exact step1 x h v
  · rintro ⟨x, h⟩ _
    rw [map_inv, map_inv]
    have hx := step1 x h v
    rw [tprod_inv_left]
    have hpe : (commutatorHom (tprod x h))⁻¹ • ⁅tprod x h, v⁆⁻¹ =
        (tprod x h)⁻¹ * ⁅tprod x h, v⁆⁻¹ * tprod x h :=
      IsCrossedModule.bdy_inv_smul (bdy := commutatorHom) (tprod x h) ⁅tprod x h, v⁆⁻¹
    calc (tprod (commutatorHom (tprod x h))
            ((commutatorHom (tprod x h))⁻¹ * commutatorHom v * commutatorHom (tprod x h)))⁻¹
        = (tprod (commutatorHom (tprod x h))
            (commutatorHom ((commutatorHom (tprod x h))⁻¹ • v)))⁻¹ := by
            rw [IsPrecrossedModule.bdy_inv_smul (bdy := commutatorHom)]
      _ = ((commutatorHom (tprod x h))⁻¹ •
            tprod (commutatorHom (tprod x h)) (commutatorHom v))⁻¹ := by
            rw [IsPrecrossedModule.bdy_inv_smul (bdy := commutatorHom), smul_tprod]
            have hconj1 : (commutatorHom (tprod x h))⁻¹ * commutatorHom (tprod x h) *
                commutatorHom (tprod x h) = commutatorHom (tprod x h) := by group
            rw [inv_inv, hconj1]
      _ = (commutatorHom (tprod x h))⁻¹ • ⁅tprod x h, v⁆⁻¹ := by
            rw [hx, smul_inv']
      _ = (tprod x h)⁻¹ * ⁅tprod x h, v⁆⁻¹ * tprod x h := hpe
      _ = ⁅(tprod x h)⁻¹, v⁆ := by simp only [commutatorElement_def]; group
  · intro z₁ z₂ ih₁ ih₂
    rw [map_mul, map_mul, tprod_mul_left]
    have hleft : tprod (commutatorHom (mkHom z₁) * commutatorHom (mkHom z₂) *
          (commutatorHom (mkHom z₁))⁻¹) (commutatorHom (mkHom z₁) * commutatorHom v *
          (commutatorHom (mkHom z₁))⁻¹) =
        commutatorHom (mkHom z₁) • tprod (commutatorHom (mkHom z₂)) (commutatorHom v) := by
      rw [smul_tprod]
    rw [hleft, ih₂, ih₁]
    have hp := IsCrossedModule.peiffer (bdy := commutatorHom) (mkHom z₁) ⁅mkHom z₂, v⁆
    rw [hp]
    simp only [commutatorElement_def]
    group

/-- Every element in the commutator subgroup $[G, G]$ has trivial diagonal tensor:
$x \in [G, G] \implies x \otimes x = 1$. -/
theorem tprod_self_mem_commutator_eq_one {x : G} (hx : x ∈ commutator G) : tprod x x = 1 := by
  rw [← range_commutatorHom] at hx
  obtain ⟨u, rfl⟩ := hx
  rw [tprod_commutatorHom_eq_commutatorElement, commutatorElement_self]

/-- Left multiplicativity for commuting factors: if $g_1, g_2$ commute with each other and with
$h$, then $(g_1 g_2) \otimes h = (g_1 \otimes h)(g_2 \otimes h)$. -/
theorem tprod_mul_left_of_commute {g₁ g₂ h : G} (h₁₂ : Commute g₁ g₂) (h₁h : Commute g₁ h) :
    tprod (g₁ * g₂) h = tprod g₁ h * tprod g₂ h := by
  rw [tprod_mul_left, h₁₂.eq, mul_inv_cancel_right, h₁h.eq, mul_inv_cancel_right]
  have hcomm : tprod g₂ h * tprod g₁ h = tprod g₁ h * tprod g₂ h := by
    rw [← commutatorElement_eq_one_iff_mul_comm, commutatorElement_tprod_tprod,
      commutatorElement_eq_one_iff_mul_comm.mpr h₁h.eq, tprod_one_right]
  exact hcomm

/-- Right multiplicativity for commuting factors: if $h_1, h_2$ commute with each other and with
$g$, then $g \otimes (h_1 h_2) = (g \otimes h_1)(g \otimes h_2)$. -/
theorem tprod_mul_right_of_commute {g h₁ h₂ : G} (h₁₂ : Commute h₁ h₂) (hgh : Commute g h₁) :
    tprod g (h₁ * h₂) = tprod g h₁ * tprod g h₂ := by
  rw [tprod_mul_right, hgh.symm.eq, mul_inv_cancel_right, h₁₂.eq, mul_inv_cancel_right]

private lemma tprod_pow_left_of_commute {x y : G} (hxy : Commute x y) (m : ℕ) :
    tprod (x ^ m) y = (tprod x y) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, tprod_mul_left_of_commute (Commute.pow_self x m) (hxy.pow_left m), ih]

private lemma tprod_pow_right_of_commute {x y : G} (hxy : Commute x y) (n : ℕ) :
    tprod x (y ^ n) = (tprod x y) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ,
      tprod_mul_right_of_commute (Commute.pow_self y n) (hxy.pow_right n), ih]

/-- Commuting-power multiplicativity in $G \otimes G$: if $x$ and $y$ commute, then
$(x^m) \otimes (y^n) = (x \otimes y)^{mn}$ for all $m, n \in \mathbb{N}$. -/
theorem tprod_pow_pow_of_commute {x y : G} (hxy : Commute x y) (m n : ℕ) :
    tprod (x ^ m) (y ^ n) = (tprod x y) ^ (m * n) := by
  rw [tprod_pow_right_of_commute (hxy.pow_left m) n, tprod_pow_left_of_commute hxy m, ← pow_mul]

private lemma tprod_zpow_left_of_commute {x y : G} (hxy : Commute x y) (m : ℤ) :
    tprod (x ^ m) y = (tprod x y) ^ m := by
  cases m with
  | ofNat m => simpa using tprod_pow_left_of_commute hxy m
  | negSucc m =>
    simp only [zpow_negSucc]
    have hc : Commute (x ^ (m + 1)) y := hxy.pow_left (m + 1)
    rw [tprod_inv_left, show (x ^ (m + 1))⁻¹ * y * (x ^ (m + 1)) = y by
      rw [mul_assoc, hc.symm.eq, inv_mul_cancel_left], tprod_pow_left_of_commute hxy (m + 1)]

private lemma tprod_zpow_right_of_commute {x y : G} (hxy : Commute x y) (n : ℤ) :
    tprod x (y ^ n) = (tprod x y) ^ n := by
  cases n with
  | ofNat n => simpa using tprod_pow_right_of_commute hxy n
  | negSucc n =>
    simp only [zpow_negSucc]
    have hc : Commute x (y ^ (n + 1)) := hxy.pow_right (n + 1)
    rw [tprod_inv_right, show (y ^ (n + 1))⁻¹ * x * (y ^ (n + 1)) = x by
      rw [mul_assoc, hc.eq, inv_mul_cancel_left], tprod_pow_right_of_commute hxy (n + 1)]

/-- Commuting-integer-power multiplicativity in $G \otimes G$: if $x$ and $y$ commute, then
$(x^m) \otimes (y^n) = (x \otimes y)^{mn}$ for all $m, n \in \mathbb{Z}$. -/
theorem tprod_zpow_zpow_of_commute {x y : G} (hxy : Commute x y) (m n : ℤ) :
    tprod (x ^ m) (y ^ n) = (tprod x y) ^ (m * n) := by
  rw [tprod_zpow_right_of_commute (hxy.zpow_left m) n, tprod_zpow_left_of_commute hxy m, ← zpow_mul]

end CrossedModuleAndBJR

/-! ### 3. Diagonal Subgroup $\nabla(G)$, Exterior Quotient, Finiteness, and Tensor Product -/

section NablaAndExterior

/-- The diagonal subgroup $\nabla(G) := \langle g \otimes g \mid g \in G \rangle \le G \otimes G$.
-/
def nablaSubgroup (G : Type*) [Group G] : Subgroup (NonabelianTensorSquare G) :=
  Subgroup.closure {t : NonabelianTensorSquare G | ∃ g : G, t = tprod g g}

/-- Definitional unfolding of `NonabelianTensorSquare.nablaSubgroup`. -/
lemma nablaSubgroup_def (G : Type*) [Group G] :
    nablaSubgroup G = Subgroup.closure {t : NonabelianTensorSquare G | ∃ g : G, t = tprod g g} :=
  by rfl

/-- Every diagonal generator $g \otimes g$ belongs to $\nabla(G)$. -/
theorem tprod_self_mem_nablaSubgroup {G : Type*} [Group G] (g : G) :
    tprod g g ∈ nablaSubgroup G :=
  Subgroup.subset_closure ⟨g, rfl⟩

/-- $\nabla(G)$ is contained in $J_2(G) = \ker(\kappa_G)$. -/
theorem nablaSubgroup_le_ker_commutatorHom {G : Type*} [Group G] :
    nablaSubgroup G ≤ (commutatorHom (G := G)).ker := by
  rw [nablaSubgroup_def, Subgroup.closure_le]
  rintro _ ⟨g, rfl⟩
  simp

/-- $\nabla(G)$ is central in $G \otimes G$. -/
theorem nablaSubgroup_le_center {G : Type*} [Group G] :
    nablaSubgroup G ≤ Subgroup.center (NonabelianTensorSquare G) :=
  le_trans nablaSubgroup_le_ker_commutatorHom ker_commutatorHom_le_center

/-- $\nabla(G)$ is a normal subgroup of $G \otimes G$. -/
instance instNormalNablaSubgroup (G : Type*) [Group G] : (nablaSubgroup G).Normal :=
  Subgroup.normal_of_le_center nablaSubgroup_le_center

/-- Canonical quotient homomorphism $G \otimes G \to_* G \wedge G$ sending $g \otimes h \mapsto
$g \wedge h$. -/
def toExteriorSquare {G : Type*} [Group G] :
    NonabelianTensorSquare G →* NonabelianExteriorSquare G :=
  lift NonabelianExteriorSquare.wedge
    NonabelianExteriorSquare.isCrossedAlternating_wedge.isCrossedBilinear

@[simp, grind =]
theorem toExteriorSquare_tprod {G : Type*} [Group G] (g h : G) :
    toExteriorSquare (tprod g h) = NonabelianExteriorSquare.wedge g h :=
  lift_tprod _ _ g h

/-- The canonical homomorphism $G \otimes G \to_* G \wedge G$ is surjective. -/
theorem toExteriorSquare_surjective {G : Type*} [Group G] :
    Function.Surjective (toExteriorSquare (G := G)) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff]
  rintro y -
  refine QuotientGroup.induction_on y fun z ↦ ?_
  change NonabelianExteriorSquare.mkHom z ∈ (toExteriorSquare (G := G)).range
  refine FreeGroup.induction_on z ?_ ?_ ?_ ?_
  · rw [map_one]; exact (toExteriorSquare (G := G)).range.one_mem
  · rintro ⟨g, h⟩
    exact ⟨tprod g h, toExteriorSquare_tprod g h⟩
  · rintro ⟨g, h⟩ ih
    rw [map_inv]; exact (toExteriorSquare (G := G)).range.inv_mem ih
  · intro z₁ z₂ ih₁ ih₂
    rw [map_mul]; exact (toExteriorSquare (G := G)).range.mul_mem ih₁ ih₂

/-- The commutator homomorphisms factor compatibly: $\kappa'_G \circ \mathrm{toExteriorSquare} =
\kappa_G$. -/
theorem commutatorHom_comp_toExteriorSquare {G : Type*} [Group G] :
    (NonabelianExteriorSquare.commutatorHom (G := G)).comp toExteriorSquare = commutatorHom := by
  ext g h; simp

/-- Exactness of $\nabla(G)$: $\ker(G \otimes G \to_* G \wedge G) = \nabla(G)$. -/
theorem ker_toExteriorSquare {G : Type*} [Group G] :
    (toExteriorSquare (G := G)).ker = nablaSubgroup G := by
  apply le_antisymm
  · let q : NonabelianTensorSquare G →* NonabelianTensorSquare G ⧸ nablaSubgroup G :=
      QuotientGroup.mk' (nablaSubgroup G)
    have hf_ca : IsCrossedAlternating (fun g h : G ↦ q (tprod g h)) := by
      refine ⟨fun g₁ g₂ h ↦ ?_, fun g h₁ h₂ ↦ ?_, fun g ↦ ?_⟩
      · dsimp only; rw [tprod_mul_left, map_mul]
      · dsimp only; rw [tprod_mul_right, map_mul]
      · dsimp only
        rw [show q (tprod g g) = QuotientGroup.mk (s := nablaSubgroup G) (tprod g g) from rfl,
          QuotientGroup.eq_one_iff]
        exact tprod_self_mem_nablaSubgroup g
    let ψ : NonabelianExteriorSquare G →* NonabelianTensorSquare G ⧸ nablaSubgroup G :=
      NonabelianExteriorSquare.lift (fun g h ↦ q (tprod g h)) hf_ca
    have hcomp : ψ.comp toExteriorSquare = q := by
      ext g h
      simp [ψ]
    intro x hx
    rw [← QuotientGroup.eq_one_iff]
    change q x = 1
    rw [← hcomp, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one]
  · rw [nablaSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨g, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, toExteriorSquare_tprod,
      NonabelianExteriorSquare.wedge_self]

/-- Canonical isomorphism $(G \otimes G) / \nabla(G) \simeq_* G \wedge G$. -/
noncomputable def quotientNablaEquivExteriorSquare (G : Type*) [Group G] :
    NonabelianTensorSquare G ⧸ nablaSubgroup G ≃* NonabelianExteriorSquare G :=
  (QuotientGroup.quotientMulEquivOfEq ker_toExteriorSquare.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective toExteriorSquare toExteriorSquare_surjective)

/-- Quotient descent criterion (Ellis, Proposition 16): if $N \trianglelefteq G$ satisfies
$n \otimes g = 1$ for all $n \in N$ and $g \in G$, then `map (QuotientGroup.mk' N)` has trivial
kernel (and is hence a group isomorphism). -/
theorem ker_map_quotientMk_of_forall_tprod_eq_one {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] (hN : ∀ n ∈ N, ∀ g : G, tprod n g = 1) :
    (map (QuotientGroup.mk' N)).ker = ⊥ := by
  have hN_right : ∀ g : G, ∀ n ∈ N, tprod g n = 1 := fun g n hn ↦
    (tprod_eq_one_iff_swap g n).mpr (hN n hn g)
  have hwell : ∀ {g₁ g₂ h₁ h₂ : G},
      QuotientGroup.mk' N g₁ = QuotientGroup.mk' N g₂ →
      QuotientGroup.mk' N h₁ = QuotientGroup.mk' N h₂ →
      tprod g₁ h₁ = tprod g₂ h₂ := by
    intro g₁ g₂ h₁ h₂ hg hh
    have hng : g₁⁻¹ * g₂ ∈ N := by
      rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker, map_mul, map_inv, hg, inv_mul_cancel]
    have hnh : h₁⁻¹ * h₂ ∈ N := by
      rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker, map_mul, map_inv, hh, inv_mul_cancel]
    have h1 : tprod g₂ h₁ = tprod g₁ h₁ := by
      have hg2 : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
      rw [hg2, tprod_mul_left,
        hN _ ((inferInstance : N.Normal).conj_mem _ hng g₁) _, one_mul]
    have h2 : tprod g₂ h₂ = tprod g₂ h₁ := by
      have hh2 : h₂ = h₁ * (h₁⁻¹ * h₂) := by group
      rw [hh2, tprod_mul_right,
        hN_right _ _ ((inferInstance : N.Normal).conj_mem _ hnh h₁), mul_one]
    exact (h2.trans h1).symm
  have hsurj : Function.Surjective (QuotientGroup.mk' N) := QuotientGroup.mk'_surjective N
  let sec : (G ⧸ N) → G := Function.surjInv hsurj
  have hsec : ∀ q : G ⧸ N, QuotientGroup.mk' N (sec q) = q := Function.surjInv_eq hsurj
  let f : (G ⧸ N) → (G ⧸ N) → NonabelianTensorSquare G := fun q₁ q₂ ↦ tprod (sec q₁) (sec q₂)
  have hf_cb : IsCrossedBilinear f := by
    refine ⟨fun q₁ q₂ q ↦ ?_, fun q q₁ q₂ ↦ ?_⟩
    · dsimp only [f]
      rw [show tprod (sec (q₁ * q₂)) (sec q) = tprod (sec q₁ * sec q₂) (sec q) from
        hwell (by simp only [map_mul, hsec]) rfl, tprod_mul_left]
      congr 1
      exact hwell (by simp only [map_mul, map_inv, hsec]) (by simp only [map_mul, map_inv, hsec])
    · dsimp only [f]
      rw [show tprod (sec q) (sec (q₁ * q₂)) = tprod (sec q) (sec q₁ * sec q₂) from
        hwell rfl (by simp only [map_mul, hsec]), tprod_mul_right]
      congr 1
      exact hwell (by simp only [map_mul, map_inv, hsec]) (by simp only [map_mul, map_inv, hsec])
  let ψ : NonabelianTensorSquare (G ⧸ N) →* NonabelianTensorSquare G := lift f hf_cb
  have hψ_comp : ψ.comp (map (QuotientGroup.mk' N)) = MonoidHom.id (NonabelianTensorSquare G) := by
    ext g h
    simp only [MonoidHom.comp_apply, map_tprod, MonoidHom.id_apply]
    change f (QuotientGroup.mk' N g) (QuotientGroup.mk' N h) = tprod g h
    exact hwell (hsec _) (hsec _)
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  have h1 := DFunLike.congr_fun hψ_comp x
  rw [MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one, MonoidHom.id_apply] at h1
  exact h1.symm

/-- For any perfect group $G$, the diagonal subgroup $\nabla(G)$ is trivial. -/
theorem nablaSubgroup_eq_bot_of_isPerfect (G : Type*) [Group G] [Group.IsPerfect G] :
    nablaSubgroup G = ⊥ := by
  rw [eq_bot_iff, nablaSubgroup_def, Subgroup.closure_le]
  rintro _ ⟨g, rfl⟩
  exact tprod_self_mem_commutator_eq_one
    (Group.IsPerfect.commutator_eq_top (G := G) ▸ Subgroup.mem_top g)

/-- For any perfect group $G$, the canonical projection $G \otimes G \to_* G \wedge G$ is a
group isomorphism. -/
noncomputable def toExteriorSquareEquivOfIsPerfect (G : Type*) [Group G] [Group.IsPerfect G] :
    NonabelianTensorSquare G ≃* NonabelianExteriorSquare G :=
  MulEquiv.ofBijective toExteriorSquare
    ⟨(MonoidHom.ker_eq_bot_iff _).mp
      (ker_toExteriorSquare.trans (nablaSubgroup_eq_bot_of_isPerfect G)),
     toExteriorSquare_surjective⟩

/-- For every perfect group $G$, $\kappa_G : G \otimes G \to_* G$ is a universal central
extension of $G$. -/
theorem isUniversalCentralExtension_commutatorHom {G : Type u} [Group G] [Group.IsPerfect G] :
    (commutatorHom (G := G)).IsUniversalCentralExtension.{w} := by
  let e := toExteriorSquareEquivOfIsPerfect G
  have hU := NonabelianExteriorSquare.isUniversalCentralExtension_commutatorHom.{u, w} (G := G)
  refine ⟨⟨commutatorHom_surjective_of_isPerfect, ker_commutatorHom_le_center⟩, fun E' _ q hq ↦ ?_⟩
  obtain ⟨f₀, hf₀, huniq⟩ := hU.existsUnique_comp_eq hq
  refine ⟨f₀.comp e.toMonoidHom, ?_, fun g hg ↦ ?_⟩
  · dsimp only
    rw [← MonoidHom.comp_assoc, hf₀]
    exact commutatorHom_comp_toExteriorSquare
  · have hg' : q.comp (g.comp e.symm.toMonoidHom) =
        NonabelianExteriorSquare.commutatorHom := by
      rw [← MonoidHom.comp_assoc, hg]
      refine NonabelianExteriorSquare.hom_ext fun a b ↦ ?_
      change commutatorHom (e.symm (NonabelianExteriorSquare.wedge a b)) =
        NonabelianExteriorSquare.commutatorHom (NonabelianExteriorSquare.wedge a b)
      have heab : e.symm (NonabelianExteriorSquare.wedge a b) = tprod a b := by
        apply e.injective
        rw [MulEquiv.apply_symm_apply]
        exact toExteriorSquare_tprod a b
      rw [heab, commutatorHom_tprod, NonabelianExteriorSquare.commutatorHom_wedge]
    have hcomp := huniq (g.comp e.symm.toMonoidHom) hg'
    refine MonoidHom.ext fun t ↦ ?_
    have ht := DFunLike.congr_fun hcomp (e t)
    simpa using ht

private lemma finite_nablaSubgroup (G : Type*) [Group G] [Finite G] :
    Finite (nablaSubgroup G) := by
  classical
  rcases nonempty_fintype G with ⟨_⟩
  by_cases hcard : Nat.card G = 1
  · have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp hcard.le
    have hbot : nablaSubgroup G = ⊥ := by
      rw [eq_bot_iff, nablaSubgroup_def, Subgroup.closure_le]
      rintro _ ⟨g, rfl⟩
      rw [Subsingleton.elim g 1, tprod_one_left]
      exact Subgroup.one_mem _
    rw [hbot]
    exact inferInstance
  · have hpos : 0 < Nat.card G := Nat.card_pos
    have hgt : 1 < Nat.card G := lt_of_le_of_ne hpos (Ne.symm hcard)
    have : NeZero (Nat.card G) := ⟨hpos.ne'⟩
    have : Fact (1 < Nat.card G) := ⟨hgt⟩
    let _instComm : CommGroup (nablaSubgroup G) :=
      Subgroup.commGroupOfLeCenter nablaSubgroup_le_center
    let powHom (x : nablaSubgroup G) (hx : x ^ (Nat.card G) = 1) :
        Multiplicative (ZMod (Nat.card G)) →* nablaSubgroup G :=
      { toFun k := x ^ (Multiplicative.toAdd k).val
        map_one' := by simp
        map_mul' a b := by
          simp only [toAdd_mul, ZMod.val_add]
          have hdiv := Nat.div_add_mod ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val)
            (Nat.card G)
          have hmod : x ^ (((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) %
              Nat.card G) =
              x ^ ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) := by
            conv_rhs => rw [← hdiv, pow_add, pow_mul, hx, one_pow, one_mul]
          rw [hmod, pow_add] }
    let φ : (G → Multiplicative (ZMod (Nat.card G))) →* nablaSubgroup G :=
      { toFun f := ∏ g : G, powHom ⟨tprod g g, tprod_self_mem_nablaSubgroup g⟩ (by
          ext1
          push_cast
          have hp := tprod_pow_pow_of_commute (Commute.refl g) (Nat.card G) 1
          have hpow : g ^ Nat.card G = 1 := by
            rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
          rw [hpow, pow_one, tprod_one_left, mul_one] at hp
          exact hp.symm) (f g)
        map_one' := by simp
        map_mul' f₁ f₂ := by
          simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib] }
    have hsurj : Function.Surjective φ := by
      rw [← MonoidHom.range_eq_top, eq_top_iff]
      rintro ⟨x, hx⟩ -
      have hx_eq : ∀ g : G, (⟨tprod g g, tprod_self_mem_nablaSubgroup g⟩ : nablaSubgroup G) ∈
          φ.range := by
        intro g
        refine ⟨fun y ↦ if y = g then Multiplicative.ofAdd 1 else 1, ?_⟩
        simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [Finset.prod_eq_single g]
        · simp [powHom, ZMod.val_one]
        · intro y _ hy
          simp [hy]
        · intro hg
          exact absurd (Finset.mem_univ g) hg
      have hsub : nablaSubgroup G ≤ φ.range.map (nablaSubgroup G).subtype := by
        conv_lhs => rw [nablaSubgroup_def]
        rw [Subgroup.closure_le]
        rintro _ ⟨g, rfl⟩
        exact ⟨⟨tprod g g, tprod_self_mem_nablaSubgroup g⟩, hx_eq g, rfl⟩
      rcases hsub hx with ⟨y, hy, hyval⟩
      exact (Subtype.ext hyval : y = ⟨x, hx⟩) ▸ hy
    exact Finite.of_surjective φ hsurj

/-- If $G$ is finite, then its non-abelian tensor square $G \otimes G$ is finite. -/
instance instFinite (G : Type*) [Group G] [Finite G] : Finite (NonabelianTensorSquare G) := by
  have : Finite (nablaSubgroup G) := finite_nablaSubgroup G
  have : Finite (NonabelianTensorSquare G ⧸ nablaSubgroup G) :=
    Finite.of_equiv _ (quotientNablaEquivExteriorSquare G).symm.toEquiv
  exact (Subgroup.finite_iff_finite_and_finiteIndex (nablaSubgroup G)).mpr
    ⟨inferInstance, Subgroup.finiteIndex_iff_finite_quotient.mpr inferInstance⟩

/-- Cardinality relation $|G \otimes G| = |G \wedge G| \cdot |\nabla(G)|$ for any group $G$
(in the sense of `Nat.card`). -/
theorem natCard_eq_mul_nablaSubgroup (G : Type*) [Group G] :
    Nat.card (NonabelianTensorSquare G) =
      Nat.card (NonabelianExteriorSquare G) * Nat.card (nablaSubgroup G) := by
  have hcard : (nablaSubgroup G).index = Nat.card (NonabelianExteriorSquare G) := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (quotientNablaEquivExteriorSquare G).toEquiv
  rw [← (nablaSubgroup G).card_mul_index, hcard, mul_comm]

private lemma commute_tprod_tprod_of_commGroup {G : Type*} [CommGroup G] (g₁ h₁ g₂ h₂ : G) :
    Commute (tprod g₁ h₁) (tprod g₂ h₂) := by
  have hdouble :
      tprod g₂ h₁ * (tprod g₁ h₁ * tprod g₂ h₂) * tprod g₁ h₂ =
        tprod g₂ h₁ * (tprod g₂ h₂ * tprod g₁ h₁) * tprod g₁ h₂ := by
    calc tprod g₂ h₁ * (tprod g₁ h₁ * tprod g₂ h₂) * tprod g₁ h₂
        = (tprod g₂ h₁ * tprod g₁ h₁) * (tprod g₂ h₂ * tprod g₁ h₂) := by group
      _ = tprod (g₁ * g₂) h₁ * tprod (g₁ * g₂) h₂ := by
          rw [← tprod_mul_left_of_commute (Commute.all g₂ g₁) (Commute.all g₂ h₁),
            ← tprod_mul_left_of_commute (Commute.all g₂ g₁) (Commute.all g₂ h₂), mul_comm g₂ g₁]
      _ = tprod (g₁ * g₂) (h₁ * h₂) :=
          (tprod_mul_right_of_commute (Commute.all h₁ h₂) (Commute.all (g₁ * g₂) h₁)).symm
      _ = tprod g₂ (h₁ * h₂) * tprod g₁ (h₁ * h₂) := by
          rw [mul_comm g₁ g₂, tprod_mul_left_of_commute (Commute.all g₂ g₁)
            (Commute.all g₂ (h₁ * h₂))]
      _ = (tprod g₂ h₁ * tprod g₂ h₂) * (tprod g₁ h₁ * tprod g₁ h₂) := by
          rw [tprod_mul_right_of_commute (Commute.all h₁ h₂) (Commute.all g₂ h₁),
            tprod_mul_right_of_commute (Commute.all h₁ h₂) (Commute.all g₁ h₁)]
      _ = tprod g₂ h₁ * (tprod g₂ h₂ * tprod g₁ h₁) * tprod g₁ h₂ := by group
  exact mul_left_cancel (mul_right_cancel hdouble)

private lemma mul_comm_of_commGroup {G : Type*} [CommGroup G]
    (x y : NonabelianTensorSquare G) : x * y = y * x := by
  suffices h : Commute x y from h.eq
  have hx_gen : ∀ (g₁ h₁ : G) (u : NonabelianTensorSquare G), Commute (tprod g₁ h₁) u := by
    intro g₁ h₁ u
    refine QuotientGroup.induction_on u fun z ↦ ?_
    change Commute (tprod g₁ h₁) (mkHom z)
    refine FreeGroup.induction_on z ?_ ?_ ?_ ?_
    · rw [map_one]; exact Commute.one_right _
    · rintro ⟨g₂, h₂⟩; exact commute_tprod_tprod_of_commGroup g₁ h₁ g₂ h₂
    · rintro ⟨g₂, h₂⟩ ih; rw [map_inv]; exact ih.inv_right
    · intro z₁ z₂ ih₁ ih₂; rw [map_mul]; exact ih₁.mul_right ih₂
  refine QuotientGroup.induction_on x fun z ↦ ?_
  change Commute (mkHom z) y
  refine FreeGroup.induction_on z ?_ ?_ ?_ ?_
  · rw [map_one]; exact Commute.one_left _
  · rintro ⟨g₁, h₁⟩; exact hx_gen g₁ h₁ y
  · rintro ⟨g₁, h₁⟩ ih; rw [map_inv]; exact ih.inv_left
  · intro z₁ z₂ ih₁ ih₂; rw [map_mul]; exact ih₁.mul_left ih₂

private lemma isCrossedBilinear_ofAdd_tmul (G : Type*) [CommGroup G] :
    IsCrossedBilinear
      (fun g h : G ↦ Multiplicative.ofAdd (Additive.ofMul g ⊗ₜ[ℤ] Additive.ofMul h)) :=
  ⟨fun g₁ g₂ h ↦ by
    simp only [mul_inv_cancel_comm, ← ofAdd_add, ← TensorProduct.add_tmul, ofMul_mul, add_comm],
   fun g h₁ h₂ ↦ by
    simp only [mul_inv_cancel_comm, ← ofAdd_add, ← TensorProduct.tmul_add, ofMul_mul]⟩

private noncomputable def tensorToHom (G : Type*) [CommGroup G] :
    NonabelianTensorSquare G →* Multiplicative (Additive G ⊗[ℤ] Additive G) :=
  lift (fun g h ↦ Multiplicative.ofAdd (Additive.ofMul g ⊗ₜ[ℤ] Additive.ofMul h))
    (isCrossedBilinear_ofAdd_tmul G)

private lemma tensorToHom_tprod (G : Type*) [CommGroup G] (g h : G) :
    tensorToHom G (tprod g h) =
      Multiplicative.ofAdd (Additive.ofMul g ⊗ₜ[ℤ] Additive.ofMul h) :=
  lift_tprod _ (isCrossedBilinear_ofAdd_tmul G) g h

private noncomputable def tensorInvBundle (G : Type*) [CommGroup G] :
    { f : Multiplicative (Additive G ⊗[ℤ] Additive G) →* NonabelianTensorSquare G //
      ∀ x z : Additive G, f (Multiplicative.ofAdd (x ⊗ₜ[ℤ] z)) = tprod x.toMul z.toMul } :=
  let _ : CommGroup (NonabelianTensorSquare G) :=
    { (inferInstance : Group (NonabelianTensorSquare G)) with
      mul_comm := mul_comm_of_commGroup }
  let row (x : Additive G) : Additive G →+ Additive (NonabelianTensorSquare G) :=
    { toFun y := Additive.ofMul (tprod x.toMul y.toMul)
      map_zero' := by simp
      map_add' y₁ y₂ := by
        simp only [← ofMul_mul]
        congr 1
        exact tprod_mul_right_of_commute (Commute.all _ _) (Commute.all _ _) }
  let colHom : Additive G →+ (Additive G →ₗ[ℤ] Additive (NonabelianTensorSquare G)) :=
    AddMonoidHom.mk' (fun x ↦ (row x).toIntLinearMap) fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
      change Additive.ofMul (tprod (x₁.toMul * x₂.toMul) y.toMul) =
        Additive.ofMul (tprod x₁.toMul y.toMul) + Additive.ofMul (tprod x₂.toMul y.toMul)
      rw [← ofMul_mul]
      congr 1
      exact tprod_mul_left_of_commute (Commute.all _ _) (Commute.all _ _)
  let invLin : (Additive G ⊗[ℤ] Additive G) →ₗ[ℤ] Additive (NonabelianTensorSquare G) :=
    TensorProduct.lift colHom.toIntLinearMap
  ⟨invLin.toAddMonoidHom.toMultiplicativeLeft, fun x z ↦ by
    change Additive.toMul (invLin (x ⊗ₜ[ℤ] z)) = tprod x.toMul z.toMul
    exact congrArg Additive.toMul
      (TensorProduct.lift.tmul (f' := colHom.toIntLinearMap) x z)⟩

/-- For any commutative group $G$, $G \otimes G$ is canonically isomorphic to
$\mathrm{Multiplicative}(G_{\mathrm{add}} \otimes_{\mathbb{Z}} G_{\mathrm{add}})$. -/
noncomputable def mulEquivTensorProduct (G : Type*) [CommGroup G] :
    NonabelianTensorSquare G ≃* Multiplicative (Additive G ⊗[ℤ] Additive G) :=
  let toFun := tensorToHom G
  let invBundle := tensorInvBundle G
  let invFun := invBundle.1
  { toFun := toFun
    invFun := invFun
    map_mul' := toFun.map_mul
    left_inv x := by
      have hid : invFun.comp toFun = MonoidHom.id (NonabelianTensorSquare G) := by
        ext g h
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, toFun, tensorToHom_tprod]
        exact invBundle.2 (Additive.ofMul g) (Additive.ofMul h)
      exact DFunLike.congr_fun hid x
    right_inv y := by
      let compAdd : (Additive G ⊗[ℤ] Additive G) →+ (Additive G ⊗[ℤ] Additive G) :=
        { toFun z := (toFun (invFun (Multiplicative.ofAdd z))).toAdd
          map_zero' := by simp
          map_add' z₁ z₂ := by rw [ofAdd_add, map_mul, map_mul, toAdd_mul] }
      have hid : compAdd = AddMonoidHom.id (Additive G ⊗[ℤ] Additive G) := by
        apply AddMonoidHom.toIntLinearMap_injective
        apply TensorProduct.ext'
        intro x z
        change (toFun (invFun (Multiplicative.ofAdd (x ⊗ₜ[ℤ] z)))).toAdd = x ⊗ₜ[ℤ] z
        rw [invBundle.2 x z]
        simp only [toFun, tensorToHom_tprod, toAdd_ofAdd]
        rfl
      exact Multiplicative.toAdd.injective (DFunLike.congr_fun hid y.toAdd) }

/-- Additive formulation of `mulEquivTensorProduct` for commutative groups:
$(G \otimes G)_{\mathrm{add}} \simeq_+ G_{\mathrm{add}} \otimes_{\mathbb{Z}} G_{\mathrm{add}}$.
-/
noncomputable def addEquivTensorProduct (G : Type*) [CommGroup G] :
    Additive (NonabelianTensorSquare G) ≃+ (Additive G ⊗[ℤ] Additive G) :=
  let e := mulEquivTensorProduct G
  { toFun x := (e x.toMul).toAdd
    invFun y := Additive.ofMul (e.symm (Multiplicative.ofAdd y))
    left_inv x := by simp
    right_inv y := by simp
    map_add' x₁ x₂ := by simp }

end NablaAndExterior

end NonabelianTensorSquare
