module

public import PaperLib.Algebra.SkewBrace.RotaBaxter

import Mathlib.GroupTheory.Perm.Fin

/-!
# Post-Groups and Relative Rota–Baxter Operators on Groups

This module formalizes **relative Rota–Baxter operators** (of weight $1$) on groups and
**post-groups** following Bai, Guo, Sheng, and Tang and Jiang, Sheng, and Zhu, proved under
standard Lean axioms. Given $\Phi : G \to_* \mathrm{Aut}(H)$, a map $B : H \to G$ is a relative
Rota–Baxter operator if $B(h) \cdot B(k) = B(h \cdot \Phi(B(h))(k))$, endowing $H$ with the
descendant group law $h \star_B k = h \cdot \Phi(B(h))(k)$. A post-group $(G, \cdot,
\triangleright)$ equips $(G, \cdot)$ with left automorphisms $L^\triangleright_a = (a
\triangleright -)$ obeying $(a \cdot (a \triangleright b)) \triangleright c = a \triangleright
(b \triangleright c)$, yielding the sub-adjacent group $G_\circ$, the action $L^\triangleright :
G_\circ \to_* \mathrm{Aut}(G)$, the skew left brace $(G, \cdot, \circ)$, and a correspondence
with relative Rota–Baxter operators.

## Main declarations
- `Group.IsRelativeRotaBaxterOp`, `Group.isRelativeRotaBaxterOp_mulAutConj_iff`,
  `Group.RelativeRotaBaxterOp`, `Group.RelativeRotaBaxterDescendant`,
  `Group.RelativeRotaBaxterOp.descendantHom`: relative Rota–Baxter operators and descendant group.
- `PostGroup`, `PostGroup.leftMulAut`, `PostGroup.subadjMul`, `PostGroup.subadjInv`,
  `PostGroup.Subadjacent`, `PostGroup.subadjacentAction`, `PostGroup.SubadjacentSkewBrace`:
  post-groups, unit/inverse laws, sub-adjacent group, action, and associated skew left brace.
- `PostGroupHom`, `PostGroupEquiv`, `PostGroupHom.toSubadjacentMonoidHom`,
  `PostGroupEquiv.toSubadjacentMulEquiv`: morphisms, isomorphisms, and functoriality.
- `Group.RelativeRotaBaxterOp.toPostGroup`, `PostGroup.toRelativeRotaBaxterOp`,
  `PostGroup.ofTrivial`, `PostGroup.ofConjInv`, `PostGroup.exists_nontrivial_post_ne_id`:
  operator/post-group correspondence and nontrivial separation witnesses on `Equiv.Perm (Fin 3)`.
-/
public section

/-! ### 1. Relative Rota–Baxter Operators on Groups and Descendant Groups -/

namespace Group
section RelativeRotaBaxter
variable {G H : Type*} [Group G] [Group H]

/-- A map $B : H \to G$ between groups is a **relative Rota–Baxter operator** (of weight $1$) for
$\Phi : G \to_* \mathrm{Aut}(H)$ if $B(h) \cdot B(k) = B(h \cdot \Phi(B(h))(k))$. -/
def IsRelativeRotaBaxterOp (Φ : G →* MulAut H) (B : H → G) : Prop :=
  ∀ h k : H, B h * B k = B (h * Φ (B h) k)

theorem isRelativeRotaBaxterOp_def (Φ : G →* MulAut H) (B : H → G) :
    IsRelativeRotaBaxterOp Φ B = ∀ h k : H, B h * B k = B (h * Φ (B h) k) := (rfl)

theorem isRelativeRotaBaxterOp_iff {Φ : G →* MulAut H} {B : H → G} :
    IsRelativeRotaBaxterOp Φ B ↔ ∀ h k : H, B h * B k = B (h * Φ (B h) k) := by rfl

theorem IsRelativeRotaBaxterOp.map_mul_eq {Φ : G →* MulAut H} {B : H → G}
    (hB : IsRelativeRotaBaxterOp Φ B) (h k : H) : B h * B k = B (h * Φ (B h) k) := hB h k

/-- Every relative Rota–Baxter operator on groups preserves the identity element: $B(1) = 1$. -/
theorem IsRelativeRotaBaxterOp.map_one {Φ : G →* MulAut H} {B : H → G}
    (hB : IsRelativeRotaBaxterOp Φ B) : B 1 = 1 := by
  have h1 := hB.map_mul_eq 1 1; rw [(Φ (B 1)).map_one, mul_one] at h1
  exact mul_left_cancel (h1.trans (mul_one (B 1)).symm)

/-- Inverse formula $(B(h))^{-1} = B(\Phi(B(h))^{-1}(h^{-1}))$ for a relative Rota–Baxter map. -/
theorem IsRelativeRotaBaxterOp.inv_eq {Φ : G →* MulAut H} {B : H → G}
    (hB : IsRelativeRotaBaxterOp Φ B) (h : H) : (B h)⁻¹ = B ((Φ (B h))⁻¹ h⁻¹) := by
  have h1 := hB.map_mul_eq h ((Φ (B h))⁻¹ h⁻¹)
  rw [MulAut.apply_inv_self, mul_inv_cancel, hB.map_one] at h1
  exact inv_eq_of_mul_eq_one_right h1

/-- The constant map $h \mapsto 1$ is a relative Rota–Baxter operator for any action $\Phi$. -/
theorem isRelativeRotaBaxterOp_const_one (Φ : G →* MulAut H) :
    IsRelativeRotaBaxterOp Φ (fun _ : H ↦ (1 : G)) := fun _ _ ↦ mul_one 1

/-- Relative Rota–Baxter operators for `MulAut.conj` coincide with `Group.IsRotaBaxterOp`. -/
theorem isRelativeRotaBaxterOp_mulAutConj_iff (B : G → G) :
    IsRelativeRotaBaxterOp MulAut.conj B ↔ IsRotaBaxterOp B := by
  rw [isRelativeRotaBaxterOp_iff, isRotaBaxterOp_iff]; simp only [MulAut.conj_apply, mul_assoc]

/-- A bundled **relative Rota–Baxter operator** on groups for $\Phi : G \to_* \mathrm{Aut}(H)$. -/
structure RelativeRotaBaxterOp (Φ : G →* MulAut H) where
  /-- Underlying map $H \to G$. -/
  toFun : H → G
  /-- Relative Rota–Baxter identity $B(h) \cdot B(k) = B(h \cdot \Phi(B(h))(k))$. -/
  map_mul_eq' : ∀ h k : H, toFun h * toFun k = toFun (h * Φ (toFun h) k)

/-- Carrier type for the **descendant group** $(H, \star_B)$ of $B : H \to G$. -/
structure RelativeRotaBaxterDescendant {Φ : G →* MulAut H} (B : RelativeRotaBaxterOp Φ) where
  /-- Underlying element of $H$. -/
  val : H

namespace RelativeRotaBaxterOp
variable {Φ : G →* MulAut H}
/-- `FunLike` instance coercing `RelativeRotaBaxterOp Φ` to `H → G`. -/
instance instFunLike : FunLike (RelativeRotaBaxterOp Φ) H G where
  coe B := B.toFun; coe_injective B₁ B₂ h := by cases B₁; cases B₂; congr

@[ext] theorem ext {B₁ B₂ : RelativeRotaBaxterOp Φ} (h : ∀ x : H, B₁ x = B₂ x) : B₁ = B₂ :=
  DFunLike.ext B₁ B₂ h

@[simp, grind =] theorem coe_mk (f : H → G) (hf : ∀ h k : H, f h * f k = f (h * Φ (f h) k)) :
    ⇑(mk f hf) = f := (rfl)
section Apply
variable (B : RelativeRotaBaxterOp Φ)
theorem isRelativeRotaBaxterOp : IsRelativeRotaBaxterOp Φ B := B.map_mul_eq'

theorem map_mul_eq (h k : H) : B h * B k = B (h * Φ (B h) k) := B.map_mul_eq' h k

@[simp, grind =] theorem map_one : B 1 = 1 := B.isRelativeRotaBaxterOp.map_one

theorem inv_eq (h : H) : (B h)⁻¹ = B ((Φ (B h))⁻¹ h⁻¹) := B.isRelativeRotaBaxterOp.inv_eq h
end Apply
/-- Bundle an ordinary `Group.IsRotaBaxterOp` as a relative operator for `MulAut.conj`. -/
def ofIsRotaBaxterOp {B : G → G} (hB : IsRotaBaxterOp B) :
    RelativeRotaBaxterOp (MulAut.conj (G := G)) :=
  ⟨B, by exact (isRelativeRotaBaxterOp_mulAutConj_iff B).mpr hB⟩

@[simp, grind =] theorem ofIsRotaBaxterOp_apply {B : G → G} (hB : IsRotaBaxterOp B) (g : G) :
    ofIsRotaBaxterOp hB g = B g := (rfl)
end RelativeRotaBaxterOp
namespace RelativeRotaBaxterDescendant
variable {Φ : G →* MulAut H} (B : RelativeRotaBaxterOp Φ)
@[ext] theorem ext {B : RelativeRotaBaxterOp Φ} {x y : RelativeRotaBaxterDescendant B}
    (h : x.val = y.val) : x = y := by cases x; cases y; cases h; rfl

/-- Canonical equivalence between `RelativeRotaBaxterDescendant B` and $H$. -/
def equiv : RelativeRotaBaxterDescendant B ≃ H := ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem equiv_def : equiv B = ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := (rfl)

@[simp, grind =] theorem equiv_apply (x : RelativeRotaBaxterDescendant B) :
    equiv B x = x.val := (rfl)

@[simp, grind =] theorem equiv_symm_apply (h : H) : (equiv B).symm h = ⟨h⟩ := (rfl)

/-- `Nontrivial` instance transferred from $H$ to `RelativeRotaBaxterDescendant B`. -/
instance instNontrivial [Nontrivial H] : Nontrivial (RelativeRotaBaxterDescendant B) :=
  (equiv B).symm.injective.nontrivial

/-- `Finite` instance transferred from $H$ to `RelativeRotaBaxterDescendant B`. -/
instance instFinite [Finite H] : Finite (RelativeRotaBaxterDescendant B) :=
  Finite.of_equiv H (equiv B).symm

/-- `Fintype` instance transferred from $H$ to `RelativeRotaBaxterDescendant B`. -/
instance instFintype [Fintype H] : Fintype (RelativeRotaBaxterDescendant B) :=
  Fintype.ofEquiv H (equiv B).symm

/-- Descendant group structure on `RelativeRotaBaxterDescendant B`. -/
instance instGroup : Group (RelativeRotaBaxterDescendant B) where
  one := ⟨1⟩; mul x y := ⟨x.val * Φ (B x.val) y.val⟩; inv x := ⟨(Φ (B x.val))⁻¹ x.val⁻¹⟩
  mul_assoc x y z := ext <| by
    change (x.val * Φ (B x.val) y.val) * Φ (B (x.val * Φ (B x.val) y.val)) z.val =
      x.val * Φ (B x.val) (y.val * Φ (B y.val) z.val)
    rw [← B.map_mul_eq x.val y.val, map_mul Φ, MulAut.mul_apply, map_mul (Φ (B x.val)), mul_assoc]
  one_mul x := ext <| by
    change 1 * Φ (B 1) x.val = x.val; rw [B.map_one, Φ.map_one, MulAut.one_apply, one_mul]
  mul_one x := ext <| by change x.val * Φ (B x.val) 1 = x.val; rw [(Φ (B x.val)).map_one, mul_one]
  inv_mul_cancel x := ext <| by
    change (Φ (B x.val))⁻¹ x.val⁻¹ * Φ (B ((Φ (B x.val))⁻¹ x.val⁻¹)) x.val = 1
    rw [← B.inv_eq x.val, map_inv Φ, ← map_mul (Φ (B x.val))⁻¹, inv_mul_cancel,
      ((Φ (B x.val))⁻¹).map_one]

@[simp, grind =] theorem val_one : (1 : RelativeRotaBaxterDescendant B).val = 1 := (rfl)

@[simp, grind =] theorem val_mul (x y : RelativeRotaBaxterDescendant B) :
    (x * y).val = x.val * Φ (B x.val) y.val := (rfl)

@[simp, grind =] theorem val_inv (x : RelativeRotaBaxterDescendant B) :
    (x⁻¹).val = (Φ (B x.val))⁻¹ x.val⁻¹ := (rfl)
end RelativeRotaBaxterDescendant
namespace RelativeRotaBaxterOp
variable {Φ : G →* MulAut H} (B : RelativeRotaBaxterOp Φ)
/-- Descendant group homomorphism `RelativeRotaBaxterDescendant B →* G` sending `⟨h⟩ ↦ B h`. -/
def descendantHom : RelativeRotaBaxterDescendant B →* G where
  toFun x := B x.val; map_one' := B.map_one; map_mul' x y := (B.map_mul_eq x.val y.val).symm

theorem descendantHom_def : ⇑B.descendantHom = fun x ↦ B x.val := (rfl)

@[simp, grind =] theorem descendantHom_apply (x : RelativeRotaBaxterDescendant B) :
    B.descendantHom x = B x.val := (rfl)
end RelativeRotaBaxterOp
end RelativeRotaBaxter
end Group

/-! ### 2. Post-Groups, Sub-Adjacent Groups, and Associated Skew Left Braces -/

/-- A **post-group** (Bai–Guo–Sheng–Tang) is a group $(G, \cdot)$ equipped with a binary operation
$\triangleright : G \times G \to G$ (`PostGroup.post`) such that $b \mapsto a \triangleright b$ is
a group automorphism for each $a \in G$ and satisfies weighted associativity
$(a \cdot (a \triangleright b)) \triangleright c = a \triangleright (b \triangleright c)$. -/
class PostGroup (G : Type*) extends Group G where
  /-- Post-multiplication $a \triangleright b$. -/
  post : G → G → G
  /-- Left post-multiplication preserves products. -/
  post_mul : ∀ a b c : G, post a (b * c) = post a b * post a c
  /-- Left post-multiplication $b \mapsto a \triangleright b$ is bijective for every $a \in G$. -/
  post_bijective : ∀ a : G, Function.Bijective (post a)
  /-- Weighted associativity $(a \cdot (a \triangleright b)) \triangleright c =
  a \triangleright (b \triangleright c)$. -/
  mul_post_post : ∀ a b c : G, post (a * post a b) c = post a (post b c)

namespace PostGroup
section BasicIdentities
variable {G : Type*} [PostGroup G]

/-- Bundled left post-multiplication automorphism $L^\triangleright_a \in \mathrm{Aut}(G)$. -/
noncomputable def leftMulAut (a : G) : MulAut G :=
  MulEquiv.ofBijective (MonoidHom.mk' (post a) (post_mul a)) (post_bijective a)

theorem leftMulAut_def (a : G) : leftMulAut a =
    MulEquiv.ofBijective (MonoidHom.mk' (post a) (post_mul a)) (post_bijective a) := (rfl)

@[simp, grind =] theorem leftMulAut_apply (a b : G) : leftMulAut a b = post a b := (rfl)

@[simp, grind =] theorem apply_leftMulAut_symm (a b : G) :
    post a ((leftMulAut a).symm b) = b := by exact (leftMulAut a).apply_symm_apply b

@[simp, grind =] theorem leftMulAut_symm_apply (a b : G) :
    (leftMulAut a).symm (post a b) = b := by exact (leftMulAut a).symm_apply_apply b

/-- Right unit law $a \triangleright 1 = 1$ in any post-group. -/
@[simp, grind =] theorem post_one (a : G) : post a (1 : G) = 1 := by exact (leftMulAut a).map_one

/-- Left unit law $1 \triangleright a = a$ in any post-group. -/
@[simp, grind =] theorem one_post (a : G) : post (1 : G) a = a := by
  have h := mul_post_post (1 : G) 1 a; rw [post_one, mul_one] at h
  exact (post_bijective (1 : G)).1 h.symm

/-- Left post-multiplication by $1$ is the identity automorphism of $G$. -/
@[simp, grind =] theorem leftMulAut_one : leftMulAut (1 : G) = 1 := by
  ext a; rw [leftMulAut_apply, one_post, MulAut.one_apply]

/-- Left post-multiplication commutes with group inversion. -/
@[simp, grind =] theorem post_inv (a b : G) : post a b⁻¹ = (post a b)⁻¹ := by
  exact map_inv (leftMulAut a) b

/-- **Sub-adjacent multiplication** $a \circ b = a \cdot (a \triangleright b)$ of a post-group. -/
def subadjMul (a b : G) : G := a * post a b

theorem subadjMul_def : (subadjMul : G → G → G) = fun a b ↦ a * post a b := (rfl)

@[simp, grind =] theorem subadjMul_apply (a b : G) : subadjMul a b = a * post a b := (rfl)

/-- **Sub-adjacent inverse** $a^\dagger = (L^\triangleright_a)^{-1}(a^{-1})$ of $a \in G$. -/
noncomputable def subadjInv (a : G) : G := (leftMulAut a).symm a⁻¹

theorem subadjInv_def : (subadjInv : G → G) = fun a ↦ (leftMulAut a).symm a⁻¹ := (rfl)

@[simp, grind =] theorem subadjInv_apply (a : G) : subadjInv a = (leftMulAut a).symm a⁻¹ := (rfl)

/-- Associativity $(a \circ b) \circ c = a \circ (b \circ c)$ of sub-adjacent multiplication. -/
theorem subadjMul_assoc (a b c : G) :
    subadjMul (subadjMul a b) c = subadjMul a (subadjMul b c) := by
  simp only [subadjMul_apply, mul_post_post, post_mul, mul_assoc]

/-- Left identity law $1 \circ a = a$ for sub-adjacent multiplication. -/
@[grind =] theorem one_subadjMul (a : G) : subadjMul 1 a = a := by
  rw [subadjMul_apply, one_post, one_mul]

/-- Right identity law $a \circ 1 = a$ for sub-adjacent multiplication. -/
@[grind =] theorem subadjMul_one (a : G) : subadjMul a 1 = a := by
  rw [subadjMul_apply, post_one, mul_one]

/-- Right inverse law $a \circ a^\dagger = 1$ for sub-adjacent multiplication. -/
@[grind =] theorem subadjMul_subadjInv (a : G) : subadjMul a (subadjInv a) = 1 := by
  rw [subadjMul_apply, subadjInv_apply, apply_leftMulAut_symm, mul_inv_cancel]

/-- Left inverse law $a^\dagger \circ a = 1$ for sub-adjacent multiplication. -/
@[grind =] theorem subadjInv_subadjMul (a : G) : subadjMul (subadjInv a) a = 1 := by
  have h : subadjMul (subadjMul (subadjInv a) a)
      (subadjMul (subadjInv a) (subadjInv (subadjInv a))) =
      subadjMul (subadjInv a) (subadjMul (subadjMul a (subadjInv a)) (subadjInv (subadjInv a))) :=
    by rw [subadjMul_assoc, subadjMul_assoc]
  simpa only [subadjMul_subadjInv, subadjMul_one, one_subadjMul] using h

/-- Homomorphism law $L^\triangleright_{a \circ b} = L^\triangleright_a L^\triangleright_b$. -/
@[grind =] theorem leftMulAut_subadjMul (a b : G) :
    leftMulAut (subadjMul a b) = leftMulAut a * leftMulAut b := by
  ext c; simp only [leftMulAut_apply, subadjMul_apply, MulAut.mul_apply, mul_post_post]

@[grind =] theorem leftMulAut_subadjInv (a : G) :
    leftMulAut (subadjInv a) = (leftMulAut a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← leftMulAut_subadjMul, subadjInv_subadjMul, leftMulAut_one])

@[grind =] theorem subadjInv_one : subadjInv (1 : G) = 1 := by
  rw [subadjInv_apply, leftMulAut_one, inv_one]; rfl
end BasicIdentities
/-- Carrier type for the **sub-adjacent group** $G_\circ = (G, \circ)$ of a post-group. -/
structure Subadjacent (G : Type*) where
  /-- Wrap an element of $G$ into `Subadjacent G`. -/
  ofPost ::
  /-- Underlying element of $G$. -/
  val : G
namespace Subadjacent
variable {G : Type*}
@[ext] theorem ext {x y : Subadjacent G} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

variable (G) in
/-- Canonical equivalence between `Subadjacent G` and $G$. -/
def equiv : Subadjacent G ≃ G := ⟨val, ofPost, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (G) in
theorem equiv_def : equiv G = ⟨val, ofPost, fun _ ↦ rfl, fun _ ↦ rfl⟩ := (rfl)

@[simp, grind =] theorem equiv_apply (x : Subadjacent G) : equiv G x = x.val := (rfl)

@[simp, grind =] theorem equiv_symm_apply (g : G) : (equiv G).symm g = ofPost g := (rfl)

/-- `Nontrivial` instance transferred from $G$ to `Subadjacent G`. -/
instance instNontrivial [Nontrivial G] : Nontrivial (Subadjacent G) :=
  (equiv G).symm.injective.nontrivial

/-- `Finite` instance transferred from $G$ to `Subadjacent G`. -/
instance instFinite [Finite G] : Finite (Subadjacent G) := Finite.of_equiv G (equiv G).symm

/-- `Fintype` instance transferred from $G$ to `Subadjacent G`. -/
instance instFintype [Fintype G] : Fintype (Subadjacent G) := Fintype.ofEquiv G (equiv G).symm
section GroupInst
variable [PostGroup G]
/-- Sub-adjacent group structure on `Subadjacent G` with product `subadjMul`. -/
noncomputable instance instGroup : Group (Subadjacent G) where
  one := ⟨1⟩; mul x y := ⟨subadjMul x.val y.val⟩; inv x := ⟨subadjInv x.val⟩
  mul_assoc x y z := ext (subadjMul_assoc x.val y.val z.val)
  one_mul x := ext (one_subadjMul x.val); mul_one x := ext (subadjMul_one x.val)
  inv_mul_cancel x := ext (subadjInv_subadjMul x.val)

@[simp, grind =] theorem val_one : (1 : Subadjacent G).val = 1 := (rfl)

@[simp, grind =] theorem val_mul (x y : Subadjacent G) :
    (x * y).val = subadjMul x.val y.val := (rfl)

@[simp, grind =] theorem val_inv (x : Subadjacent G) : (x⁻¹).val = subadjInv x.val := (rfl)
end GroupInst
end Subadjacent
/-- Action homomorphism $L^\triangleright : G_\circ \to_* \mathrm{Aut}(G)$ of `Subadjacent G` on
$(G, \cdot)$ sending `⟨a⟩ ↦ leftMulAut a`. -/
noncomputable def subadjacentAction (G : Type*) [PostGroup G] : Subadjacent G →* MulAut G where
  toFun x := leftMulAut x.val; map_one' := leftMulAut_one
  map_mul' x y := leftMulAut_subadjMul x.val y.val

theorem subadjacentAction_def (G : Type*) [PostGroup G] :
    ⇑(subadjacentAction G) = fun x ↦ leftMulAut x.val := (rfl)

@[simp, grind =] theorem subadjacentAction_apply {G : Type*} [PostGroup G] (x : Subadjacent G) :
    subadjacentAction G x = leftMulAut x.val := (rfl)

/-- Carrier type for the **skew left brace** $(G, \cdot, \circ)$ associated to a post-group, where
addition is $(G, \cdot)$ and multiplication is $(G, \circ)$. -/
structure SubadjacentSkewBrace (G : Type*) where
  /-- Wrap an element of $G$ into `SubadjacentSkewBrace G`. -/
  ofPost ::
  /-- Underlying element of $G$. -/
  val : G
namespace SubadjacentSkewBrace
variable {G : Type*}
@[ext] theorem ext {x y : SubadjacentSkewBrace G} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

variable (G) in
/-- Canonical equivalence between `SubadjacentSkewBrace G` and $G$. -/
def equiv : SubadjacentSkewBrace G ≃ G := ⟨val, ofPost, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (G) in
theorem equiv_def : equiv G = ⟨val, ofPost, fun _ ↦ rfl, fun _ ↦ rfl⟩ := (rfl)

@[simp, grind =] theorem equiv_apply (x : SubadjacentSkewBrace G) : equiv G x = x.val := (rfl)

@[simp, grind =] theorem equiv_symm_apply (g : G) : (equiv G).symm g = ofPost g := (rfl)

/-- `Nontrivial` instance transferred from $G$ to `SubadjacentSkewBrace G`. -/
instance instNontrivial [Nontrivial G] : Nontrivial (SubadjacentSkewBrace G) :=
  (equiv G).symm.injective.nontrivial

/-- `Finite` instance transferred from $G$ to `SubadjacentSkewBrace G`. -/
instance instFinite [Finite G] : Finite (SubadjacentSkewBrace G) :=
  Finite.of_equiv G (equiv G).symm

/-- `Fintype` instance transferred from $G$ to `SubadjacentSkewBrace G`. -/
instance instFintype [Fintype G] : Fintype (SubadjacentSkewBrace G) :=
  Fintype.ofEquiv G (equiv G).symm
section SkewBraceInst
variable [PostGroup G]
/-- Additive group structure on `SubadjacentSkewBrace G` given by $(G, \cdot)$. -/
instance instAddGroup : AddGroup (SubadjacentSkewBrace G) where
  zero := ⟨1⟩; add x y := ⟨x.val * y.val⟩; neg x := ⟨x.val⁻¹⟩; sub x y := ⟨x.val * y.val⁻¹⟩
  nsmul n x := ⟨x.val ^ n⟩; zsmul n x := ⟨x.val ^ n⟩
  add_assoc x y z := ext (mul_assoc x.val y.val z.val)
  zero_add x := ext (one_mul x.val); add_zero x := ext (mul_one x.val)
  neg_add_cancel x := ext (inv_mul_cancel x.val); sub_eq_add_neg _ _ := rfl
  nsmul_zero x := ext (pow_zero x.val); nsmul_succ n x := ext (pow_succ x.val n)
  zsmul_zero' x := ext (zpow_zero x.val)
  zsmul_succ' n x := ext (DivInvMonoid.zpow_succ' n x.val)
  zsmul_neg' n x := ext (DivInvMonoid.zpow_neg' n x.val)

/-- Multiplicative group structure on `SubadjacentSkewBrace G` given by `subadjMul`. -/
noncomputable instance instGroup : Group (SubadjacentSkewBrace G) where
  one := ⟨1⟩; mul x y := ⟨subadjMul x.val y.val⟩; inv x := ⟨subadjInv x.val⟩
  mul_assoc x y z := ext (subadjMul_assoc x.val y.val z.val)
  one_mul x := ext (one_subadjMul x.val); mul_one x := ext (subadjMul_one x.val)
  inv_mul_cancel x := ext (subadjInv_subadjMul x.val)

@[simp, grind =] theorem val_zero : (0 : SubadjacentSkewBrace G).val = 1 := (rfl)

/-- Intentionally omitted from `@[simp]`: in `SkewLeftBrace`, `1 = 0` and `val_zero` already
simplify `(1 : SubadjacentSkewBrace G).val`. -/
@[grind =] theorem val_one : (1 : SubadjacentSkewBrace G).val = 1 := (rfl)

@[simp, grind =] theorem val_add (x y : SubadjacentSkewBrace G) :
    (x + y).val = x.val * y.val := (rfl)

@[simp, grind =] theorem val_neg (x : SubadjacentSkewBrace G) : (-x).val = x.val⁻¹ := (rfl)

@[simp, grind =] theorem val_sub (x y : SubadjacentSkewBrace G) :
    (x - y).val = x.val * y.val⁻¹ := (rfl)

@[simp, grind =] theorem val_mul (x y : SubadjacentSkewBrace G) :
    (x * y).val = subadjMul x.val y.val := (rfl)

@[simp, grind =] theorem val_inv (x : SubadjacentSkewBrace G) :
    (x⁻¹).val = subadjInv x.val := (rfl)

/-- Every post-group induces a skew left brace `SubadjacentSkewBrace G` (Bai–Guo–Sheng–Tang). -/
noncomputable instance instSkewLeftBrace : SkewLeftBrace (SubadjacentSkewBrace G) where
  mul_add x y z := ext <| by
    simp only [val_mul, val_add, val_sub, subadjMul_apply, post_mul, mul_assoc,
      inv_mul_cancel_left]

/-- In `SubadjacentSkewBrace G`, the brace $\lambda$-action agrees with `PostGroup.post`. -/
@[grind =] theorem val_lambdaFun (x y : SubadjacentSkewBrace G) :
    (SkewLeftBrace.lambdaFun x y).val = post x.val y.val := by
  rw [SkewLeftBrace.lambdaFun_apply, val_add, val_neg, val_mul, subadjMul_apply,
    inv_mul_cancel_left]
end SkewBraceInst
end SubadjacentSkewBrace
end PostGroup

/-! ### 3. Morphisms and Isomorphisms of Post-Groups -/
/-- Bundled **post-group homomorphism**: a group homomorphism preserving `PostGroup.post`. -/
structure PostGroupHom (G H : Type*) [PostGroup G] [PostGroup H] extends G →* H where
  /-- Compatibility with `PostGroup.post`. -/
  map_post' : ∀ a b : G, toFun (PostGroup.post a b) = PostGroup.post (toFun a) (toFun b)
/-- Reinterpret a `PostGroupHom` as a `MonoidHom`. -/
add_decl_doc PostGroupHom.toMonoidHom
/-- Bundled **post-group isomorphism**: a group isomorphism preserving `PostGroup.post`. -/
structure PostGroupEquiv (G H : Type*) [PostGroup G] [PostGroup H] extends G ≃* H where
  /-- Compatibility with `PostGroup.post`. -/
  map_post' : ∀ a b : G, toFun (PostGroup.post a b) = PostGroup.post (toFun a) (toFun b)
/-- Reinterpret a `PostGroupEquiv` as a `MulEquiv`. -/
add_decl_doc PostGroupEquiv.toMulEquiv
namespace PostGroupHom
variable {G H K L : Type*} [PostGroup G] [PostGroup H] [PostGroup K] [PostGroup L]
/-- `FunLike` instance coercing `PostGroupHom G H` to `G → H`. -/
instance instFunLike : FunLike (PostGroupHom G H) G H where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- `MonoidHomClass` instance for `PostGroupHom G H`. -/
instance instMonoidHomClass : MonoidHomClass (PostGroupHom G H) G H where
  map_mul f := f.map_mul'; map_one f := f.map_one'

@[ext] theorem ext {f g : PostGroupHom G H} (h : ∀ a : G, f a = g a) : f = g := DFunLike.ext f g h
section Apply
variable (f : PostGroupHom G H)
@[simp, grind =] theorem toMonoidHom_apply (a : G) : f.toMonoidHom a = f a := (rfl)

protected theorem map_one : f 1 = 1 := f.map_one'

protected theorem map_mul (a b : G) : f (a * b) = f a * f b := f.map_mul' a b

protected theorem map_inv (a : G) : f a⁻¹ = (f a)⁻¹ := map_inv f a

@[simp, grind =] theorem map_post (a b : G) :
    f (PostGroup.post a b) = PostGroup.post (f a) (f b) := f.map_post' a b

@[grind =] theorem map_subadjMul (a b : G) :
    f (PostGroup.subadjMul a b) = PostGroup.subadjMul (f a) (f b) := by
  rw [PostGroup.subadjMul_apply, PostGroup.subadjMul_apply, f.map_mul, f.map_post]

/-- Functorial group homomorphism `Subadjacent G →* Subadjacent H` induced by $f : G \to H$. -/
noncomputable def toSubadjacentMonoidHom :
    PostGroup.Subadjacent G →* PostGroup.Subadjacent H where
  toFun x := ⟨f x.val⟩; map_one' := PostGroup.Subadjacent.ext f.map_one
  map_mul' x y := PostGroup.Subadjacent.ext (f.map_subadjMul x.val y.val)

theorem toSubadjacentMonoidHom_def : ⇑f.toSubadjacentMonoidHom = fun x ↦ ⟨f x.val⟩ := (rfl)

@[simp, grind =] theorem toSubadjacentMonoidHom_apply (x : PostGroup.Subadjacent G) :
    f.toSubadjacentMonoidHom x = ⟨f x.val⟩ := (rfl)

@[grind =] theorem map_subadjInv (a : G) :
    f (PostGroup.subadjInv a) = PostGroup.subadjInv (f a) :=
  congrArg PostGroup.Subadjacent.val (f.toSubadjacentMonoidHom.map_inv ⟨a⟩)
end Apply
variable (G) in
/-- Identity post-group homomorphism on $G$. -/
def id : PostGroupHom G G := { toMonoidHom := MonoidHom.id G, map_post' := fun _ _ ↦ rfl }

variable (G) in
theorem id_def : (PostGroupHom.id G).toMonoidHom = MonoidHom.id G := (rfl)

@[simp, grind =] theorem id_apply (a : G) : PostGroupHom.id G a = a := (rfl)

/-- Composition of post-group homomorphisms. -/
def comp (g : PostGroupHom H K) (f : PostGroupHom G H) : PostGroupHom G K where
  toMonoidHom := g.toMonoidHom.comp f.toMonoidHom
  map_post' a b := by change g (f (PostGroup.post a b)) = _; rw [f.map_post, g.map_post]; rfl

theorem comp_def (g : PostGroupHom H K) (f : PostGroupHom G H) :
    (g.comp f).toMonoidHom = g.toMonoidHom.comp f.toMonoidHom := (rfl)

@[simp, grind =] theorem comp_apply (g : PostGroupHom H K) (f : PostGroupHom G H) (a : G) :
    (g.comp f) a = g (f a) := (rfl)

@[simp, grind =] theorem comp_id (f : PostGroupHom G H) :
    f.comp (PostGroupHom.id G) = f := ext fun _ ↦ by simp

@[simp, grind =] theorem id_comp (f : PostGroupHom G H) :
    (PostGroupHom.id H).comp f = f := ext fun _ ↦ by simp

theorem comp_assoc (h : PostGroupHom K L) (g : PostGroupHom H K) (f : PostGroupHom G H) :
    (h.comp g).comp f = h.comp (g.comp f) := ext fun _ ↦ by simp

@[simp, grind =] theorem toSubadjacentMonoidHom_id :
    (PostGroupHom.id G).toSubadjacentMonoidHom = MonoidHom.id (PostGroup.Subadjacent G) :=
  MonoidHom.ext fun _ ↦ by simp

@[simp, grind =] theorem toSubadjacentMonoidHom_comp
    (g : PostGroupHom H K) (f : PostGroupHom G H) :
    (g.comp f).toSubadjacentMonoidHom =
      g.toSubadjacentMonoidHom.comp f.toSubadjacentMonoidHom := MonoidHom.ext fun _ ↦ by simp
end PostGroupHom

namespace PostGroupEquiv
variable {G H K : Type*} [PostGroup G] [PostGroup H] [PostGroup K]
/-- `EquivLike` instance coercing `PostGroupEquiv G H` to `G ≃ H`. -/
instance instEquivLike : EquivLike (PostGroupEquiv G H) G H where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact MulEquiv.ext (congr_fun h₁)

/-- `MulEquivClass` instance for `PostGroupEquiv G H`. -/
instance instMulEquivClass : MulEquivClass (PostGroupEquiv G H) G H where map_mul e := e.map_mul'

@[ext] theorem ext {e₁ e₂ : PostGroupEquiv G H} (h : ∀ a : G, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
section Apply
variable (e : PostGroupEquiv G H)
@[simp, grind =] theorem toMulEquiv_apply (a : G) : e.toMulEquiv a = e a := (rfl)

@[simp, grind =] theorem map_post (a b : G) :
    e (PostGroup.post a b) = PostGroup.post (e a) (e b) := e.map_post' a b

/-- Underlying `PostGroupHom` of a post-group isomorphism. -/
def toPostGroupHom : PostGroupHom G H where
  toFun := e; map_one' := map_one e; map_mul' := map_mul e; map_post' := e.map_post

theorem toPostGroupHom_def : ⇑e.toPostGroupHom = ⇑e := (rfl)

@[simp, grind =] theorem toPostGroupHom_apply (a : G) : e.toPostGroupHom a = e a := (rfl)

/-- Inverse of a post-group isomorphism. -/
def symm : PostGroupEquiv H G where
  toFun := e.invFun; invFun := e.toFun; left_inv := e.right_inv; right_inv := e.left_inv
  map_mul' := e.toMulEquiv.symm.map_mul'
  map_post' a b := e.toMulEquiv.injective <| by
    have hr : ∀ y : H, e (e.invFun y) = y := e.right_inv
    change e (e.invFun (PostGroup.post a b)) = e (PostGroup.post (e.invFun a) (e.invFun b))
    rw [hr, e.map_post, hr, hr]

theorem symm_def : e.symm.toMulEquiv = e.toMulEquiv.symm := (rfl)

@[simp, grind =] theorem symm_apply_apply (a : G) : e.symm (e a) = a := e.left_inv a

@[simp, grind =] theorem apply_symm_apply (b : H) : e (e.symm b) = b := e.right_inv b

@[simp, grind =] theorem symm_symm : e.symm.symm = e := ext fun _ ↦ (rfl)

/-- Induced isomorphism `Subadjacent G ≃* Subadjacent H` of sub-adjacent groups. -/
noncomputable def toSubadjacentMulEquiv : PostGroup.Subadjacent G ≃* PostGroup.Subadjacent H where
  toFun x := ⟨e x.val⟩; invFun y := ⟨e.symm y.val⟩
  left_inv x := PostGroup.Subadjacent.ext (e.symm_apply_apply x.val)
  right_inv y := PostGroup.Subadjacent.ext (e.apply_symm_apply y.val)
  map_mul' x y := PostGroup.Subadjacent.ext <| by
    simp only [PostGroup.Subadjacent.val_mul, ← toPostGroupHom_apply,
      PostGroupHom.map_subadjMul]

theorem toSubadjacentMulEquiv_def : ⇑e.toSubadjacentMulEquiv = fun x ↦ ⟨e x.val⟩ := (rfl)

@[simp, grind =] theorem toSubadjacentMulEquiv_apply (x : PostGroup.Subadjacent G) :
    e.toSubadjacentMulEquiv x = ⟨e x.val⟩ := (rfl)

@[simp, grind =] theorem toSubadjacentMulEquiv_symm_apply (y : PostGroup.Subadjacent H) :
    e.toSubadjacentMulEquiv.symm y = ⟨e.symm y.val⟩ := (rfl)
end Apply
variable (G) in
/-- Identity post-group isomorphism on $G$. -/
def refl : PostGroupEquiv G G := { toMulEquiv := MulEquiv.refl G, map_post' := fun _ _ ↦ rfl }

variable (G) in
theorem refl_def : (PostGroupEquiv.refl G).toMulEquiv = MulEquiv.refl G := (rfl)

@[simp, grind =] theorem refl_apply (a : G) : PostGroupEquiv.refl G a = a := (rfl)

/-- Composition of post-group isomorphisms. -/
def trans (e₁ : PostGroupEquiv G H) (e₂ : PostGroupEquiv H K) : PostGroupEquiv G K where
  toMulEquiv := e₁.toMulEquiv.trans e₂.toMulEquiv
  map_post' a b := by
    change e₂ (e₁ (PostGroup.post a b)) = PostGroup.post (e₂ (e₁ a)) (e₂ (e₁ b))
    rw [e₁.map_post, e₂.map_post]

theorem trans_def (e₁ : PostGroupEquiv G H) (e₂ : PostGroupEquiv H K) :
    (e₁.trans e₂).toMulEquiv = e₁.toMulEquiv.trans e₂.toMulEquiv := (rfl)

@[simp, grind =] theorem trans_apply (e₁ : PostGroupEquiv G H) (e₂ : PostGroupEquiv H K) (a : G) :
    (e₁.trans e₂) a = e₂ (e₁ a) := (rfl)
end PostGroupEquiv

/-! ### 4. Relative Rota–Baxter / Post-Group Correspondence and Separation Witnesses -/

namespace Group.RelativeRotaBaxterOp
variable {G H : Type*} [Group G] [Group H] {Φ : G →* MulAut H}
/-- Every bundled relative Rota–Baxter operator $B : H \to G$ for $\Phi : G \to_* \mathrm{Aut}(H)$
induces a `PostGroup` structure on $H$ with $h \triangleright_B k = \Phi(B(h))(k)$. -/
@[expose, instance_reducible]
def toPostGroup (B : RelativeRotaBaxterOp Φ) : PostGroup H where
  post h k := Φ (B h) k; post_mul h k₁ k₂ := map_mul (Φ (B h)) k₁ k₂
  post_bijective h := (Φ (B h)).bijective
  mul_post_post h k m := by rw [← B.map_mul_eq h k, map_mul Φ, MulAut.mul_apply]

theorem toPostGroup_post (B : RelativeRotaBaxterOp Φ) (h k : H) :
    @PostGroup.post H B.toPostGroup h k = Φ (B h) k := rfl

theorem toPostGroup_subadjMul (B : RelativeRotaBaxterOp Φ) (h k : H) :
    @PostGroup.subadjMul H B.toPostGroup h k = h * Φ (B h) k := (rfl)
end Group.RelativeRotaBaxterOp

namespace PostGroup
section FromPostGroup
variable {G : Type*} [PostGroup G]
variable (G) in
/-- For any post-group $G$, `Subadjacent.ofPost : G → Subadjacent G` is a relative Rota–Baxter
operator with respect to `subadjacentAction G`. -/
theorem isRelativeRotaBaxterOp_ofPost :
    Group.IsRelativeRotaBaxterOp (subadjacentAction G) Subadjacent.ofPost := by
  rw [Group.isRelativeRotaBaxterOp_iff]; intro h k; exact Subadjacent.ext (by simp)

variable (G) in
/-- Bundled identity-map relative Rota–Baxter operator `G → Subadjacent G` of a post-group $G$. -/
noncomputable def toRelativeRotaBaxterOp : Group.RelativeRotaBaxterOp (subadjacentAction G) where
  toFun := Subadjacent.ofPost
  map_mul_eq' := by exact (Group.isRelativeRotaBaxterOp_iff).mp (isRelativeRotaBaxterOp_ofPost G)

variable (G) in
theorem toRelativeRotaBaxterOp_def : ⇑(toRelativeRotaBaxterOp G) = Subadjacent.ofPost := (rfl)

@[simp, grind =] theorem toRelativeRotaBaxterOp_apply (g : G) :
    toRelativeRotaBaxterOp G g = Subadjacent.ofPost g := (rfl)
end FromPostGroup
/-- Forming the induced post-group of `toRelativeRotaBaxterOp G` recovers `[PostGroup G]`. -/
@[simp, grind =] theorem toPostGroup_toRelativeRotaBaxterOp (G : Type*) [inst : PostGroup G] :
    (toRelativeRotaBaxterOp G).toPostGroup = inst := by cases inst; congr
section CanonicalPostGroups
variable {G : Type*} [Group G]
variable (G) in
/-- **Trivial post-group** structure on any group $G$, with $a \triangleright b = b$. -/
@[expose, instance_reducible]
def ofTrivial : PostGroup G where
  post _ b := b; post_mul _ _ _ := rfl
  post_bijective _ := Function.bijective_id; mul_post_post _ _ _ := rfl

theorem ofTrivial_post (a b : G) : @post G (ofTrivial G) a b = b := rfl

variable (G) in
/-- **Inverse-conjugation post-group** structure on any group $G$, with
$a \triangleright b = a^{-1} b a$ and opposite sub-adjacent product $a \circ b = b a$. -/
@[expose, instance_reducible]
def ofConjInv : PostGroup G where
  post a b := a⁻¹ * b * a; post_mul a b c := by simp only [mul_assoc, mul_inv_cancel_left]
  post_bijective a := (MulAut.conj a).symm.bijective
  mul_post_post a b c := by simp only [mul_assoc, mul_inv_rev, mul_inv_cancel_left]

theorem ofConjInv_post (a b : G) : @post G (ofConjInv G) a b = a⁻¹ * b * a := rfl

theorem ofConjInv_subadjMul (a b : G) : @subadjMul G (ofConjInv G) a b = b * a := by
  let _ : PostGroup G := ofConjInv G
  rw [subadjMul_apply, ofConjInv_post]; simp only [mul_assoc, mul_inv_cancel_left]
end CanonicalPostGroups
private lemma post_ofConjInv_perm_fin3_ne :
    @post (Equiv.Perm (Fin 3)) (ofConjInv (Equiv.Perm (Fin 3))) ≠ fun _ b ↦ b := by
  intro h; let s₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have h0 : (s₁⁻¹ * s₂ * s₁) 0 = s₂ 0 :=
    congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) (congrFun (congrFun h s₁) s₂)
  revert h0; decide

/-- On `Equiv.Perm (Fin 3)`, the inverse-conjugation post-group differs from the trivial one. -/
theorem ofConjInv_perm_fin3_ne_ofTrivial :
    ofConjInv (Equiv.Perm (Fin 3)) ≠ ofTrivial (Equiv.Perm (Fin 3)) :=
  fun h ↦ post_ofConjInv_perm_fin3_ne (congrArg (@post (Equiv.Perm (Fin 3))) h)

/-- Non-vacuity and separation witness: there exists a nontrivial post-group $G$ with
$a \triangleright b \ne b$ and non-trivial associated skew left brace `SubadjacentSkewBrace G`. -/
theorem exists_nontrivial_post_ne_id :
    ∃ (G : Type) (inst : PostGroup G), Nontrivial G ∧ @post G inst ≠ (fun _ b ↦ b) ∧
      ¬ @SkewLeftBrace.IsTrivial (SubadjacentSkewBrace G)
          (@SubadjacentSkewBrace.instSkewLeftBrace G inst) := by
  refine ⟨Equiv.Perm (Fin 3), ofConjInv (Equiv.Perm (Fin 3)),
    ⟨⟨1, Equiv.swap 0 1, by decide⟩⟩, post_ofConjInv_perm_fin3_ne, ?_⟩
  let _ : PostGroup (Equiv.Perm (Fin 3)) := ofConjInv (Equiv.Perm (Fin 3))
  rw [SkewLeftBrace.isTrivial_iff]; intro htriv
  let s₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1; let s₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hval := congrArg SubadjacentSkewBrace.val (htriv ⟨s₁⟩ ⟨s₂⟩)
  simp only [SubadjacentSkewBrace.val_mul, SubadjacentSkewBrace.val_add] at hval
  rw [ofConjInv_subadjMul] at hval
  have h0 : (s₂ * s₁) 0 = (s₁ * s₂) 0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) hval
  revert h0; decide
end PostGroup
