module

public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Group.Prod
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Tactic.Group

/-!
# Relative Rota--Baxter Groups, Descendent Groups, and Morphisms

This module formalizes relative Rota--Baxter groups $(H, G, \phi, R)$, their Jiang--Sheng--Zhu
descendent group law $H^{(\circ_R)}$, special regimes (trivial actions, bijective operators,
conjugation-inversion weight-$1$ Rota--Baxter groups, exact group factorizations), products,
morphisms, isomorphisms, and automorphism groups:

- **Relative Rota--Baxter groups** (`PaperLib.GroupWithAction.RelativeRotaBaxterGroup`): groups $H$
  and $G$ equipped with a left automorphic action $\phi : G \to^* \mathrm{MulAut}\,H$ and a map
  $R : H \to G$ satisfying $R(h_1) R(h_2) = R(h_1 \phi_{R(h_1)}(h_2))$ for all $h_1, h_2 \in H$.
- **Descendent group and skew left brace law**
  (`PaperLib.GroupWithAction.RelativeRotaBaxterGroup.Descendent`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterGroup.descendentHom`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterGroup.skew_brace_distrib`): the deformed product
  $h_1 \circ_R h_2 = h_1 \phi_{R(h_1)}(h_2)$ with identity $1_H$ and inverse
  $h^\dagger = \phi_{R(h)^{-1}}(h^{-1})$, for which $R : H^{(\circ_R)} \to^* G$ is a group
  homomorphism and $(H, \cdot, \circ_R)$ satisfies the skew left brace distributivity law.
- **Special regimes and canonical constructions**
  (`PaperLib.GroupWithAction.RelativeRotaBaxterGroup.IsTrivial`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterGroup.IsBijective`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterGroup.ofMonoidHom`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterGroup.conjInv`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterGroup.unit`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterGroup.prod`): trivial-action homomorphisms, bijective
  operators, conjugation-inversion weight-$1$ Rota--Baxter groups, unit objects, and direct
  products, instantiated on the non-abelian dihedral group $D_4$.
- **Morphisms, isomorphisms, and automorphism group**
  (`PaperLib.GroupWithAction.RelativeRotaBaxterHom`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterEquiv`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterAut`): action-equivariant operator-intertwining pairs
  of group homomorphisms, automatic invertibility of bijective morphisms, functoriality of the
  descendent group, and the group structure on $\mathrm{Aut}(H, G, \phi, R)$.

## Main definitions

* `PaperLib.GroupWithAction.RelativeRotaBaxterGroup`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterGroup.descendentMul`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterGroup.descendentInv`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterGroup.Descendent`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterGroup.descendentHom`.
* `PaperLib.GroupWithAction.RelativeRotaBaxterGroup.IsTrivial`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterGroup.IsBijective`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterGroup.ofMonoidHom`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterGroup.toMonoidHom`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterGroup.trivialMap`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterGroup.conjInv`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterGroup.unit`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterGroup.prod`.
* `PaperLib.GroupWithAction.RelativeRotaBaxterHom`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterEquiv`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterEquiv.ofBijective`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterAut`.

## Main results

* `PaperLib.GroupWithAction.RelativeRotaBaxterGroup.map_mul_act`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterGroup.map_one`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterGroup.map_descendentInv`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterGroup.skew_brace_distrib`.

## References

* L. Guo, H. Lang, and Y. Sheng, *Integration and geometrization of Rota--Baxter Lie algebras*,
  Adv. Math. 387 (2021), 107834, DOI: 10.1016/j.aim.2021.107834.
* J. Jiang, Y. Sheng, and C. Zhu, *Lie theory and cohomology of relative Rota--Baxter operators*,
  J. Lond. Math. Soc. 109 (2024), e12863, DOI: 10.1112/jlms.12863.
-/

public section

namespace PaperLib.GroupWithAction

universe u v u₁ v₁ u₂ v₂ u₃ v₃

/-- A *relative Rota--Baxter group* $(H, G, \phi, R)$ consists of groups $H$ and $G$, a group
homomorphism $\phi : G \to^* \mathrm{MulAut}\,H$, and a map $R : H \to G$ satisfying
$R(h_1) R(h_2) = R(h_1 \phi_{R(h_1)}(h_2))$ for all $h_1, h_2 \in H$. -/
structure RelativeRotaBaxterGroup (H : Type u) (G : Type v) [Group H] [Group G] where
  /-- The left action of $G$ on $H$ by group automorphisms. -/
  act : G →* MulAut H
  /-- The underlying relative Rota--Baxter operator $R : H \to G$. -/
  toFun : H → G
  /-- The relative Rota--Baxter identity $R(h_1) R(h_2) = R(h_1 \phi_{R(h_1)}(h_2))$. -/
  map_mul_act' : ∀ h₁ h₂ : H, toFun h₁ * toFun h₂ = toFun (h₁ * act (toFun h₁) h₂)

namespace RelativeRotaBaxterGroup

section Basic

variable {H : Type u} {G : Type v} [Group H] [Group G]

/-- Coercion of a relative Rota--Baxter group to its underlying operator $H \to G$. -/
instance instCoeFun : CoeFun (RelativeRotaBaxterGroup H G) (fun _ ↦ H → G) where
  coe r := r.toFun

@[simp]
theorem coe_mk (φ : G →* MulAut H) (f : H → G)
    (hf : ∀ h₁ h₂ : H, f h₁ * f h₂ = f (h₁ * φ (f h₁) h₂)) :
    ((mk φ f hf : RelativeRotaBaxterGroup H G) : H → G) = f :=
  rfl

/-- Two relative Rota--Baxter group structures on $(H, G)$ are equal if they have the same action
and agree pointwise as operators. -/
@[ext]
theorem ext {r₁ r₂ : RelativeRotaBaxterGroup H G} (hact : r₁.act = r₂.act)
    (hop : ∀ h : H, r₁ h = r₂ h) : r₁ = r₂ := by
  cases r₁
  cases r₂
  simp only [mk.injEq]
  exact ⟨hact, funext hop⟩

/-- The defining relative Rota--Baxter identity $R(h_1) R(h_2) = R(h_1 \phi_{R(h_1)}(h_2))$. -/
theorem map_mul_act (r : RelativeRotaBaxterGroup H G) (h₁ h₂ : H) :
    r h₁ * r h₂ = r (h₁ * r.act (r h₁) h₂) :=
  r.map_mul_act' h₁ h₂

/-- A relative Rota--Baxter operator sends $1_H$ to $1_G$. -/
@[simp]
theorem map_one (r : RelativeRotaBaxterGroup H G) : r 1 = 1 := by
  have h := r.map_mul_act 1 1
  simp only [_root_.map_one, mul_one] at h
  exact mul_left_cancel (a := r 1) (by simpa using h)

/-- The Jiang--Sheng--Zhu descendent multiplication $h_1 \circ_R h_2 := h_1 \phi_{R(h_1)}(h_2)$. -/
@[expose] def descendentMul (r : RelativeRotaBaxterGroup H G) (h₁ h₂ : H) : H :=
  h₁ * r.act (r h₁) h₂

/-- Unfolding lemma for `RelativeRotaBaxterGroup.descendentMul`. -/
theorem descendentMul_def (r : RelativeRotaBaxterGroup H G) (h₁ h₂ : H) :
    r.descendentMul h₁ h₂ = h₁ * r.act (r h₁) h₂ :=
  rfl

/-- The descendent inverse $h^\dagger := \phi_{R(h)^{-1}}(h^{-1})$. -/
@[expose] def descendentInv (r : RelativeRotaBaxterGroup H G) (h : H) : H :=
  r.act (r h)⁻¹ h⁻¹

/-- Unfolding lemma for `RelativeRotaBaxterGroup.descendentInv`. -/
theorem descendentInv_def (r : RelativeRotaBaxterGroup H G) (h : H) :
    r.descendentInv h = r.act (r h)⁻¹ h⁻¹ :=
  rfl

/-- $R$ intertwines the descendent product $\circ_R$ with multiplication in $G$. -/
@[simp]
theorem map_descendentMul (r : RelativeRotaBaxterGroup H G) (h₁ h₂ : H) :
    r (r.descendentMul h₁ h₂) = r h₁ * r h₂ :=
  (r.map_mul_act h₁ h₂).symm

/-- Applying $\phi_{R(h)}$ to $h^\dagger$ recovers $h^{-1}$. -/
@[simp]
theorem act_map_descendentInv (r : RelativeRotaBaxterGroup H G) (h : H) :
    r.act (r h) (r.descendentInv h) = h⁻¹ := by
  rw [descendentInv_def, ← MulAut.mul_apply, ← _root_.map_mul, mul_inv_cancel, _root_.map_one,
    MulAut.one_apply]

/-- Twisted inversion formula $R(h)^{-1} = R(\phi_{R(h)^{-1}}(h^{-1}))$. -/
@[simp]
theorem map_descendentInv (r : RelativeRotaBaxterGroup H G) (h : H) :
    r (r.descendentInv h) = (r h)⁻¹ := by
  have h1 : r h * r (r.descendentInv h) = 1 := by
    rw [r.map_mul_act, r.act_map_descendentInv, mul_inv_cancel, r.map_one]
  exact eq_inv_of_mul_eq_one_right h1

/-- Associativity of the descendent product $\circ_R$. -/
theorem descendentMul_assoc (r : RelativeRotaBaxterGroup H G) (h₁ h₂ h₃ : H) :
    r.descendentMul (r.descendentMul h₁ h₂) h₃ = r.descendentMul h₁ (r.descendentMul h₂ h₃) := by
  rw [descendentMul_def, descendentMul_def, ← r.map_mul_act, _root_.map_mul,
    MulAut.mul_apply, descendentMul_def, descendentMul_def, _root_.map_mul, mul_assoc]

/-- Left identity $1_H \circ_R h = h$. -/
@[simp]
theorem one_descendentMul (r : RelativeRotaBaxterGroup H G) (h : H) :
    r.descendentMul 1 h = h := by
  simp [descendentMul_def]

/-- Right identity $h \circ_R 1_H = h$. -/
@[simp]
theorem descendentMul_one (r : RelativeRotaBaxterGroup H G) (h : H) :
    r.descendentMul h 1 = h := by
  simp [descendentMul_def]

/-- Left inverse $h^\dagger \circ_R h = 1_H$. -/
@[simp]
theorem descendentInv_descendentMul (r : RelativeRotaBaxterGroup H G) (h : H) :
    r.descendentMul (r.descendentInv h) h = 1 := by
  rw [descendentMul_def, r.map_descendentInv, descendentInv_def, ← _root_.map_mul,
    inv_mul_cancel, _root_.map_one]

/-- Right inverse $h \circ_R h^\dagger = 1_H$. -/
@[simp]
theorem descendentMul_descendentInv (r : RelativeRotaBaxterGroup H G) (h : H) :
    r.descendentMul h (r.descendentInv h) = 1 := by
  rw [descendentMul_def, r.act_map_descendentInv, mul_inv_cancel]

/-- Skew left brace distributivity
$h_1 \circ_R (h_2 h_3) = (h_1 \circ_R h_2) h_1^{-1} (h_1 \circ_R h_3)$. -/
theorem skew_brace_distrib (r : RelativeRotaBaxterGroup H G) (h₁ h₂ h₃ : H) :
    r.descendentMul h₁ (h₂ * h₃) =
      r.descendentMul h₁ h₂ * h₁⁻¹ * r.descendentMul h₁ h₃ := by
  simp only [descendentMul_def, map_mul, mul_assoc, inv_mul_cancel_left]

/-- Type synonym carrying the Jiang--Sheng--Zhu descendent group $H^{(\circ_R)}$ of a relative
Rota--Baxter group $(H, G, \phi, R)$. -/
@[expose] def Descendent (_r : RelativeRotaBaxterGroup H G) : Type u := H

/-- Canonical equivalence between the underlying set $H$ and $H^{(\circ_R)}$. -/
@[expose] def toDescendent (r : RelativeRotaBaxterGroup H G) : H ≃ r.Descendent :=
  Equiv.refl H

/-- Group instance on the descendent group $H^{(\circ_R)}$. -/
instance instGroupDescendent (r : RelativeRotaBaxterGroup H G) : Group r.Descendent where
  mul a b := r.toDescendent (r.descendentMul (r.toDescendent.symm a) (r.toDescendent.symm b))
  mul_assoc a b c := r.descendentMul_assoc _ _ _
  one := r.toDescendent 1
  one_mul a := r.one_descendentMul _
  mul_one a := r.descendentMul_one _
  inv a := r.toDescendent (r.descendentInv (r.toDescendent.symm a))
  inv_mul_cancel a := r.descendentInv_descendentMul _

/-- The relative Rota--Baxter operator as a homomorphism $R : H^{(\circ_R)} \to^* G$. -/
@[expose] def descendentHom (r : RelativeRotaBaxterGroup H G) : r.Descendent →* G where
  toFun a := r (r.toDescendent.symm a)
  map_one' := r.map_one
  map_mul' a b := r.map_descendentMul (r.toDescendent.symm a) (r.toDescendent.symm b)

@[simp]
theorem descendentHom_apply (r : RelativeRotaBaxterGroup H G) (h : H) :
    r.descendentHom (r.toDescendent h) = r h :=
  rfl

/-- A relative Rota--Baxter group $(H, G, \phi, R)$ is *trivial* if $\phi : G \to^*
\mathrm{MulAut}\,H$ is the trivial homomorphism. -/
@[expose] def IsTrivial (r : RelativeRotaBaxterGroup H G) : Prop :=
  r.act = 1

/-- Characterization of triviality in terms of pointwise action on $H$. -/
theorem isTrivial_iff (r : RelativeRotaBaxterGroup H G) :
    r.IsTrivial ↔ ∀ (g : G) (h : H), r.act g h = h := by
  simp only [IsTrivial, DFunLike.ext_iff, MonoidHom.one_apply, MulAut.one_apply]

/-- A relative Rota--Baxter group $(H, G, \phi, R)$ is *bijective* if $R : H \to G$ is bijective. -/
@[expose] def IsBijective (r : RelativeRotaBaxterGroup H G) : Prop :=
  Function.Bijective r

/-- Any group homomorphism $f : H \to^* G$ defines a trivial relative Rota--Baxter group
$(H, G, 1, f)$. -/
@[expose] def ofMonoidHom (f : H →* G) : RelativeRotaBaxterGroup H G where
  act := 1
  toFun := f
  map_mul_act' h₁ h₂ := by simp

@[simp]
theorem ofMonoidHom_act (f : H →* G) : (ofMonoidHom f).act = 1 :=
  rfl

@[simp]
theorem ofMonoidHom_apply (f : H →* G) (h : H) : ofMonoidHom f h = f h :=
  rfl

theorem isTrivial_ofMonoidHom (f : H →* G) : (ofMonoidHom f).IsTrivial :=
  rfl

/-- When $(H, G, \phi, R)$ is trivial, $R : H \to^* G$ is a group homomorphism. -/
@[expose] def toMonoidHom (r : RelativeRotaBaxterGroup H G) (hr : r.IsTrivial) : H →* G where
  toFun := r
  map_one' := r.map_one
  map_mul' h₁ h₂ := by
    have hact : r.act (r h₁) h₂ = h₂ := (r.isTrivial_iff.mp hr) (r h₁) h₂
    rw [r.map_mul_act, hact]

@[simp]
theorem toMonoidHom_apply (r : RelativeRotaBaxterGroup H G) (hr : r.IsTrivial) (h : H) :
    r.toMonoidHom hr h = r h :=
  rfl

/-- The trivial-image relative Rota--Baxter group $(H, G, \phi, 1)$ with $R(h) = 1_G$. -/
@[expose] def trivialMap (H' : Type*) (G' : Type*) [Group H'] [Group G'] (φ : G' →* MulAut H') :
    RelativeRotaBaxterGroup H' G' where
  act := φ
  toFun _ := 1
  map_mul_act' _ _ := by simp

@[simp]
theorem trivialMap_apply (φ : G →* MulAut H) (h : H) : trivialMap H G φ h = 1 :=
  rfl

end Basic

section Constructions

/-- The one-element relative Rota--Baxter group $\mathbf{1}$ on `PUnit`. -/
@[expose] def unit : RelativeRotaBaxterGroup PUnit.{u + 1} PUnit.{v + 1} where
  act := 1
  toFun _ := PUnit.unit
  map_mul_act' _ _ := rfl

@[simp]
theorem unit_apply (x : PUnit.{u + 1}) : unit.{u, v} x = PUnit.unit :=
  rfl

/-- Direct product $(H_1 \times H_2, G_1 \times G_2, \phi_1 \times \phi_2, R_1 \times R_2)$ of two
relative Rota--Baxter groups. -/
@[expose] def prod {H₁ : Type u₁} {G₁ : Type v₁} {H₂ : Type u₂} {G₂ : Type v₂}
    [Group H₁] [Group G₁] [Group H₂] [Group G₂]
    (r₁ : RelativeRotaBaxterGroup H₁ G₁) (r₂ : RelativeRotaBaxterGroup H₂ G₂) :
    RelativeRotaBaxterGroup (H₁ × H₂) (G₁ × G₂) where
  act :=
    { toFun := fun g ↦
        { toEquiv := (r₁.act g.1).toEquiv.prodCongr (r₂.act g.2).toEquiv
          map_mul' := fun x y ↦ by ext <;> simp }
      map_one' := by ext x <;> simp
      map_mul' := fun g g' ↦ by ext x <;> simp }
  toFun h := (r₁ h.1, r₂ h.2)
  map_mul_act' h h' := by
    ext
    · exact r₁.map_mul_act h.1 h'.1
    · exact r₂.map_mul_act h.2 h'.2

@[simp]
theorem prod_apply {H₁ : Type u₁} {G₁ : Type v₁} {H₂ : Type u₂} {G₂ : Type v₂}
    [Group H₁] [Group G₁] [Group H₂] [Group G₂]
    (r₁ : RelativeRotaBaxterGroup H₁ G₁) (r₂ : RelativeRotaBaxterGroup H₂ G₂) (h : H₁ × H₂) :
    r₁.prod r₂ h = (r₁ h.1, r₂ h.2) :=
  rfl

@[simp]
theorem prod_act_apply {H₁ : Type u₁} {G₁ : Type v₁} {H₂ : Type u₂} {G₂ : Type v₂}
    [Group H₁] [Group G₁] [Group H₂] [Group G₂]
    (r₁ : RelativeRotaBaxterGroup H₁ G₁) (r₂ : RelativeRotaBaxterGroup H₂ G₂)
    (g : G₁ × G₂) (h : H₁ × H₂) :
    (r₁.prod r₂).act g h = (r₁.act g.1 h.1, r₂.act g.2 h.2) :=
  rfl

/-- Componentwise formula for the descendent multiplication on a direct product. -/
theorem prod_descendentMul {H₁ : Type u₁} {G₁ : Type v₁} {H₂ : Type u₂} {G₂ : Type v₂}
    [Group H₁] [Group G₁] [Group H₂] [Group G₂]
    (r₁ : RelativeRotaBaxterGroup H₁ G₁) (r₂ : RelativeRotaBaxterGroup H₂ G₂)
    (h h' : H₁ × H₂) :
    (r₁.prod r₂).descendentMul h h' = (r₁.descendentMul h.1 h'.1, r₂.descendentMul h.2 h'.2) :=
  rfl

/-- For any group $G$, left conjugation $\mathrm{conj}_g(x) = g x g^{-1}$ and inversion
$R(g) = g^{-1}$ form a bijective weight-$1$ Rota--Baxter group
$(G, G, \mathrm{conj}, (\cdot)^{-1})$. -/
@[expose] def conjInv (G : Type u) [Group G] : RelativeRotaBaxterGroup G G where
  act := MulAut.conj
  toFun g := g⁻¹
  map_mul_act' g₁ g₂ := by
    simp only [MulAut.conj_apply]
    group

@[simp]
theorem conjInv_apply (G : Type u) [Group G] (g : G) : conjInv G g = g⁻¹ :=
  rfl

@[simp]
theorem conjInv_act_apply (G : Type u) [Group G] (g x : G) :
    (conjInv G).act g x = g * x * g⁻¹ :=
  rfl

theorem conjInv_isBijective (G : Type u) [Group G] : (conjInv G).IsBijective :=
  inv_bijective

/-- On the dihedral group $D_4$ of order $8$, $(D_4, D_4, \mathrm{conj}, (\cdot)^{-1})$ is a
non-trivial bijective relative Rota--Baxter group. -/
theorem conjInv_dihedralFour_not_isTrivial : ¬ (conjInv (DihedralGroup 4)).IsTrivial := by
  intro htriv
  have h := (conjInv (DihedralGroup 4)).isTrivial_iff.mp htriv
    (DihedralGroup.sr 0) (DihedralGroup.r 1)
  revert h
  decide

end Constructions

end RelativeRotaBaxterGroup

/-- A *homomorphism* $(\psi, \eta) : (H_1, G_1, \phi_1, R_1) \to (H_2, G_2, \phi_2, R_2)$ of
relative Rota--Baxter groups is a pair of group homomorphisms $\psi : H_1 \to^* H_2$ and
$\eta : G_1 \to^* G_2$ satisfying $\eta \circ R_1 = R_2 \circ \psi$ and
$\psi((\phi_1)_g(h)) = (\phi_2)_{\eta(g)}(\psi(h))$ for all $g \in G_1$ and $h \in H_1$. -/
structure RelativeRotaBaxterHom {H₁ : Type u₁} {G₁ : Type v₁} {H₂ : Type u₂} {G₂ : Type v₂}
    [Group H₁] [Group G₁] [Group H₂] [Group G₂]
    (r₁ : RelativeRotaBaxterGroup H₁ G₁) (r₂ : RelativeRotaBaxterGroup H₂ G₂) where
  /-- The group homomorphism on the acted-upon groups $H_1 \to^* H_2$. -/
  toLeftHom : H₁ →* H₂
  /-- The group homomorphism on the acting groups $G_1 \to^* G_2$. -/
  toRightHom : G₁ →* G₂
  /-- Operator compatibility $\eta(R_1(h)) = R_2(\psi(h))$. -/
  map_op' : ∀ h : H₁, toRightHom (r₁ h) = r₂ (toLeftHom h)
  /-- Action equivariance $\psi((\phi_1)_g(h)) = (\phi_2)_{\eta(g)}(\psi(h))$. -/
  map_act' : ∀ (g : G₁) (h : H₁),
    toLeftHom (r₁.act g h) = r₂.act (toRightHom g) (toLeftHom h)

namespace RelativeRotaBaxterHom

section

variable {H₁ : Type u₁} {G₁ : Type v₁} {H₂ : Type u₂} {G₂ : Type v₂} {H₃ : Type u₃} {G₃ : Type v₃}
  [Group H₁] [Group G₁] [Group H₂] [Group G₂] [Group H₃] [Group G₃]
  {r₁ : RelativeRotaBaxterGroup H₁ G₁} {r₂ : RelativeRotaBaxterGroup H₂ G₂}
  {r₃ : RelativeRotaBaxterGroup H₃ G₃}

/-- Two homomorphisms of relative Rota--Baxter groups are equal when their left and right group
homomorphisms agree. -/
@[ext]
theorem ext {f g : RelativeRotaBaxterHom r₁ r₂} (hl : f.toLeftHom = g.toLeftHom)
    (hr : f.toRightHom = g.toRightHom) : f = g := by
  cases f
  cases g
  simp only [mk.injEq]
  exact ⟨hl, hr⟩

/-- Operator compatibility $\eta(R_1(h)) = R_2(\psi(h))$. -/
@[simp]
theorem map_op (f : RelativeRotaBaxterHom r₁ r₂) (h : H₁) :
    f.toRightHom (r₁ h) = r₂ (f.toLeftHom h) :=
  f.map_op' h

/-- Action equivariance $\psi((\phi_1)_g(h)) = (\phi_2)_{\eta(g)}(\psi(h))$. -/
@[simp]
theorem map_act (f : RelativeRotaBaxterHom r₁ r₂) (g : G₁) (h : H₁) :
    f.toLeftHom (r₁.act g h) = r₂.act (f.toRightHom g) (f.toLeftHom h) :=
  f.map_act' g h

/-- The identity homomorphism on a relative Rota--Baxter group. -/
@[expose] def id (r : RelativeRotaBaxterGroup H₁ G₁) : RelativeRotaBaxterHom r r where
  toLeftHom := MonoidHom.id H₁
  toRightHom := MonoidHom.id G₁
  map_op' _ := rfl
  map_act' _ _ := rfl

@[simp]
theorem id_toLeftHom (r : RelativeRotaBaxterGroup H₁ G₁) :
    (id r).toLeftHom = MonoidHom.id H₁ :=
  rfl

@[simp]
theorem id_toRightHom (r : RelativeRotaBaxterGroup H₁ G₁) :
    (id r).toRightHom = MonoidHom.id G₁ :=
  rfl

/-- Composition of homomorphisms of relative Rota--Baxter groups. -/
@[expose] def comp (g : RelativeRotaBaxterHom r₂ r₃) (f : RelativeRotaBaxterHom r₁ r₂) :
    RelativeRotaBaxterHom r₁ r₃ where
  toLeftHom := g.toLeftHom.comp f.toLeftHom
  toRightHom := g.toRightHom.comp f.toRightHom
  map_op' h := by simp
  map_act' x h := by simp

@[simp]
theorem comp_toLeftHom (g : RelativeRotaBaxterHom r₂ r₃) (f : RelativeRotaBaxterHom r₁ r₂) :
    (g.comp f).toLeftHom = g.toLeftHom.comp f.toLeftHom :=
  rfl

@[simp]
theorem comp_toRightHom (g : RelativeRotaBaxterHom r₂ r₃) (f : RelativeRotaBaxterHom r₁ r₂) :
    (g.comp f).toRightHom = g.toRightHom.comp f.toRightHom :=
  rfl

/-- A homomorphism of relative Rota--Baxter groups is an *embedding* if both component group
homomorphisms are injective. -/
@[expose] def IsEmbedding (f : RelativeRotaBaxterHom r₁ r₂) : Prop :=
  Function.Injective f.toLeftHom ∧ Function.Injective f.toRightHom

/-- A homomorphism of relative Rota--Baxter groups is an *epimorphism* if both component group
homomorphisms are surjective. -/
@[expose] def IsEpimorphism (f : RelativeRotaBaxterHom r₁ r₂) : Prop :=
  Function.Surjective f.toLeftHom ∧ Function.Surjective f.toRightHom

/-- Induced group homomorphism $H_1^{(\circ_{R_1})} \to^* H_2^{(\circ_{R_2})}$ on descendent
groups. -/
@[expose] def descendentMap (f : RelativeRotaBaxterHom r₁ r₂) : r₁.Descendent →* r₂.Descendent where
  toFun a := r₂.toDescendent (f.toLeftHom (r₁.toDescendent.symm a))
  map_one' := map_one f.toLeftHom
  map_mul' a b := by
    change f.toLeftHom (r₁.descendentMul _ _) = r₂.descendentMul _ _
    simp [RelativeRotaBaxterGroup.descendentMul_def]

@[simp]
theorem descendentMap_apply (f : RelativeRotaBaxterHom r₁ r₂) (h : H₁) :
    f.descendentMap (r₁.toDescendent h) = r₂.toDescendent (f.toLeftHom h) :=
  rfl

end

end RelativeRotaBaxterHom

/-- An *isomorphism* $(\psi, \eta) : (H_1, G_1, \phi_1, R_1) \simeq (H_2, G_2, \phi_2, R_2)$ of
relative Rota--Baxter groups is a pair of group isomorphisms $\psi : H_1 \simeq^* H_2$ and
$\eta : G_1 \simeq^* G_2$ satisfying $\eta(R_1(h)) = R_2(\psi(h))$ and
$\psi((\phi_1)_g(h)) = (\phi_2)_{\eta(g)}(\psi(h))$. -/
structure RelativeRotaBaxterEquiv {H₁ : Type u₁} {G₁ : Type v₁} {H₂ : Type u₂} {G₂ : Type v₂}
    [Group H₁] [Group G₁] [Group H₂] [Group G₂]
    (r₁ : RelativeRotaBaxterGroup H₁ G₁) (r₂ : RelativeRotaBaxterGroup H₂ G₂) where
  /-- The group isomorphism $H_1 \simeq^* H_2$. -/
  toLeftEquiv : H₁ ≃* H₂
  /-- The group isomorphism $G_1 \simeq^* G_2$. -/
  toRightEquiv : G₁ ≃* G₂
  /-- Operator compatibility $\eta(R_1(h)) = R_2(\psi(h))$. -/
  map_op' : ∀ h : H₁, toRightEquiv (r₁ h) = r₂ (toLeftEquiv h)
  /-- Action equivariance $\psi((\phi_1)_g(h)) = (\phi_2)_{\eta(g)}(\psi(h))$. -/
  map_act' : ∀ (g : G₁) (h : H₁),
    toLeftEquiv (r₁.act g h) = r₂.act (toRightEquiv g) (toLeftEquiv h)

namespace RelativeRotaBaxterEquiv

section

variable {H₁ : Type u₁} {G₁ : Type v₁} {H₂ : Type u₂} {G₂ : Type v₂} {H₃ : Type u₃} {G₃ : Type v₃}
  [Group H₁] [Group G₁] [Group H₂] [Group G₂] [Group H₃] [Group G₃]
  {r₁ : RelativeRotaBaxterGroup H₁ G₁} {r₂ : RelativeRotaBaxterGroup H₂ G₂}
  {r₃ : RelativeRotaBaxterGroup H₃ G₃}

/-- Two isomorphisms of relative Rota--Baxter groups are equal when their left and right group
isomorphisms agree. -/
@[ext]
theorem ext {e₁ e₂ : RelativeRotaBaxterEquiv r₁ r₂} (hl : e₁.toLeftEquiv = e₂.toLeftEquiv)
    (hr : e₁.toRightEquiv = e₂.toRightEquiv) : e₁ = e₂ := by
  cases e₁
  cases e₂
  simp only [mk.injEq]
  exact ⟨hl, hr⟩

/-- Operator compatibility $\eta(R_1(h)) = R_2(\psi(h))$. -/
@[simp]
theorem map_op (e : RelativeRotaBaxterEquiv r₁ r₂) (h : H₁) :
    e.toRightEquiv (r₁ h) = r₂ (e.toLeftEquiv h) :=
  e.map_op' h

/-- Action equivariance $\psi((\phi_1)_g(h)) = (\phi_2)_{\eta(g)}(\psi(h))$. -/
@[simp]
theorem map_act (e : RelativeRotaBaxterEquiv r₁ r₂) (g : G₁) (h : H₁) :
    e.toLeftEquiv (r₁.act g h) = r₂.act (e.toRightEquiv g) (e.toLeftEquiv h) :=
  e.map_act' g h

/-- Forgetful conversion from an isomorphism to a homomorphism of relative Rota--Baxter groups. -/
@[expose] def toHom (e : RelativeRotaBaxterEquiv r₁ r₂) : RelativeRotaBaxterHom r₁ r₂ where
  toLeftHom := e.toLeftEquiv.toMonoidHom
  toRightHom := e.toRightEquiv.toMonoidHom
  map_op' := e.map_op'
  map_act' := e.map_act'

/-- Identity isomorphism on a relative Rota--Baxter group. -/
@[expose] def refl (r : RelativeRotaBaxterGroup H₁ G₁) : RelativeRotaBaxterEquiv r r where
  toLeftEquiv := MulEquiv.refl H₁
  toRightEquiv := MulEquiv.refl G₁
  map_op' _ := rfl
  map_act' _ _ := rfl

@[simp]
theorem refl_toLeftEquiv (r : RelativeRotaBaxterGroup H₁ G₁) :
    (refl r).toLeftEquiv = MulEquiv.refl H₁ :=
  rfl

@[simp]
theorem refl_toRightEquiv (r : RelativeRotaBaxterGroup H₁ G₁) :
    (refl r).toRightEquiv = MulEquiv.refl G₁ :=
  rfl

/-- Inverse of an isomorphism of relative Rota--Baxter groups. -/
@[expose] def symm (e : RelativeRotaBaxterEquiv r₁ r₂) : RelativeRotaBaxterEquiv r₂ r₁ where
  toLeftEquiv := e.toLeftEquiv.symm
  toRightEquiv := e.toRightEquiv.symm
  map_op' h₂ := by
    apply e.toRightEquiv.injective
    simp
  map_act' g₂ h₂ := by
    apply e.toLeftEquiv.injective
    simp

@[simp]
theorem symm_toLeftEquiv (e : RelativeRotaBaxterEquiv r₁ r₂) :
    e.symm.toLeftEquiv = e.toLeftEquiv.symm :=
  rfl

@[simp]
theorem symm_toRightEquiv (e : RelativeRotaBaxterEquiv r₁ r₂) :
    e.symm.toRightEquiv = e.toRightEquiv.symm :=
  rfl

/-- Transitivity (diagrammatic composition) of isomorphisms of relative Rota--Baxter groups. -/
@[expose] def trans (e₁ : RelativeRotaBaxterEquiv r₁ r₂) (e₂ : RelativeRotaBaxterEquiv r₂ r₃) :
    RelativeRotaBaxterEquiv r₁ r₃ where
  toLeftEquiv := e₁.toLeftEquiv.trans e₂.toLeftEquiv
  toRightEquiv := e₁.toRightEquiv.trans e₂.toRightEquiv
  map_op' h := by simp
  map_act' g h := by simp

@[simp]
theorem trans_toLeftEquiv (e₁ : RelativeRotaBaxterEquiv r₁ r₂)
    (e₂ : RelativeRotaBaxterEquiv r₂ r₃) :
    (e₁.trans e₂).toLeftEquiv = e₁.toLeftEquiv.trans e₂.toLeftEquiv :=
  rfl

@[simp]
theorem trans_toRightEquiv (e₁ : RelativeRotaBaxterEquiv r₁ r₂)
    (e₂ : RelativeRotaBaxterEquiv r₂ r₃) :
    (e₁.trans e₂).toRightEquiv = e₁.toRightEquiv.trans e₂.toRightEquiv :=
  rfl

/-- A homomorphism of relative Rota--Baxter groups whose component group homomorphisms are
bijective upgrades to an isomorphism of relative Rota--Baxter groups. -/
@[expose] noncomputable def ofBijective (f : RelativeRotaBaxterHom r₁ r₂)
    (hl : Function.Bijective f.toLeftHom) (hr : Function.Bijective f.toRightHom) :
    RelativeRotaBaxterEquiv r₁ r₂ where
  toLeftEquiv := MulEquiv.ofBijective f.toLeftHom hl
  toRightEquiv := MulEquiv.ofBijective f.toRightHom hr
  map_op' := f.map_op'
  map_act' := f.map_act'

end

end RelativeRotaBaxterEquiv

/-- The automorphism group $\mathrm{Aut}(H, G, \phi, R)$ of a relative Rota--Baxter group under
composition of automorphisms. -/
abbrev RelativeRotaBaxterAut {H : Type u} {G : Type v} [Group H] [Group G]
    (r : RelativeRotaBaxterGroup H G) : Type (max u v) :=
  RelativeRotaBaxterEquiv r r

namespace RelativeRotaBaxterAut

variable {H : Type u} {G : Type v} [Group H] [Group G] {r : RelativeRotaBaxterGroup H G}

/-- Group instance on $\mathrm{Aut}(H, G, \phi, R)$ with multiplication given by composition
`e₁ * e₂ = e₂.trans e₁` (matching `MulAut`). -/
instance instGroup : Group (RelativeRotaBaxterAut r) where
  mul e₁ e₂ := e₂.trans e₁
  mul_assoc e₁ e₂ e₃ := by ext <;> rfl
  one := RelativeRotaBaxterEquiv.refl r
  one_mul e := by ext <;> rfl
  mul_one e := by ext <;> rfl
  inv e := e.symm
  inv_mul_cancel e := by
    ext x
    · exact e.toLeftEquiv.symm_apply_apply x
    · exact e.toRightEquiv.symm_apply_apply x

@[simp]
theorem one_toLeftEquiv : (1 : RelativeRotaBaxterAut r).toLeftEquiv = 1 :=
  rfl

@[simp]
theorem one_toRightEquiv : (1 : RelativeRotaBaxterAut r).toRightEquiv = 1 :=
  rfl

@[simp]
theorem mul_toLeftEquiv (e₁ e₂ : RelativeRotaBaxterAut r) :
    (e₁ * e₂).toLeftEquiv = e₁.toLeftEquiv * e₂.toLeftEquiv :=
  rfl

@[simp]
theorem mul_toRightEquiv (e₁ e₂ : RelativeRotaBaxterAut r) :
    (e₁ * e₂).toRightEquiv = e₁.toRightEquiv * e₂.toRightEquiv :=
  rfl

@[simp]
theorem inv_toLeftEquiv (e : RelativeRotaBaxterAut r) :
    e⁻¹.toLeftEquiv = e.toLeftEquiv⁻¹ :=
  rfl

@[simp]
theorem inv_toRightEquiv (e : RelativeRotaBaxterAut r) :
    e⁻¹.toRightEquiv = e.toRightEquiv⁻¹ :=
  rfl

end RelativeRotaBaxterAut

end PaperLib.GroupWithAction
