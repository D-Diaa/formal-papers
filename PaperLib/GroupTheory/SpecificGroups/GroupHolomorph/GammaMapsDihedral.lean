/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.SkewBrace.Holomorph

import PaperLib.GroupTheory.SpecificGroups.Dihedral

/-!
# Group Holomorphs, Skew $\gamma$-Maps, and Infinite Dihedral Coordinates

This module develops two general, reusable group-theoretic frameworks proved unconditionally under
standard Lean axioms:

1. **Holomorphs, $\gamma$-maps, and skew left braces**: for any multiplicative group $G$, we define
   $\gamma$-maps $\gamma : G \to \mathrm{Aut}(G)$ satisfying the functional equation
   $\gamma(a \cdot \gamma(a)(b)) = \gamma(a) \circ \gamma(b)$ (`PaperLib.Holomorph.IsGammaMap`
   and `PaperLib.Holomorph.GammaMap`), the right conjugation action
   $\gamma^\varphi(a) = \varphi^{-1} \circ \gamma(\varphi(a)) \circ \varphi$ of
   $\varphi \in \mathrm{Aut}(G)$ (`PaperLib.Holomorph.GammaMap.conjAct`), the equivalence relation
   $\gamma_1 \sim \gamma_2$ and its quotient `PaperLib.Holomorph.GammaMapEquivClass`, the
   associated skew left brace `PaperLib.Holomorph.GammaMapBrace γ` with circle multiplication
   $a \circ b = a \cdot \gamma(a)(b)$, and the canonical three-way bijections relating
   `SkewLeftBraceIsoClass (Additive G)`, `Holomorph.RegularSubgroupConjClass (Additive G)`, and
   `PaperLib.Holomorph.GammaMapEquivClass G`.
2. **Coordinate calculus on $D_\infty$ and $\mathrm{Aut}(D_\infty)$**: on the canonical infinite
   dihedral carrier $D_\infty = \mathtt{DihedralGroup\ 0}$, we establish the $(a, s) = x^a y^s$
   coordinate system `(a : ℤ, s : ZMod 2)` (`PaperLib.DihedralGroup.dInfCoordEquiv`) with
   multiplication $(a, s)(b, t) = (a + (-1)^s b, s + t)$ and inversion
   $(a, s)^{-1} = (-(-1)^s a, s)$, together with the explicit parametrization
   $\mathrm{Aut}(D_\infty) = \{[b, t] \mid b \in \mathbb{Z},\, t \in \mathbb{Z}/2\mathbb{Z}\}$
   acting by $[b, t](a, s) = ((-1)^t a + b s, s)$ (`PaperLib.DihedralGroup.dInfAutEquiv`) and its
   composition, inversion, and conjugation laws.

## Main definitions

* `PaperLib.Holomorph.IsGammaMap`, `PaperLib.Holomorph.GammaMap`,
  `PaperLib.Holomorph.GammaMap.ofIsGammaMap`, `PaperLib.Holomorph.GammaMap.trivial`,
  `PaperLib.Holomorph.GammaMap.conjAct`, `PaperLib.Holomorph.GammaMap.Equiv`,
  `PaperLib.Holomorph.GammaMapEquivClass`, `PaperLib.Holomorph.GammaMapBrace`.
* `PaperLib.Holomorph.mulEquivMultAdd`, `PaperLib.Holomorph.GammaMap.toRegularSubgroup`,
  `PaperLib.Holomorph.GammaMap.ofRegularSubgroup`,
  `PaperLib.Holomorph.gammaMapEquivRegularSubgroup`,
  `PaperLib.Holomorph.isoClassEquivRegularSubgroupConjClass`,
  `PaperLib.Holomorph.regularSubgroupConjClassEquivGammaMapClass`,
  `PaperLib.Holomorph.isoClassEquivGammaMapClass`.
* `PaperLib.DihedralGroup.zmod2Sign`, `PaperLib.DihedralGroup.zmod2ToInt`,
  `PaperLib.DihedralGroup.dInfMk`, `PaperLib.DihedralGroup.dInfFst`,
  `PaperLib.DihedralGroup.dInfSnd`, `PaperLib.DihedralGroup.dInfCoordEquiv`.
* `PaperLib.DihedralGroup.dInfAut`, `PaperLib.DihedralGroup.dInfAutP`,
  `PaperLib.DihedralGroup.dInfAutQ`, `PaperLib.DihedralGroup.dInfAutEquiv`.

## Main results

* `PaperLib.Holomorph.IsGammaMap.map_one`, `PaperLib.Holomorph.IsGammaMap.map_inv_apply_inv`,
  `PaperLib.Holomorph.GammaMap.conjAct_one`, `PaperLib.Holomorph.GammaMap.conjAct_mul`:
  basic identities and right action of $\mathrm{Aut}(G)$ on $\gamma$-maps.
* `PaperLib.Holomorph.nonempty_skewLeftBraceEquiv_gammaMapBrace_iff`,
  `PaperLib.Holomorph.exists_gammaMap_skewLeftBraceEquiv`,
  `PaperLib.Holomorph.GammaMap.equiv_iff_holomorph_conj`: isomorphism and conjugacy
  characterizations linking $\gamma$-maps, skew left braces, and regular subgroups.
* `PaperLib.DihedralGroup.dInfMk_mul`, `PaperLib.DihedralGroup.dInfMk_inv`,
  `PaperLib.DihedralGroup.dInfAut_dInfAutP_dInfAutQ`, `PaperLib.DihedralGroup.range_dInfAut`,
  `PaperLib.DihedralGroup.dInfAut_mul`, `PaperLib.DihedralGroup.dInfAut_inv`,
  `PaperLib.DihedralGroup.dInfAut_conj`: coordinate group laws in $D_\infty$ and
  $\mathrm{Aut}(D_\infty)$.
* `PaperLib.Holomorph.GammaMap.trivial_toRegularSubgroup_eq_translationSubgroup`,
  `PaperLib.Holomorph.GammaMap.exists_ne_trivial_dInf`,
  `PaperLib.DihedralGroup.dInfAut_one_zero_mul_zero_one_ne`,
  `PaperLib.DihedralGroup.not_isMulCommutative_mulAut_dihedralZero`: translation-subgroup
  identification, nontrivial $\gamma$-map existence on $D_\infty$, and noncommutativity of
  $\mathrm{Aut}(D_\infty)$.

## References

* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Springer New York, NY, Ch. I,
  Sections 2–5, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [P. M. Cohn, *Basic algebra. Groups, rings and fields*][cohn_2003] (2003), London: Springer,
  Ch. 3, ISBN 1-85233-587-4, Zbl 1003.00001.
* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Springer-Verlag, 1977, Ch. I, §1
  and Ch. IV (Infinite Dihedral Group), ISBN 3-540-07642-5.

## Tags

group holomorph, gamma-map, skew left brace, regular subgroup, infinite dihedral group
-/

public section

namespace PaperLib

namespace Holomorph

/-! ### 1. $\gamma$-Maps and the Action of $\mathrm{Aut}(G)$ -/

section IsGammaMapSection

variable {G : Type*} [Group G]

/-- A map $\gamma : G \to \mathrm{Aut}(G)$ is a **$\gamma$-map** on $G$ if
$\gamma(a \cdot \gamma(a)(b)) = \gamma(a) \circ \gamma(b)$ holds for all $a, b \in G$. -/
@[expose]
def IsGammaMap (γ : G → MulAut G) : Prop :=
  ∀ a b : G, γ (a * γ a b) = γ a * γ b

/-- Definitional equality for `IsGammaMap`. -/
theorem isGammaMap_def (γ : G → MulAut G) :
    IsGammaMap γ = ∀ a b : G, γ (a * γ a b) = γ a * γ b := rfl

/-- Characterization of `IsGammaMap` as the functional equation
`∀ a b : G, γ (a * γ a b) = γ a * γ b`. -/
theorem isGammaMap_iff (γ : G → MulAut G) :
    IsGammaMap γ ↔ ∀ a b : G, γ (a * γ a b) = γ a * γ b := Iff.rfl

/-- Every $\gamma$-map sends $1 \in G$ to $\mathrm{id}_G \in \mathrm{Aut}(G)$. -/
theorem IsGammaMap.map_one {γ : G → MulAut G} (hγ : IsGammaMap γ) : γ 1 = 1 :=
  mul_left_cancel ((hγ 1 1).symm.trans (by simp))

/-- Inversion identity for a $\gamma$-map: $\gamma(\gamma(a)^{-1}(a^{-1})) = \gamma(a)^{-1}$. -/
theorem IsGammaMap.map_inv_apply_inv {γ : G → MulAut G} (hγ : IsGammaMap γ) (a : G) :
    γ ((γ a)⁻¹ a⁻¹) = (γ a)⁻¹ := by
  have h := hγ a ((γ a)⁻¹ a⁻¹)
  rw [← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply, mul_inv_cancel, hγ.map_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

end IsGammaMapSection

/-- Bundled $\gamma$-map $\gamma : G \to \mathrm{Aut}(G)$ satisfying
$\gamma(a \cdot \gamma(a)(b)) = \gamma(a) \circ \gamma(b)$ for all $a, b \in G$. -/
structure GammaMap (G : Type*) [Group G] where
  /-- The underlying function $G \to \mathrm{Aut}(G)$. -/
  toFun : G → MulAut G
  /-- The $\gamma$-map functional equation $\gamma(a \cdot \gamma(a)(b)) = \gamma(a) \gamma(b)$. -/
  map_mul_apply' : ∀ a b : G, toFun (a * toFun a b) = toFun a * toFun b

namespace GammaMap

section GammaMapAPI

variable {G : Type*} [Group G]

instance instFunLike : FunLike (GammaMap G) G (MulAut G) where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- The underlying function `γ.toFun` coincides with the coercion of `γ`. -/
@[simp]
theorem toFun_eq_coe (γ : GammaMap G) : γ.toFun = γ := rfl

/-- Evaluating a bundled `GammaMap` constructed via `⟨f, hf⟩` agrees with `f`. -/
@[simp]
theorem mk_apply (f : G → MulAut G) (hf : ∀ a b : G, f (a * f a b) = f a * f b) (a : G) :
    (⟨f, hf⟩ : GammaMap G) a = f a := rfl

/-- Pointwise extensionality for bundled $\gamma$-maps. -/
@[ext]
theorem ext {γ₁ γ₂ : GammaMap G} (h : ∀ a : G, γ₁ a = γ₂ a) : γ₁ = γ₂ :=
  DFunLike.ext γ₁ γ₂ h

/-- Every bundled `GammaMap G` satisfies `IsGammaMap`. -/
theorem isGammaMap (γ : GammaMap G) : IsGammaMap γ := γ.map_mul_apply'

/-- Defining functional equation $\gamma(a \cdot \gamma(a)(b)) = \gamma(a) \gamma(b)$. -/
theorem map_mul_apply (γ : GammaMap G) (a b : G) : γ (a * γ a b) = γ a * γ b :=
  γ.map_mul_apply' a b

/-- Every bundled $\gamma$-map maps $1 \in G$ to $1 \in \mathrm{Aut}(G)$. -/
@[simp, grind =]
theorem map_one (γ : GammaMap G) : γ 1 = 1 := γ.isGammaMap.map_one

/-- Inversion identity $\gamma(\gamma(a)^{-1}(a^{-1})) = \gamma(a)^{-1}$. -/
theorem map_inv_apply_inv (γ : GammaMap G) (a : G) : γ ((γ a)⁻¹ a⁻¹) = (γ a)⁻¹ :=
  γ.isGammaMap.map_inv_apply_inv a

/-- Bundle a map $\gamma : G \to \mathrm{Aut}(G)$ satisfying `IsGammaMap γ` into `GammaMap G`. -/
@[expose]
def ofIsGammaMap (γ : G → MulAut G) (h : IsGammaMap γ) : GammaMap G := ⟨γ, h⟩

/-- Definitional equality for `GammaMap.ofIsGammaMap`. -/
theorem ofIsGammaMap_def (γ : G → MulAut G) (h : IsGammaMap γ) : ofIsGammaMap γ h = ⟨γ, h⟩ := rfl

/-- Evaluation of `GammaMap.ofIsGammaMap γ h` agrees with `γ`. -/
@[simp, grind =]
theorem ofIsGammaMap_apply (γ : G → MulAut G) (h : IsGammaMap γ) (a : G) :
    ofIsGammaMap γ h a = γ a := rfl

variable (G) in
/-- The trivial $\gamma$-map sending every $a \in G$ to $\mathrm{id}_G \in \mathrm{Aut}(G)$. -/
@[expose]
def trivial : GammaMap G := ⟨fun _ ↦ 1, by simp⟩

/-- Definitional equality for `GammaMap.trivial`. -/
theorem trivial_def : trivial G = ⟨fun _ ↦ 1, fun _ _ ↦ (mul_one 1).symm⟩ := rfl

/-- The trivial $\gamma$-map evaluates to `1` at every element. -/
@[simp, grind =]
theorem trivial_apply (a : G) : trivial G a = 1 := rfl

instance instInhabited : Inhabited (GammaMap G) := ⟨trivial G⟩

/-- Right conjugation action $\gamma^\varphi(a) = \varphi^{-1} \circ \gamma(\varphi(a)) \circ
\varphi$ of $\varphi \in \mathrm{Aut}(G)$ on $\gamma \in \mathrm{GammaMap}(G)$. -/
@[expose]
def conjAct (φ : MulAut G) (γ : GammaMap G) : GammaMap G where
  toFun a := φ⁻¹ * γ (φ a) * φ
  map_mul_apply' a b := by
    have harg : φ (a * (φ⁻¹ * γ (φ a) * φ) b) = φ a * γ (φ a) (φ b) := by
      rw [_root_.map_mul, MulAut.mul_apply, MulAut.mul_apply, MulAut.inv_apply,
        MulEquiv.apply_symm_apply]
    rw [harg, γ.map_mul_apply]
    simp [mul_assoc]

/-- Definitional equality for `GammaMap.conjAct` applied to $a \in G$. -/
theorem conjAct_def (φ : MulAut G) (γ : GammaMap G) (a : G) :
    γ.conjAct φ a = φ⁻¹ * γ (φ a) * φ := rfl

/-- Evaluation of `γ.conjAct φ` at `a : G`. -/
@[simp, grind =]
theorem conjAct_apply (φ : MulAut G) (γ : GammaMap G) (a : G) :
    γ.conjAct φ a = φ⁻¹ * γ (φ a) * φ := rfl

/-- Pointwise evaluation $(\gamma^\varphi(a))(b) = \varphi^{-1}(\gamma(\varphi(a))(\varphi(b)))$. -/
theorem conjAct_apply_apply (φ : MulAut G) (γ : GammaMap G) (a b : G) :
    (γ.conjAct φ a) b = φ⁻¹ (γ (φ a) (φ b)) := rfl

/-- The identity automorphism acts trivially under `conjAct`. -/
@[simp, grind =]
theorem conjAct_one (γ : GammaMap G) : γ.conjAct 1 = γ := by ext a; simp

/-- Right-action composition law $(\gamma^\varphi)^\psi = \gamma^{\varphi \psi}$. -/
theorem conjAct_mul (φ ψ : MulAut G) (γ : GammaMap G) :
    (γ.conjAct φ).conjAct ψ = γ.conjAct (φ * ψ) := by ext a; simp [mul_assoc]

/-- Acting by `φ` and then `φ⁻¹` under `conjAct` recovers `γ`. -/
@[simp]
theorem conjAct_inv_cancel (φ : MulAut G) (γ : GammaMap G) :
    (γ.conjAct φ).conjAct φ⁻¹ = γ := by
  rw [conjAct_mul, mul_inv_cancel, conjAct_one]

/-- Acting by `φ⁻¹` and then `φ` under `conjAct` recovers `γ`. -/
@[simp]
theorem conjAct_cancel_inv (φ : MulAut G) (γ : GammaMap G) :
    (γ.conjAct φ⁻¹).conjAct φ = γ := by
  rw [conjAct_mul, inv_mul_cancel, conjAct_one]

/-- Equivalence relation $\gamma_1 \sim \gamma_2$ on `GammaMap G` induced by $\mathrm{Aut}(G)$. -/
@[expose]
def Equiv (γ₁ γ₂ : GammaMap G) : Prop := ∃ φ : MulAut G, γ₁.conjAct φ = γ₂

/-- Definitional equality for `GammaMap.Equiv`. -/
theorem equiv_def (γ₁ γ₂ : GammaMap G) : Equiv γ₁ γ₂ = ∃ φ : MulAut G, γ₁.conjAct φ = γ₂ := rfl

/-- Equivalence characterization for `GammaMap.Equiv`. -/
theorem equiv_iff (γ₁ γ₂ : GammaMap G) : Equiv γ₁ γ₂ ↔ ∃ φ : MulAut G, γ₁.conjAct φ = γ₂ :=
  Iff.rfl

/-- Reflexivity of `GammaMap.Equiv`. -/
theorem equiv_refl (γ : GammaMap G) : Equiv γ γ := ⟨1, conjAct_one γ⟩

/-- Symmetry of `GammaMap.Equiv`. -/
theorem equiv_symm {γ₁ γ₂ : GammaMap G} : Equiv γ₁ γ₂ → Equiv γ₂ γ₁ :=
  fun ⟨φ, h⟩ ↦ ⟨φ⁻¹, h ▸ conjAct_inv_cancel φ γ₁⟩

/-- Transitivity of `GammaMap.Equiv`. -/
theorem equiv_trans {γ₁ γ₂ γ₃ : GammaMap G} : Equiv γ₁ γ₂ → Equiv γ₂ γ₃ → Equiv γ₁ γ₃ :=
  fun ⟨φ, h₁⟩ ⟨ψ, h₂⟩ ↦ ⟨φ * ψ, h₂ ▸ h₁ ▸ (conjAct_mul φ ψ γ₁).symm⟩

variable (G) in
/-- Setoid on `GammaMap G` defined by `GammaMap.Equiv`. -/
@[instance_reducible]
instance instSetoid : Setoid (GammaMap G) := ⟨Equiv, ⟨equiv_refl, equiv_symm, equiv_trans⟩⟩

end GammaMapAPI

end GammaMap

/-- Quotient type of $\sim$-equivalence classes of $\gamma$-maps on $G$. -/
@[expose]
def GammaMapEquivClass (G : Type*) [Group G] : Type _ := Quotient (GammaMap.instSetoid G)

namespace GammaMapEquivClass

section EquivClassAPI

variable {G : Type*} [Group G]

/-- Project a bundled $\gamma$-map $\gamma$ to its equivalence class in `GammaMapEquivClass G`. -/
@[expose]
def mk (γ : GammaMap G) : GammaMapEquivClass G := Quotient.mk (GammaMap.instSetoid G) γ

/-- Definitional equality for `GammaMapEquivClass.mk`. -/
theorem mk_def (γ : GammaMap G) : mk γ = Quotient.mk (GammaMap.instSetoid G) γ := rfl

/-- The quotient projection `GammaMapEquivClass.mk` is surjective. -/
theorem mk_surjective : Function.Surjective (mk (G := G)) := Quotient.mk_surjective

/-- Two $\gamma$-maps project to the same class iff they are `GammaMap.Equiv`. -/
@[simp, grind =]
theorem mk_eq_iff {γ₁ γ₂ : GammaMap G} : mk γ₁ = mk γ₂ ↔ GammaMap.Equiv γ₁ γ₂ :=
  Quotient.eq

end EquivClassAPI

end GammaMapEquivClass

/-! ### 2. Skew Left Brace Associated to a $\gamma$-Map and Holomorph Bijections -/

/-- Carrier wrapper equipping $G$ with the skew left brace structure associated to
$\gamma : \mathrm{GammaMap}(G)$, with group addition and circle multiplication
$a \circ b = a \cdot \gamma(a)(b)$. -/
structure GammaMapBrace {G : Type*} [Group G] (γ : GammaMap G) where
  /-- Wrap an element of $G$ into `GammaMapBrace γ`. -/
  ofMul ::
  /-- Extract the underlying element of $G$. -/
  toMul : G

section GammaMapBraceSection

variable {G : Type*} [Group G]

namespace GammaMapBrace

variable {γ : GammaMap G}

/-- Extensionality for `GammaMapBrace γ`. -/
@[ext]
theorem ext {x y : GammaMapBrace γ} (h : x.toMul = y.toMul) : x = y := by
  cases x; cases y; cases h; rfl

/-- Wrapping `x.toMul` via `ofMul` recovers `x`. -/
@[simp, grind =]
theorem ofMul_toMul (x : GammaMapBrace γ) : ofMul x.toMul = x := rfl

/-- Unwrapping `ofMul a` via `toMul` recovers `a`. -/
@[simp]
theorem toMul_ofMul (a : G) : (ofMul a : GammaMapBrace γ).toMul = a := rfl

/-- Additive group structure on `GammaMapBrace γ` inherited from the group operation of $G$. -/
instance instAddGroup (γ : GammaMap G) : AddGroup (GammaMapBrace γ) where
  zero := ⟨1⟩
  add x y := ⟨x.toMul * y.toMul⟩
  neg x := ⟨x.toMul⁻¹⟩
  sub x y := ⟨x.toMul * y.toMul⁻¹⟩
  nsmul n x := ⟨x.toMul ^ n⟩
  zsmul n x := ⟨x.toMul ^ n⟩
  add_assoc x y z := ext (mul_assoc x.toMul y.toMul z.toMul)
  zero_add x := ext (one_mul x.toMul)
  add_zero x := ext (mul_one x.toMul)
  neg_add_cancel x := ext (inv_mul_cancel x.toMul)
  sub_eq_add_neg _ _ := rfl
  nsmul_zero x := ext (pow_zero x.toMul)
  nsmul_succ n x := ext (pow_succ x.toMul n)
  zsmul_zero' x := ext (zpow_zero x.toMul)
  zsmul_succ' n x := ext (DivInvMonoid.zpow_succ' n x.toMul)
  zsmul_neg' n x := ext (DivInvMonoid.zpow_neg' n x.toMul)

/-- The underlying group element of `0 : GammaMapBrace γ` is `1`. -/
@[simp, grind =]
theorem toMul_zero : (0 : GammaMapBrace γ).toMul = 1 := rfl

/-- Addition in `GammaMapBrace γ` corresponds to multiplication in `G`. -/
@[simp, grind =]
theorem toMul_add (x y : GammaMapBrace γ) : (x + y).toMul = x.toMul * y.toMul := rfl

/-- Additive negation in `GammaMapBrace γ` corresponds to inversion in `G`. -/
@[simp, grind =]
theorem toMul_neg (x : GammaMapBrace γ) : (-x).toMul = x.toMul⁻¹ := rfl

/-- Additive subtraction in `GammaMapBrace γ` corresponds to `x.toMul * y.toMul⁻¹` in `G`. -/
@[simp, grind =]
theorem toMul_sub (x y : GammaMapBrace γ) : (x - y).toMul = x.toMul * y.toMul⁻¹ := rfl

/-- Addition of wrapped elements in `GammaMapBrace γ`. -/
theorem ofMul_add_ofMul (a b : G) :
    (ofMul a : GammaMapBrace γ) + ofMul b = ofMul (a * b) := rfl

/-- Multiplicative group structure on `GammaMapBrace γ` with $a \circ b = a \cdot \gamma(a)(b)$. -/
instance instGroup (γ : GammaMap G) : Group (GammaMapBrace γ) where
  one := ⟨1⟩
  mul x y := ⟨x.toMul * γ x.toMul y.toMul⟩
  inv x := ⟨(γ x.toMul)⁻¹ x.toMul⁻¹⟩
  mul_assoc x y z := by
    apply ext
    change (x.toMul * γ x.toMul y.toMul) * γ (x.toMul * γ x.toMul y.toMul) z.toMul =
      x.toMul * γ x.toMul (y.toMul * γ y.toMul z.toMul)
    rw [γ.map_mul_apply, MulAut.mul_apply, _root_.map_mul, mul_assoc]
  one_mul x := by
    apply ext
    change 1 * γ 1 x.toMul = x.toMul
    rw [γ.map_one, MulAut.one_apply, one_mul]
  mul_one x := by
    apply ext
    change x.toMul * γ x.toMul 1 = x.toMul
    rw [_root_.map_one, mul_one]
  inv_mul_cancel x := by
    apply ext
    change (γ x.toMul)⁻¹ x.toMul⁻¹ * γ ((γ x.toMul)⁻¹ x.toMul⁻¹) x.toMul = 1
    rw [γ.map_inv_apply_inv, ← _root_.map_mul, inv_mul_cancel, _root_.map_one]

/-- The underlying group element of `1 : GammaMapBrace γ` is `1`. -/
@[simp, grind =]
theorem toMul_one : (1 : GammaMapBrace γ).toMul = 1 := rfl

/-- Circle multiplication in `GammaMapBrace γ` is given by `x.toMul * γ x.toMul y.toMul`. -/
@[simp, grind =]
theorem toMul_mul (x y : GammaMapBrace γ) : (x * y).toMul = x.toMul * γ x.toMul y.toMul := rfl

/-- Circle inversion in `GammaMapBrace γ` is given by `(γ x.toMul)⁻¹ x.toMul⁻¹`. -/
@[simp, grind =]
theorem toMul_inv (x : GammaMapBrace γ) : x⁻¹.toMul = (γ x.toMul)⁻¹ x.toMul⁻¹ := rfl

/-- Circle multiplication of wrapped elements in `GammaMapBrace γ`. -/
theorem ofMul_mul_ofMul (a b : G) :
    (ofMul a : GammaMapBrace γ) * ofMul b = ofMul (a * γ a b) := rfl

/-- `GammaMapBrace γ` is a skew left brace. -/
instance instSkewLeftBrace (γ : GammaMap G) : SkewLeftBrace (GammaMapBrace γ) where
  mul_add x y z := ext <| by
    simp only [toMul_mul, toMul_add, toMul_sub, _root_.map_mul, mul_assoc, inv_mul_cancel_left]

/-- Canonical additive isomorphism `(GammaMapBrace γ, +) ≃+ Additive G`. -/
def addEquiv (γ : GammaMap G) : GammaMapBrace γ ≃+ Additive G where
  toFun x := Additive.ofMul x.toMul
  invFun g := ofMul (Additive.toMul g)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Evaluation of `GammaMapBrace.addEquiv γ` on `x`. -/
@[simp, grind =]
theorem addEquiv_apply (γ : GammaMap G) (x : GammaMapBrace γ) :
    addEquiv γ x = Additive.ofMul x.toMul := by rfl

/-- Evaluation of `(GammaMapBrace.addEquiv γ).symm` on `g`. -/
@[simp, grind =]
theorem addEquiv_symm_apply (γ : GammaMap G) (g : Additive G) :
    (addEquiv γ).symm g = ofMul (Additive.toMul g) := by rfl

end GammaMapBrace

/-- Isomorphism class in `SkewLeftBraceIsoClass (Additive G)` of `GammaMapBrace γ`. -/
def GammaMap.toIsoClass (γ : GammaMap G) : SkewLeftBraceIsoClass (Additive G) :=
  SkewLeftBraceIsoClass.ofAddEquiv (GammaMapBrace.addEquiv γ)

/-- Definitional equality for `GammaMap.toIsoClass`. -/
theorem GammaMap.toIsoClass_def (γ : GammaMap G) :
    γ.toIsoClass = SkewLeftBraceIsoClass.ofAddEquiv (GammaMapBrace.addEquiv γ) := by rfl

/-- Two $\gamma$-maps define isomorphic skew left braces if and only if they are equivalent under
the conjugation action of $\mathrm{Aut}(G)$. -/
theorem nonempty_skewLeftBraceEquiv_gammaMapBrace_iff {γ₁ γ₂ : GammaMap G} :
    Nonempty (SkewLeftBraceEquiv (GammaMapBrace γ₁) (GammaMapBrace γ₂)) ↔
      GammaMap.Equiv γ₁ γ₂ := by
  constructor
  · -- Forward: extract `ψ ∈ Aut(G)` from the brace isomorphism's additive part and take `φ = ψ⁻¹`.
    rintro ⟨e⟩
    let ψ : MulAut G :=
      { toFun := fun a ↦ (e (GammaMapBrace.ofMul a)).toMul
        invFun := fun b ↦ (e.symm (GammaMapBrace.ofMul b)).toMul
        left_inv := fun a ↦ congrArg GammaMapBrace.toMul (e.symm_apply_apply ⟨a⟩)
        right_inv := fun b ↦ congrArg GammaMapBrace.toMul (e.apply_symm_apply ⟨b⟩)
        map_mul' := fun a b ↦ congrArg GammaMapBrace.toMul (e.map_add ⟨a⟩ ⟨b⟩) }
    have hmul : ∀ a b : G, ψ (γ₁ a b) = γ₂ (ψ a) (ψ b) := fun a b ↦ by
      have hm := congrArg GammaMapBrace.toMul (e.map_mul ⟨a⟩ ⟨b⟩)
      change ψ (a * γ₁ a b) = ψ a * γ₂ (ψ a) (ψ b) at hm
      exact mul_left_cancel ((_root_.map_mul ψ a (γ₁ a b)).symm.trans hm)
    refine ⟨ψ⁻¹, ?_⟩
    ext a b
    rw [GammaMap.conjAct_apply_apply, inv_inv, hmul (ψ⁻¹ a) (ψ⁻¹ b)]
    simp only [MulAut.inv_apply, MulEquiv.apply_symm_apply]
  · -- Converse: `φ⁻¹` transports `GammaMapBrace γ₁` to `GammaMapBrace (γ₁.conjAct φ)`.
    rintro ⟨φ, rfl⟩
    refine ⟨{
      toFun := fun x ↦ GammaMapBrace.ofMul (φ⁻¹ x.toMul)
      invFun := fun y ↦ GammaMapBrace.ofMul (φ y.toMul)
      left_inv := fun x ↦ GammaMapBrace.ext <| by
        change φ (φ⁻¹ x.toMul) = x.toMul
        rw [MulAut.inv_apply, φ.apply_symm_apply]
      right_inv := fun y ↦ GammaMapBrace.ext <| by
        change φ⁻¹ (φ y.toMul) = y.toMul
        rw [MulAut.inv_apply, φ.symm_apply_apply]
      map_add' := fun x y ↦ GammaMapBrace.ext (_root_.map_mul φ⁻¹ x.toMul y.toMul)
      map_mul' := fun x y ↦ GammaMapBrace.ext <| by
        change φ⁻¹ (x.toMul * γ₁ x.toMul y.toMul) =
          φ⁻¹ x.toMul * (γ₁.conjAct φ (φ⁻¹ x.toMul)) (φ⁻¹ y.toMul)
        rw [_root_.map_mul, GammaMap.conjAct_apply_apply]
        simp only [MulAut.inv_apply, MulEquiv.apply_symm_apply] }⟩

/-- Every skew left brace $A$ equipped with an additive isomorphism
$e : A \simeq_+ \mathrm{Additive}(G)$ is isomorphic as a skew left brace to `GammaMapBrace γ` for
some $\gamma : \mathrm{GammaMap}(G)$. -/
theorem exists_gammaMap_skewLeftBraceEquiv {A : Type*} [SkewLeftBrace A]
    (e : A ≃+ Additive G) :
    ∃ γ : GammaMap G, Nonempty (SkewLeftBraceEquiv A (GammaMapBrace γ)) := by
  -- Step 1: Transport the brace's left-multiplication map `λ` along `e` to `α : G → MulAut G`.
  let f : G → AddAut (Additive G) := fun a ↦
    e.symm.trans ((SkewLeftBrace.lambdaAddAut (e.symm (Additive.ofMul a))).trans e)
  let α : G → MulAut G := fun a ↦
    { toFun := fun b ↦ Additive.toMul (f a (Additive.ofMul b))
      invFun := fun b ↦ Additive.toMul ((f a).symm (Additive.ofMul b))
      left_inv := fun b ↦ by dsimp only; rw [ofMul_toMul, AddEquiv.symm_apply_apply, toMul_ofMul]
      right_inv := fun b ↦ by dsimp only; rw [ofMul_toMul, AddEquiv.apply_symm_apply, toMul_ofMul]
      map_mul' := fun b c ↦ by rw [ofMul_mul, map_add, toMul_add] }
  have hα_apply : ∀ a b : G, α a b = Additive.toMul
      (e (SkewLeftBrace.lambdaFun (e.symm (Additive.ofMul a)) (e.symm (Additive.ofMul b)))) :=
    fun _ _ ↦ rfl
  have hmul_toMul : ∀ u v : A, Additive.toMul (e (u * v)) =
      Additive.toMul (e u) * α (Additive.toMul (e u)) (Additive.toMul (e v)) := fun u v ↦ by
    rw [SkewLeftBrace.mul_eq_add_lambdaFun, map_add e, toMul_add, hα_apply,
      ofMul_toMul, ofMul_toMul, e.symm_apply_apply, e.symm_apply_apply]
  -- Step 2: Verify `IsGammaMap α` from `SkewLeftBrace.lambdaFun_mul`.
  have hα : IsGammaMap α := fun a b ↦ by
    ext c
    let u : A := e.symm (Additive.ofMul a)
    let v : A := e.symm (Additive.ofMul b)
    have huv : e.symm (Additive.ofMul (a * α a b)) = u * v := by
      apply e.injective
      rw [e.apply_symm_apply]
      apply Additive.toMul.injective
      rw [toMul_ofMul, hmul_toMul u v]
      change a * α a b = Additive.toMul (e (e.symm (Additive.ofMul a))) *
        α (Additive.toMul (e (e.symm (Additive.ofMul a))))
          (Additive.toMul (e (e.symm (Additive.ofMul b))))
      rw [e.apply_symm_apply, e.apply_symm_apply, toMul_ofMul, toMul_ofMul]
    change α (a * α a b) c = α a (α b c)
    rw [hα_apply, huv, SkewLeftBrace.lambdaFun_mul, hα_apply, hα_apply, ofMul_toMul,
      e.symm_apply_apply]
  -- Step 3: Package `e` as a `SkewLeftBraceEquiv A (GammaMapBrace (ofIsGammaMap α hα))`.
  exact ⟨GammaMap.ofIsGammaMap α hα, ⟨{
    toFun := fun u ↦ GammaMapBrace.ofMul (Additive.toMul (e u))
    invFun := fun x ↦ e.symm (Additive.ofMul x.toMul)
    left_inv := fun u ↦ by dsimp only; rw [ofMul_toMul, e.symm_apply_apply]
    right_inv := fun x ↦ GammaMapBrace.ext (by dsimp only; rw [e.apply_symm_apply, toMul_ofMul])
    map_add' := fun u v ↦ GammaMapBrace.ext (by rw [map_add e]; rfl)
    map_mul' := fun u v ↦ GammaMapBrace.ext (hmul_toMul u v) }⟩⟩

variable (G) in
/-- Canonical multiplicative isomorphism $G \simeq_* \mathrm{Multiplicative}(\mathrm{Additive}(G))$.
-/
def mulEquivMultAdd : G ≃* Multiplicative (Additive G) where
  toFun g := Multiplicative.ofAdd (Additive.ofMul g)
  invFun x := Additive.toMul (Multiplicative.toAdd x)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Definitional equality for `mulEquivMultAdd` applied to an element of $G$. -/
theorem mulEquivMultAdd_apply (g : G) :
    mulEquivMultAdd G g = Multiplicative.ofAdd (Additive.ofMul g) := by rfl

/-- Definitional equality for `(mulEquivMultAdd G).symm`. -/
theorem mulEquivMultAdd_symm_apply (x : Multiplicative (Additive G)) :
    (mulEquivMultAdd G).symm x = Additive.toMul (Multiplicative.toAdd x) := by rfl

/-- Regular subgroup $\{(a, \gamma(a)) \mid a \in G\} \le \mathrm{Hol}(G)$ associated to a
$\gamma$-map $\gamma : \mathrm{GammaMap}(G)$. -/
def GammaMap.toRegularSubgroup (γ : GammaMap G) : _root_.Holomorph.RegularSubgroup (Additive G) :=
  ⟨{ carrier :=
       { z | z.right = MulAut.congr (mulEquivMultAdd G) (γ ((mulEquivMultAdd G).symm z.left)) }
     one_mem' := by
       change (1 : _root_.Holomorph (Multiplicative (Additive G))).right =
         MulAut.congr (mulEquivMultAdd G) (γ ((mulEquivMultAdd G).symm 1))
       rw [_root_.map_one, γ.map_one]
       ext x
       rfl
     mul_mem' := by
       intro z w hz hw
       change z.right = _ at hz
       change w.right = _ at hw
       change z.right * w.right =
         MulAut.congr (mulEquivMultAdd G) (γ ((mulEquivMultAdd G).symm (z.left * z.right w.left)))
       have hleft : (mulEquivMultAdd G).symm (z.left * z.right w.left) =
           (mulEquivMultAdd G).symm z.left *
             γ ((mulEquivMultAdd G).symm z.left) ((mulEquivMultAdd G).symm w.left) := by
         rw [_root_.map_mul, hz]
         rfl
       rw [hleft, hz, hw, γ.map_mul_apply, _root_.map_mul]
     inv_mem' := by
       intro z hz
       change z.right = _ at hz
       change z.right⁻¹ =
         MulAut.congr (mulEquivMultAdd G) (γ ((mulEquivMultAdd G).symm (z.right⁻¹ z.left⁻¹)))
       have hleft : (mulEquivMultAdd G).symm (z.right⁻¹ z.left⁻¹) =
           (γ ((mulEquivMultAdd G).symm z.left))⁻¹ ((mulEquivMultAdd G).symm z.left)⁻¹ := by
         rw [hz, ← _root_.map_inv]
         rfl
       rw [hleft, hz, γ.map_inv_apply_inv, _root_.map_inv] },
   by
     rw [_root_.Holomorph.isRegularSubgroup_iff_inf_autSubgroup_eq_bot_and_surjective_projLeft]
     refine ⟨eq_bot_iff.mpr fun z hz ↦ ?_, fun x ↦ ⟨⟨SemidirectProduct.mk x
       (MulAut.congr (mulEquivMultAdd G) (γ ((mulEquivMultAdd G).symm x))), rfl⟩, rfl⟩⟩
     rw [Subgroup.mem_inf, _root_.Holomorph.mem_autSubgroup_iff] at hz
     rcases hz with ⟨hzr, hzl⟩
     change z.right =
       MulAut.congr (mulEquivMultAdd G) (γ ((mulEquivMultAdd G).symm z.left)) at hzr
     rw [hzl, _root_.map_one, γ.map_one] at hzr
     exact SemidirectProduct.ext hzl (hzr.trans (by ext; rfl))⟩

/-- Membership in `γ.toRegularSubgroup` characterizes the graph of `γ` inside the holomorph. -/
theorem GammaMap.mem_toRegularSubgroup_iff (γ : GammaMap G)
    (z : _root_.Holomorph (Multiplicative (Additive G))) :
    z ∈ γ.toRegularSubgroup.1 ↔
      z.right = MulAut.congr (mulEquivMultAdd G) (γ ((mulEquivMultAdd G).symm z.left)) :=
  Iff.rfl

/-- Construct a bundled `GammaMap G` from a regular subgroup $H \le \mathrm{Hol}(G)$ via its
unique graph parametrization $H = \{(a, \lambda_a) \mid a \in G\}$. -/
noncomputable def GammaMap.ofRegularSubgroup
    (H : _root_.Holomorph.RegularSubgroup (Additive G)) : GammaMap G where
  toFun a := MulAut.congr (mulEquivMultAdd G).symm (H.2.lambda (mulEquivMultAdd G a))
  map_mul_apply' a b := by
    have harg : mulEquivMultAdd G
        (a * MulAut.congr (mulEquivMultAdd G).symm (H.2.lambda (mulEquivMultAdd G a)) b) =
        mulEquivMultAdd G a * H.2.lambda (mulEquivMultAdd G a) (mulEquivMultAdd G b) := rfl
    rw [harg, H.2.lambda_mul_apply, _root_.map_mul]

/-- Evaluation of `GammaMap.ofRegularSubgroup H` at `a : G`. -/
@[simp, grind =]
theorem GammaMap.ofRegularSubgroup_apply
    (H : _root_.Holomorph.RegularSubgroup (Additive G)) (a : G) :
    GammaMap.ofRegularSubgroup H a =
      MulAut.congr (mulEquivMultAdd G).symm (H.2.lambda (mulEquivMultAdd G a)) := by rfl

/-- Extracting the $\gamma$-map of `γ.toRegularSubgroup` recovers `γ`. -/
@[simp]
theorem GammaMap.ofRegularSubgroup_toRegularSubgroup (γ : GammaMap G) :
    ofRegularSubgroup γ.toRegularSubgroup = γ := by
  ext a b
  have hmem : (SemidirectProduct.mk (mulEquivMultAdd G a)
      (MulAut.congr (mulEquivMultAdd G) (γ a)) :
      _root_.Holomorph (Multiplicative (Additive G))) ∈ γ.toRegularSubgroup.1 := by
    rw [mem_toRegularSubgroup_iff]
    rfl
  have hlam : γ.toRegularSubgroup.2.lambda (mulEquivMultAdd G a) =
      MulAut.congr (mulEquivMultAdd G) (γ a) :=
    γ.toRegularSubgroup.2.lambda_eq_right_of_mem hmem
  rw [ofRegularSubgroup_apply, hlam]
  rfl

/-- Forming the regular subgroup of `GammaMap.ofRegularSubgroup H` recovers `H`. -/
@[simp]
theorem GammaMap.toRegularSubgroup_ofRegularSubgroup
    (H : _root_.Holomorph.RegularSubgroup (Additive G)) :
    (ofRegularSubgroup H).toRegularSubgroup = H := by
  apply Subtype.ext
  ext z
  rw [mem_toRegularSubgroup_iff, H.2.mem_iff_eq_mk_lambda, ofRegularSubgroup_apply]
  exact ⟨fun hz ↦ SemidirectProduct.ext rfl
      (MulEquiv.ext fun x ↦ congrArg (fun f : MulAut _ ↦ f x) hz),
    fun hz ↦ by rw [congrArg SemidirectProduct.right hz]; ext x; rfl⟩

variable (G) in
/-- Canonical bijection between $\gamma$-maps on $G$ and regular subgroups of $\mathrm{Hol}(G)$. -/
noncomputable def gammaMapEquivRegularSubgroup :
    GammaMap G ≃ _root_.Holomorph.RegularSubgroup (Additive G) :=
  ⟨GammaMap.toRegularSubgroup, GammaMap.ofRegularSubgroup,
    GammaMap.ofRegularSubgroup_toRegularSubgroup, GammaMap.toRegularSubgroup_ofRegularSubgroup⟩

/-- Forward evaluation of `gammaMapEquivRegularSubgroup G`. -/
@[simp, grind =]
theorem gammaMapEquivRegularSubgroup_apply (γ : GammaMap G) :
    gammaMapEquivRegularSubgroup G γ = γ.toRegularSubgroup := by rfl

/-- Inverse evaluation of `gammaMapEquivRegularSubgroup G`. -/
@[simp, grind =]
theorem gammaMapEquivRegularSubgroup_symm_apply
    (H : _root_.Holomorph.RegularSubgroup (Additive G)) :
    (gammaMapEquivRegularSubgroup G).symm H = GammaMap.ofRegularSubgroup H := by rfl

private theorem ofRegularSubgroup_conj_inr (γ : GammaMap G) (φ : MulAut G) :
    GammaMap.ofRegularSubgroup
      ⟨γ.toRegularSubgroup.1.map (MulAut.conj
          (SemidirectProduct.inr (MulAut.congr (mulEquivMultAdd G) φ⁻¹))).toMonoidHom,
       γ.toRegularSubgroup.2.conj_inr (MulAut.congr (mulEquivMultAdd G) φ⁻¹)⟩ = γ.conjAct φ := by
  let β : MulAut (Multiplicative (Additive G)) := MulAut.congr (mulEquivMultAdd G) φ⁻¹
  ext a b
  have hlam := γ.toRegularSubgroup.2.conj_inr_lambda β (mulEquivMultAdd G a)
  have hmem : (SemidirectProduct.mk (β⁻¹ (mulEquivMultAdd G a))
      (MulAut.congr (mulEquivMultAdd G) (γ (φ a))) :
      _root_.Holomorph (Multiplicative (Additive G))) ∈ γ.toRegularSubgroup.1 := by
    rw [GammaMap.mem_toRegularSubgroup_iff]
    dsimp only
    have harg : (mulEquivMultAdd G).symm (β⁻¹ (mulEquivMultAdd G a)) = φ a := by simp [β]
    rw [harg]
  have hlam1 : γ.toRegularSubgroup.2.lambda (β⁻¹ (mulEquivMultAdd G a)) =
      MulAut.congr (mulEquivMultAdd G) (γ (φ a)) :=
    γ.toRegularSubgroup.2.lambda_eq_right_of_mem hmem
  rw [GammaMap.ofRegularSubgroup_apply]
  change MulAut.congr (mulEquivMultAdd G).symm
    ((γ.toRegularSubgroup.2.conj_inr β).lambda (mulEquivMultAdd G a)) b = (γ.conjAct φ a) b
  rw [hlam, hlam1]
  simp [β, GammaMap.conjAct_apply]

/-- Two $\gamma$-maps are $\mathrm{Aut}(G)$-equivalent iff their regular subgroups are conjugate. -/
theorem GammaMap.equiv_iff_holomorph_conj {γ₁ γ₂ : GammaMap G} :
    GammaMap.Equiv γ₁ γ₂ ↔ ∃ z : _root_.Holomorph (Multiplicative (Additive G)),
      γ₁.toRegularSubgroup.1.map (MulAut.conj z).toMonoidHom = γ₂.toRegularSubgroup.1 := by
  rw [γ₁.toRegularSubgroup.2.exists_holomorph_conj_iff_exists_aut_conj]
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, rfl⟩
    refine ⟨MulAut.congr (mulEquivMultAdd G) φ⁻¹, ?_⟩
    have hsub := congrArg (fun γ ↦ γ.toRegularSubgroup.1) (ofRegularSubgroup_conj_inr γ₁ φ)
    rwa [GammaMap.toRegularSubgroup_ofRegularSubgroup] at hsub
  · rintro ⟨β, hβ⟩
    let φ : MulAut G := (MulAut.congr (mulEquivMultAdd G).symm β)⁻¹
    have hβ' : MulAut.congr (mulEquivMultAdd G) φ⁻¹ = β := by ext x; simp [φ]
    refine ⟨φ, ?_⟩
    rw [← ofRegularSubgroup_conj_inr γ₁ φ, ← GammaMap.ofRegularSubgroup_toRegularSubgroup γ₂]
    exact congrArg GammaMap.ofRegularSubgroup (Subtype.ext (by rw [hβ']; exact hβ))

variable (G) in
/-- Bijection from skew left brace isomorphism classes to regular subgroup conjugacy classes. -/
noncomputable def isoClassEquivRegularSubgroupConjClass :
    SkewLeftBraceIsoClass (Additive G) ≃ _root_.Holomorph.RegularSubgroupConjClass (Additive G) :=
  (SkewLeftBrace.isoClassEquivRegularSubgroupConjClass (Additive G)).symm

variable (G) in
/-- Bijection from regular subgroup conjugacy classes to $\gamma$-map equivalence classes. -/
noncomputable def regularSubgroupConjClassEquivGammaMapClass :
    _root_.Holomorph.RegularSubgroupConjClass (Additive G) ≃ GammaMapEquivClass G where
  toFun := Quotient.lift (fun H ↦ GammaMapEquivClass.mk (GammaMap.ofRegularSubgroup H))
    (fun H₁ H₂ hconj ↦ by
      rw [GammaMapEquivClass.mk_eq_iff, GammaMap.equiv_iff_holomorph_conj,
        GammaMap.toRegularSubgroup_ofRegularSubgroup, GammaMap.toRegularSubgroup_ofRegularSubgroup]
      exact hconj)
  invFun := Quotient.lift
    (fun γ ↦ Quotient.mk (_root_.Holomorph.regularSubgroupConjSetoid (Additive G))
      γ.toRegularSubgroup)
    (fun _ _ h ↦ Quotient.sound (GammaMap.equiv_iff_holomorph_conj.mp h))
  left_inv c := by
    induction c using Quotient.inductionOn with | h H =>
    change Quotient.mk (_root_.Holomorph.regularSubgroupConjSetoid (Additive G))
      (GammaMap.ofRegularSubgroup H).toRegularSubgroup = _
    rw [GammaMap.toRegularSubgroup_ofRegularSubgroup]
  right_inv c := by
    induction c using Quotient.inductionOn with | h γ =>
    change GammaMapEquivClass.mk (GammaMap.ofRegularSubgroup γ.toRegularSubgroup) = _
    rw [GammaMap.ofRegularSubgroup_toRegularSubgroup]
    rfl

/-- Two $\gamma$-maps induce the same brace isomorphism class iff they are `GammaMap.Equiv`. -/
@[simp]
theorem GammaMap.toIsoClass_eq_iff {γ₁ γ₂ : GammaMap G} :
    γ₁.toIsoClass = γ₂.toIsoClass ↔ GammaMap.Equiv γ₁ γ₂ := by
  rw [GammaMap.toIsoClass_def, GammaMap.toIsoClass_def, SkewLeftBraceIsoClass.ofAddEquiv_eq_iff,
    nonempty_skewLeftBraceEquiv_gammaMapBrace_iff]

/-- Every skew left brace isomorphism class on `Additive G` arises from a $\gamma$-map. -/
theorem GammaMap.toIsoClass_surjective :
    Function.Surjective (GammaMap.toIsoClass (G := G)) := by
  intro c
  induction c using Quotient.inductionOn with | h B =>
  obtain ⟨γ, ⟨e⟩⟩ := exists_gammaMap_skewLeftBraceEquiv B.addEquiv
  have hB : Quotient.mk (SkewLeftBraceOn.isoSetoid (Additive G)) B =
      SkewLeftBraceIsoClass.ofAddEquiv B.addEquiv :=
    Quotient.sound ⟨SkewLeftBraceOn.equivOfAddEquiv B.addEquiv⟩
  exact ⟨γ, by
    rw [hB, GammaMap.toIsoClass_def, SkewLeftBraceIsoClass.ofAddEquiv_eq_iff]
    exact ⟨e.symm⟩⟩

variable (G) in
/-- Canonical bijection between isomorphism classes of skew left braces with additive group $G$
and $\sim$-equivalence classes of $\gamma$-maps on $G$. -/
noncomputable def isoClassEquivGammaMapClass :
    SkewLeftBraceIsoClass (Additive G) ≃ GammaMapEquivClass G :=
  (Equiv.ofBijective
    (Quotient.lift GammaMap.toIsoClass (fun _ _ h ↦ GammaMap.toIsoClass_eq_iff.mpr h))
    ⟨fun c₁ c₂ h ↦ by
       induction c₁ using Quotient.inductionOn with | h γ₁ =>
       induction c₂ using Quotient.inductionOn with | h γ₂ =>
       exact GammaMapEquivClass.mk_eq_iff.mpr (GammaMap.toIsoClass_eq_iff.mp h),
     fun c ↦ by
       obtain ⟨γ, rfl⟩ := GammaMap.toIsoClass_surjective c
       exact ⟨GammaMapEquivClass.mk γ, rfl⟩⟩).symm

/-- Compatibility of `(isoClassEquivGammaMapClass G).symm` with `GammaMap.toIsoClass`. -/
@[simp, grind =]
theorem isoClassEquivGammaMapClass_symm_mk (γ : GammaMap G) :
    (isoClassEquivGammaMapClass G).symm (GammaMapEquivClass.mk γ) = γ.toIsoClass := by rfl

/-- Evaluating `isoClassEquivGammaMapClass G` on `γ.toIsoClass` yields `GammaMapEquivClass.mk γ`. -/
@[simp, grind =]
theorem isoClassEquivGammaMapClass_toIsoClass (γ : GammaMap G) :
    isoClassEquivGammaMapClass G γ.toIsoClass = GammaMapEquivClass.mk γ := by
  rw [← isoClassEquivGammaMapClass_symm_mk]
  exact (isoClassEquivGammaMapClass G).apply_symm_apply _

end GammaMapBraceSection

end Holomorph

namespace DihedralGroup

/-! ### 3. The Infinite Dihedral Group $D_\infty$ in $(a, s)$ Coordinates -/

section InfiniteDihedral

/-- Every element of `ZMod 2` is either `0` or `1`. -/
theorem zmod2_eq_zero_or_one (s : ZMod 2) : s = 0 ∨ s = 1 := by
  revert s
  decide

/-- Sign map $s \mapsto (-1)^s \in \mathbb{Z}$ on $s \in \mathbb{Z}_2 = \mathtt{ZMod\ 2}$. -/
def zmod2Sign (s : ZMod 2) : ℤ := (-1 : ℤ) ^ s.val

/-- Definitional equality for `zmod2Sign`. -/
theorem zmod2Sign_def (s : ZMod 2) : zmod2Sign s = (-1 : ℤ) ^ s.val := by rfl

/-- `zmod2Sign` evaluates to `1` at `0`. -/
@[simp, grind =]
theorem zmod2Sign_zero : zmod2Sign 0 = 1 := by rfl

/-- `zmod2Sign` evaluates to `-1` at `1`. -/
@[simp, grind =]
theorem zmod2Sign_one : zmod2Sign 1 = -1 := by rfl

/-- Conditional expression for `zmod2Sign s`. -/
theorem zmod2Sign_eq_ite (s : ZMod 2) : zmod2Sign s = if s = 0 then 1 else -1 := by
  rcases zmod2_eq_zero_or_one s with rfl | rfl <;> decide

/-- Multiplicativity of `zmod2Sign` under addition in `ZMod 2`. -/
theorem zmod2Sign_add (s t : ZMod 2) : zmod2Sign (s + t) = zmod2Sign s * zmod2Sign t := by
  revert s t
  decide

/-- Multiplicativity of `zmod2Sign` under subtraction in `ZMod 2`. -/
theorem zmod2Sign_sub (s t : ZMod 2) : zmod2Sign (s - t) = zmod2Sign s * zmod2Sign t := by
  revert s t
  decide

/-- Negation invariance `(-1)^(-s) = (-1)^s` on `ZMod 2`. -/
@[grind =]
theorem zmod2Sign_neg (s : ZMod 2) : zmod2Sign (-s) = zmod2Sign s := by
  revert s
  decide

/-- Squaring `zmod2Sign s` as a product yields `1`. -/
@[simp, grind =]
theorem zmod2Sign_mul_self (s : ZMod 2) : zmod2Sign s * zmod2Sign s = 1 := by
  revert s
  decide

/-- Squaring `zmod2Sign s` yields `1`. -/
@[simp, grind =]
theorem zmod2Sign_sq (s : ZMod 2) : zmod2Sign s ^ 2 = 1 := by
  revert s
  decide

/-- Adding `1` in `ZMod 2` negates `zmod2Sign`. -/
theorem zmod2Sign_add_one (s : ZMod 2) : zmod2Sign (s + 1) = -zmod2Sign s := by
  revert s
  decide

/-- Incrementing the exponent `s.val` by `1` negates `zmod2Sign s`. -/
theorem neg_one_pow_val_add_one (s : ZMod 2) : (-1 : ℤ) ^ (s.val + 1) = -zmod2Sign s := by
  revert s
  decide

/-- On an integer cast $(a : \mathtt{ZMod\ 2})$, `zmod2Sign` is $1$ when $a$ is even and $-1$ when
$a$ is odd. -/
theorem zmod2Sign_intCast (a : ℤ) : zmod2Sign (a : ZMod 2) = if Even a then 1 else -1 := by
  have h0 : (a : ZMod 2) = 0 ↔ Even a := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]
    rfl
  rw [zmod2Sign_eq_ite]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (h0.mp h1) h2
  · exact absurd (h0.mpr h2) h1
  · rfl

/-- Sign invariance on negated integer casts into `ZMod 2`. -/
theorem zmod2Sign_intCast_neg (a : ℤ) :
    zmod2Sign ((-a : ℤ) : ZMod 2) = zmod2Sign (a : ZMod 2) := by
  rw [Int.cast_neg, zmod2Sign_neg]

/-- Even integer casts $(2k : \mathtt{ZMod\ 2})$ have `zmod2Sign` equal to $1$. -/
theorem zmod2Sign_intCast_two_mul (k : ℤ) : zmod2Sign ((2 * k : ℤ) : ZMod 2) = 1 := by
  rw [zmod2Sign_intCast]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, two_mul k⟩ h

/-- Odd integer casts $(2k + 1 : \mathtt{ZMod\ 2})$ have `zmod2Sign` equal to $-1$. -/
theorem zmod2Sign_intCast_two_mul_add_one (k : ℤ) :
    zmod2Sign ((2 * k + 1 : ℤ) : ZMod 2) = -1 := by
  rw [zmod2Sign_intCast]
  exact ite_eq_right_iff.mpr fun h ↦ by rw [even_iff_two_dvd] at h; omega

/-- Canonical embedding $\mathbb{Z}_2 = \{0, 1\} \hookrightarrow \mathbb{Z}$ sending $0 \mapsto 0$
and $1 \mapsto 1$. -/
def zmod2ToInt (s : ZMod 2) : ℤ := (s.val : ℤ)

/-- Definitional equality for `zmod2ToInt`. -/
theorem zmod2ToInt_def (s : ZMod 2) : zmod2ToInt s = (s.val : ℤ) := by rfl

/-- `zmod2ToInt` evaluates to `0` at `0`. -/
@[simp, grind =]
theorem zmod2ToInt_zero : zmod2ToInt 0 = 0 := by rfl

/-- `zmod2ToInt` evaluates to `1` at `1`. -/
@[simp, grind =]
theorem zmod2ToInt_one : zmod2ToInt 1 = 1 := by rfl

/-- Conditional expression for `zmod2ToInt s`. -/
theorem zmod2ToInt_eq_ite (s : ZMod 2) : zmod2ToInt s = if s = 0 then 0 else 1 := by
  revert s
  decide

/-- Negation invariance of `zmod2ToInt` on `ZMod 2`. -/
@[grind =]
theorem zmod2ToInt_neg (s : ZMod 2) : zmod2ToInt (-s) = zmod2ToInt s := by
  revert s
  decide

/-- Casting `zmod2ToInt s` back to `ZMod 2` recovers `s`. -/
@[simp, grind =]
theorem intCast_zmod2ToInt (s : ZMod 2) : (zmod2ToInt s : ZMod 2) = s := by
  rw [zmod2ToInt_def, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Multiplicativity of `zmod2ToInt` on `ZMod 2`. -/
theorem zmod2ToInt_mul (s t : ZMod 2) : zmod2ToInt (s * t) = zmod2ToInt s * zmod2ToInt t := by
  revert s t
  decide

/-- Idempotence of `zmod2ToInt` in `ℤ`. -/
@[simp, grind =]
theorem zmod2ToInt_mul_self (s : ZMod 2) : zmod2ToInt s * zmod2ToInt s = zmod2ToInt s := by
  revert s
  decide

/-- Addition law for `zmod2ToInt` in `ℤ`. -/
theorem zmod2ToInt_add (s t : ZMod 2) :
    zmod2ToInt (s + t) = zmod2ToInt s + zmod2ToInt t - 2 * zmod2ToInt s * zmod2ToInt t := by
  revert s t
  decide

/-- Algebraic identity $(-1)^s = 1 - 2s$ relating `zmod2Sign` and `zmod2ToInt`. -/
theorem zmod2Sign_eq_one_sub_two_mul_zmod2ToInt (s : ZMod 2) :
    zmod2Sign s = 1 - 2 * zmod2ToInt s := by
  rcases zmod2_eq_zero_or_one s with rfl | rfl <;> decide

/-- Element $(a, s) = x^a y^s \in D_\infty$ (`DihedralGroup 0`) for $a \in \mathbb{Z}$ and
$s \in \mathbb{Z}_2$, where $x = \mathtt{r\ 1}$ and $y = \mathtt{sr\ 0}$. -/
def dInfMk (a : ℤ) (s : ZMod 2) : _root_.DihedralGroup 0 := if s = 0 then .r a else .sr (-a)

/-- Definitional equality for `dInfMk`. -/
theorem dInfMk_def (a : ℤ) (s : ZMod 2) :
    dInfMk a s = if s = 0 then .r a else .sr (-a) := by rfl

/-- Coordinate `(a, 0)` represents the rotation `r a` in `DihedralGroup 0`. -/
theorem dInfMk_zero_right (a : ℤ) : dInfMk a 0 = .r a := by rfl

/-- Coordinate `(a, 1)` represents the reflection `sr (-a)` in `DihedralGroup 0`. -/
theorem dInfMk_one_right (a : ℤ) : dInfMk a 1 = .sr (-a) := by rfl

/-- First coordinate $a \in \mathbb{Z}$ of an element $(a, s) = x^a y^s \in D_\infty$. -/
def dInfFst : _root_.DihedralGroup 0 → ℤ
  | .r a => ZMod.cast a
  | .sr a => -ZMod.cast a

/-- Second coordinate $s \in \mathbb{Z}_2$ of an element $(a, s) = x^a y^s \in D_\infty$. -/
def dInfSnd : _root_.DihedralGroup 0 → ZMod 2
  | .r _ => 0
  | .sr _ => 1

/-- First coordinate of a rotation `r a` in `DihedralGroup 0`. -/
@[simp, grind =]
theorem dInfFst_r (a : ZMod 0) : dInfFst (.r a) = ZMod.cast a := by rfl

/-- First coordinate of a reflection `sr a` in `DihedralGroup 0`. -/
@[simp, grind =]
theorem dInfFst_sr (a : ZMod 0) : dInfFst (.sr a) = -ZMod.cast a := by rfl

/-- Second coordinate of a rotation `r a` in `DihedralGroup 0`. -/
@[simp, grind =]
theorem dInfSnd_r (a : ZMod 0) : dInfSnd (.r a) = 0 := by rfl

/-- Second coordinate of a reflection `sr a` in `DihedralGroup 0`. -/
@[simp, grind =]
theorem dInfSnd_sr (a : ZMod 0) : dInfSnd (.sr a) = 1 := by rfl

/-- Recovering the first coordinate of `dInfMk a s`. -/
@[simp, grind =]
theorem dInfFst_dInfMk (a : ℤ) (s : ZMod 2) : dInfFst (dInfMk a s) = a :=
  (zmod2_eq_zero_or_one s).elim (fun h ↦ h ▸ rfl) (fun h ↦ h ▸ neg_neg a)

/-- Recovering the second coordinate of `dInfMk a s`. -/
@[simp, grind =]
theorem dInfSnd_dInfMk (a : ℤ) (s : ZMod 2) : dInfSnd (dInfMk a s) = s := by
  rcases zmod2_eq_zero_or_one s with rfl | rfl <;> rfl

/-- Reconstructing an element of `DihedralGroup 0` from `(dInfFst g, dInfSnd g)`. -/
@[simp, grind =]
theorem dInfMk_dInfFst_dInfSnd : ∀ g : _root_.DihedralGroup 0,
    dInfMk (dInfFst g) (dInfSnd g) = g
  | .r _ => rfl
  | .sr a => congrArg (_root_.DihedralGroup.sr (n := 0)) (neg_neg a)

/-- Coordinate bijection $\mathbb{Z} \times \mathbb{Z}_2 \simeq D_\infty$. -/
def dInfCoordEquiv : ℤ × ZMod 2 ≃ _root_.DihedralGroup 0 where
  toFun p := dInfMk p.1 p.2
  invFun g := (dInfFst g, dInfSnd g)
  left_inv p := Prod.ext (dInfFst_dInfMk p.1 p.2) (dInfSnd_dInfMk p.1 p.2)
  right_inv := dInfMk_dInfFst_dInfSnd

/-- Forward evaluation of `dInfCoordEquiv`. -/
@[simp, grind =]
theorem dInfCoordEquiv_apply (p : ℤ × ZMod 2) : dInfCoordEquiv p = dInfMk p.1 p.2 := by rfl

/-- Inverse evaluation of `dInfCoordEquiv`. -/
@[simp, grind =]
theorem dInfCoordEquiv_symm_apply (g : _root_.DihedralGroup 0) :
    dInfCoordEquiv.symm g = (dInfFst g, dInfSnd g) := by rfl

/-- Injectivity of coordinate presentation `dInfMk`. -/
@[simp, grind =]
theorem dInfMk_inj {a b : ℤ} {s t : ZMod 2} :
    dInfMk a s = dInfMk b t ↔ a = b ∧ s = t :=
  ⟨fun h ↦ ⟨by simpa using congrArg dInfFst h, by simpa using congrArg dInfSnd h⟩,
   fun ⟨ha, hs⟩ ↦ ha ▸ hs ▸ rfl⟩

/-- Coordinate `(0, 0)` represents the identity element `1 : DihedralGroup 0`. -/
@[simp, grind =]
theorem dInfMk_zero_zero : dInfMk 0 0 = 1 := by rfl

/-- First coordinate of the identity element `1 : DihedralGroup 0`. -/
@[simp, grind =]
theorem dInfFst_one : dInfFst 1 = 0 := by rfl

/-- Second coordinate of the identity element `1 : DihedralGroup 0`. -/
@[simp, grind =]
theorem dInfSnd_one : dInfSnd 1 = 0 := by rfl

/-- `dInfMk a s = 1` if and only if `a = 0` and `s = 0`. -/
@[simp, grind =]
theorem dInfMk_eq_one_iff {a : ℤ} {s : ZMod 2} :
    dInfMk a s = 1 ↔ a = 0 ∧ s = 0 := by
  rw [← dInfMk_zero_zero, dInfMk_inj]

/-- Multiplication in $(a, s)$ coordinates: $(a, s)(b, t) = (a + (-1)^s b, s + t)$. -/
@[simp, grind =]
theorem dInfMk_mul (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    dInfMk a s * dInfMk b t = dInfMk (a + zmod2Sign s * b) (s + t) := by
  rcases zmod2_eq_zero_or_one s with rfl | rfl <;> rcases zmod2_eq_zero_or_one t with rfl | rfl
  · exact congrArg (_root_.DihedralGroup.r (n := 0)) (by change a + b = a + 1 * b; ring)
  · exact congrArg (_root_.DihedralGroup.sr (n := 0)) (by change -b - a = -(a + 1 * b); ring)
  · exact congrArg (_root_.DihedralGroup.sr (n := 0)) (by change -a + b = -(a + -1 * b); ring)
  · rw [show ((1 : ZMod 2) + 1) = 0 by decide]
    exact congrArg (_root_.DihedralGroup.r (n := 0)) (by change -b - -a = a + -1 * b; ring)

/-- Group inverse in $(a, s)$ coordinates on $D_\infty$: $(a, s)^{-1} = (-(-1)^s a, s)$. -/
@[simp, grind =]
theorem dInfMk_inv (a : ℤ) (s : ZMod 2) :
    (dInfMk a s)⁻¹ = dInfMk (-zmod2Sign s * a) s := by
  apply mul_left_cancel (a := dInfMk a s)
  rw [mul_inv_cancel, dInfMk_mul, ← dInfMk_zero_zero, dInfMk_inj]
  rcases zmod2_eq_zero_or_one s with rfl | rfl <;> exact ⟨by simp, by decide⟩

/-- Universal quantification over $D_\infty$ in $(a, s)$ coordinates. -/
theorem forall_dInf_iff {P : _root_.DihedralGroup 0 → Prop} :
    (∀ g : _root_.DihedralGroup 0, P g) ↔ ∀ (a : ℤ) (s : ZMod 2), P (dInfMk a s) :=
  ⟨fun h a s ↦ h (dInfMk a s), fun h g ↦ dInfMk_dInfFst_dInfSnd g ▸ h (dInfFst g) (dInfSnd g)⟩

/-- Defining relation $y^2 = 1$ for $y = (0, 1) \in D_\infty$. -/
theorem dInfMk_zero_one_sq : dInfMk 0 1 ^ 2 = 1 := by
  rw [sq, dInfMk_mul]
  decide

/-- Defining relation $y x = x^{-1} y$ for $x = (1, 0)$ and $y = (0, 1)$ in $D_\infty$. -/
theorem dInfMk_zero_one_mul_one_zero :
    dInfMk 0 1 * dInfMk 1 0 = (dInfMk 1 0)⁻¹ * dInfMk 0 1 := by
  simp

/-- Integer powers of $x = (1, 0)$ satisfy $x^a = (a, 0)$. -/
theorem dInfMk_one_zero_zpow (a : ℤ) : dInfMk 1 0 ^ a = dInfMk a 0 :=
  _root_.DihedralGroup.r_one_zpow (n := 0) a

/-- Generator factorization $x^a y^s = (a, s)$ in $D_\infty$. -/
theorem dInfMk_one_zero_zpow_mul_zero_one_pow (a : ℤ) (s : ZMod 2) :
    dInfMk 1 0 ^ a * dInfMk 0 1 ^ s.val = dInfMk a s := by
  rw [dInfMk_one_zero_zpow]
  rcases zmod2_eq_zero_or_one s with rfl | rfl
  · change dInfMk a 0 * dInfMk 0 1 ^ 0 = dInfMk a 0
    rw [pow_zero, mul_one]
  · change dInfMk a 0 * dInfMk 0 1 ^ 1 = dInfMk a 1
    rw [pow_one, dInfMk_mul, zmod2Sign_zero, mul_zero, add_zero, zero_add]

/-! ### 4. Automorphism Group $\mathrm{Aut}(D_\infty)$ and Coordinate Projections -/

/-- Automorphism $[b, t] \in \mathrm{Aut}(D_\infty)$ (`MulAut (DihedralGroup 0)`) acting in
$(a, s)$ coordinates by $[b, t](a, s) = ((-1)^t a + b s, s)$ for $b \in \mathbb{Z}$ and
$t \in \mathbb{Z}_2$. -/
def dInfAut (b : ℤ) (t : ZMod 2) : MulAut (_root_.DihedralGroup 0) where
  toFun g := dInfMk (zmod2Sign t * dInfFst g + b * zmod2ToInt (dInfSnd g)) (dInfSnd g)
  invFun g :=
    dInfMk (zmod2Sign t * dInfFst g + (-zmod2Sign t * b) * zmod2ToInt (dInfSnd g)) (dInfSnd g)
  left_inv g := by
    dsimp only
    simp only [dInfFst_dInfMk, dInfSnd_dInfMk]
    have h : zmod2Sign t * (zmod2Sign t * dInfFst g + b * zmod2ToInt (dInfSnd g)) +
        -zmod2Sign t * b * zmod2ToInt (dInfSnd g) = dInfFst g := by
      calc _ = (zmod2Sign t * zmod2Sign t) * dInfFst g := by ring
        _ = dInfFst g := by rw [zmod2Sign_mul_self, one_mul]
    rw [h, dInfMk_dInfFst_dInfSnd]
  right_inv g := by
    dsimp only
    simp only [dInfFst_dInfMk, dInfSnd_dInfMk]
    have h : zmod2Sign t * (zmod2Sign t * dInfFst g + -zmod2Sign t * b * zmod2ToInt (dInfSnd g)) +
        b * zmod2ToInt (dInfSnd g) = dInfFst g := by
      calc _ = (zmod2Sign t * zmod2Sign t) * dInfFst g +
          (1 - zmod2Sign t * zmod2Sign t) * b * zmod2ToInt (dInfSnd g) := by ring
        _ = dInfFst g := by rw [zmod2Sign_mul_self]; ring
    rw [h, dInfMk_dInfFst_dInfSnd]
  map_mul' x y := by
    rw [← dInfMk_dInfFst_dInfSnd x, ← dInfMk_dInfFst_dInfSnd y]
    generalize dInfFst x = a, dInfSnd x = u, dInfFst y = c, dInfSnd y = v
    simp only [dInfMk_mul, dInfFst_dInfMk, dInfSnd_dInfMk]
    have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
    rcases zmod2_eq_zero_or_one u with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one v with rfl | rfl <;>
      refine congrArg (fun z ↦ dInfMk z _) (by simp [h11]; ring)

/-- Action of `dInfAut b t` on the coordinate element `dInfMk a s`. -/
@[simp, grind =]
theorem dInfAut_apply_dInfMk (b : ℤ) (t : ZMod 2) (a : ℤ) (s : ZMod 2) :
    dInfAut b t (dInfMk a s) = dInfMk (zmod2Sign t * a + b * zmod2ToInt s) s := by
  change dInfMk (zmod2Sign t * dInfFst (dInfMk a s) + b * zmod2ToInt (dInfSnd (dInfMk a s)))
      (dInfSnd (dInfMk a s)) = _
  rw [dInfFst_dInfMk, dInfSnd_dInfMk]

/-- First parameter $b \in \mathbb{Z}$ of $\varphi = [b, t] \in \mathrm{Aut}(D_\infty)$. -/
def dInfAutP (φ : MulAut (_root_.DihedralGroup 0)) : ℤ := dInfFst (φ (dInfMk 0 1))

/-- Definitional equality for `dInfAutP`. -/
theorem dInfAutP_def (φ : MulAut (_root_.DihedralGroup 0)) :
    dInfAutP φ = dInfFst (φ (dInfMk 0 1)) := by rfl

/-- Second parameter $t \in \mathbb{Z}_2$ of $\varphi = [b, t] \in \mathrm{Aut}(D_\infty)$. -/
def dInfAutQ (φ : MulAut (_root_.DihedralGroup 0)) : ZMod 2 :=
  if dInfFst (φ (dInfMk 1 0)) = 1 then 0 else 1

/-- Definitional equality for `dInfAutQ`. -/
theorem dInfAutQ_def (φ : MulAut (_root_.DihedralGroup 0)) :
    dInfAutQ φ = if dInfFst (φ (dInfMk 1 0)) = 1 then 0 else 1 := by rfl

/-- Recovering the first parameter `b` from `dInfAut b t`. -/
@[simp, grind =]
theorem dInfAutP_dInfAut (b : ℤ) (t : ZMod 2) : dInfAutP (dInfAut b t) = b := by
  rw [dInfAutP_def, dInfAut_apply_dInfMk, dInfFst_dInfMk]
  simp

/-- Recovering the second parameter `t` from `dInfAut b t`. -/
@[simp, grind =]
theorem dInfAutQ_dInfAut (b : ℤ) (t : ZMod 2) : dInfAutQ (dInfAut b t) = t := by
  rw [dInfAutQ_def, dInfAut_apply_dInfMk, dInfFst_dInfMk]
  rcases zmod2_eq_zero_or_one t with rfl | rfl <;> simp

/-- Every automorphism of $D_\infty$ is equal to `[dInfAutP φ, dInfAutQ φ]`. -/
@[simp, grind =]
theorem dInfAut_dInfAutP_dInfAutQ (φ : MulAut (_root_.DihedralGroup 0)) :
    dInfAut (dInfAutP φ) (dInfAutQ φ) = φ := by
  let g := (_root_.DihedralGroup.affineMulEquivMulAut (by decide : 0 ≠ 1)
    (by decide : 0 ≠ 2)).symm φ
  have hφ : φ = _root_.DihedralGroup.autOfAffine 0 g := by
    rw [← _root_.DihedralGroup.affineMulEquivMulAut_apply (by decide : 0 ≠ 1)
      (by decide : 0 ≠ 2) g]
    exact ((_root_.DihedralGroup.affineMulEquivMulAut _ _).apply_symm_apply φ).symm
  let c : ℤ := ZMod.cast g.left.toAdd
  suffices hex : ∃ (b : ℤ) (t : ZMod 2), φ = dInfAut b t by
    rcases hex with ⟨b, t, rfl⟩
    rw [dInfAutP_dInfAut, dInfAutQ_dInfAut]
  have hstep (t : ZMod 2) (ht : (g.right : ZMod 0) = zmod2Sign t) : φ = dInfAut (-c) t := by
    ext (i | i)
    · rw [hφ, _root_.DihedralGroup.autOfAffine_r, ht]
      exact congrArg (_root_.DihedralGroup.r (n := 0))
        (by
          change zmod2Sign t * ZMod.cast i = zmod2Sign t * ZMod.cast i + -c * zmod2ToInt 0
          simp)
    · rw [hφ, _root_.DihedralGroup.autOfAffine_sr, ht]
      exact congrArg (_root_.DihedralGroup.sr (n := 0))
        (by
          change zmod2Sign t * ZMod.cast i + c =
            -(zmod2Sign t * -(ZMod.cast i) + -c * zmod2ToInt 1)
          simp; ring)
  rcases Int.units_eq_one_or g.right with hu | hu
  · exact ⟨-c, 0, hstep 0 (by rw [hu]; rfl)⟩
  · exact ⟨-c, 1, hstep 1 (by rw [hu]; rfl)⟩

/-- Coordinate bijection $\mathbb{Z} \times \mathbb{Z}_2 \simeq \mathrm{Aut}(D_\infty)$. -/
def dInfAutEquiv : ℤ × ZMod 2 ≃ MulAut (_root_.DihedralGroup 0) where
  toFun p := dInfAut p.1 p.2
  invFun φ := (dInfAutP φ, dInfAutQ φ)
  left_inv p := Prod.ext (dInfAutP_dInfAut p.1 p.2) (dInfAutQ_dInfAut p.1 p.2)
  right_inv := dInfAut_dInfAutP_dInfAutQ

/-- Forward evaluation of `dInfAutEquiv`. -/
@[simp, grind =]
theorem dInfAutEquiv_apply (p : ℤ × ZMod 2) : dInfAutEquiv p = dInfAut p.1 p.2 := by rfl

/-- Inverse evaluation of `dInfAutEquiv`. -/
@[simp, grind =]
theorem dInfAutEquiv_symm_apply (φ : MulAut (_root_.DihedralGroup 0)) :
    dInfAutEquiv.symm φ = (dInfAutP φ, dInfAutQ φ) := by rfl

/-- Exhaustiveness of $(b, t) \mapsto [b, t]$ on $\mathrm{Aut}(D_\infty)$. -/
theorem range_dInfAut : Set.range (fun p : ℤ × ZMod 2 ↦ dInfAut p.1 p.2) = Set.univ :=
  dInfAutEquiv.range_eq_univ

/-- Injectivity of the `[a, s]` parametrization of `MulAut (DihedralGroup 0)`. -/
@[simp, grind =]
theorem dInfAut_inj {a b : ℤ} {s t : ZMod 2} :
    dInfAut a s = dInfAut b t ↔ a = b ∧ s = t :=
  ⟨fun h ↦ ⟨by simpa using congrArg dInfAutP h, by simpa using congrArg dInfAutQ h⟩,
   fun ⟨ha, hs⟩ ↦ ha ▸ hs ▸ rfl⟩

/-- Parameter `(0, 0)` gives the identity automorphism `1 : MulAut (DihedralGroup 0)`. -/
@[simp, grind =]
theorem dInfAut_zero_zero : dInfAut 0 0 = 1 := by
  ext g
  rw [← dInfMk_dInfFst_dInfSnd g, dInfAut_apply_dInfMk]
  simp

/-- First parameter of the identity automorphism `1 : MulAut (DihedralGroup 0)`. -/
@[simp, grind =]
theorem dInfAutP_one : dInfAutP 1 = 0 := by
  rw [← dInfAut_zero_zero, dInfAutP_dInfAut]

/-- Second parameter of the identity automorphism `1 : MulAut (DihedralGroup 0)`. -/
@[simp, grind =]
theorem dInfAutQ_one : dInfAutQ 1 = 0 := by
  rw [← dInfAut_zero_zero, dInfAutQ_dInfAut]

/-- Composition law in $\mathrm{Aut}(D_\infty)$: $[a, s][b, t] = [a + (-1)^s b, s + t]$. -/
theorem dInfAut_mul (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    dInfAut a s * dInfAut b t = dInfAut (a + zmod2Sign s * b) (s + t) := by
  ext g
  rw [← dInfMk_dInfFst_dInfSnd g, MulAut.mul_apply]
  simp only [dInfAut_apply_dInfMk, zmod2Sign_add]
  exact congrArg (fun x ↦ dInfMk x (dInfSnd g)) (by ring)

/-- Inversion law in $\mathrm{Aut}(D_\infty)$: $[a, s]^{-1} = [-(-1)^s a, s]$. -/
theorem dInfAut_inv (a : ℤ) (s : ZMod 2) : (dInfAut a s)⁻¹ = dInfAut (-zmod2Sign s * a) s := by
  apply mul_left_cancel (a := dInfAut a s)
  rw [mul_inv_cancel, dInfAut_mul, ← dInfAut_zero_zero, dInfAut_inj]
  rcases zmod2_eq_zero_or_one s with rfl | rfl <;> exact ⟨by simp, by decide⟩

/-- Inversion law in $\mathrm{Aut}(D_\infty)$ with $(-1)^{s + 1}$:
$[a, s]^{-1} = [(-1)^{s + 1} a, s]$. -/
theorem dInfAut_inv' (a : ℤ) (s : ZMod 2) :
    (dInfAut a s)⁻¹ = dInfAut ((-1 : ℤ) ^ (s.val + 1) * a) s := by
  rw [neg_one_pow_val_add_one, dInfAut_inv]

/-- Conjugation law in $\mathrm{Aut}(D_\infty)$:
$[b, t]^{-1} [a, s] [b, t] = [(-1)^t a - (-1)^t b + (-1)^{s + t} b, s]$. -/
theorem dInfAut_conj (b : ℤ) (t : ZMod 2) (a : ℤ) (s : ZMod 2) :
    (dInfAut b t)⁻¹ * dInfAut a s * dInfAut b t =
      dInfAut (zmod2Sign t * a - zmod2Sign t * b + zmod2Sign (s + t) * b) s := by
  rw [dInfAut_inv, dInfAut_mul, dInfAut_mul, zmod2Sign_add, zmod2Sign_add]
  refine congrArg₂ dInfAut (by ring) ?_
  rcases zmod2_eq_zero_or_one s with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one t with rfl | rfl <;> decide

/-- Conjugation law in $\mathrm{Aut}(D_\infty)$ with $(-1)^{t + 1}$:
$[b, t]^{-1} [a, s] [b, t] = [(-1)^t a + (-1)^{t + 1} b + (-1)^{s + t} b, s]$. -/
theorem dInfAut_conj' (b : ℤ) (t : ZMod 2) (a : ℤ) (s : ZMod 2) :
    (dInfAut b t)⁻¹ * dInfAut a s * dInfAut b t =
      dInfAut (zmod2Sign t * a + (-1 : ℤ) ^ (t.val + 1) * b + zmod2Sign (s + t) * b) s := by
  rw [neg_one_pow_val_add_one, dInfAut_conj]
  exact congrArg (fun x ↦ dInfAut x s) (by ring)

end InfiniteDihedral

end DihedralGroup

/-! ### 5. Concrete Non-Vacuity and Noncommutativity Results -/

namespace Holomorph

/-- The regular subgroup associated to the trivial $\gamma$-map on any group $G$ is the
translation subgroup of $\mathrm{Hol}(G)$. -/
theorem GammaMap.trivial_toRegularSubgroup_eq_translationSubgroup (G : Type*) [Group G] :
    (GammaMap.trivial G).toRegularSubgroup.1 =
      _root_.Holomorph.translationSubgroup (Multiplicative (Additive G)) := by
  ext z
  rw [GammaMap.mem_toRegularSubgroup_iff, GammaMap.trivial_apply,
    _root_.Holomorph.translationSubgroup_def, MonoidHom.mem_range]
  have h1 : MulAut.congr (mulEquivMultAdd G) (1 : MulAut G) = 1 := by ext x; rfl
  rw [h1]
  constructor
  · intro hz
    exact ⟨z.left, SemidirectProduct.ext rfl hz.symm⟩
  · rintro ⟨x, rfl⟩
    rfl

/-- Concrete non-trivial $\gamma$-map on $D_\infty$: $\gamma(a, s) = [0, s]$ satisfies the
$\gamma$-map equation and is distinct from `GammaMap.trivial (DihedralGroup 0)`. -/
theorem GammaMap.exists_ne_trivial_dInf :
    ∃ γ : GammaMap (_root_.DihedralGroup 0), γ ≠ GammaMap.trivial (_root_.DihedralGroup 0) := by
  let f : _root_.DihedralGroup 0 → MulAut (_root_.DihedralGroup 0) :=
    fun g ↦ DihedralGroup.dInfAut 0 (DihedralGroup.dInfSnd g)
  have hf : IsGammaMap f := fun a b ↦ by
    rw [← DihedralGroup.dInfMk_dInfFst_dInfSnd a, ← DihedralGroup.dInfMk_dInfFst_dInfSnd b]
    generalize DihedralGroup.dInfFst a = x, DihedralGroup.dInfSnd a = s,
      DihedralGroup.dInfFst b = y, DihedralGroup.dInfSnd b = t
    simp only [f, DihedralGroup.dInfSnd_dInfMk, DihedralGroup.dInfAut_apply_dInfMk,
      DihedralGroup.dInfMk_mul, DihedralGroup.dInfAut_mul, mul_zero, add_zero]
  refine ⟨GammaMap.ofIsGammaMap f hf, fun h ↦ ?_⟩
  have hval :=
    congrArg (fun γ : GammaMap (_root_.DihedralGroup 0) ↦ γ (DihedralGroup.dInfMk 0 1)) h
  simp only [GammaMap.ofIsGammaMap_apply, GammaMap.trivial_apply, f,
    DihedralGroup.dInfSnd_dInfMk, ← DihedralGroup.dInfAut_zero_zero,
    DihedralGroup.dInfAut_inj] at hval
  exact (by decide : (1 : ZMod 2) ≠ 0) hval.2

end Holomorph

namespace DihedralGroup

/-- Concrete non-commutativity of $[1, 0]$ and $[0, 1]$ in $\mathrm{Aut}(D_\infty)$:
$[1, 0][0, 1] \ne [0, 1][1, 0]$. -/
theorem dInfAut_one_zero_mul_zero_one_ne :
    dInfAut 1 0 * dInfAut 0 1 ≠ dInfAut 0 1 * dInfAut 1 0 := by
  rw [dInfAut_mul, dInfAut_mul]
  intro h
  have h1 := (dInfAut_inj.mp h).1
  simp only [zmod2Sign_zero, zmod2Sign_one, mul_zero, add_zero, zero_add, mul_one] at h1
  exact (by decide : (1 : ℤ) ≠ -1) h1

/-- The automorphism group $\mathrm{Aut}(D_\infty)$ is not commutative. -/
theorem not_isMulCommutative_mulAut_dihedralZero :
    ¬ IsMulCommutative (MulAut (_root_.DihedralGroup 0)) := fun h ↦
  dInfAut_one_zero_mul_zero_one_ne (h.is_comm.comm _ _)

end DihedralGroup

example : PaperLib.DihedralGroup.dInfMk (2 : ℤ) 1 * PaperLib.DihedralGroup.dInfMk (3 : ℤ) 1 =
    PaperLib.DihedralGroup.dInfMk (-1 : ℤ) 0 := by
  simp only [PaperLib.DihedralGroup.dInfMk_mul, PaperLib.DihedralGroup.zmod2Sign_one]
  refine congrArg₂ PaperLib.DihedralGroup.dInfMk (by ring) (by decide)

end PaperLib
