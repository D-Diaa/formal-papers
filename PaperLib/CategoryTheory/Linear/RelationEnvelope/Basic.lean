module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.LinearAlgebra.Submodule.Relation.Basic

/-!
# Linear Relation Categories, Excess-Dimension Cocycle, and Skeletal Equivalence

This module develops the coordinate-free algebra of composable linear relations together with
Knop's $k$-linear category of linear relations over a finite field $\mathbb{F}_q$ at degree
parameter $t \in k$ and its skeletal model on $\mathbb{N}$.

Given modules $U, V, W$ over a ring (or field) $R$ and linear relations $P \le U \times V$ and
$Q \le V \times W$, building on relational composition `Submodule.relComp` from
`TauCeti.LinearAlgebra.Submodule.Relation`, we define the excess fiber kernel
`PaperLib.Submodule.relKernel P Q` (`{v ∈ V | (0, v) ∈ P ∧ (v, 0) ∈ Q}`) and the excess fiber
dimension `PaperLib.Submodule.relExcessDim P Q`. Over any division ring with finite-dimensional
intermediate spaces, we establish the associativity cocycle
`relExcessDim P Q + relExcessDim (P.relComp Q) R = relExcessDim Q R + relExcessDim P (Q.relComp R)`
by applying rank-nullity to the two projections out of the fiber over $(0, 0)$ of the
composable-triple correspondence.

Specializing to a finite field `Fq`, a commutative ring `k`, and a parameter `t : k`, we construct:
1. the coordinate-free $k$-linear category `PaperLib.CategoryTheory.LinearRelationCat Fq k t` on
   `FGModuleCat Fq`, whose morphism modules `U ⟶ V` are `Submodule Fq (U × V) →₀ k` with identity
   `Finsupp.single LinearMap.id.graph 1` and composition weighted by
   `t ^ PaperLib.Submodule.relExcessDim P Q`;
2. the skeletal $k$-linear category `PaperLib.CategoryTheory.SkeletalLinearRelationCat Fq k t` on
   `ℕ` (`[n] := Fin n → Fq`), together with the $k$-linear categorical equivalence
   `PaperLib.CategoryTheory.SkeletalLinearRelationCat.equivalence`;
3. the degree-zero $k$-algebra isomorphisms
   `PaperLib.CategoryTheory.LinearRelationCat.endSubsingletonAlgEquiv` and
   `PaperLib.CategoryTheory.SkeletalLinearRelationCat.endZeroAlgEquiv` (`End ⟨0⟩ ≃ₐ[k] k`),
   yielding semisimplicity of `End ⟨0⟩` over any field `k`.

## Main definitions

- `PaperLib.Submodule.relKernel`, `PaperLib.Submodule.relExcessDim`:
  excess fiber kernel `{v ∈ V | (0, v) ∈ P ∧ (v, 0) ∈ Q}` and its `finrank`.
- `PaperLib.CategoryTheory.LinearRelationCat`, `PaperLib.CategoryTheory.LinearRelationCat.of`:
  coordinate-free $k$-linear category of linear relations on `FGModuleCat Fq`.
- `PaperLib.CategoryTheory.LinearRelationCat.isoOfLinearEquiv`:
  functorial promotion of an `Fq`-linear equivalence `U ≃ₗ[Fq] V` to an isomorphism in
  `PaperLib.CategoryTheory.LinearRelationCat Fq k t`.
- `PaperLib.CategoryTheory.SkeletalLinearRelationCat`,
  `PaperLib.CategoryTheory.SkeletalLinearRelationCat.toLinearRelationCat`,
  `PaperLib.CategoryTheory.SkeletalLinearRelationCat.equivalence`:
  skeletal model on `ℕ` and its $k$-linear equivalence with `LinearRelationCat Fq k t`.
- `PaperLib.CategoryTheory.LinearRelationCat.endSubsingletonAlgEquiv`,
  `PaperLib.CategoryTheory.SkeletalLinearRelationCat.endZeroAlgEquiv`:
  degree-zero endomorphism algebra identification `End ⟨0⟩ ≃ₐ[k] k`.

## Main results

- `PaperLib.Submodule.graph_relKernel`, `PaperLib.Submodule.graph_relExcessDim`,
  `PaperLib.Submodule.relKernel_graph_of_injective`,
  `PaperLib.Submodule.relExcessDim_graph_of_injective`:
  vanishing of excess fiber kernels and dimensions against graphs of linear maps and injective
  linear maps.
- `PaperLib.Submodule.relExcessDim_cocycle`:
  rank-nullity associativity cocycle for `PaperLib.Submodule.relExcessDim`.
- `PaperLib.CategoryTheory.LinearRelationCat.isSemisimpleRing_end_of_subsingleton`,
  `PaperLib.CategoryTheory.SkeletalLinearRelationCat.isSemisimpleRing_end_zero`:
  semisimplicity of degree-zero endomorphism rings over any field `K`.

## References

* F. Knop, *Tensor envelopes of regular categories*, Adv. Math. **214** (2007), no. 2, 571–617,
  DOI `10.1016/j.aim.2007.03.001`.
-/

public section

namespace PaperLib

section

open Submodule

namespace Submodule

section Semiring

variable {R U V W U' V' W' : Type*} [Semiring R]
  [AddCommMonoid U] [Module R U]
  [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W]
  [AddCommMonoid U'] [Module R U']
  [AddCommMonoid V'] [Module R V']
  [AddCommMonoid W'] [Module R W']

/-- The excess fiber kernel of composable linear relations `P : Submodule R (U × V)` and
`Q : Submodule R (V × W)`, consisting of all `v : V` with `(0, v) ∈ P` and `(v, 0) ∈ Q`. -/
@[expose]
def relKernel (P : Submodule R (U × V)) (Q : Submodule R (V × W)) : Submodule R V :=
  P.comap (LinearMap.inr R U V) ⊓ Q.comap (LinearMap.inl R V W)

/-- Explicit formula for `PaperLib.Submodule.relKernel` as the intersection of coordinate
preimages. -/
theorem relKernel_def (P : Submodule R (U × V)) (Q : Submodule R (V × W)) :
    relKernel P Q = P.comap (LinearMap.inr R U V) ⊓ Q.comap (LinearMap.inl R V W) :=
  rfl

@[simp, grind =]
theorem mem_relKernel {P : Submodule R (U × V)} {Q : Submodule R (V × W)} {v : V} :
    v ∈ relKernel P Q ↔ ((0 : U), v) ∈ P ∧ (v, (0 : W)) ∈ Q :=
  Iff.rfl

/-- The excess fiber dimension of composable linear relations `P : Submodule R (U × V)` and
`Q : Submodule R (V × W)`, defined as `Module.finrank R (relKernel P Q)`. -/
noncomputable def relExcessDim (P : Submodule R (U × V)) (Q : Submodule R (V × W)) : ℕ :=
  Module.finrank R (relKernel P Q)

/-- Explicit formula for `PaperLib.Submodule.relExcessDim` as the `finrank` of
`PaperLib.Submodule.relKernel`. -/
theorem relExcessDim_def (P : Submodule R (U × V)) (Q : Submodule R (V × W)) :
    relExcessDim P Q = Module.finrank R (relKernel P Q) := by
  rfl

/-- Precomposing any linear relation `Q` with the graph of a linear map `f : U →ₗ[R] V` has trivial
excess fiber kernel. -/
@[simp]
theorem graph_relKernel (f : U →ₗ[R] V) (Q : Submodule R (V × W)) :
    relKernel f.graph Q = ⊥ := by
  ext v
  simp only [mem_relKernel, LinearMap.mem_graph_iff, map_zero, mem_bot]
  exact ⟨fun h ↦ h.1, fun hv ↦ ⟨hv, hv.symm ▸ zero_mem Q⟩⟩

/-- Precomposing any linear relation `Q` with the graph of a linear map `f : U →ₗ[R] V` yields zero
excess fiber dimension over any nontrivial semiring. -/
@[simp]
theorem graph_relExcessDim [Nontrivial R] (f : U →ₗ[R] V) (Q : Submodule R (V × W)) :
    relExcessDim f.graph Q = 0 := by
  rw [relExcessDim_def, graph_relKernel, finrank_bot]

/-- Postcomposing a linear relation `P` with the graph of an injective linear map `g : V →ₗ[R] W`
has trivial excess fiber kernel. -/
theorem relKernel_graph_of_injective (P : Submodule R (U × V)) {g : V →ₗ[R] W}
    (hg : Function.Injective g) :
    relKernel P g.graph = ⊥ := by
  ext v
  simp only [mem_relKernel, LinearMap.mem_graph_iff, mem_bot]
  refine ⟨fun ⟨_, hgv⟩ ↦ hg (by rw [← hgv, map_zero]), fun hv ↦ ?_⟩
  subst hv
  exact ⟨zero_mem P, (map_zero g).symm⟩

/-- Postcomposing a linear relation `P` with the graph of an injective linear map `g : V →ₗ[R] W`
yields zero excess fiber dimension over any nontrivial semiring. -/
theorem relExcessDim_graph_of_injective [Nontrivial R] (P : Submodule R (U × V)) {g : V →ₗ[R] W}
    (hg : Function.Injective g) :
    relExcessDim P g.graph = 0 := by
  rw [relExcessDim_def, relKernel_graph_of_injective P hg, finrank_bot]

@[simp]
theorem relKernel_graph_id (P : Submodule R (U × V)) :
    relKernel P (LinearMap.id : V →ₗ[R] V).graph = ⊥ :=
  relKernel_graph_of_injective P Function.injective_id

@[simp]
theorem relExcessDim_graph_id [Nontrivial R] (P : Submodule R (U × V)) :
    relExcessDim P (LinearMap.id : V →ₗ[R] V).graph = 0 :=
  relExcessDim_graph_of_injective P Function.injective_id

@[simp]
theorem relKernel_graph_equiv (P : Submodule R (U × V)) (e : V ≃ₗ[R] W) :
    relKernel P e.toLinearMap.graph = ⊥ :=
  relKernel_graph_of_injective P e.injective

@[simp]
theorem relExcessDim_graph_equiv [Nontrivial R] (P : Submodule R (U × V)) (e : V ≃ₗ[R] W) :
    relExcessDim P e.toLinearMap.graph = 0 :=
  relExcessDim_graph_of_injective P e.injective

@[simp]
theorem bot_relKernel (Q : Submodule R (V × W)) :
    relKernel (⊥ : Submodule R (U × V)) Q = ⊥ := by
  ext v
  simp only [mem_relKernel, mem_bot, Prod.mk_eq_zero, true_and]
  exact ⟨fun h ↦ h.1, fun hv ↦ ⟨hv, hv.symm ▸ zero_mem Q⟩⟩

@[simp]
theorem relKernel_bot (P : Submodule R (U × V)) :
    relKernel P (⊥ : Submodule R (V × W)) = ⊥ := by
  ext v
  simp only [mem_relKernel, mem_bot, Prod.mk_eq_zero, and_true]
  exact ⟨fun h ↦ h.2, fun hv ↦ ⟨hv.symm ▸ zero_mem P, hv⟩⟩

@[simp]
theorem bot_relExcessDim [Nontrivial R] (Q : Submodule R (V × W)) :
    relExcessDim (⊥ : Submodule R (U × V)) Q = 0 := by
  rw [relExcessDim_def, bot_relKernel, finrank_bot]

@[simp]
theorem relExcessDim_bot [Nontrivial R] (P : Submodule R (U × V)) :
    relExcessDim P (⊥ : Submodule R (V × W)) = 0 := by
  rw [relExcessDim_def, relKernel_bot, finrank_bot]

/-- Relational composition commutes with pulling back along product linear equivalences. -/
theorem relComp_comap_prodCongr (α : U' ≃ₗ[R] U) (β : V' ≃ₗ[R] V) (γ : W' ≃ₗ[R] W)
    (P : Submodule R (U × V)) (Q : Submodule R (V × W)) :
    (P.comap (α.prodCongr β).toLinearMap).relComp (Q.comap (β.prodCongr γ).toLinearMap) =
      (P.relComp Q).comap (α.prodCongr γ).toLinearMap := by
  ext ⟨u', w'⟩
  simp only [mem_relComp, mem_comap, LinearEquiv.coe_toLinearMap, LinearEquiv.prodCongr_apply]
  exact ⟨fun ⟨v', hp, hq⟩ ↦ ⟨β v', hp, hq⟩, fun ⟨v, hp, hq⟩ ↦
    ⟨β.symm v, by simpa using hp, by simpa using hq⟩⟩

/-- Conjugating a linear relation `P : Submodule R (U × V)` by the graphs of `α : U' ≃ₗ[R] U` and
`β.symm : V ≃ₗ[R] V'` pulls `P` back along `α.prodCongr β`. -/
theorem graph_equiv_relComp_relComp_graph_equiv_symm (α : U' ≃ₗ[R] U) (β : V' ≃ₗ[R] V)
    (P : Submodule R (U × V)) :
    α.toLinearMap.graph.relComp (P.relComp β.symm.toLinearMap.graph) =
      P.comap (α.prodCongr β).toLinearMap := by
  ext ⟨u', v'⟩
  simp only [mem_relComp, LinearMap.mem_graph_iff, LinearEquiv.coe_toLinearMap, mem_comap,
    LinearEquiv.prodCongr_apply]
  constructor
  · rintro ⟨u, rfl, v, hp, hv⟩
    have hv' : β v' = v := by simpa using congrArg β hv
    rwa [hv']
  · intro hp
    exact ⟨α u', rfl, β v', hp, (β.symm_apply_apply v').symm⟩

/-- Excess fiber kernels pull back along intermediate linear equivalences. -/
theorem relKernel_comap_prodCongr (α : U' ≃ₗ[R] U) (β : V' ≃ₗ[R] V) (γ : W' ≃ₗ[R] W)
    (P : Submodule R (U × V)) (Q : Submodule R (V × W)) :
    relKernel (P.comap (α.prodCongr β).toLinearMap) (Q.comap (β.prodCongr γ).toLinearMap) =
      (relKernel P Q).comap β.toLinearMap := by
  ext v'
  simp

/-- Excess fiber dimension is invariant under pulling back along product linear equivalences. -/
theorem relExcessDim_comap_prodCongr (α : U' ≃ₗ[R] U) (β : V' ≃ₗ[R] V) (γ : W' ≃ₗ[R] W)
    (P : Submodule R (U × V)) (Q : Submodule R (V × W)) :
    relExcessDim (P.comap (α.prodCongr β).toLinearMap) (Q.comap (β.prodCongr γ).toLinearMap) =
      relExcessDim P Q := by
  rw [relExcessDim_def, relExcessDim_def, relKernel_comap_prodCongr]
  let e : (relKernel P Q).comap β.toLinearMap ≃ₗ[R] relKernel P Q :=
    { toFun := fun x ↦ ⟨β x.1, x.2⟩
      invFun := fun y ↦ ⟨β.symm y.1, by simp [mem_comap, y.2]⟩
      left_inv := fun x ↦ Subtype.ext (β.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (β.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add β x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul β c x.1) }
  exact e.finrank_eq

end Semiring

section Cocycle

variable {Fq U V W Z : Type*} [DivisionRing Fq]
  [AddCommGroup U] [Module Fq U]
  [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V]
  [AddCommGroup W] [Module Fq W] [FiniteDimensional Fq W]
  [AddCommGroup Z] [Module Fq Z]

/-- **Associativity Cocycle for Excess Fiber Dimension**:
for linear relations `P : Submodule Fq (U × V)`, `Q : Submodule Fq (V × W)`, and
`R : Submodule Fq (W × Z)` over a division ring `Fq` with finite-dimensional intermediate spaces
`V` and `W`,
`relExcessDim P Q + relExcessDim (P.relComp Q) R =`
`relExcessDim Q R + relExcessDim P (Q.relComp R)`.
-/
theorem relExcessDim_cocycle (P : Submodule Fq (U × V)) (Q : Submodule Fq (V × W))
    (R : Submodule Fq (W × Z)) :
    relExcessDim P Q + relExcessDim (P.relComp Q) R =
      relExcessDim Q R + relExcessDim P (Q.relComp R) := by
  let M : Submodule Fq (V × W) :=
    (P.comap (LinearMap.inr Fq U V)).prod (R.comap (LinearMap.inl Fq W Z)) ⊓ Q
  let π₁ : M →ₗ[Fq] V := (LinearMap.fst Fq V W).comp M.subtype
  let π₂ : M →ₗ[Fq] W := (LinearMap.snd Fq V W).comp M.subtype
  have hran₁ : LinearMap.range π₁ = relKernel P (Q.relComp R) := by
    ext v
    rw [mem_relKernel, mem_relComp]
    constructor
    · rintro ⟨⟨⟨v', w⟩, ⟨⟨hp, hr⟩, hq⟩⟩, rfl⟩
      exact ⟨hp, w, hq, hr⟩
    · rintro ⟨hp, w, hq, hr⟩
      exact ⟨⟨(v, w), ⟨⟨hp, hr⟩, hq⟩⟩, rfl⟩
  have hran₂ : LinearMap.range π₂ = relKernel (P.relComp Q) R := by
    ext w
    rw [mem_relKernel, mem_relComp]
    constructor
    · rintro ⟨⟨⟨v, w'⟩, ⟨⟨hp, hr⟩, hq⟩⟩, rfl⟩
      exact ⟨⟨v, hp, hq⟩, hr⟩
    · rintro ⟨⟨v, hp, hq⟩, hr⟩
      exact ⟨⟨(v, w), ⟨⟨hp, hr⟩, hq⟩⟩, rfl⟩
  let e₁ : LinearMap.ker π₁ ≃ₗ[Fq] relKernel Q R :=
    { toFun := fun ⟨⟨⟨v, w⟩, ⟨⟨_, hr⟩, hq⟩⟩, hv⟩ ↦
        ⟨w, by
          have hv0 : v = 0 := hv
          subst hv0
          exact ⟨hq, hr⟩⟩
      invFun := fun w ↦ ⟨⟨(0, w.1), ⟨⟨zero_mem P, w.2.2⟩, w.2.1⟩⟩, rfl⟩
      left_inv := fun ⟨⟨⟨v, w⟩, _⟩, hv⟩ ↦ by
        have hv0 : v = 0 := hv
        subst hv0
        rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let e₂ : LinearMap.ker π₂ ≃ₗ[Fq] relKernel P Q :=
    { toFun := fun ⟨⟨⟨v, w⟩, ⟨⟨hp, _⟩, hq⟩⟩, hw⟩ ↦
        ⟨v, by
          have hw0 : w = 0 := hw
          subst hw0
          exact ⟨hp, hq⟩⟩
      invFun := fun v ↦ ⟨⟨(v.1, 0), ⟨⟨v.2.1, zero_mem R⟩, v.2.2⟩⟩, rfl⟩
      left_inv := fun ⟨⟨⟨v, w⟩, _⟩, hw⟩ ↦ by
        have hw0 : w = 0 := hw
        subst hw0
        rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have h₁ := LinearMap.finrank_range_add_finrank_ker π₁
  have h₂ := LinearMap.finrank_range_add_finrank_ker π₂
  rw [hran₁, e₁.finrank_eq, ← relExcessDim_def, ← relExcessDim_def] at h₁
  rw [hran₂, e₂.finrank_eq, ← relExcessDim_def, ← relExcessDim_def] at h₂
  omega

end Cocycle

end Submodule

end

open CategoryTheory

namespace CategoryTheory

universe u v

section LinearRelationCat

/-- An object of the coordinate-free $k$-linear category `LinearRelationCat Fq k t` of linear
relations over a finite field `Fq` with degree parameter `t : k` wraps a finite-dimensional
`Fq`-vector space in `FGModuleCat Fq`. -/
@[ext]
structure LinearRelationCat (Fq : Type u) [Field Fq] [Finite Fq]
    (k : Type v) [CommRing k] (t : k) where
  /-- The underlying finite-dimensional `Fq`-vector space. -/
  obj : FGModuleCat.{u} Fq

namespace LinearRelationCat

section

variable {Fq : Type u} [Field Fq] [Finite Fq] {k : Type v} [CommRing k] {t : k}

/-- Underlying carrier type of an object of `LinearRelationCat Fq k t`. -/
@[expose, reducible]
def carrier (U : LinearRelationCat Fq k t) : Type u := U.obj

instance instCoeSort : CoeSort (LinearRelationCat Fq k t) (Type u) :=
  ⟨carrier⟩

end

/-- Bundle a finite-dimensional `Fq`-vector space `V` as an object of `LinearRelationCat Fq k t`. -/
abbrev of (Fq : Type u) [Field Fq] [Finite Fq] (k : Type v) [CommRing k] (t : k)
    (V : Type u) [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V] :
    LinearRelationCat Fq k t :=
  ⟨FGModuleCat.of Fq V⟩

section

variable {Fq : Type u} [Field Fq] [Finite Fq] {k : Type v} [CommRing k] {t : k}

/-- Weighted $k$-bilinear relational composition on finitely supported linear combinations of
subspaces, sending `(P, Q)` to
`t ^ (PaperLib.Submodule.relExcessDim P Q) • single (P.relComp Q) 1`. -/
noncomputable def compBilin (U V W : LinearRelationCat Fq k t) :
    (Submodule Fq (U × V) →₀ k) →ₗ[k]
      (Submodule Fq (V × W) →₀ k) →ₗ[k]
        (Submodule Fq (U × W) →₀ k) :=
  Finsupp.lsum k fun P ↦
    LinearMap.toSpanSingleton k _
      (Finsupp.lsum k fun Q ↦
        LinearMap.toSpanSingleton k _
          (Finsupp.single (P.relComp Q) (t ^ PaperLib.Submodule.relExcessDim P Q)))

@[simp]
theorem compBilin_single (U V W : LinearRelationCat Fq k t)
    (P : Submodule Fq (U × V)) (Q : Submodule Fq (V × W)) (a b : k) :
    compBilin U V W (Finsupp.single P a) (Finsupp.single Q b) =
      Finsupp.single (P.relComp Q) (a * b * t ^ PaperLib.Submodule.relExcessDim P Q) := by
  simp [compBilin, Finsupp.smul_single, smul_eq_mul, mul_assoc]

/-- `LinearRelationCat Fq k t` is a category with `Hom U V := Submodule Fq (U × V) →₀ k`,
identity `Finsupp.single LinearMap.id.graph 1`, and weighted relational composition. -/
noncomputable instance instCategory : Category.{max u v} (LinearRelationCat Fq k t) where
  Hom U V := Submodule Fq (U × V) →₀ k
  id U := Finsupp.single (LinearMap.id : U →ₗ[Fq] U).graph (1 : k)
  comp {U V W} f g := compBilin U V W f g
  id_comp {U V} f := by
    change (compBilin U U V (Finsupp.single (LinearMap.id : U →ₗ[Fq] U).graph (1 : k))) f =
      LinearMap.id (R := k) f
    refine LinearMap.congr_fun (Finsupp.lhom_ext' fun P ↦ LinearMap.ext_ring ?_) f
    simp
  comp_id {U V} f := by
    let R : (Submodule Fq (U × V) →₀ k) →ₗ[k] (Submodule Fq (U × V) →₀ k) :=
      (compBilin U V V).flip (Finsupp.single (LinearMap.id : V →ₗ[Fq] V).graph (1 : k))
    change R f = LinearMap.id (R := k) f
    refine LinearMap.congr_fun (Finsupp.lhom_ext' fun P ↦ LinearMap.ext_ring ?_) f
    simp [R, LinearMap.flip_apply]
  assoc {U V W Z} f g h := by
    let L : (Submodule Fq (U × V) →₀ k) →ₗ[k] (Submodule Fq (V × W) →₀ k) →ₗ[k]
        (Submodule Fq (W × Z) →₀ k) →ₗ[k] (Submodule Fq (U × Z) →₀ k) :=
      { toFun := fun f' ↦
          { toFun := fun g' ↦
              { toFun := fun h' ↦ compBilin U W Z (compBilin U V W f' g') h'
                map_add' := fun _ _ ↦ map_add _ _ _
                map_smul' := fun _ _ ↦ map_smul _ _ _ }
            map_add' := fun g₁ g₂ ↦ by ext h'; simp [map_add]
            map_smul' := fun c g₁ ↦ by ext h'; simp [map_smul] }
        map_add' := fun f₁ f₂ ↦ by ext g' h'; simp [map_add]
        map_smul' := fun c f₁ ↦ by ext g' h'; simp [map_smul] }
    let R : (Submodule Fq (U × V) →₀ k) →ₗ[k] (Submodule Fq (V × W) →₀ k) →ₗ[k]
        (Submodule Fq (W × Z) →₀ k) →ₗ[k] (Submodule Fq (U × Z) →₀ k) :=
      { toFun := fun f' ↦
          { toFun := fun g' ↦
              { toFun := fun h' ↦ compBilin U V Z f' (compBilin V W Z g' h')
                map_add' := fun _ _ ↦ by simp [map_add]
                map_smul' := fun _ _ ↦ by simp [map_smul] }
            map_add' := fun g₁ g₂ ↦ by ext h'; simp [map_add]
            map_smul' := fun c g₁ ↦ by ext h'; simp [map_smul] }
        map_add' := fun f₁ f₂ ↦ by ext g' h'; simp [map_add]
        map_smul' := fun c f₁ ↦ by ext g' h'; simp [map_smul] }
    have hLR : L = R := by
      refine Finsupp.lhom_ext' fun P ↦ LinearMap.ext_ring ?_
      refine Finsupp.lhom_ext' fun Q ↦ LinearMap.ext_ring ?_
      refine Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring ?_
      simp only [L, R, LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
        LinearMap.coe_mk, AddHom.coe_mk, compBilin_single, one_mul, mul_one]
      rw [← pow_add, ← pow_add, P.relComp_assoc Q S,
        PaperLib.Submodule.relExcessDim_cocycle P Q S]
    exact congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe
      (congrFun (congrArg DFunLike.coe hLR) f)) g)) h

/-- Explicit formula for the identity morphism in `LinearRelationCat Fq k t`. -/
theorem id_def (U : LinearRelationCat Fq k t) :
    (𝟙 U : U ⟶ U) = Finsupp.single (LinearMap.id : U →ₗ[Fq] U).graph 1 :=
  rfl

/-- Explicit formula for morphism composition in `LinearRelationCat Fq k t`. -/
theorem comp_def {U V W : LinearRelationCat Fq k t} (f : U ⟶ V) (g : V ⟶ W) :
    f ≫ g = compBilin U V W f g :=
  rfl

/-- Morphism in `LinearRelationCat Fq k t` supported on a single linear relation `P` with
coefficient `a : k`. -/
noncomputable def relHom {U V : LinearRelationCat Fq k t}
    (P : Submodule Fq (U × V)) (a : k) : U ⟶ V :=
  Finsupp.single P a

/-- Explicit `Finsupp.single` definition of `PaperLib.CategoryTheory.LinearRelationCat.relHom`. -/
theorem relHom_def {U V : LinearRelationCat Fq k t} (P : Submodule Fq (U × V)) (a : k) :
    relHom (t := t) P a = (Finsupp.single P a : U ⟶ V) := by
  rfl

@[simp, grind =]
theorem relHom_comp_relHom {U V W : LinearRelationCat Fq k t}
    (P : Submodule Fq (U × V)) (Q : Submodule Fq (V × W)) (a b : k) :
    relHom (t := t) P a ≫ relHom (t := t) Q b =
      relHom (t := t) (P.relComp Q) (a * b * t ^ PaperLib.Submodule.relExcessDim P Q) :=
  compBilin_single U V W P Q a b

theorem single_comp_single {U V W : LinearRelationCat Fq k t}
    (P : Submodule Fq (U × V)) (Q : Submodule Fq (V × W)) (a b : k) :
    ((Finsupp.single P a : U ⟶ V) ≫ (Finsupp.single Q b : V ⟶ W) : U ⟶ W) =
      (Finsupp.single (P.relComp Q) (a * b * t ^ PaperLib.Submodule.relExcessDim P Q) : U ⟶ W) :=
  compBilin_single U V W P Q a b

/-- Composition of unit basis morphisms `(Finsupp.single P 1) ≫ (Finsupp.single Q 1)` equals
`(t ^ PaperLib.Submodule.relExcessDim P Q) • Finsupp.single (P.relComp Q) 1`. -/
theorem single_one_comp_single_one {U V W : LinearRelationCat Fq k t}
    (P : Submodule Fq (U × V)) (Q : Submodule Fq (V × W)) :
    ((Finsupp.single P (1 : k) : U ⟶ V) ≫ (Finsupp.single Q (1 : k) : V ⟶ W) : U ⟶ W) =
      (t ^ PaperLib.Submodule.relExcessDim P Q) •
        (Finsupp.single (P.relComp Q) (1 : k) : U ⟶ W) := by
  rw [single_comp_single]
  change Finsupp.single (P.relComp Q) (1 * 1 * t ^ PaperLib.Submodule.relExcessDim P Q) =
    (t ^ PaperLib.Submodule.relExcessDim P Q) • Finsupp.single (P.relComp Q) (1 : k)
  simp [Finsupp.smul_single]

/-- Additive group structure on morphism spaces of `LinearRelationCat Fq k t`. -/
noncomputable instance instAddCommGroupHom (U V : LinearRelationCat Fq k t) :
    AddCommGroup (U ⟶ V) :=
  inferInstanceAs <| AddCommGroup (Submodule Fq (U × V) →₀ k)

/-- `k`-module structure on morphism spaces of `LinearRelationCat Fq k t`. -/
noncomputable instance instModuleHom (U V : LinearRelationCat Fq k t) :
    Module k (U ⟶ V) :=
  inferInstanceAs <| Module k (Submodule Fq (U × V) →₀ k)

/-- `LinearRelationCat Fq k t` is a preadditive category. -/
noncomputable instance instPreadditive : Preadditive (LinearRelationCat Fq k t) where
  homGroup U V := instAddCommGroupHom U V
  add_comp U V W f f' g := by
    change compBilin U V W (f + f') g = compBilin U V W f g + compBilin U V W f' g
    rw [map_add, LinearMap.add_apply]
  comp_add U V W f g g' := by
    change compBilin U V W f (g + g') = compBilin U V W f g + compBilin U V W f g'
    exact map_add (compBilin U V W f) g g'

/-- `LinearRelationCat Fq k t` is a $k$-linear category. -/
noncomputable instance instLinear : Linear k (LinearRelationCat Fq k t) where
  homModule U V := instModuleHom U V
  smul_comp U V W c f g := by
    change compBilin U V W (c • f) g = c • compBilin U V W f g
    rw [map_smul, LinearMap.smul_apply]
  comp_smul U V W f c g := by
    change compBilin U V W f (c • g) = c • compBilin U V W f g
    exact map_smul (compBilin U V W f) c g

/-- Every `Fq`-linear equivalence `e : U ≃ₗ[Fq] V` induces an isomorphism `U ≅ V` in
`LinearRelationCat Fq k t` via the graphs of `e` and `e.symm`. -/
noncomputable def isoOfLinearEquiv {U V : LinearRelationCat Fq k t} (e : U ≃ₗ[Fq] V) : U ≅ V where
  hom := Finsupp.single e.toLinearMap.graph (1 : k)
  inv := Finsupp.single e.symm.toLinearMap.graph (1 : k)
  hom_inv_id := by
    rw [single_comp_single, PaperLib.Submodule.graph_relExcessDim, pow_zero, mul_one, mul_one,
      LinearMap.graph_relComp_graph, e.symm_comp]
    rfl
  inv_hom_id := by
    rw [single_comp_single, PaperLib.Submodule.graph_relExcessDim, pow_zero, mul_one, mul_one,
      LinearMap.graph_relComp_graph, e.comp_symm]
    rfl

@[simp]
theorem isoOfLinearEquiv_hom {U V : LinearRelationCat Fq k t} (e : U ≃ₗ[Fq] V) :
    (isoOfLinearEquiv (t := t) e).hom =
      (Finsupp.single e.toLinearMap.graph (1 : k) : U ⟶ V) := by
  rfl

@[simp]
theorem isoOfLinearEquiv_inv {U V : LinearRelationCat Fq k t} (e : U ≃ₗ[Fq] V) :
    (isoOfLinearEquiv (t := t) e).inv =
      (Finsupp.single e.symm.toLinearMap.graph (1 : k) : V ⟶ U) := by
  rfl

/-- Conjugating a basis morphism `Finsupp.single P a` by `isoOfLinearEquiv α` and
`isoOfLinearEquiv β` pulls `P` back along `α.prodCongr β` with no excess-dimension scalar. -/
theorem isoOfLinearEquiv_conj_single {U' U V' V : LinearRelationCat Fq k t}
    (α : U' ≃ₗ[Fq] U) (β : V' ≃ₗ[Fq] V) (P : Submodule Fq (U × V)) (a : k) :
    (isoOfLinearEquiv (t := t) α).hom ≫ (Finsupp.single P a : U ⟶ V) ≫
        (isoOfLinearEquiv (t := t) β).inv =
      (Finsupp.single (P.comap (α.prodCongr β).toLinearMap) a : U' ⟶ V') := by
  rw [isoOfLinearEquiv_hom, isoOfLinearEquiv_inv, single_comp_single, single_comp_single]
  simp [PaperLib.Submodule.graph_equiv_relComp_relComp_graph_equiv_symm]

/-- For any zero-dimensional object `U : LinearRelationCat Fq k t` (`[Subsingleton U]`),
the endomorphism algebra `End U` is canonically isomorphic as a $k$-algebra to `k`. -/
noncomputable def endSubsingletonAlgEquiv (U : LinearRelationCat Fq k t) [Subsingleton U] :
    End U ≃ₐ[k] k := by
  have hsub : Subsingleton (Submodule Fq (U × U)) :=
    ⟨fun P Q ↦ _root_.Submodule.ext fun x ↦ by
      rw [Subsingleton.elim x 0]
      exact ⟨fun _ ↦ zero_mem Q, fun _ ↦ zero_mem P⟩⟩
  let Δ : Submodule Fq (U × U) := (LinearMap.id : U →ₗ[Fq] U).graph
  let evalΔ : (Submodule Fq (U × U) →₀ k) →ₗ[k] k := Finsupp.lapply Δ
  refine (AlgEquiv.ofBijective (Algebra.ofId k (End U)) ⟨fun a b hab ↦ ?_, fun f ↦ ?_⟩).symm
  · have h := congrArg (fun g : End U ↦ evalΔ g.asHom) hab
    have ha : evalΔ ((Algebra.ofId k (End U)) a).asHom = a := by
      change evalΔ (a • Finsupp.single Δ (1 : k)) = a
      simp [evalΔ]
    have hb : evalΔ ((Algebra.ofId k (End U)) b).asHom = b := by
      change evalΔ (b • Finsupp.single Δ (1 : k)) = b
      simp [evalΔ]
    exact ha.symm.trans (h.trans hb)
  · refine ⟨evalΔ f.asHom, ?_⟩
    ext1
    change (evalΔ f.asHom) • Finsupp.single Δ (1 : k) = (f.asHom : Submodule Fq (U × U) →₀ k)
    refine Finsupp.ext fun P ↦ ?_
    rw [Subsingleton.elim P Δ]
    simp [evalΔ]

/-- Over any field `K`, the endomorphism ring of a zero-dimensional object in
`LinearRelationCat Fq K t` is semisimple. -/
theorem isSemisimpleRing_end_of_subsingleton {K : Type v} [Field K] {t : K}
    (U : LinearRelationCat Fq K t) [Subsingleton U] :
    IsSemisimpleRing (End U) :=
  (endSubsingletonAlgEquiv U).toRingEquiv.symm.isSemisimpleRing

end

end LinearRelationCat

section

variable {k : Type v} [CommRing k]

/-- Any isomorphism `i : X ≅ Y` in a $k$-linear category induces a $k$-algebra isomorphism
`End X ≃ₐ[k] End Y` by conjugation `f ↦ i.inv ≫ f ≫ i.hom`. -/
@[expose]
noncomputable def Iso.endAlgEquiv {C : Type*} [Category* C] [Preadditive C]
    [Linear k C] {X Y : C} (i : X ≅ Y) : End X ≃ₐ[k] End Y where
  toFun f := .of (i.inv ≫ f.asHom ≫ i.hom)
  invFun g := .of (i.hom ≫ g.asHom ≫ i.inv)
  left_inv f := by ext; simp
  right_inv g := by ext; simp
  map_mul' f g := by ext; simp [Category.assoc]
  map_add' f g := by ext; simp [Preadditive.comp_add, Preadditive.add_comp]
  commutes' c := by
    ext
    change i.inv ≫ (c • 𝟙 X) ≫ i.hom = c • 𝟙 Y
    simp

end

/-- The skeletal $k$-linear category of linear relations over `Fq` with degree parameter `t : k`,
whose objects `[n]` (`deg : ℕ`) represent the standard coordinate vector spaces `Fin n → Fq`. -/
@[ext]
structure SkeletalLinearRelationCat (Fq : Type u) [Field Fq] [Finite Fq]
    (k : Type v) [CommRing k] (t : k) where
  /-- Dimension `n : ℕ` of the standard coordinate space `Fin n → Fq`. -/
  deg : ℕ

namespace SkeletalLinearRelationCat

section

variable {Fq : Type u} [Field Fq] [Finite Fq] {k : Type v} [CommRing k] {t : k}

/-- Associate to `[n] : SkeletalLinearRelationCat Fq k t` the coordinate object
`LinearRelationCat.of Fq k t (Fin n → Fq)`. -/
@[expose, reducible]
def toObj (X : SkeletalLinearRelationCat Fq k t) : LinearRelationCat Fq k t :=
  LinearRelationCat.of Fq k t (Fin X.deg → Fq)

/-- `SkeletalLinearRelationCat Fq k t` is a category with
`Hom X Y := Submodule Fq ((Fin X.deg → Fq) × (Fin Y.deg → Fq)) →₀ k`. -/
noncomputable instance instCategory : Category.{max u v} (SkeletalLinearRelationCat Fq k t) where
  Hom X Y := Submodule Fq ((Fin X.deg → Fq) × (Fin Y.deg → Fq)) →₀ k
  id X := Finsupp.single (LinearMap.id : (Fin X.deg → Fq) →ₗ[Fq] _).graph (1 : k)
  comp {X Y Z} f g := LinearRelationCat.compBilin X.toObj Y.toObj Z.toObj f g
  id_comp {X Y} f := Category.id_comp (X := X.toObj) (Y := Y.toObj) f
  comp_id {X Y} f := Category.comp_id (X := X.toObj) (Y := Y.toObj) f
  assoc {W X Y Z} f g h := Category.assoc (W := W.toObj) (X := X.toObj) (Y := Y.toObj)
    (Z := Z.toObj) f g h

/-- Explicit formula for the identity morphism in `SkeletalLinearRelationCat Fq k t`. -/
theorem id_def (X : SkeletalLinearRelationCat Fq k t) :
    (𝟙 X : X ⟶ X) = Finsupp.single (LinearMap.id : (Fin X.deg → Fq) →ₗ[Fq] _).graph (1 : k) :=
  rfl

/-- Morphism in `SkeletalLinearRelationCat Fq k t` supported on a single linear relation `P` with
coefficient `a : k`. -/
noncomputable def relHom {X Y : SkeletalLinearRelationCat Fq k t}
    (P : Submodule Fq ((Fin X.deg → Fq) × (Fin Y.deg → Fq))) (a : k) : X ⟶ Y :=
  Finsupp.single P a

/-- Explicit `Finsupp.single` definition of
`PaperLib.CategoryTheory.SkeletalLinearRelationCat.relHom`. -/
theorem relHom_def {X Y : SkeletalLinearRelationCat Fq k t}
    (P : Submodule Fq ((Fin X.deg → Fq) × (Fin Y.deg → Fq))) (a : k) :
    relHom (t := t) P a = (Finsupp.single P a : X ⟶ Y) := by
  rfl

@[simp, grind =]
theorem relHom_comp_relHom {X Y Z : SkeletalLinearRelationCat Fq k t}
    (P : Submodule Fq ((Fin X.deg → Fq) × (Fin Y.deg → Fq)))
    (Q : Submodule Fq ((Fin Y.deg → Fq) × (Fin Z.deg → Fq))) (a b : k) :
    relHom (t := t) P a ≫ relHom (t := t) Q b =
      relHom (t := t) (P.relComp Q) (a * b * t ^ PaperLib.Submodule.relExcessDim P Q) :=
  LinearRelationCat.compBilin_single X.toObj Y.toObj Z.toObj P Q a b

theorem single_comp_single {X Y Z : SkeletalLinearRelationCat Fq k t}
    (P : Submodule Fq ((Fin X.deg → Fq) × (Fin Y.deg → Fq)))
    (Q : Submodule Fq ((Fin Y.deg → Fq) × (Fin Z.deg → Fq))) (a b : k) :
    ((Finsupp.single P a : X ⟶ Y) ≫ (Finsupp.single Q b : Y ⟶ Z) : X ⟶ Z) =
      (Finsupp.single (P.relComp Q) (a * b * t ^ PaperLib.Submodule.relExcessDim P Q) : X ⟶ Z) :=
  LinearRelationCat.compBilin_single X.toObj Y.toObj Z.toObj P Q a b

/-- Additive group structure on morphism spaces of `SkeletalLinearRelationCat Fq k t`. -/
noncomputable instance instAddCommGroupHom (X Y : SkeletalLinearRelationCat Fq k t) :
    AddCommGroup (X ⟶ Y) :=
  inferInstanceAs <| AddCommGroup (Submodule Fq ((Fin X.deg → Fq) × (Fin Y.deg → Fq)) →₀ k)

/-- `k`-module structure on morphism spaces of `SkeletalLinearRelationCat Fq k t`. -/
noncomputable instance instModuleHom (X Y : SkeletalLinearRelationCat Fq k t) :
    Module k (X ⟶ Y) :=
  inferInstanceAs <| Module k (Submodule Fq ((Fin X.deg → Fq) × (Fin Y.deg → Fq)) →₀ k)

/-- `SkeletalLinearRelationCat Fq k t` is a preadditive category. -/
noncomputable instance instPreadditive : Preadditive (SkeletalLinearRelationCat Fq k t) where
  homGroup X Y := instAddCommGroupHom X Y
  add_comp X Y Z f f' g := Preadditive.add_comp X.toObj Y.toObj Z.toObj f f' g
  comp_add X Y Z f g g' := Preadditive.comp_add X.toObj Y.toObj Z.toObj f g g'

/-- `SkeletalLinearRelationCat Fq k t` is a $k$-linear category. -/
noncomputable instance instLinear : Linear k (SkeletalLinearRelationCat Fq k t) where
  homModule X Y := instModuleHom X Y
  smul_comp X Y Z c f g := Linear.smul_comp X.toObj Y.toObj Z.toObj c f g
  comp_smul X Y Z f c g := Linear.comp_smul X.toObj Y.toObj Z.toObj f c g

end

/-- The canonical $k$-linear embedding of `SkeletalLinearRelationCat Fq k t` into
`LinearRelationCat Fq k t`, sending `⟨n⟩` to `Fin n → Fq` and acting as the identity on morphism
modules. -/
@[expose, simps]
def toLinearRelationCat (Fq : Type u) [Field Fq] [Finite Fq] (k : Type v) [CommRing k] (t : k) :
    SkeletalLinearRelationCat Fq k t ⥤ LinearRelationCat Fq k t where
  obj X := X.toObj
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

section

variable {Fq : Type u} [Field Fq] [Finite Fq] {k : Type v} [CommRing k] {t : k}

/-- `toLinearRelationCat` is an additive functor. -/
instance instAdditiveToLinearRelationCat :
    (toLinearRelationCat Fq k t).Additive where

/-- `toLinearRelationCat` is a $k$-linear functor. -/
instance instLinearToLinearRelationCat :
    (toLinearRelationCat Fq k t).Linear k where

/-- `toLinearRelationCat` is faithful. -/
instance instFaithfulToLinearRelationCat :
    (toLinearRelationCat Fq k t).Faithful where
  map_injective h := h

/-- `toLinearRelationCat` is full. -/
instance instFullToLinearRelationCat :
    (toLinearRelationCat Fq k t).Full where
  map_surjective f := ⟨f, rfl⟩

/-- `toLinearRelationCat` is essentially surjective: every finite-dimensional `Fq`-vector space `U`
is isomorphic in `LinearRelationCat Fq k t` to `Fin (finrank Fq U) → Fq` via `Module.finBasis`. -/
instance instEssSurjToLinearRelationCat :
    (toLinearRelationCat Fq k t).EssSurj where
  mem_essImage U :=
    ⟨⟨Module.finrank Fq U⟩,
      ⟨LinearRelationCat.isoOfLinearEquiv (Module.finBasis Fq U).equivFun.symm⟩⟩

/-- `toLinearRelationCat` is an equivalence of categories. -/
instance instIsEquivalenceToLinearRelationCat :
    (toLinearRelationCat Fq k t).IsEquivalence where

end

/-- Canonical $k$-linear equivalence between the skeletal category
`SkeletalLinearRelationCat Fq k t` and the coordinate-free category
`LinearRelationCat Fq k t`. -/
noncomputable def equivalence (Fq : Type u) [Field Fq] [Finite Fq]
    (k : Type v) [CommRing k] (t : k) :
    SkeletalLinearRelationCat Fq k t ≌ LinearRelationCat Fq k t :=
  (toLinearRelationCat Fq k t).asEquivalence

section

variable {Fq : Type u} [Field Fq] [Finite Fq] {k : Type v} [CommRing k] {t : k}

/-- The forward functor of `PaperLib.CategoryTheory.SkeletalLinearRelationCat.equivalence` is
additive. -/
instance instAdditiveEquivalenceFunctor :
    (equivalence Fq k t).functor.Additive :=
  instAdditiveToLinearRelationCat

/-- The forward functor of `PaperLib.CategoryTheory.SkeletalLinearRelationCat.equivalence` is
$k$-linear. -/
instance instLinearEquivalenceFunctor :
    (equivalence Fq k t).functor.Linear k :=
  instLinearToLinearRelationCat

/-- Canonical $k$-algebra isomorphism between `End X` in `SkeletalLinearRelationCat Fq k t` and
`End X.toObj` in `LinearRelationCat Fq k t`. -/
noncomputable def endToObjAlgEquiv (X : SkeletalLinearRelationCat Fq k t) :
    End X ≃ₐ[k] End X.toObj where
  toFun f := .of f.asHom
  invFun g := .of g.asHom
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

end

/-- In degree zero, `End (⟨0⟩ : SkeletalLinearRelationCat Fq k t)` is canonically isomorphic as a
$k$-algebra to `k`. -/
noncomputable def endZeroAlgEquiv (Fq : Type u) [Field Fq] [Finite Fq]
    (k : Type v) [CommRing k] (t : k) :
    End (⟨0⟩ : SkeletalLinearRelationCat Fq k t) ≃ₐ[k] k :=
  (endToObjAlgEquiv (⟨0⟩ : SkeletalLinearRelationCat Fq k t)).trans
    (LinearRelationCat.endSubsingletonAlgEquiv ((⟨0⟩ : SkeletalLinearRelationCat Fq k t).toObj))

/-- Over any field `K`, the degree-zero endomorphism ring
`End (⟨0⟩ : SkeletalLinearRelationCat Fq K t)` is semisimple for every `t : K`. -/
theorem isSemisimpleRing_end_zero (Fq : Type u) [Field Fq] [Finite Fq]
    (K : Type v) [Field K] (t : K) :
    IsSemisimpleRing (End (⟨0⟩ : SkeletalLinearRelationCat Fq K t)) :=
  (endZeroAlgEquiv Fq K t).toRingEquiv.symm.isSemisimpleRing

end SkeletalLinearRelationCat

end LinearRelationCat

end CategoryTheory

end PaperLib
