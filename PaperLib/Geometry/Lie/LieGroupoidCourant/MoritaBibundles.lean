/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.LieGroupoidCourant.LieGroupoids
public import PaperLib.Geometry.Manifold.LieGroupoid.Isotropy
public import PaperLib.Geometry.Manifold.Transversality.FiberProduct

/-!
# Biprincipal Morita Bibundles and Morita Invariance for Lie Groupoids

This module develops smooth biprincipal Morita bibundles between Lie groupoids over boundaryless
finite-dimensional smooth real manifolds, requiring smooth principality via explicit shear
diffeomorphisms `leftShear` and `rightShear` on `PaperLib.Manifold.TransverseFiberProduct`.
Under standard Lean axioms, it establishes reflexivity, symmetry, orbit-space bijection, smooth
Lie-group isomorphism of vertex isotropy groups, and the concrete Morita equivalence between the
pair groupoid `M × M ⇉ M` and the discrete point groupoid `Unit ⇉ Unit`.

## Main definitions

* `PaperLib.LieGroupoid.MoritaBibundle`: smooth biprincipal Morita bibundle between Lie groupoids
  `G₁` and `G₂`.
* `PaperLib.LieGroupoid.MoritaBibundle.refl`, `PaperLib.LieGroupoid.MoritaBibundle.symm`:
  reflexivity and symmetry of Morita equivalence.
* `PaperLib.LieGroupoid.MoritaBibundle.orbitEquiv`: canonical bijection
  `G₁.OrbitSpace ≃ G₂.OrbitSpace` between orbit spaces induced by a Morita bibundle.
* `PaperLib.LieGroupoid.MoritaBibundle.isotropyMulEquiv`,
  `PaperLib.LieGroupoid.MoritaBibundle.isotropyDiffeomorph`: canonical Lie group isomorphism
  between vertex isotropy groups induced by a Morita bibundle.
* `PaperLib.LieGroupoid.pairMoritaUnit`: concrete Morita bibundle between the pair Lie groupoid
  `M × M ⇉ M` (for nonempty `M`) and the discrete point groupoid `Unit ⇉ Unit`.

## Main results

* `PaperLib.LieGroupoid.MoritaBibundle.leftFree`,
  `PaperLib.LieGroupoid.MoritaBibundle.leftTrans`,
  `PaperLib.LieGroupoid.MoritaBibundle.rightFree`,
  `PaperLib.LieGroupoid.MoritaBibundle.rightTrans`,
  `PaperLib.LieGroupoid.MoritaBibundle.rightAct_inj`,
  `PaperLib.LieGroupoid.MoritaBibundle.leftAct_inj`: freeness, transitivity, and arrow
  uniqueness derived from the shear diffeomorphisms.
* `PaperLib.LieGroupoid.MoritaBibundle.refl_leftMoment`,
  `PaperLib.LieGroupoid.MoritaBibundle.refl_rightMoment`,
  `PaperLib.LieGroupoid.MoritaBibundle.refl_leftAct`,
  `PaperLib.LieGroupoid.MoritaBibundle.refl_rightAct`: moment and action identities for `refl`.
* `PaperLib.LieGroupoid.MoritaBibundle.symm_leftMoment`,
  `PaperLib.LieGroupoid.MoritaBibundle.symm_rightMoment`,
  `PaperLib.LieGroupoid.MoritaBibundle.symm_leftAct_apply`,
  `PaperLib.LieGroupoid.MoritaBibundle.symm_rightAct_apply`: moment and action laws for `symm`.
* `PaperLib.LieGroupoid.MoritaBibundle.orbitEquiv_mk_leftMoment`,
  `PaperLib.LieGroupoid.MoritaBibundle.orbitEquiv_symm_mk_rightMoment`: forward and inverse
  evaluations of `orbitEquiv` on orbit classes.
* `PaperLib.LieGroupoid.MoritaBibundle.rightAct_isotropyMulEquiv`,
  `PaperLib.LieGroupoid.MoritaBibundle.leftAct_isotropyMulEquiv_symm`,
  `PaperLib.LieGroupoid.MoritaBibundle.isotropyMulEquiv_eq_iff`,
  `PaperLib.LieGroupoid.MoritaBibundle.contMDiff_isotropyMulEquiv`,
  `PaperLib.LieGroupoid.MoritaBibundle.contMDiff_isotropyMulEquiv_symm`,
  `PaperLib.LieGroupoid.MoritaBibundle.isotropyDiffeomorph_apply`,
  `PaperLib.LieGroupoid.MoritaBibundle.isotropyDiffeomorph_symm_apply`: equivariance and
  `C^∞` smoothness of the isotropy Lie group isomorphism and its inverse.
* `PaperLib.LieGroupoid.pairMoritaUnit_leftMoment`,
  `PaperLib.LieGroupoid.pairMoritaUnit_rightMoment`,
  `PaperLib.LieGroupoid.pairMoritaUnit_leftAct`,
  `PaperLib.LieGroupoid.pairMoritaUnit_rightAct`: moment and action formulas for the
  pair-to-point Morita bibundle.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][lee2012], 2nd ed. 2013, Springer New York,
  Chapters 4 and 6, doi:10.1007/978-1-4419-9982-5.
* K. C. H. Mackenzie, *General Theory of Lie Groupoids and Lie Algebroids*, London Math. Soc.
  Lecture Note Ser. 213, Cambridge Univ. Press, 2005.
* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Stud. Adv.
  Math. 91, Cambridge Univ. Press, 2003, Chapter 5, §5.4.

## Tags

Lie groupoid, Morita bibundle, Morita equivalence, shear diffeomorphism, orbit space, isotropy group
-/

public section

noncomputable section

open Function Set
open _root_.LieGroupoid (discrete pair)
open PaperLib.Manifold (IsTransversePair isTransversePair_of_isSubmersion_left
  isTransversePair_of_isSubmersion_right TransverseFiberProduct fiberProductModel)
open scoped Manifold ContDiff

namespace PaperLib.LieGroupoid

open scoped PaperLib.LieGroupoid

universe u₁ v₁ w₁ z₁ u₂ v₂ w₂ z₂

section Morita

variable {EM₁ HM₁ : Type u₁} [NormedAddCommGroup EM₁] [NormedSpace ℝ EM₁]
  [FiniteDimensional ℝ EM₁] [TopologicalSpace HM₁]
  {EG₁ HG₁ : Type v₁} [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁]
  [FiniteDimensional ℝ EG₁] [TopologicalSpace HG₁]
  {IM₁ : ModelWithCorners ℝ EM₁ HM₁} [IM₁.Boundaryless]
  {IG₁ : ModelWithCorners ℝ EG₁ HG₁} [IG₁.Boundaryless]
  {M₁ : Type w₁} [TopologicalSpace M₁] [ChartedSpace HM₁ M₁] [IsManifold IM₁ ∞ M₁]
  {G₀₁ : Type z₁} [TopologicalSpace G₀₁] [ChartedSpace HG₁ G₀₁] [IsManifold IG₁ ∞ G₀₁]
  {EM₂ HM₂ : Type u₂} [NormedAddCommGroup EM₂] [NormedSpace ℝ EM₂]
  [FiniteDimensional ℝ EM₂] [TopologicalSpace HM₂]
  {EG₂ HG₂ : Type v₂} [NormedAddCommGroup EG₂] [NormedSpace ℝ EG₂]
  [FiniteDimensional ℝ EG₂] [TopologicalSpace HG₂]
  {IM₂ : ModelWithCorners ℝ EM₂ HM₂} [IM₂.Boundaryless]
  {IG₂ : ModelWithCorners ℝ EG₂ HG₂} [IG₂.Boundaryless]
  {M₂ : Type w₂} [TopologicalSpace M₂] [ChartedSpace HM₂ M₂] [IsManifold IM₂ ∞ M₂]
  {G₀₂ : Type z₂} [TopologicalSpace G₀₂] [ChartedSpace HG₂ G₀₂] [IsManifold IG₂ ∞ G₀₂]

/-- A smooth biprincipal Morita bibundle `(P, IP)` between Lie groupoids `G₁` and `G₂`, with
smooth biprincipality witnessed by the shear diffeomorphisms `leftShear` and `rightShear`. -/
structure MoritaBibundle (G₁ : LieGroupoid IM₁ IG₁ M₁ G₀₁) (G₂ : LieGroupoid IM₂ IG₂ M₂ G₀₂)
    {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
    [TopologicalSpace HP] (IP : ModelWithCorners ℝ EP HP) [IP.Boundaryless]
    (P : Type*) [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P] where
  /-- Smooth left moment map `J_L : P → M₁`. -/
  leftMoment : P → M₁
  /-- Smooth right moment map `J_R : P → M₂`. -/
  rightMoment : P → M₂
  /-- Smoothness of the left moment map `leftMoment`. -/
  contMDiff_leftMoment : ContMDiff IP IM₁ ∞ leftMoment
  /-- Smoothness of the right moment map `rightMoment`. -/
  contMDiff_rightMoment : ContMDiff IP IM₂ ∞ rightMoment
  /-- The left moment map `leftMoment` is a smooth submersion. -/
  isSubmersion_leftMoment : Manifold.IsSubmersion IP IM₁ ∞ leftMoment
  /-- The right moment map `rightMoment` is a smooth submersion. -/
  isSubmersion_rightMoment : Manifold.IsSubmersion IP IM₂ ∞ rightMoment
  /-- Surjectivity of the left moment map `leftMoment`. -/
  surjective_leftMoment : Surjective leftMoment
  /-- Surjectivity of the right moment map `rightMoment`. -/
  surjective_rightMoment : Surjective rightMoment
  /-- Smooth left `G₁`-action along `G₁.src = leftMoment`. -/
  leftAct : TransverseFiberProduct IG₁ IP IM₁ G₁.contMDiff_src contMDiff_leftMoment
    (isTransversePair_of_isSubmersion_left G₁.isSubmersion_src leftMoment) → P
  /-- Smoothness of `leftAct` on the transverse fiber product `G₁ ×_{s₁, M₁, J_L} P`. -/
  contMDiff_leftAct : ContMDiff (fiberProductModel EG₁ EP EM₁) IP ∞ leftAct
  /-- Smooth right `G₂`-action along `rightMoment = G₂.tgt`. -/
  rightAct : TransverseFiberProduct IP IG₂ IM₂ contMDiff_rightMoment G₂.contMDiff_tgt
    (isTransversePair_of_isSubmersion_right rightMoment G₂.isSubmersion_tgt) → P
  /-- Smoothness of `rightAct` on the transverse fiber product `P ×_{J_R, M₂, t₂} G₂`. -/
  contMDiff_rightAct : ContMDiff (fiberProductModel EP EG₂ EM₂) IP ∞ rightAct
  /-- Target equivariance of the left action: `leftMoment (g₁ • p) = G₁.tgt g₁`. -/
  leftMoment_leftAct : ∀ q, leftMoment (leftAct q) = G₁.tgt q.pair.1
  /-- Invariance of `rightMoment` under the left `G₁`-action. -/
  rightMoment_leftAct : ∀ q, rightMoment (leftAct q) = rightMoment q.pair.2
  /-- Source equivariance of the right action: `rightMoment (p • g₂) = G₂.src g₂`. -/
  rightMoment_rightAct : ∀ q, rightMoment (rightAct q) = G₂.src q.pair.2
  /-- Invariance of `leftMoment` under the right `G₂`-action. -/
  leftMoment_rightAct : ∀ q, leftMoment (rightAct q) = leftMoment q.pair.1
  /-- Left unit law: `G₁.unit (leftMoment p) • p = p`. -/
  unit_leftAct : ∀ p : P, leftAct ⟨(G₁.unit (leftMoment p), p), G₁.src_unit _⟩ = p
  /-- Left action associativity: `(g₁ * h₁) • p = g₁ • (h₁ • p)`. -/
  mul_leftAct : ∀ (g₁ h₁ : G₀₁) (p : P) (hgh : G₁.src g₁ = G₁.tgt h₁)
    (hp : G₁.src h₁ = leftMoment p),
    leftAct ⟨(G₁.mul g₁ h₁, p), by rw [G₁.src_mul hgh]; exact hp⟩ =
      leftAct ⟨(g₁, leftAct ⟨(h₁, p), hp⟩), by rw [leftMoment_leftAct]; exact hgh⟩
  /-- Right unit law: `p • G₂.unit (rightMoment p) = p`. -/
  rightAct_unit : ∀ p : P, rightAct ⟨(p, G₂.unit (rightMoment p)), (G₂.tgt_unit _).symm⟩ = p
  /-- Right action associativity: `p • (g₂ * h₂) = (p • g₂) • h₂`. -/
  rightAct_mul : ∀ (p : P) (g₂ h₂ : G₀₂) (hp : rightMoment p = G₂.tgt g₂)
    (hgh : G₂.src g₂ = G₂.tgt h₂),
    rightAct ⟨(p, G₂.mul g₂ h₂), by rw [G₂.tgt_mul hgh]; exact hp⟩ =
      rightAct ⟨(rightAct ⟨(p, g₂), hp⟩, h₂), by rw [rightMoment_rightAct]; exact hgh⟩
  /-- Commutativity of the left and right actions: `g₁ • (p • g₂) = (g₁ • p) • g₂`. -/
  leftAct_rightAct : ∀ (g₁ : G₀₁) (p : P) (g₂ : G₀₂) (hl : G₁.src g₁ = leftMoment p)
    (hr : rightMoment p = G₂.tgt g₂),
    leftAct ⟨(g₁, rightAct ⟨(p, g₂), hr⟩), by rw [leftMoment_rightAct]; exact hl⟩ =
      rightAct ⟨(leftAct ⟨(g₁, p), hl⟩, g₂), by rw [rightMoment_leftAct]; exact hr⟩
  /-- Left shear diffeomorphism `G₁ ×_{s₁, M₁, J_L} P ≃ₘ^∞ P ×_{J_R, M₂, J_R} P` given by
  `(g₁, p) ↦ (g₁ • p, p)`. -/
  leftShear :
    TransverseFiberProduct IG₁ IP IM₁ G₁.contMDiff_src contMDiff_leftMoment
      (isTransversePair_of_isSubmersion_left G₁.isSubmersion_src leftMoment) ≃ₘ^∞⟮
      fiberProductModel EG₁ EP EM₁, fiberProductModel EP EP EM₂⟯
    TransverseFiberProduct IP IP IM₂ contMDiff_rightMoment contMDiff_rightMoment
      (isTransversePair_of_isSubmersion_left isSubmersion_rightMoment rightMoment)
  /-- Action formula for the left shear map: `(leftShear q).pair = (leftAct q, q.pair.2)`. -/
  leftShear_pair : ∀ q, (leftShear q).pair = (leftAct q, q.pair.2)
  /-- Right shear diffeomorphism `P ×_{J_R, M₂, t₂} G₂ ≃ₘ^∞ P ×_{J_L, M₁, J_L} P` given by
  `(p, g₂) ↦ (p, p • g₂)`. -/
  rightShear :
    TransverseFiberProduct IP IG₂ IM₂ contMDiff_rightMoment G₂.contMDiff_tgt
      (isTransversePair_of_isSubmersion_right rightMoment G₂.isSubmersion_tgt) ≃ₘ^∞⟮
      fiberProductModel EP EG₂ EM₂, fiberProductModel EP EP EM₁⟯
    TransverseFiberProduct IP IP IM₁ contMDiff_leftMoment contMDiff_leftMoment
      (isTransversePair_of_isSubmersion_left isSubmersion_leftMoment leftMoment)
  /-- Action formula for the right shear map: `(rightShear q).pair = (q.pair.1, rightAct q)`. -/
  rightShear_pair : ∀ q, (rightShear q).pair = (q.pair.1, rightAct q)

namespace MoritaBibundle

section Principality

variable {G₁ : LieGroupoid IM₁ IG₁ M₁ G₀₁} {G₂ : LieGroupoid IM₂ IG₂ M₂ G₀₂} {EP HP P : Type*}
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P] (B : MoritaBibundle G₁ G₂ IP P)

/-- Freeness of the left `G₁`-action along `rightMoment`-fibers, derived from `leftShear`. -/
theorem leftFree {g₁ : G₀₁} {p : P} (h : G₁.src g₁ = B.leftMoment p)
    (heq : B.leftAct ⟨(g₁, p), h⟩ = p) : g₁ = G₁.unit (B.leftMoment p) := by
  have hsh : B.leftShear ⟨(g₁, p), h⟩ =
      B.leftShear ⟨(G₁.unit (B.leftMoment p), p), G₁.src_unit _⟩ := by
    apply TransverseFiberProduct.ext
    rw [B.leftShear_pair, B.leftShear_pair]
    exact Prod.ext (heq.trans (B.unit_leftAct p).symm) rfl
  exact congrArg (fun q ↦ q.pair.1) (B.leftShear.injective hsh)

/-- Transitivity of the left `G₁`-action along `rightMoment`-fibers, derived from `leftShear`. -/
theorem leftTrans {p q : P} (h : B.rightMoment p = B.rightMoment q) :
    ∃ (g₁ : G₀₁) (hg : G₁.src g₁ = B.leftMoment p), B.leftAct ⟨(g₁, p), hg⟩ = q := by
  let r : TransverseFiberProduct IP IP IM₂ B.contMDiff_rightMoment B.contMDiff_rightMoment
      (isTransversePair_of_isSubmersion_left B.isSubmersion_rightMoment B.rightMoment) :=
    ⟨(q, p), h.symm⟩
  let s := B.leftShear.symm r
  have hsh : (B.leftShear s).pair = r.pair := congrArg TransverseFiberProduct.pair
    (B.leftShear.apply_symm_apply r)
  rw [B.leftShear_pair] at hsh
  have hs2 : s.pair.2 = p := congrArg Prod.snd hsh
  have hs1 : B.leftAct s = q := congrArg Prod.fst hsh
  have hg : G₁.src s.pair.1 = B.leftMoment p := by rw [← hs2]; exact s.eq
  have hmk : (⟨(s.pair.1, p), hg⟩ :
      TransverseFiberProduct IG₁ IP IM₁ G₁.contMDiff_src B.contMDiff_leftMoment
        (isTransversePair_of_isSubmersion_left G₁.isSubmersion_src B.leftMoment)) = s := by
    apply TransverseFiberProduct.ext
    exact Prod.ext rfl hs2.symm
  exact ⟨s.pair.1, hg, by rw [hmk, hs1]⟩

/-- Freeness of the right `G₂`-action along `leftMoment`-fibers, derived from `rightShear`. -/
theorem rightFree {p : P} {g₂ : G₀₂} (h : B.rightMoment p = G₂.tgt g₂)
    (heq : B.rightAct ⟨(p, g₂), h⟩ = p) : g₂ = G₂.unit (B.rightMoment p) := by
  have hsh : B.rightShear ⟨(p, g₂), h⟩ =
      B.rightShear ⟨(p, G₂.unit (B.rightMoment p)), (G₂.tgt_unit _).symm⟩ := by
    apply TransverseFiberProduct.ext
    rw [B.rightShear_pair, B.rightShear_pair]
    exact Prod.ext rfl (heq.trans (B.rightAct_unit p).symm)
  exact congrArg (fun q ↦ q.pair.2) (B.rightShear.injective hsh)

/-- Transitivity of the right `G₂`-action along `leftMoment`-fibers, derived from `rightShear`. -/
theorem rightTrans {p q : P} (h : B.leftMoment p = B.leftMoment q) :
    ∃ (g₂ : G₀₂) (hg : B.rightMoment p = G₂.tgt g₂), B.rightAct ⟨(p, g₂), hg⟩ = q := by
  let r : TransverseFiberProduct IP IP IM₁ B.contMDiff_leftMoment B.contMDiff_leftMoment
      (isTransversePair_of_isSubmersion_left B.isSubmersion_leftMoment B.leftMoment) :=
    ⟨(p, q), h⟩
  let s := B.rightShear.symm r
  have hsh : (B.rightShear s).pair = r.pair := congrArg TransverseFiberProduct.pair
    (B.rightShear.apply_symm_apply r)
  rw [B.rightShear_pair] at hsh
  have hs1 : s.pair.1 = p := congrArg Prod.fst hsh
  have hs2 : B.rightAct s = q := congrArg Prod.snd hsh
  have hg : B.rightMoment p = G₂.tgt s.pair.2 := by rw [← hs1]; exact s.eq
  have hmk : (⟨(p, s.pair.2), hg⟩ :
      TransverseFiberProduct IP IG₂ IM₂ B.contMDiff_rightMoment G₂.contMDiff_tgt
        (isTransversePair_of_isSubmersion_right B.rightMoment G₂.isSubmersion_tgt)) = s := by
    apply TransverseFiberProduct.ext
    exact Prod.ext hs1.symm rfl
  exact ⟨s.pair.2, hg, by rw [hmk, hs2]⟩

end Principality

/-- Reflexivity of Morita equivalence: `G₁` acting on itself on the left and right. -/
def refl (G₁ : LieGroupoid IM₁ IG₁ M₁ G₀₁) : MoritaBibundle G₁ G₁ IG₁ G₀₁ where
  leftMoment := G₁.tgt
  rightMoment := G₁.src
  contMDiff_leftMoment := G₁.contMDiff_tgt
  contMDiff_rightMoment := G₁.contMDiff_src
  isSubmersion_leftMoment := G₁.isSubmersion_tgt
  isSubmersion_rightMoment := G₁.isSubmersion_src
  surjective_leftMoment := G₁.tgt_surjective
  surjective_rightMoment := G₁.src_surjective
  leftAct q := G₁.mul q.pair.1 q.pair.2
  contMDiff_leftAct := G₁.contMDiff_mul_mk TransverseFiberProduct.contMDiff_fst
    TransverseFiberProduct.contMDiff_snd (fun q ↦ q.eq)
  rightAct q := G₁.mul q.pair.1 q.pair.2
  contMDiff_rightAct := G₁.contMDiff_mul_mk TransverseFiberProduct.contMDiff_fst
    TransverseFiberProduct.contMDiff_snd (fun q ↦ q.eq)
  leftMoment_leftAct q := G₁.tgt_mul q.eq
  rightMoment_leftAct q := G₁.src_mul q.eq
  rightMoment_rightAct q := G₁.src_mul q.eq
  leftMoment_rightAct q := G₁.tgt_mul q.eq
  unit_leftAct := G₁.mul_unit_left
  mul_leftAct _ _ _ hgh hp := G₁.mul_assoc hgh hp
  rightAct_unit := G₁.mul_unit_right
  rightAct_mul _ _ _ hp hgh := (G₁.mul_assoc hp hgh).symm
  leftAct_rightAct _ _ _ hl hr := (G₁.mul_assoc hl hr).symm
  leftShear :=
    { toFun := fun q ↦ ⟨(G₁.mul q.pair.1 q.pair.2, q.pair.2), G₁.src_mul q.eq⟩
      invFun := fun r ↦ ⟨(G₁.mul r.pair.1 (G₁.inv r.pair.2), r.pair.2), by
        rw [G₁.src_mul (by rw [G₁.tgt_inv]; exact r.eq), G₁.src_inv]⟩
      left_inv := fun q ↦ TransverseFiberProduct.ext <| Prod.ext (by
        dsimp only
        rw [G₁.mul_assoc q.eq (G₁.tgt_inv q.pair.2).symm]
        exact G₁.mul_eq_left_of_eq_unit ((G₁.mul_inv_right q.pair.2).trans (congrArg G₁.unit
          q.eq.symm))) rfl
      right_inv := fun r ↦ TransverseFiberProduct.ext <| Prod.ext (by
        have hcomp : G₁.src r.pair.1 = G₁.tgt (G₁.inv r.pair.2) := by
          rw [G₁.tgt_inv]; exact r.eq
        dsimp only
        rw [G₁.mul_assoc hcomp (G₁.src_inv r.pair.2)]
        exact G₁.mul_eq_left_of_eq_unit ((G₁.mul_inv_left r.pair.2).trans (congrArg G₁.unit
          r.eq.symm))) rfl
      contMDiff_toFun := TransverseFiberProduct.contMDiff_mk
        (G₁.contMDiff_mul_mk TransverseFiberProduct.contMDiff_fst
          TransverseFiberProduct.contMDiff_snd (fun q ↦ q.eq))
        TransverseFiberProduct.contMDiff_snd (fun q ↦ G₁.src_mul q.eq)
      contMDiff_invFun := TransverseFiberProduct.contMDiff_mk
        (G₁.contMDiff_mul_mk TransverseFiberProduct.contMDiff_fst
          (G₁.contMDiff_inv.comp TransverseFiberProduct.contMDiff_snd)
          (fun r ↦ by dsimp only [Function.comp_apply]; rw [G₁.tgt_inv]; exact r.eq))
        TransverseFiberProduct.contMDiff_snd
        (fun r ↦ by
          dsimp only [Function.comp_apply]
          rw [G₁.src_mul (by rw [G₁.tgt_inv]; exact r.eq), G₁.src_inv]) }
  leftShear_pair _ := rfl
  rightShear :=
    { toFun := fun q ↦ ⟨(q.pair.1, G₁.mul q.pair.1 q.pair.2), (G₁.tgt_mul q.eq).symm⟩
      invFun := fun r ↦ ⟨(r.pair.1, G₁.mul (G₁.inv r.pair.1) r.pair.2), by
        rw [G₁.tgt_mul (by rw [G₁.src_inv]; exact r.eq), G₁.tgt_inv]⟩
      left_inv := fun q ↦ TransverseFiberProduct.ext <| Prod.ext rfl (by
        dsimp only
        rw [← G₁.mul_assoc (G₁.src_inv q.pair.1) q.eq]
        exact G₁.mul_eq_right_of_eq_unit ((G₁.mul_inv_left q.pair.1).trans (congrArg G₁.unit
          q.eq)))
      right_inv := fun r ↦ TransverseFiberProduct.ext <| Prod.ext rfl (by
        have hcomp : G₁.src (G₁.inv r.pair.1) = G₁.tgt r.pair.2 := by
          rw [G₁.src_inv]; exact r.eq
        dsimp only
        rw [← G₁.mul_assoc (G₁.tgt_inv r.pair.1).symm hcomp]
        exact G₁.mul_eq_right_of_eq_unit ((G₁.mul_inv_right r.pair.1).trans (congrArg G₁.unit
          r.eq)))
      contMDiff_toFun := TransverseFiberProduct.contMDiff_mk
        TransverseFiberProduct.contMDiff_fst
        (G₁.contMDiff_mul_mk TransverseFiberProduct.contMDiff_fst
          TransverseFiberProduct.contMDiff_snd (fun q ↦ q.eq))
        (fun q ↦ (G₁.tgt_mul q.eq).symm)
      contMDiff_invFun := TransverseFiberProduct.contMDiff_mk
        TransverseFiberProduct.contMDiff_fst
        (G₁.contMDiff_mul_mk (G₁.contMDiff_inv.comp TransverseFiberProduct.contMDiff_fst)
          TransverseFiberProduct.contMDiff_snd
          (fun r ↦ by dsimp only [Function.comp_apply]; rw [G₁.src_inv]; exact r.eq))
        (fun r ↦ by
          dsimp only [Function.comp_apply]
          rw [G₁.tgt_mul (by rw [G₁.src_inv]; exact r.eq), G₁.tgt_inv]) }
  rightShear_pair _ := rfl

/-- The left moment map of `refl G₁` is `G₁.tgt`. -/
@[simp] theorem refl_leftMoment (G₁ : LieGroupoid IM₁ IG₁ M₁ G₀₁) :
    (refl G₁).leftMoment = G₁.tgt := by
  rfl

/-- The right moment map of `refl G₁` is `G₁.src`. -/
@[simp] theorem refl_rightMoment (G₁ : LieGroupoid IM₁ IG₁ M₁ G₀₁) :
    (refl G₁).rightMoment = G₁.src := by
  rfl

/-- The left action of `refl G₁` is groupoid multiplication. -/
@[simp] theorem refl_leftAct (G₁ : LieGroupoid IM₁ IG₁ M₁ G₀₁)
    (q : TransverseFiberProduct IG₁ IG₁ IM₁ G₁.contMDiff_src (refl G₁).contMDiff_leftMoment
      (isTransversePair_of_isSubmersion_left G₁.isSubmersion_src (refl G₁).leftMoment)) :
    (refl G₁).leftAct q = G₁.mul q.pair.1 q.pair.2 := by
  rfl

/-- The right action of `refl G₁` is groupoid multiplication. -/
@[simp] theorem refl_rightAct (G₁ : LieGroupoid IM₁ IG₁ M₁ G₀₁)
    (q : TransverseFiberProduct IG₁ IG₁ IM₁ (refl G₁).contMDiff_rightMoment G₁.contMDiff_tgt
      (isTransversePair_of_isSubmersion_right (refl G₁).rightMoment G₁.isSubmersion_tgt)) :
    (refl G₁).rightAct q = G₁.mul q.pair.1 q.pair.2 := by
  rfl

section BibundleOps

variable {G₁ : LieGroupoid IM₁ IG₁ M₁ G₀₁} {G₂ : LieGroupoid IM₂ IG₂ M₂ G₀₂} {EP HP P : Type*}
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P] (B : MoritaBibundle G₁ G₂ IP P)

private theorem leftAct_mk_congr {g₁ g₂ : G₀₁} {p₁ p₂ : P}
    (hq₁ : G₁.src g₁ = B.leftMoment p₁) (hq₂ : G₁.src g₂ = B.leftMoment p₂)
    (h₁ : g₁ = g₂) (h₂ : p₁ = p₂) : B.leftAct ⟨(g₁, p₁), hq₁⟩ = B.leftAct ⟨(g₂, p₂), hq₂⟩ := by
  subst h₁; subst h₂; rfl

private theorem rightAct_mk_congr {p₁ p₂ : P} {g₁ g₂ : G₀₂}
    (hq₁ : B.rightMoment p₁ = G₂.tgt g₁) (hq₂ : B.rightMoment p₂ = G₂.tgt g₂)
    (h₁ : p₁ = p₂) (h₂ : g₁ = g₂) : B.rightAct ⟨(p₁, g₁), hq₁⟩ = B.rightAct ⟨(p₂, g₂), hq₂⟩ := by
  subst h₁; subst h₂; rfl

/-- Uniqueness of the right `G₂`-arrow relating two points in the same `leftMoment`-fiber. -/
theorem rightAct_inj {p : P} {g₂ h₂ : G₀₂} (hg : B.rightMoment p = G₂.tgt g₂)
    (hh : B.rightMoment p = G₂.tgt h₂)
    (heq : B.rightAct ⟨(p, g₂), hg⟩ = B.rightAct ⟨(p, h₂), hh⟩) : g₂ = h₂ := by
  have hsrc : G₂.src g₂ = G₂.src h₂ := by
    rw [← B.rightMoment_rightAct ⟨(p, g₂), hg⟩, heq, B.rightMoment_rightAct]
  have hmem : B.rightMoment p = G₂.tgt (G₂.mul g₂ (G₂.inv h₂)) := by
    rw [G₂.tgt_mul (hsrc.trans (G₂.tgt_inv h₂).symm)]
    exact hg
  have h1 : B.rightAct ⟨(p, G₂.mul g₂ (G₂.inv h₂)), hmem⟩ = p := by
    rw [B.rightAct_mul p g₂ (G₂.inv h₂) hg (hsrc.trans (G₂.tgt_inv h₂).symm)]
    refine (B.rightAct_mk_congr _ (by rw [B.rightMoment_rightAct, G₂.tgt_inv]) heq rfl).trans ?_
    rw [← B.rightAct_mul p h₂ (G₂.inv h₂) hh (G₂.tgt_inv h₂).symm]
    exact (B.rightAct_mk_congr _ _ rfl
      ((G₂.mul_inv_right h₂).trans (congrArg G₂.unit hh.symm))).trans (B.rightAct_unit p)
  have hfree := B.rightFree hmem h1
  calc g₂ = G₂.mul g₂ (G₂.mul (G₂.inv h₂) h₂) :=
        (G₂.mul_eq_left_of_eq_unit ((G₂.mul_inv_left h₂).trans (congrArg G₂.unit hsrc.symm))).symm
    _ = G₂.mul (G₂.mul g₂ (G₂.inv h₂)) h₂ :=
        (G₂.mul_assoc (hsrc.trans (G₂.tgt_inv h₂).symm) (G₂.src_inv h₂)).symm
    _ = h₂ := G₂.mul_eq_right_of_eq_unit (hfree.trans (congrArg G₂.unit hh))

/-- Symmetry of Morita equivalence: inverting both groupoid actions swaps `G₁` and `G₂`. -/
def symm : MoritaBibundle G₂ G₁ IP P where
  leftMoment := B.rightMoment
  rightMoment := B.leftMoment
  contMDiff_leftMoment := B.contMDiff_rightMoment
  contMDiff_rightMoment := B.contMDiff_leftMoment
  isSubmersion_leftMoment := B.isSubmersion_rightMoment
  isSubmersion_rightMoment := B.isSubmersion_leftMoment
  surjective_leftMoment := B.surjective_rightMoment
  surjective_rightMoment := B.surjective_leftMoment
  leftAct q := B.rightAct ⟨(q.pair.2, G₂.inv q.pair.1), by rw [G₂.tgt_inv]; exact q.eq.symm⟩
  contMDiff_leftAct := B.contMDiff_rightAct.comp <|
    TransverseFiberProduct.contMDiff_mk TransverseFiberProduct.contMDiff_snd
      (G₂.contMDiff_inv.comp TransverseFiberProduct.contMDiff_fst)
      (fun q ↦ by dsimp only [Function.comp_apply]; rw [G₂.tgt_inv]; exact q.eq.symm)
  rightAct q := B.leftAct ⟨(G₁.inv q.pair.2, q.pair.1), by rw [G₁.src_inv]; exact q.eq.symm⟩
  contMDiff_rightAct := B.contMDiff_leftAct.comp <|
    TransverseFiberProduct.contMDiff_mk
      (G₁.contMDiff_inv.comp TransverseFiberProduct.contMDiff_snd)
      TransverseFiberProduct.contMDiff_fst
      (fun q ↦ by dsimp only [Function.comp_apply]; rw [G₁.src_inv]; exact q.eq.symm)
  leftMoment_leftAct q := by simp [B.rightMoment_rightAct]
  rightMoment_leftAct _ := B.leftMoment_rightAct _
  rightMoment_rightAct q := by simp [B.leftMoment_leftAct]
  leftMoment_rightAct _ := B.rightMoment_leftAct _
  unit_leftAct p := (B.rightAct_mk_congr _ _ rfl (G₂.inv_unit _)).trans (B.rightAct_unit p)
  mul_leftAct g₂ h₂ p hgh hp :=
    (B.rightAct_mk_congr _ _ rfl (G₂.inv_mul hgh)).trans
      (B.rightAct_mul p (G₂.inv h₂) (G₂.inv g₂) (by simp [hp.symm]) (by simp [hgh]))
  rightAct_unit p := (B.leftAct_mk_congr _ _ (G₁.inv_unit _) rfl).trans (B.unit_leftAct p)
  rightAct_mul p g₁ h₁ hp hgh :=
    (B.leftAct_mk_congr _ _ (G₁.inv_mul hgh) rfl).trans
      (B.mul_leftAct (G₁.inv h₁) (G₁.inv g₁) p (by simp [hgh]) (by simp [hp.symm]))
  leftAct_rightAct g₂ p g₁ hl hr :=
    (B.leftAct_rightAct (G₁.inv g₁) p (G₂.inv g₂) (by simp [hr.symm]) (by simp [hl.symm])).symm
  leftShear :=
    let idP : P ≃ₘ^∞⟮IP, IP⟯ P :=
      { toFun := id
        invFun := id
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        contMDiff_toFun := contMDiff_id
        contMDiff_invFun := contMDiff_id }
    let invSwap :
        TransverseFiberProduct IG₂ IP IM₂ G₂.contMDiff_src B.contMDiff_rightMoment
          (isTransversePair_of_isSubmersion_left G₂.isSubmersion_src B.rightMoment) ≃ₘ^∞⟮
          fiberProductModel EG₂ EP EM₂, fiberProductModel EP EG₂ EM₂⟯
        TransverseFiberProduct IP IG₂ IM₂ B.contMDiff_rightMoment G₂.contMDiff_tgt
          (isTransversePair_of_isSubmersion_right B.rightMoment G₂.isSubmersion_tgt) :=
      TransverseFiberProduct.symmDiffeomorph.trans
        (TransverseFiberProduct.mapDiffeomorph idP G₂.invDiffeomorph (fun _ ↦ rfl)
          (fun _ ↦ by rw [G₂.invDiffeomorph_apply, G₂.tgt_inv]))
    (invSwap.trans B.rightShear).trans TransverseFiberProduct.symmDiffeomorph
  leftShear_pair q := by
    dsimp only [Diffeomorph.coe_trans, Function.comp_apply]
    rw [TransverseFiberProduct.symmDiffeomorph_apply]
    dsimp only
    rw [B.rightShear_pair]
    refine Prod.ext (congrArg B.rightAct (TransverseFiberProduct.ext ?_)) ?_
    · rw [TransverseFiberProduct.mapDiffeomorph_apply,
        TransverseFiberProduct.symmDiffeomorph_apply]
      exact Prod.ext rfl (G₂.invDiffeomorph_apply _)
    · rw [TransverseFiberProduct.mapDiffeomorph_apply,
        TransverseFiberProduct.symmDiffeomorph_apply]
      rfl
  rightShear :=
    let idP : P ≃ₘ^∞⟮IP, IP⟯ P :=
      { toFun := id
        invFun := id
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        contMDiff_toFun := contMDiff_id
        contMDiff_invFun := contMDiff_id }
    let invSwap :
        TransverseFiberProduct IP IG₁ IM₁ B.contMDiff_leftMoment G₁.contMDiff_tgt
          (isTransversePair_of_isSubmersion_right B.leftMoment G₁.isSubmersion_tgt) ≃ₘ^∞⟮
          fiberProductModel EP EG₁ EM₁, fiberProductModel EG₁ EP EM₁⟯
        TransverseFiberProduct IG₁ IP IM₁ G₁.contMDiff_src B.contMDiff_leftMoment
          (isTransversePair_of_isSubmersion_left G₁.isSubmersion_src B.leftMoment) :=
      TransverseFiberProduct.symmDiffeomorph.trans
        (TransverseFiberProduct.mapDiffeomorph G₁.invDiffeomorph idP
          (fun _ ↦ by rw [G₁.invDiffeomorph_apply, G₁.src_inv]) (fun _ ↦ rfl))
    (invSwap.trans B.leftShear).trans TransverseFiberProduct.symmDiffeomorph
  rightShear_pair q := by
    dsimp only [Diffeomorph.coe_trans, Function.comp_apply]
    rw [TransverseFiberProduct.symmDiffeomorph_apply]
    dsimp only
    rw [B.leftShear_pair]
    refine Prod.ext ?_ (congrArg B.leftAct (TransverseFiberProduct.ext ?_))
    · rw [TransverseFiberProduct.mapDiffeomorph_apply,
        TransverseFiberProduct.symmDiffeomorph_apply]
      rfl
    · rw [TransverseFiberProduct.mapDiffeomorph_apply,
        TransverseFiberProduct.symmDiffeomorph_apply]
      exact Prod.ext (G₁.invDiffeomorph_apply _) rfl

/-- The left moment map of `B.symm` is `B.rightMoment`. -/
@[simp] theorem symm_leftMoment : B.symm.leftMoment = B.rightMoment := by
  rfl

/-- The right moment map of `B.symm` is `B.leftMoment`. -/
@[simp] theorem symm_rightMoment : B.symm.rightMoment = B.leftMoment := by
  rfl

/-- Evaluation of the left `G₂`-action of `B.symm`. -/
@[simp] theorem symm_leftAct_apply
    (q : TransverseFiberProduct IG₂ IP IM₂ G₂.contMDiff_src B.symm.contMDiff_leftMoment
      (isTransversePair_of_isSubmersion_left G₂.isSubmersion_src B.symm.leftMoment)) :
    B.symm.leftAct q = B.rightAct ⟨(q.pair.2, G₂.inv q.pair.1), by
      rw [G₂.tgt_inv, ← B.symm_leftMoment]; exact q.eq.symm⟩ := by
  rfl

/-- Evaluation of the right `G₁`-action of `B.symm`. -/
@[simp] theorem symm_rightAct_apply
    (q : TransverseFiberProduct IP IG₁ IM₁ B.symm.contMDiff_rightMoment G₁.contMDiff_tgt
      (isTransversePair_of_isSubmersion_right B.symm.rightMoment G₁.isSubmersion_tgt)) :
    B.symm.rightAct q = B.leftAct ⟨(G₁.inv q.pair.2, q.pair.1), by
      rw [G₁.src_inv, ← B.symm_rightMoment]; exact q.eq.symm⟩ := by
  rfl

/-- Uniqueness of the left `G₁`-arrow relating two points in the same `rightMoment`-fiber. -/
theorem leftAct_inj {p : P} {g₁ h₁ : G₀₁} (hg : G₁.src g₁ = B.leftMoment p)
    (hh : G₁.src h₁ = B.leftMoment p)
    (heq : B.leftAct ⟨(g₁, p), hg⟩ = B.leftAct ⟨(h₁, p), hh⟩) : g₁ = h₁ := by
  have hg' : B.symm.rightMoment p = G₁.tgt (G₁.inv g₁) := hg.symm.trans (G₁.tgt_inv g₁).symm
  have hh' : B.symm.rightMoment p = G₁.tgt (G₁.inv h₁) := hh.symm.trans (G₁.tgt_inv h₁).symm
  have hinj := B.symm.rightAct_inj hg' hh' <| by
    rw [B.symm_rightAct_apply, B.symm_rightAct_apply]
    exact (B.leftAct_mk_congr _ hg (G₁.inv_inv g₁) rfl).trans
      (heq.trans (B.leftAct_mk_congr _ hh (G₁.inv_inv h₁) rfl).symm)
  simpa using congrArg G₁.inv hinj

private def orbitMap : G₁.OrbitSpace → G₂.OrbitSpace :=
  Quotient.lift (fun x₁ ↦ Quotient.mk G₂.orbitSetoid
      (B.rightMoment (B.surjective_leftMoment x₁).choose))
    fun x₁ y₁ ⟨g₁, hs, ht⟩ ↦ Quotient.sound <| by
      set p := (B.surjective_leftMoment x₁).choose
      set q := (B.surjective_leftMoment y₁).choose
      have hp : B.leftMoment p = x₁ := (B.surjective_leftMoment x₁).choose_spec
      have hq : B.leftMoment q = y₁ := (B.surjective_leftMoment y₁).choose_spec
      let p' := B.leftAct ⟨(g₁, p), hs.trans hp.symm⟩
      obtain ⟨g₂, hg₂, hact⟩ := B.rightTrans
        (show B.leftMoment p' = B.leftMoment q by rw [B.leftMoment_leftAct, ht, hq])
      exact ⟨G₂.inv g₂, by rw [G₂.src_inv, ← hg₂, B.rightMoment_leftAct],
        by rw [G₂.tgt_inv, ← B.rightMoment_rightAct ⟨(p', g₂), hg₂⟩, hact]⟩

/-- Canonical bijection between orbit spaces `G₁.OrbitSpace ≃ G₂.OrbitSpace` induced by `B`. -/
def orbitEquiv : G₁.OrbitSpace ≃ G₂.OrbitSpace where
  toFun := B.orbitMap
  invFun := B.symm.orbitMap
  left_inv := Quotient.ind fun x₁ ↦ Quotient.sound <| by
    set p := (B.surjective_leftMoment x₁).choose
    have hp : B.leftMoment p = x₁ := (B.surjective_leftMoment x₁).choose_spec
    set q := (B.symm.surjective_leftMoment (B.rightMoment p)).choose
    have hq : B.rightMoment q = B.rightMoment p :=
      (B.symm.surjective_leftMoment (B.rightMoment p)).choose_spec
    obtain ⟨g₁, hg₁, hact⟩ := B.leftTrans hq
    exact ⟨g₁, hg₁, by rw [← B.leftMoment_leftAct ⟨(g₁, q), hg₁⟩, hact, hp]⟩
  right_inv := Quotient.ind fun x₂ ↦ Quotient.sound <| by
    set p := (B.symm.surjective_leftMoment x₂).choose
    have hp : B.rightMoment p = x₂ := (B.symm.surjective_leftMoment x₂).choose_spec
    set q := (B.surjective_leftMoment (B.symm.rightMoment p)).choose
    have hq : B.leftMoment q = B.leftMoment p :=
      (B.surjective_leftMoment (B.symm.rightMoment p)).choose_spec
    obtain ⟨g₂, hg₂, hact⟩ := B.rightTrans hq
    exact ⟨G₂.inv g₂, by rw [G₂.src_inv, ← hg₂],
      by rw [G₂.tgt_inv, ← B.rightMoment_rightAct ⟨(q, g₂), hg₂⟩, hact, hp]⟩

/-- The induced orbit-space bijection sends `[B.leftMoment p]` to `[B.rightMoment p]`. -/
@[simp, grind =] theorem orbitEquiv_mk_leftMoment (p : P) :
    B.orbitEquiv (Quotient.mk G₁.orbitSetoid (B.leftMoment p)) =
      Quotient.mk G₂.orbitSetoid (B.rightMoment p) := by
  apply Quotient.sound
  set q := (B.surjective_leftMoment (B.leftMoment p)).choose
  have hq : B.leftMoment q = B.leftMoment p :=
    (B.surjective_leftMoment (B.leftMoment p)).choose_spec
  obtain ⟨g₂, hg₂, hact⟩ := B.rightTrans hq.symm
  exact ⟨g₂, by rw [← B.rightMoment_rightAct ⟨(p, g₂), hg₂⟩, hact], hg₂.symm⟩

/-- The inverse orbit-space bijection sends `[B.rightMoment p]` to `[B.leftMoment p]`. -/
@[simp, grind =] theorem orbitEquiv_symm_mk_rightMoment (p : P) :
    B.orbitEquiv.symm (Quotient.mk G₂.orbitSetoid (B.rightMoment p)) =
      Quotient.mk G₁.orbitSetoid (B.leftMoment p) :=
  B.orbitEquiv.symm_apply_eq.mpr (B.orbitEquiv_mk_leftMoment p).symm

private def isotropyHom (p : P) (g₁ : G₁.isotropyGroup (B.leftMoment p)) :
    G₂.isotropyGroup (B.rightMoment p) :=
  let hL : B.leftMoment p = B.leftMoment (B.leftAct ⟨(g₁.1, p), g₁.2.1⟩) := by
    rw [B.leftMoment_leftAct, g₁.2.2]
  let g₂ := (B.rightTrans hL).choose
  have hg₂ := (B.rightTrans hL).choose_spec
  ⟨g₂, by rw [← B.rightMoment_rightAct ⟨(p, g₂), hg₂.1⟩, hg₂.2, B.rightMoment_leftAct], hg₂.1.symm⟩

private theorem rightAct_isotropyHom (p : P) (g₁ : G₁.isotropyGroup (B.leftMoment p)) :
    B.rightAct ⟨(p, (B.isotropyHom p g₁).1), (B.isotropyHom p g₁).2.2.symm⟩ =
      B.leftAct ⟨(g₁.1, p), g₁.2.1⟩ :=
  (B.rightTrans (by rw [B.leftMoment_leftAct, g₁.2.2])).choose_spec.2

private def isotropyInv (p : P) (g₂ : G₂.isotropyGroup (B.rightMoment p)) :
    G₁.isotropyGroup (B.leftMoment p) :=
  let g₁' := B.symm.isotropyHom p ⟨G₂.inv g₂.1, by simp [g₂.2.2], by simp [g₂.2.1]⟩
  ⟨G₁.inv g₁'.1, (G₁.src_inv g₁'.1).trans g₁'.2.2, (G₁.tgt_inv g₁'.1).trans g₁'.2.1⟩

private theorem leftAct_isotropyInv (p : P) (g₂ : G₂.isotropyGroup (B.rightMoment p)) :
    B.leftAct ⟨((B.isotropyInv p g₂).1, p), (B.isotropyInv p g₂).2.1⟩ =
      B.rightAct ⟨(p, g₂.1), g₂.2.2.symm⟩ := by
  let g₂' : G₂.isotropyGroup (B.symm.leftMoment p) :=
    ⟨G₂.inv g₂.1, by simp [g₂.2.2], by simp [g₂.2.1]⟩
  have hsym := B.symm.rightAct_isotropyHom p g₂'
  rw [B.symm_rightAct_apply, B.symm_leftAct_apply] at hsym
  exact hsym.trans (B.rightAct_mk_congr _ _ rfl (G₂.inv_inv g₂.1))

/-- Canonical group isomorphism
`G₁.isotropyGroup (B.leftMoment p) ≃* G₂.isotropyGroup (B.rightMoment p)` induced by `B`. -/
def isotropyMulEquiv (p : P) :
    G₁.isotropyGroup (B.leftMoment p) ≃* G₂.isotropyGroup (B.rightMoment p) where
  toFun := B.isotropyHom p
  invFun := B.isotropyInv p
  left_inv g₁ := Subtype.ext <|
    B.leftAct_inj _ g₁.2.1
      ((B.leftAct_isotropyInv p (B.isotropyHom p g₁)).trans (B.rightAct_isotropyHom p g₁))
  right_inv g₂ := Subtype.ext <|
    B.rightAct_inj (B.isotropyHom p (B.isotropyInv p g₂)).2.2.symm g₂.2.2.symm
      ((B.rightAct_isotropyHom p (B.isotropyInv p g₂)).trans (B.leftAct_isotropyInv p g₂))
  map_mul' g₁ h₁ := Subtype.ext <| by
    rw [G₂.isotropyGroup_mul_coe]
    have hcomp : G₂.src (B.isotropyHom p g₁).1 = G₂.tgt (B.isotropyHom p h₁).1 :=
      (B.isotropyHom p g₁).2.1.trans (B.isotropyHom p h₁).2.2.symm
    apply B.rightAct_inj (B.isotropyHom p (g₁ * h₁)).2.2.symm
      (by rw [G₂.tgt_mul hcomp]; exact (B.isotropyHom p g₁).2.2.symm)
    rw [B.rightAct_isotropyHom p (g₁ * h₁)]
    refine (B.leftAct_mk_congr _ (by rw [G₁.src_mul (g₁.2.1.trans h₁.2.2.symm)]; exact h₁.2.1)
      (G₁.isotropyGroup_mul_coe g₁ h₁) rfl).trans ?_
    rw [B.mul_leftAct g₁.1 h₁.1 p (g₁.2.1.trans h₁.2.2.symm) h₁.2.1]
    refine (B.leftAct_mk_congr _ (by rw [B.leftMoment_rightAct]; exact g₁.2.1)
      rfl (B.rightAct_isotropyHom p h₁).symm).trans ?_
    rw [B.leftAct_rightAct g₁.1 p (B.isotropyHom p h₁).1 g₁.2.1 (B.isotropyHom p h₁).2.2.symm]
    refine (B.rightAct_mk_congr _
      (by rw [B.rightMoment_rightAct]; exact hcomp)
      (B.rightAct_isotropyHom p g₁).symm rfl).trans ?_
    exact (B.rightAct_mul p (B.isotropyHom p g₁).1 (B.isotropyHom p h₁).1
      (B.isotropyHom p g₁).2.2.symm hcomp).symm

/-- Defining equivariance identity `p • isotropyMulEquiv p g₁ = g₁ • p`. -/
@[simp] theorem rightAct_isotropyMulEquiv (p : P) (g₁ : G₁.isotropyGroup (B.leftMoment p)) :
    B.rightAct ⟨(p, (B.isotropyMulEquiv p g₁).1), (B.isotropyMulEquiv p g₁).2.2.symm⟩ =
      B.leftAct ⟨(g₁.1, p), g₁.2.1⟩ := by
  exact B.rightAct_isotropyHom p g₁

/-- Inverse equivariance identity `(isotropyMulEquiv p).symm g₂ • p = p • g₂`. -/
@[simp] theorem leftAct_isotropyMulEquiv_symm (p : P) (g₂ : G₂.isotropyGroup (B.rightMoment p)) :
    B.leftAct ⟨(((B.isotropyMulEquiv p).symm g₂).1, p), ((B.isotropyMulEquiv p).symm g₂).2.1⟩ =
      B.rightAct ⟨(p, g₂.1), g₂.2.2.symm⟩ := by
  exact B.leftAct_isotropyInv p g₂

/-- Characterization of `B.isotropyMulEquiv p g₁ = g₂` by equivariant action `p • g₂ = g₁ • p`. -/
theorem isotropyMulEquiv_eq_iff (p : P) (g₁ : G₁.isotropyGroup (B.leftMoment p))
    (g₂ : G₂.isotropyGroup (B.rightMoment p)) :
    B.isotropyMulEquiv p g₁ = g₂ ↔
      B.rightAct ⟨(p, g₂.1), g₂.2.2.symm⟩ = B.leftAct ⟨(g₁.1, p), g₁.2.1⟩ :=
  ⟨fun h ↦ h ▸ B.rightAct_isotropyMulEquiv p g₁,
    fun h ↦ Subtype.ext (B.rightAct_inj _ g₂.2.2.symm ((B.rightAct_isotropyMulEquiv p g₁).trans
      h.symm))⟩

/-- Smoothness of the vertex isotropy isomorphism `B.isotropyMulEquiv p`. -/
theorem contMDiff_isotropyMulEquiv (p : P) :
    ContMDiff (isotropyModel G₁ (B.leftMoment p))
      (isotropyModel G₂ (B.rightMoment p)) ∞ (B.isotropyMulEquiv p) := by
  have hι₁ := isotropy_isSmoothEmbedding G₁ (B.leftMoment p)
  have hι₂ := isotropy_isSmoothEmbedding G₂ (B.rightMoment p)
  rw [hι₂.contMDiff_iff_comp]
  let φ₁ : G₁.isotropyGroup (B.leftMoment p) →
      TransverseFiberProduct IG₁ IP IM₁ G₁.contMDiff_src B.contMDiff_leftMoment
        (isTransversePair_of_isSubmersion_left G₁.isSubmersion_src B.leftMoment) :=
    fun g₁ ↦ ⟨(g₁.1, p), g₁.2.1⟩
  have hφ₁ : ContMDiff (isotropyModel G₁ (B.leftMoment p))
      (fiberProductModel EG₁ EP EM₁) ∞ φ₁ :=
    TransverseFiberProduct.contMDiff_mk hι₁.contMDiff contMDiff_const (fun g₁ ↦ g₁.2.1)
  let φ₂ : G₁.isotropyGroup (B.leftMoment p) →
      TransverseFiberProduct IP IP IM₁ B.contMDiff_leftMoment B.contMDiff_leftMoment
        (isTransversePair_of_isSubmersion_left B.isSubmersion_leftMoment B.leftMoment) :=
    fun g₁ ↦ ⟨(p, B.leftAct (φ₁ g₁)), by rw [B.leftMoment_leftAct]; exact g₁.2.2.symm⟩
  have hφ₂ : ContMDiff (isotropyModel G₁ (B.leftMoment p))
      (fiberProductModel EP EP EM₁) ∞ φ₂ :=
    TransverseFiberProduct.contMDiff_mk contMDiff_const (B.contMDiff_leftAct.comp hφ₁)
      (fun g₁ ↦ by
        dsimp only [Function.comp_apply, φ₁]; rw [B.leftMoment_leftAct]; exact g₁.2.2.symm)
  have hsh : ContMDiff (isotropyModel G₁ (B.leftMoment p)) IG₂ ∞
      (fun g₁ ↦ (B.rightShear.symm (φ₂ g₁)).pair.2) :=
    TransverseFiberProduct.contMDiff_snd.comp (B.rightShear.symm.contMDiff.comp hφ₂)
  have heq : (fun g₁ : G₁.isotropyGroup (B.leftMoment p) ↦ (B.isotropyMulEquiv p g₁).1) =
      fun g₁ ↦ (B.rightShear.symm (φ₂ g₁)).pair.2 := by
    ext g₁
    let s := B.rightShear.symm (φ₂ g₁)
    have hspair : (B.rightShear s).pair = (φ₂ g₁).pair :=
      congrArg TransverseFiberProduct.pair (B.rightShear.apply_symm_apply (φ₂ g₁))
    rw [B.rightShear_pair] at hspair
    have hs1 : s.pair.1 = p := congrArg Prod.fst hspair
    have hs2 : B.rightAct s = B.leftAct (φ₁ g₁) := congrArg Prod.snd hspair
    have htgt : B.rightMoment p = G₂.tgt s.pair.2 := by rw [← hs1]; exact s.eq
    have hsrc : G₂.src s.pair.2 = B.rightMoment p := by
      rw [← B.rightMoment_rightAct s, hs2, B.rightMoment_leftAct]
    let g₂ : G₂.isotropyGroup (B.rightMoment p) := ⟨s.pair.2, hsrc, htgt.symm⟩
    have hact : B.rightAct ⟨(p, g₂.1), g₂.2.2.symm⟩ = B.leftAct ⟨(g₁.1, p), g₁.2.1⟩ := by
      have hmk : (⟨(p, g₂.1), g₂.2.2.symm⟩ :
          TransverseFiberProduct IP IG₂ IM₂ B.contMDiff_rightMoment G₂.contMDiff_tgt
            (isTransversePair_of_isSubmersion_right B.rightMoment G₂.isSubmersion_tgt)) = s :=
        TransverseFiberProduct.ext (Prod.ext hs1.symm rfl)
      rw [hmk, hs2]
    exact congrArg Subtype.val ((B.isotropyMulEquiv_eq_iff p g₁ g₂).mpr hact)
  simpa only [Function.comp_def, heq] using hsh

/-- Smoothness of the inverse vertex isotropy isomorphism `(B.isotropyMulEquiv p).symm`. -/
theorem contMDiff_isotropyMulEquiv_symm (p : P) :
    ContMDiff (isotropyModel G₂ (B.rightMoment p))
      (isotropyModel G₁ (B.leftMoment p)) ∞ (B.isotropyMulEquiv p).symm := by
  have hι₁ := isotropy_isSmoothEmbedding G₁ (B.leftMoment p)
  have hι₂ := isotropy_isSmoothEmbedding G₂ (B.rightMoment p)
  rw [hι₁.contMDiff_iff_comp]
  let ψ₁ : G₂.isotropyGroup (B.rightMoment p) →
      TransverseFiberProduct IP IG₂ IM₂ B.contMDiff_rightMoment G₂.contMDiff_tgt
        (isTransversePair_of_isSubmersion_right B.rightMoment G₂.isSubmersion_tgt) :=
    fun g₂ ↦ ⟨(p, g₂.1), g₂.2.2.symm⟩
  have hψ₁ : ContMDiff (isotropyModel G₂ (B.rightMoment p))
      (fiberProductModel EP EG₂ EM₂) ∞ ψ₁ :=
    TransverseFiberProduct.contMDiff_mk contMDiff_const hι₂.contMDiff (fun g₂ ↦ g₂.2.2.symm)
  let ψ₂ : G₂.isotropyGroup (B.rightMoment p) →
      TransverseFiberProduct IP IP IM₂ B.contMDiff_rightMoment B.contMDiff_rightMoment
        (isTransversePair_of_isSubmersion_left B.isSubmersion_rightMoment B.rightMoment) :=
    fun g₂ ↦ ⟨(B.rightAct (ψ₁ g₂), p), by rw [B.rightMoment_rightAct]; exact g₂.2.1⟩
  have hψ₂ : ContMDiff (isotropyModel G₂ (B.rightMoment p))
      (fiberProductModel EP EP EM₂) ∞ ψ₂ :=
    TransverseFiberProduct.contMDiff_mk (B.contMDiff_rightAct.comp hψ₁) contMDiff_const
      (fun g₂ ↦ by dsimp only [Function.comp_apply, ψ₁]; rw [B.rightMoment_rightAct]; exact g₂.2.1)
  have hsh : ContMDiff (isotropyModel G₂ (B.rightMoment p)) IG₁ ∞
      (fun g₂ ↦ (B.leftShear.symm (ψ₂ g₂)).pair.1) :=
    TransverseFiberProduct.contMDiff_fst.comp (B.leftShear.symm.contMDiff.comp hψ₂)
  have heq : (fun g₂ : G₂.isotropyGroup (B.rightMoment p) ↦
      ((B.isotropyMulEquiv p).symm g₂).1) = fun g₂ ↦ (B.leftShear.symm (ψ₂ g₂)).pair.1 := by
    ext g₂
    let s := B.leftShear.symm (ψ₂ g₂)
    have hspair : (B.leftShear s).pair = (ψ₂ g₂).pair :=
      congrArg TransverseFiberProduct.pair (B.leftShear.apply_symm_apply (ψ₂ g₂))
    rw [B.leftShear_pair] at hspair
    have hs2 : s.pair.2 = p := congrArg Prod.snd hspair
    have hs1 : B.leftAct s = B.rightAct (ψ₁ g₂) := congrArg Prod.fst hspair
    have hsrc : G₁.src s.pair.1 = B.leftMoment p := by rw [← hs2]; exact s.eq
    have htgt : G₁.tgt s.pair.1 = B.leftMoment p := by
      rw [← B.leftMoment_leftAct s, hs1, B.leftMoment_rightAct]
    let g₁ : G₁.isotropyGroup (B.leftMoment p) := ⟨s.pair.1, hsrc, htgt⟩
    have hact : B.rightAct ⟨(p, g₂.1), g₂.2.2.symm⟩ = B.leftAct ⟨(g₁.1, p), g₁.2.1⟩ := by
      have hmk : (⟨(g₁.1, p), g₁.2.1⟩ :
          TransverseFiberProduct IG₁ IP IM₁ G₁.contMDiff_src B.contMDiff_leftMoment
            (isTransversePair_of_isSubmersion_left G₁.isSubmersion_src B.leftMoment)) = s :=
        TransverseFiberProduct.ext (Prod.ext rfl hs2.symm)
      rw [hmk, hs1]
    have hiso : (B.isotropyMulEquiv p).symm g₂ = g₁ :=
      (B.isotropyMulEquiv p).symm_apply_eq.mpr ((B.isotropyMulEquiv_eq_iff p g₁ g₂).mpr hact).symm
    exact congrArg Subtype.val hiso
  simpa only [Function.comp_def, heq] using hsh

/-- Canonical `C^∞` diffeomorphism of vertex isotropy Lie groups
`G₁.isotropyGroup (B.leftMoment p) ≃ₘ^∞ G₂.isotropyGroup (B.rightMoment p)` induced by `B`. -/
def isotropyDiffeomorph (p : P) :
    G₁.isotropyGroup (B.leftMoment p) ≃ₘ^∞⟮isotropyModel G₁ (B.leftMoment p),
      isotropyModel G₂ (B.rightMoment p)⟯ G₂.isotropyGroup (B.rightMoment p) where
  toEquiv := (B.isotropyMulEquiv p).toEquiv
  contMDiff_toFun := B.contMDiff_isotropyMulEquiv p
  contMDiff_invFun := B.contMDiff_isotropyMulEquiv_symm p

/-- Forward evaluation of `B.isotropyDiffeomorph p` agrees with `B.isotropyMulEquiv p`. -/
@[simp] theorem isotropyDiffeomorph_apply (p : P)
    (g₁ : G₁.isotropyGroup (B.leftMoment p)) :
    B.isotropyDiffeomorph p g₁ = B.isotropyMulEquiv p g₁ := by
  rfl

/-- Inverse evaluation of `B.isotropyDiffeomorph p` agrees with `(B.isotropyMulEquiv p).symm`. -/
@[simp] theorem isotropyDiffeomorph_symm_apply (p : P)
    (g₂ : G₂.isotropyGroup (B.rightMoment p)) :
    (B.isotropyDiffeomorph p).symm g₂ = (B.isotropyMulEquiv p).symm g₂ := by
  rfl

end BibundleOps
end MoritaBibundle

/-- Concrete Morita bibundle `P = M` between the pair Lie groupoid `M × M ⇉ M` of a nonempty
manifold `M` and the discrete point Lie groupoid `Unit ⇉ Unit`. -/
def pairMoritaUnit {EM HM : Type u₁} {M : Type w₁}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [TopologicalSpace HM]
    (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [Nonempty M] :
    MoritaBibundle (pair IM M) (discrete 𝓘(ℝ, Unit) Unit) IM M where
  leftMoment := id
  rightMoment _ := ()
  contMDiff_leftMoment := contMDiff_id
  contMDiff_rightMoment := contMDiff_const
  isSubmersion_leftMoment := Manifold.IsSubmersion.id
  isSubmersion_rightMoment := Manifold.isSubmersion_const_unit
  surjective_leftMoment := surjective_id
  surjective_rightMoment := fun _ ↦ ⟨Classical.arbitrary M, rfl⟩
  leftAct q := q.pair.1.2
  contMDiff_leftAct := contMDiff_snd.comp TransverseFiberProduct.contMDiff_fst
  rightAct q := q.pair.1
  contMDiff_rightAct := TransverseFiberProduct.contMDiff_fst
  leftMoment_leftAct _ := rfl
  rightMoment_leftAct _ := rfl
  rightMoment_rightAct _ := rfl
  leftMoment_rightAct _ := rfl
  unit_leftAct _ := rfl
  mul_leftAct _ _ _ _ _ := rfl
  rightAct_unit _ := rfl
  rightAct_mul _ _ _ _ _ := rfl
  leftAct_rightAct _ _ _ _ _ := rfl
  leftShear :=
    { toFun := fun q ↦ ⟨(q.pair.1.2, q.pair.2), rfl⟩
      invFun := fun r ↦ ⟨((r.pair.2, r.pair.1), r.pair.2), rfl⟩
      left_inv := fun q ↦ TransverseFiberProduct.ext <| Prod.ext (Prod.ext q.eq.symm rfl) rfl
      right_inv := fun _ ↦ rfl
      contMDiff_toFun := TransverseFiberProduct.contMDiff_mk
        (contMDiff_snd.comp TransverseFiberProduct.contMDiff_fst)
        TransverseFiberProduct.contMDiff_snd (fun _ ↦ rfl)
      contMDiff_invFun := TransverseFiberProduct.contMDiff_mk
        (TransverseFiberProduct.contMDiff_snd.prodMk TransverseFiberProduct.contMDiff_fst)
        TransverseFiberProduct.contMDiff_snd (fun _ ↦ rfl) }
  leftShear_pair _ := rfl
  rightShear :=
    { toFun := fun q ↦ ⟨(q.pair.1, q.pair.1), rfl⟩
      invFun := fun r ↦ ⟨(r.pair.1, ()), rfl⟩
      left_inv := fun _ ↦ TransverseFiberProduct.ext <| Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun r ↦ TransverseFiberProduct.ext <| Prod.ext rfl r.eq
      contMDiff_toFun := TransverseFiberProduct.contMDiff_mk
        TransverseFiberProduct.contMDiff_fst TransverseFiberProduct.contMDiff_fst (fun _ ↦ rfl)
      contMDiff_invFun := TransverseFiberProduct.contMDiff_mk
        TransverseFiberProduct.contMDiff_fst contMDiff_const (fun _ ↦ rfl) }
  rightShear_pair _ := rfl

/-- The left moment map of `pairMoritaUnit IM` is `id`. -/
@[simp] theorem pairMoritaUnit_leftMoment {EM HM : Type u₁} {M : Type w₁}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [TopologicalSpace HM]
    (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [Nonempty M] :
    (pairMoritaUnit IM (M := M)).leftMoment = id := by
  rfl

/-- The right moment map of `pairMoritaUnit IM` sends every `p : M` to `()`. -/
@[simp] theorem pairMoritaUnit_rightMoment {EM HM : Type u₁} {M : Type w₁}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [TopologicalSpace HM]
    (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [Nonempty M] (p : M) :
    (pairMoritaUnit IM).rightMoment p = () := by
  rfl

/-- The left action of `pairMoritaUnit IM` sends `((x, y), x)` to `y`. -/
@[simp] theorem pairMoritaUnit_leftAct {EM HM : Type u₁} {M : Type w₁}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [TopologicalSpace HM]
    (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [Nonempty M]
    (q : TransverseFiberProduct (IM.prod IM) IM IM
      (pair IM M).contMDiff_src (pairMoritaUnit IM (M := M)).contMDiff_leftMoment
      (isTransversePair_of_isSubmersion_left (pair IM M).isSubmersion_src
        (pairMoritaUnit IM (M := M)).leftMoment)) :
    (pairMoritaUnit IM).leftAct q = q.pair.1.2 := by
  rfl

/-- The right action of `pairMoritaUnit IM` fixes the point `p : M`. -/
@[simp] theorem pairMoritaUnit_rightAct {EM HM : Type u₁} {M : Type w₁}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [TopologicalSpace HM]
    (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [Nonempty M]
    (q : TransverseFiberProduct IM 𝓘(ℝ, Unit) 𝓘(ℝ, Unit)
      (pairMoritaUnit IM (M := M)).contMDiff_rightMoment (discrete 𝓘(ℝ, Unit) Unit).contMDiff_tgt
      (isTransversePair_of_isSubmersion_right (pairMoritaUnit IM (M := M)).rightMoment
        (discrete 𝓘(ℝ, Unit) Unit).isSubmersion_tgt)) :
    (pairMoritaUnit IM).rightAct q = q.pair.1 := by
  rfl

example : (pairMoritaUnit 𝓘(ℝ, ℝ)).orbitEquiv
    (Quotient.mk (pair 𝓘(ℝ, ℝ) ℝ).orbitSetoid (0 : ℝ)) =
    Quotient.mk (discrete 𝓘(ℝ, Unit) Unit).orbitSetoid () := by
  exact (pairMoritaUnit 𝓘(ℝ, ℝ)).orbitEquiv_mk_leftMoment 0

example : Nonempty
    ((pair 𝓘(ℝ, ℝ) ℝ).isotropyGroup ((pairMoritaUnit 𝓘(ℝ, ℝ)).leftMoment (0 : ℝ)) ≃*
      (discrete 𝓘(ℝ, Unit) Unit).isotropyGroup
        ((pairMoritaUnit 𝓘(ℝ, ℝ)).rightMoment (0 : ℝ))) :=
  ⟨(pairMoritaUnit 𝓘(ℝ, ℝ)).isotropyMulEquiv 0⟩

example : Nonempty
    ((pair 𝓘(ℝ, ℝ) ℝ).isotropyGroup ((pairMoritaUnit 𝓘(ℝ, ℝ)).leftMoment (0 : ℝ)) ≃ₘ^∞⟮
      isotropyModel (pair 𝓘(ℝ, ℝ) ℝ) ((pairMoritaUnit 𝓘(ℝ, ℝ)).leftMoment (0 : ℝ)),
      isotropyModel (discrete 𝓘(ℝ, Unit) Unit)
        ((pairMoritaUnit 𝓘(ℝ, ℝ)).rightMoment (0 : ℝ))⟯
      (discrete 𝓘(ℝ, Unit) Unit).isotropyGroup
        ((pairMoritaUnit 𝓘(ℝ, ℝ)).rightMoment (0 : ℝ))) :=
  ⟨(pairMoritaUnit 𝓘(ℝ, ℝ)).isotropyDiffeomorph 0⟩

end Morita

end PaperLib.LieGroupoid

end
