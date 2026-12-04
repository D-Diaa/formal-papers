/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import TauCeti.LinearAlgebra.GeneralLinearGroup.Prod
public import TauCeti.LinearAlgebra.GeneralLinearGroup.TensorProduct
public import TauCeti.LinearAlgebra.GeneralLinearGroup.Unipotent

import TauCeti.LinearAlgebra.GeneralLinearGroup.Intertwining

/-!
# Contragredient Duality, Scalar Extension and Restriction, and Monoidal Functoriality

This module establishes the variance, scalar-extension and scalar-restriction functoriality, and
monoidal product and tensor-product homomorphisms of the coordinate-free general linear group
`LinearMap.GeneralLinearGroup R M` of an $R$-module $M$, without imposing finite generation on the
ambient modules:

1. **Contragredient and dual opposite representations**: over any commutative semiring $R$ and
   $R$-module $M$, we construct the contravariant dual opposite homomorphism
   `PaperLib.LinearMap.GeneralLinearGroup.dualOppositeHom` sending $g \mapsto \mathrm{op}(g^*)$ and
   the covariant contragredient homomorphism
   `PaperLib.LinearMap.GeneralLinearGroup.contragredient` sending $g \mapsto (g^{-1})^*$, prove
   canonical evaluation pairing invariance (`contragredient_apply_apply`) and bidual evaluation
   intertwining (`contragredient_contragredient_comp_eval`), upgrade both maps to group isomorphisms
   `contragredientEquiv` and `dualOppositeEquiv` when $M$ is reflexive (`[Module.IsReflexive R M]`)
   with conjugation formula `congrLinearEquiv_evalEquiv`, and verify compatibility with
   `SpecialLinearGroup.dualMap` over finitely generated free modules
   (`contragredient_toGeneralLinearGroup`).
2. **Scalar extension and restriction of scalars**: over any commutative semiring $R$, (not
   necessarily commutative) $R$-algebra $A$, and $R$-module $M$, we construct
   `PaperLib.LinearMap.GeneralLinearGroup.glBaseChangeHom R A M` via `Module.End.baseChangeHom`,
   establish scalar-tower coherence along $R \to A \to B$
   (`congrLinearEquiv_cancelBaseChange_glBaseChangeHom`), prove purity injectivity when
   $x \mapsto 1 \otimes_R x$ is injective (`glBaseChangeHom_injective_of_mk_injective`) and deduce
   injectivity on free modules along injective algebra maps (`glBaseChangeHom_injective_of_free`),
   and show preservation of unipotence over rings (`IsUnipotent.glBaseChangeHom`). Conversely, for
   semirings $R$ and $S$ acting compatibly on $N$, we construct
   `PaperLib.LinearMap.GeneralLinearGroup.restrictScalarsHom R`, prove injectivity, tower
   composition (`restrictScalarsHom_comp`), and unipotence invariance
   (`isUnipotent_restrictScalarsHom_iff`).
3. **Direct-product and external tensor-product functoriality**: building on
   `LinearMap.GeneralLinearGroup.prodMap` and `LinearMap.GeneralLinearGroup.tensorProduct`, we
   package the binary product homomorphism `PaperLib.LinearMap.GeneralLinearGroup.prodMapHom`, the
   arbitrary indexed direct-product homomorphism `PaperLib.LinearMap.GeneralLinearGroup.piMapHom`
   (with choice-free signature injectivity `piMapHom_injective`), a concrete non-surjectivity
   witness `swapProdGL` on $\mathbb{Q} \times \mathbb{Q}$ (`swapProdGL_notMem_range_prodMapHom`,
   `not_surjective_prodMapHom_rat`), and the external tensor-product homomorphism
   `PaperLib.LinearMap.GeneralLinearGroup.tensorProductHom` together with braided symmetry
   conjugation (`congrLinearEquiv_comm_tensorProductHom`) and unipotence witnesses over $\mathbb{Z}$
   and $\mathbb{Q}$.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.LinearMap.GeneralLinearGroup.dualOppositeHom`,
  `PaperLib.LinearMap.GeneralLinearGroup.contragredient`: dual opposite and contragredient group
  homomorphisms into $\mathrm{GL}_R(M^*)^{\mathrm{op}}$ and $\mathrm{GL}_R(M^*)$.
* `PaperLib.LinearMap.GeneralLinearGroup.contragredientEquiv`,
  `PaperLib.LinearMap.GeneralLinearGroup.dualOppositeEquiv`: reflexive contragredient and dual
  opposite group isomorphisms.
* `PaperLib.LinearMap.GeneralLinearGroup.glBaseChangeHom`,
  `PaperLib.LinearMap.GeneralLinearGroup.restrictScalarsHom`: scalar extension and restriction of
  scalars group homomorphisms on $\mathrm{GL}$.
* `PaperLib.LinearMap.GeneralLinearGroup.prodMapHom`,
  `PaperLib.LinearMap.GeneralLinearGroup.piMapHom`,
  `PaperLib.LinearMap.GeneralLinearGroup.tensorProductHom`: binary product, indexed direct product,
  and external tensor-product group homomorphisms.
* `PaperLib.LinearMap.GeneralLinearGroup.swapProdGL`: coordinate-swap automorphism in
  $\mathrm{GL}_{\mathbb{Q}}(\mathbb{Q} \times \mathbb{Q})$.

## Main results

* `PaperLib.LinearMap.GeneralLinearGroup.unop_dualOppositeHom_eq_contragredient_inv`,
  `PaperLib.LinearMap.GeneralLinearGroup.contragredient_apply_apply`,
  `PaperLib.LinearMap.GeneralLinearGroup.contragredient_inv_apply_inv_apply`,
  `PaperLib.LinearMap.GeneralLinearGroup.contragredient_contragredient_comp_eval`,
  `PaperLib.LinearMap.GeneralLinearGroup.contragredient_contragredient_inv_comp_eval`:
  canonical evaluation pairing invariance and bidual evaluation intertwining.
* `PaperLib.LinearMap.GeneralLinearGroup.congrLinearEquiv_evalEquiv`,
  `PaperLib.LinearMap.GeneralLinearGroup.IsUnipotent.contragredient`,
  `PaperLib.LinearMap.GeneralLinearGroup.contragredient_toGeneralLinearGroup`:
  reflexive bidual conjugation, unipotence preservation, and $\mathrm{SL}_R(M)$ transpose
  compatibility.
* `PaperLib.LinearMap.GeneralLinearGroup.congrLinearEquiv_cancelBaseChange_glBaseChangeHom`,
  `PaperLib.LinearMap.GeneralLinearGroup.glBaseChangeHom_injective_of_mk_injective`,
  `PaperLib.LinearMap.GeneralLinearGroup.glBaseChangeHom_injective_of_free`,
  `PaperLib.LinearMap.GeneralLinearGroup.IsUnipotent.glBaseChangeHom`,
  `PaperLib.LinearMap.GeneralLinearGroup.restrictScalarsHom_injective`,
  `PaperLib.LinearMap.GeneralLinearGroup.restrictScalarsHom_comp`,
  `PaperLib.LinearMap.GeneralLinearGroup.isUnipotent_restrictScalarsHom_iff`:
  base-change tower coherence, purity injectivity, faithfulness, and unipotence permanence.
* `PaperLib.LinearMap.GeneralLinearGroup.prodMapHom_injective`,
  `PaperLib.LinearMap.GeneralLinearGroup.piMapHom_injective`,
  `PaperLib.LinearMap.GeneralLinearGroup.swapProdGL_notMem_range_prodMapHom`,
  `PaperLib.LinearMap.GeneralLinearGroup.not_surjective_prodMapHom_rat`,
  `PaperLib.LinearMap.GeneralLinearGroup.congrLinearEquiv_comm_tensorProductHom`,
  `PaperLib.LinearMap.GeneralLinearGroup.not_isUnipotent_swapProdGL`,
  `PaperLib.LinearMap.GeneralLinearGroup.exists_ne_one_isUnipotent_glBaseChangeHom_int_rat`:
  product faithfulness, non-surjectivity and non-unipotence witnesses on
  $\mathbb{Q} \times \mathbb{Q}$, braided tensor symmetry compatibility, and integral-to-rational
  unipotent shear extension.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. II,
  §§2, 5, 7, ISBN 3-540-64243-9, Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Ch. III, Sections
  4–6; Ch. XIII, Sections 1–4; Ch. XVI, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

general linear group, contragredient representation, base change, restriction of scalars, direct
product, tensor product, unipotent
-/

public section

open scoped TensorProduct

open LinearMap (GeneralLinearGroup)
open LinearMap.GeneralLinearGroup
  (ofLinearEquiv congrLinearEquiv IsUnipotent isUnipotent_def prodMap coe_prodMap prodMap_apply
    prodMap_one prodMap_mul tensorProduct tensorProduct_one tensorProduct_mul tensorProduct_tmul
    comp_inv_eq_inv_comp_iff)

namespace PaperLib.LinearMap.GeneralLinearGroup

/-! ### 1. Contragredient and dual opposite representations -/

section Contragredient

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The dual opposite group homomorphism
$\tau_{R, M} : \mathrm{GL}_R(M) \to \mathrm{GL}_R(M^*)^{\mathrm{op}}$ sending an automorphism
$g \in \mathrm{GL}_R(M)$ to the multiplicative opposite of its algebraic transpose
$g^* : \varphi \mapsto \varphi \circ g$. -/
def dualOppositeHom : GeneralLinearGroup R M →* (GeneralLinearGroup R (Module.Dual R M))ᵐᵒᵖ where
  toFun g := MulOpposite.op (ofLinearEquiv g.toLinearEquiv.dualMap)
  map_one' := by
    apply MulOpposite.unop_injective
    ext φ x
    simp
  map_mul' g h := by
    apply MulOpposite.unop_injective
    ext φ x
    simp

/-- Explicit formula for `dualOppositeHom` in terms of `MulOpposite.op` and
`LinearEquiv.dualMap`. -/
theorem dualOppositeHom_def (g : GeneralLinearGroup R M) :
    dualOppositeHom g = MulOpposite.op (ofLinearEquiv g.toLinearEquiv.dualMap) := by
  rfl

/-- The endomorphism underlying `(dualOppositeHom g).unop` is the linear transpose
`(g : Module.End R M).dualMap`. -/
@[simp, grind =]
theorem val_unop_dualOppositeHom (g : GeneralLinearGroup R M) :
    ((dualOppositeHom g).unop : Module.End R (Module.Dual R M)) = (g : Module.End R M).dualMap := by
  rfl

/-- Evaluating `(dualOppositeHom g).unop • φ` at `x : M` precomposes `φ` with `g`. -/
@[simp, grind =]
theorem unop_dualOppositeHom_apply_apply (g : GeneralLinearGroup R M) (φ : Module.Dual R M)
    (x : M) :
    ((dualOppositeHom g).unop • φ) x = φ ((g : Module.End R M) x) := by
  rfl

/-- The contragredient group homomorphism
$\check{\rho}_{R, M} : \mathrm{GL}_R(M) \to \mathrm{GL}_R(M^*)$ sending an automorphism
$g \in \mathrm{GL}_R(M)$ to the transpose of its inverse
$(g^{-1})^* : \varphi \mapsto \varphi \circ g^{-1}$. -/
def contragredient : GeneralLinearGroup R M →* GeneralLinearGroup R (Module.Dual R M) where
  toFun g := ofLinearEquiv (g⁻¹).toLinearEquiv.dualMap
  map_one' := by
    ext φ x
    simp
  map_mul' g h := by
    ext φ x
    simp [mul_inv_rev]

/-- Explicit formula for `contragredient` in terms of `ofLinearEquiv` and `LinearEquiv.dualMap`. -/
theorem contragredient_def (g : GeneralLinearGroup R M) :
    contragredient g = ofLinearEquiv (g⁻¹).toLinearEquiv.dualMap := by
  rfl

/-- The endomorphism underlying `contragredient g` is the transpose of `g⁻¹`. -/
@[simp, grind =]
theorem val_contragredient (g : GeneralLinearGroup R M) :
    (contragredient g : Module.End R (Module.Dual R M)) =
      ((g⁻¹ : GeneralLinearGroup R M) : Module.End R M).dualMap := by
  rfl

/-- Evaluating `contragredient g • φ` at `x : M` gives `φ (g⁻¹ x)`. -/
@[simp, grind =]
theorem contragredient_apply (g : GeneralLinearGroup R M) (φ : Module.Dual R M) (x : M) :
    (contragredient g • φ) x = φ (((g⁻¹ : GeneralLinearGroup R M) : Module.End R M) x) := by
  rfl

/-- Evaluating `(contragredient g)⁻¹ • φ` at `x : M` precomposes `φ` with `g`. -/
@[simp, grind =]
theorem contragredient_apply_inv_apply (g : GeneralLinearGroup R M) (φ : Module.Dual R M)
    (x : M) :
    ((contragredient g)⁻¹ • φ) x = φ ((g : Module.End R M) x) := by
  simp [← map_inv]

/-- Relation between `dualOppositeHom` and `contragredient`: unwrapping `dualOppositeHom g`
gives `contragredient g⁻¹`. -/
theorem unop_dualOppositeHom_eq_contragredient_inv (g : GeneralLinearGroup R M) :
    (dualOppositeHom g).unop = contragredient g⁻¹ := by
  ext φ x
  simp [-map_inv]

/-- Canonical evaluation pairing invariance under `contragredient`: for all
$g \in \mathrm{GL}_R(M)$, $\varphi \in M^*$, and $x \in M$,
$(\check{\rho}_{R, M}(g)(\varphi))(g(x)) = \varphi(x)$. -/
@[grind =]
theorem contragredient_apply_apply (g : GeneralLinearGroup R M) (φ : Module.Dual R M) (x : M) :
    (contragredient g : Module.End R (Module.Dual R M)) φ ((g : Module.End R M) x) = φ x := by
  simp [← mul_apply_eq_comp]

/-- Variant of canonical pairing invariance evaluated at `g⁻¹ x`:
$(\check{\rho}_{R, M}(g)^{-1}(\varphi))(g^{-1}(x)) = \varphi(x)$. -/
@[grind =]
theorem contragredient_inv_apply_inv_apply (g : GeneralLinearGroup R M) (φ : Module.Dual R M)
    (x : M) :
    (((contragredient g)⁻¹ : GeneralLinearGroup R (Module.Dual R M)) :
      Module.End R (Module.Dual R M)) φ (((g⁻¹ : GeneralLinearGroup R M) : Module.End R M) x) =
      φ x := by
  simpa only [map_inv, inv_inv] using contragredient_apply_apply g⁻¹ φ x

/-- The canonical bidual evaluation map $\mathrm{ev}_{R, M} : M \to M^{**}$ intertwines every
$g \in \mathrm{GL}_R(M)$ with its iterated contragredient
$\check{\rho}_{R, M^*}(\check{\rho}_{R, M}(g))$:
$\check{\rho}_{R, M^*}(\check{\rho}_{R, M}(g)) \circ \mathrm{ev}_{R, M} =
\mathrm{ev}_{R, M} \circ g$. -/
theorem contragredient_contragredient_comp_eval (g : GeneralLinearGroup R M) :
    (contragredient (contragredient g) :
      Module.End R (Module.Dual R (Module.Dual R M))) ∘ₗ Module.Dual.eval R M =
      Module.Dual.eval R M ∘ₗ (g : Module.End R M) := by
  ext x φ
  simp [← map_inv]

/-- Equivalent inverse-intertwining form of `contragredient_contragredient_comp_eval` via
`LinearMap.GeneralLinearGroup.comp_inv_eq_inv_comp_iff`. -/
theorem contragredient_contragredient_inv_comp_eval (g : GeneralLinearGroup R M) :
    (((contragredient (contragredient g))⁻¹ :
      GeneralLinearGroup R (Module.Dual R (Module.Dual R M))) :
      Module.End R (Module.Dual R (Module.Dual R M))) ∘ₗ Module.Dual.eval R M =
      Module.Dual.eval R M ∘ₗ ((g⁻¹ : GeneralLinearGroup R M) : Module.End R M) :=
  (comp_inv_eq_inv_comp_iff.mpr (contragredient_contragredient_comp_eval g).symm).symm

end Contragredient

section ContragredientReflexive

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Module.IsReflexive R M]

/-- When $M$ is a reflexive $R$-module, conjugation by the bidual evaluation isomorphism
$\mathrm{ev}_{R, M} : M \xrightarrow{\sim} M^{**}$ equals the double contragredient:
$\mathrm{ev}_{R, M} \circ g \circ \mathrm{ev}_{R, M}^{-1} =
\check{\rho}_{R, M^*}(\check{\rho}_{R, M}(g))$. -/
theorem congrLinearEquiv_evalEquiv (g : GeneralLinearGroup R M) :
    congrLinearEquiv (Module.evalEquiv R M) g = contragredient (contragredient g) := by
  ext x φ
  have h := LinearMap.congr_fun (contragredient_contragredient_comp_eval g)
    ((Module.evalEquiv R M).symm x)
  simpa using congr($h φ).symm

variable (R M) in
/-- For a reflexive $R$-module $M$ over a commutative semiring $R$, the contragredient
representation upgrades to a group isomorphism
$\check{\rho}_{R, M} : \mathrm{GL}_R(M) \xrightarrow{\sim} \mathrm{GL}_R(M^*)$ whose inverse
transports $\check{\rho}_{R, M^*}(h)$ back along $\mathrm{ev}_{R, M}$. -/
noncomputable def contragredientEquiv :
    GeneralLinearGroup R M ≃* GeneralLinearGroup R (Module.Dual R M) where
  toFun := contragredient
  invFun h := (congrLinearEquiv (Module.evalEquiv R M)).symm (contragredient h)
  left_inv g := by
    dsimp only
    rw [← congrLinearEquiv_evalEquiv, MulEquiv.symm_apply_apply]
  right_inv h := by
    dsimp only
    apply (congrLinearEquiv (Module.evalEquiv R (Module.Dual R M))).injective
    rw [congrLinearEquiv_evalEquiv, congrLinearEquiv_evalEquiv]
    exact congr_arg contragredient
      (by rw [← congrLinearEquiv_evalEquiv, MulEquiv.apply_symm_apply])
  map_mul' := map_mul contragredient

/-- Evaluating `contragredientEquiv R M` at `g` gives `contragredient g`. -/
@[simp, grind =]
theorem contragredientEquiv_apply (g : GeneralLinearGroup R M) :
    contragredientEquiv R M g = contragredient g := by
  rfl

/-- Explicit inverse evaluation of `contragredientEquiv R M` via conjugation by
`Module.evalEquiv R M`. -/
@[simp, grind =]
theorem contragredientEquiv_symm_apply (h : GeneralLinearGroup R (Module.Dual R M)) :
    (contragredientEquiv R M).symm h =
      (congrLinearEquiv (Module.evalEquiv R M)).symm (contragredient h) := by
  rfl

/-- `contragredientEquiv R M` coerces as a monoid homomorphism to `contragredient`. -/
@[simp]
theorem coe_contragredientEquiv_toMonoidHom :
    (contragredientEquiv R M : GeneralLinearGroup R M →* GeneralLinearGroup R (Module.Dual R M)) =
      contragredient := by
  rfl

variable (R M) in
/-- For a reflexive $R$-module $M$ over a commutative semiring $R$, the dual opposite homomorphism
upgrades to a group isomorphism
$\tau_{R, M} : \mathrm{GL}_R(M) \xrightarrow{\sim} \mathrm{GL}_R(M^*)^{\mathrm{op}}$. -/
noncomputable def dualOppositeEquiv :
    GeneralLinearGroup R M ≃* (GeneralLinearGroup R (Module.Dual R M))ᵐᵒᵖ where
  toFun := dualOppositeHom
  invFun h := ((contragredientEquiv R M).symm h.unop)⁻¹
  left_inv g := by
    dsimp only
    have h1 : dualOppositeHom g = MulOpposite.op (contragredientEquiv R M g⁻¹) := by
      apply MulOpposite.unop_injective
      exact unop_dualOppositeHom_eq_contragredient_inv g
    rw [h1, MulOpposite.unop_op, MulEquiv.symm_apply_apply, inv_inv]
  right_inv h := by
    dsimp only
    apply MulOpposite.unop_injective
    rw [unop_dualOppositeHom_eq_contragredient_inv, inv_inv]
    exact (contragredientEquiv R M).apply_symm_apply h.unop
  map_mul' := map_mul dualOppositeHom

/-- Evaluating `dualOppositeEquiv R M` at `g` gives `dualOppositeHom g`. -/
@[simp, grind =]
theorem dualOppositeEquiv_apply (g : GeneralLinearGroup R M) :
    dualOppositeEquiv R M g = dualOppositeHom g := by
  rfl

/-- Explicit inverse evaluation of `dualOppositeEquiv R M` via `contragredientEquiv`. -/
@[simp, grind =]
theorem dualOppositeEquiv_symm_apply (h : (GeneralLinearGroup R (Module.Dual R M))ᵐᵒᵖ) :
    (dualOppositeEquiv R M).symm h = ((contragredientEquiv R M).symm h.unop)⁻¹ := by
  rfl

/-- `dualOppositeEquiv R M` coerces as a monoid homomorphism to `dualOppositeHom`. -/
@[simp]
theorem coe_dualOppositeEquiv_toMonoidHom :
    (dualOppositeEquiv R M :
      GeneralLinearGroup R M →* (GeneralLinearGroup R (Module.Dual R M))ᵐᵒᵖ) =
      dualOppositeHom := by
  rfl

end ContragredientReflexive

section ContragredientUnipotentAndSL

/-- Over a commutative ring $R$, the contragredient homomorphism preserves unipotence on any
additive-group $R$-module $M$. -/
theorem IsUnipotent.contragredient {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {g : GeneralLinearGroup R M} (hg : IsUnipotent g) :
    IsUnipotent (contragredient g) := by
  have hg_inv : IsUnipotent g⁻¹ := hg.inv
  rw [isUnipotent_def] at hg_inv ⊢
  rcases hg_inv with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hpow : ∀ n : ℕ,
      (((GeneralLinearGroup.contragredient g : Module.End R (Module.Dual R M)) - 1) ^ n :
        Module.End R (Module.Dual R M)) =
        ((((g⁻¹ : GeneralLinearGroup R M) : Module.End R M) - 1) ^ n).dualMap := by
    intro n
    induction n with
    | zero =>
      ext φ x
      simp
    | succ n ih =>
      ext φ x
      rw [pow_succ', pow_succ, mul_apply_eq_comp, ih]
      simp [mul_apply_eq_comp]
  rw [hpow k, hk]
  ext φ x
  simp

/-- When $R$ is a commutative ring and $M$ is finitely generated and free over $R$, the
contragredient carries the image of $\mathrm{SL}_R(M)$ into the image of $\mathrm{SL}_R(M^*)$ via
$\check{\rho}_{R, M}(\iota_{R, M}(s)) = \iota_{R, M^*}((s^{-1})^*)$. -/
theorem contragredient_toGeneralLinearGroup {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Free R M] [Module.Finite R M] (s : SpecialLinearGroup R M) :
    contragredient s.toGeneralLinearGroup =
      (SpecialLinearGroup.dualMap s⁻¹).toGeneralLinearGroup := by
  ext φ x
  simp [← map_inv, SpecialLinearGroup.coe_toGeneralLinearGroup_apply]

end ContragredientUnipotentAndSL

/-! ### 2. Scalar extension (`glBaseChangeHom`) and restriction of scalars (`restrictScalarsHom`) -/

section BaseChange

variable {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddCommMonoid M] [Module R M]

variable (R A M) in
/-- The scalar extension group homomorphism
$\beta_{R, A, M} : \mathrm{GL}_R(M) \to \mathrm{GL}_A(A \otimes_R M)$ along an arbitrary (not
necessarily commutative) $R$-algebra $A$ over a commutative semiring $R$, induced on unit groups by
the $R$-algebra homomorphism `Module.End.baseChangeHom R A M`. -/
def glBaseChangeHom : GeneralLinearGroup R M →* GeneralLinearGroup A (A ⊗[R] M) :=
  Units.map (Module.End.baseChangeHom R A M).toMonoidHom

/-- Explicit formula for `glBaseChangeHom` via `Units.map` and `Module.End.baseChangeHom`. -/
theorem glBaseChangeHom_def (g : GeneralLinearGroup R M) :
    glBaseChangeHom R A M g = Units.map (Module.End.baseChangeHom R A M).toMonoidHom g := by
  rfl

/-- The underlying $A$-linear endomorphism of `glBaseChangeHom R A M g` is
`(g : Module.End R M).baseChange A`. -/
@[simp, grind =]
theorem val_glBaseChangeHom (g : GeneralLinearGroup R M) :
    (glBaseChangeHom R A M g : Module.End A (A ⊗[R] M)) = (g : Module.End R M).baseChange A := by
  rfl

/-- Evaluating `glBaseChangeHom R A M g` as an $A$-linear endomorphism on a pure tensor
$a \otimes_R x$ gives $a \otimes_R g(x)$. -/
@[grind =]
theorem glBaseChangeHom_tmul (g : GeneralLinearGroup R M) (a : A) (x : M) :
    (glBaseChangeHom R A M g : Module.End A (A ⊗[R] M)) (a ⊗ₜ[R] x) =
      a ⊗ₜ[R] (g : Module.End R M) x := by
  rfl

/-- Evaluating the scalar action `glBaseChangeHom R A M g • (a ⊗ₜ[R] x)` on a pure tensor gives
$a \otimes_R g(x)$. -/
@[simp, grind =]
theorem glBaseChangeHom_smul_tmul (g : GeneralLinearGroup R M) (a : A) (x : M) :
    (glBaseChangeHom R A M g • (a ⊗ₜ[R] x) : A ⊗[R] M) = a ⊗ₜ[R] (g : Module.End R M) x := by
  rfl

/-- Evaluating the inverse `(glBaseChangeHom R A M g)⁻¹` via scalar action on a pure tensor
$a \otimes_R x$ gives $a \otimes_R g^{-1}(x)$. -/
@[simp, grind =]
theorem glBaseChangeHom_inv_tmul (g : GeneralLinearGroup R M) (a : A) (x : M) :
    ((glBaseChangeHom R A M g)⁻¹ • (a ⊗ₜ[R] x) : A ⊗[R] M) =
      a ⊗ₜ[R] ((g⁻¹ : GeneralLinearGroup R M) : Module.End R M) x := by
  simp [← map_inv]

/-- Equivalence-level compatibility: converting `glBaseChangeHom R A M g` to a `LinearEquiv` yields
`g.toLinearEquiv.baseChange R A M M`. -/
@[simp]
theorem toLinearEquiv_glBaseChangeHom (g : GeneralLinearGroup R M) :
    (glBaseChangeHom R A M g).toLinearEquiv = g.toLinearEquiv.baseChange R A M M := by
  ext ax
  rfl

/-- **Purity injectivity of scalar extension**: if the canonical $R$-linear map
$j_A : M \to A \otimes_R M$, $x \mapsto 1 \otimes_R x$, is injective, then
`glBaseChangeHom R A M : GeneralLinearGroup R M →* GeneralLinearGroup A (A ⊗[R] M)` is
injective. -/
theorem glBaseChangeHom_injective_of_mk_injective
    (hinj : Function.Injective (TensorProduct.mk R A M (1 : A))) :
    Function.Injective (glBaseChangeHom R A M) := by
  intro g h hgh
  ext x
  apply hinj
  simpa using congr($(Units.val_inj.mpr hgh) (1 ⊗ₜ[R] x))

end BaseChange

section BaseChangeTower

variable {R A B M : Type*} [CommSemiring R] [CommSemiring A] [Semiring B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  [AddCommMonoid M] [Module R M]

/-- **Scalar tower coherence for `glBaseChangeHom`**: for a scalar tower $R \to A \to B$ with $R, A$
commutative semirings and $B$ a (not necessarily commutative) semiring, conjugating iterated base
change `glBaseChangeHom A B (A ⊗[R] M) (glBaseChangeHom R A M g)` by the canonical $B$-linear
cancellation isomorphism `AlgebraTensorModule.cancelBaseChange R A B B M` recovers
`glBaseChangeHom R B M g`. -/
theorem congrLinearEquiv_cancelBaseChange_glBaseChangeHom (g : GeneralLinearGroup R M) :
    congrLinearEquiv (TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B M)
      (glBaseChangeHom A B (A ⊗[R] M) (glBaseChangeHom R A M g)) = glBaseChangeHom R B M g := by
  apply Units.ext
  refine TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext fun b ↦ ?_)
  ext x
  simp

end BaseChangeTower

section BaseChangeFree

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module.Free R M]

/-- **Faithfulness of base change on free modules**: if $M$ is a free $R$-module over a commutative
semiring $R$ and $A$ is a commutative $R$-algebra whose structure map `algebraMap R A` is injective,
then `glBaseChangeHom R A M : GeneralLinearGroup R M →* GeneralLinearGroup A (A ⊗[R] M)` is
injective. -/
theorem glBaseChangeHom_injective_of_free (halg : Function.Injective (algebraMap R A)) :
    Function.Injective (glBaseChangeHom R A M) := by
  refine glBaseChangeHom_injective_of_mk_injective fun x y hxy ↦ ?_
  let b := Module.Free.chooseBasis R M
  apply b.repr.injective
  ext i
  apply halg
  have h := congr_arg (fun z ↦ (b.baseChange A).repr z i) hxy
  simpa [Algebra.algebraMap_eq_smul_one] using h

end BaseChangeFree

section BaseChangeUnipotent

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]

/-- **Unipotence permanence under scalar extension**: over a commutative ring $R$ and any
associative $R$-algebra $A$, `glBaseChangeHom R A M` maps unipotent automorphisms of $M$ to
unipotent automorphisms of $A \otimes_R M$. -/
theorem IsUnipotent.glBaseChangeHom {g : GeneralLinearGroup R M} (hg : IsUnipotent g) :
    IsUnipotent (glBaseChangeHom R A M g) := by
  rw [isUnipotent_def] at hg ⊢
  have heq : (GeneralLinearGroup.glBaseChangeHom R A M g : Module.End A (A ⊗[R] M)) - 1 =
      Module.End.baseChangeHom R A M ((g : Module.End R M) - 1) := by
    rw [map_sub, map_one]
    rfl
  rw [heq]
  exact hg.map (Module.End.baseChangeHom R A M)

end BaseChangeUnipotent

section RestrictScalars

variable {R S N : Type*} [Semiring R] [Semiring S] [AddCommMonoid N] [Module R N] [Module S N]
  [LinearMap.CompatibleSMul N N R S]

variable (R) in
/-- The scalar restriction group homomorphism
$\mathrm{res}^S_R : \mathrm{GL}_S(N) \to \mathrm{GL}_R(N)$ forgetting $S$-linearity to
$R$-linearity whenever $R$ and $S$ act compatibly on $N$. -/
def restrictScalarsHom : GeneralLinearGroup S N →* GeneralLinearGroup R N where
  toFun g := ofLinearEquiv (g.toLinearEquiv.restrictScalars R)
  map_one' := by
    ext x
    simp
  map_mul' g h := by
    ext x
    simp

/-- Explicit formula for `restrictScalarsHom` in terms of `LinearEquiv.restrictScalars`. -/
theorem restrictScalarsHom_def (g : GeneralLinearGroup S N) :
    restrictScalarsHom R g = ofLinearEquiv (g.toLinearEquiv.restrictScalars R) := by
  rfl

/-- The underlying $R$-linear endomorphism of `restrictScalarsHom R g` is
`(g : Module.End S N).restrictScalars R`. -/
@[simp, grind =]
theorem val_restrictScalarsHom (g : GeneralLinearGroup S N) :
    (restrictScalarsHom R g : Module.End R N) = (g : Module.End S N).restrictScalars R := by
  rfl

/-- Scalar action of `restrictScalarsHom R g` on elements of $N$ agrees with that of $g$. -/
@[simp, grind =]
theorem restrictScalarsHom_apply (g : GeneralLinearGroup S N) (x : N) :
    restrictScalarsHom R g • x = g • x := by
  rfl

/-- `restrictScalarsHom R` is injective because it acts identically on underlying maps $N \to N$. -/
theorem restrictScalarsHom_injective :
    Function.Injective
      (restrictScalarsHom R : GeneralLinearGroup S N → GeneralLinearGroup R N) := by
  intro g h hgh
  ext x
  exact congr($(Units.val_inj.mpr hgh) x)

/-- Restricting scalars from $R$ to $R$ is the identity monoid homomorphism on
$\mathrm{GL}_R(N)$. -/
@[simp]
theorem restrictScalarsHom_self :
    restrictScalarsHom R (S := R) (N := N) = MonoidHom.id (GeneralLinearGroup R N) := by
  ext g x
  rfl

/-- Transitivity of `restrictScalarsHom` along a compatible three-semiring action $R, S, T$ on $N$:
$\mathrm{res}^S_R \circ \mathrm{res}^T_S = \mathrm{res}^T_R$. -/
theorem restrictScalarsHom_comp {T : Type*} [Semiring T] [Module T N]
    [LinearMap.CompatibleSMul N N S T] [LinearMap.CompatibleSMul N N R T] :
    (restrictScalarsHom R (S := S) (N := N)).comp (restrictScalarsHom S (S := T) (N := N)) =
      restrictScalarsHom R (S := T) (N := N) := by
  ext g x
  rfl

end RestrictScalars

section RestrictScalarsUnipotent

variable {R S N : Type*} [Ring R] [Ring S] [AddCommGroup N] [Module R N] [Module S N]
  [LinearMap.CompatibleSMul N N R S]

/-- Over associative rings $R$ and $S$ acting compatibly on an additive group $N$,
`restrictScalarsHom R` both preserves and reflects unipotence. -/
@[simp, grind =]
theorem isUnipotent_restrictScalarsHom_iff (g : GeneralLinearGroup S N) :
    IsUnipotent (restrictScalarsHom R g) ↔ IsUnipotent g := by
  rw [isUnipotent_def, isUnipotent_def]
  have hpow : ∀ k : ℕ,
      (((restrictScalarsHom R g : Module.End R N) - 1) ^ k : Module.End R N) =
        (((g : Module.End S N) - 1) ^ k).restrictScalars R := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      rfl
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, LinearMap.restrictScalars_injective R ?_⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  · rw [← hpow k, hk, LinearMap.restrictScalars_zero]
  · rw [hpow k, hk, LinearMap.restrictScalars_zero]

end RestrictScalarsUnipotent

/-! ### 3. Binary product, indexed direct product, and tensor product homomorphisms -/

section ProdMap

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

variable (R M N) in
/-- The binary direct-product group homomorphism
$\Pi_2 : \mathrm{GL}_R(M) \times \mathrm{GL}_R(N) \to \mathrm{GL}_R(M \times N)$ packaging
the componentwise automorphism `LinearMap.GeneralLinearGroup.prodMap`. -/
def prodMapHom :
    GeneralLinearGroup R M × GeneralLinearGroup R N →* GeneralLinearGroup R (M × N) where
  toFun p := prodMap p.1 p.2
  map_one' := prodMap_one
  map_mul' p q := prodMap_mul p.1 q.1 p.2 q.2

/-- Evaluating `prodMapHom R M N` on a pair `p` produces `prodMap p.1 p.2`. -/
@[simp, grind =]
theorem prodMapHom_apply (p : GeneralLinearGroup R M × GeneralLinearGroup R N) :
    prodMapHom R M N p = prodMap p.1 p.2 := by
  rfl

/-- The underlying $R$-linear endomorphism of `prodMapHom R M N p` is `LinearMap.prodMap`. -/
@[grind =]
theorem val_prodMapHom (p : GeneralLinearGroup R M × GeneralLinearGroup R N) :
    (prodMapHom R M N p : Module.End R (M × N)) =
      (p.1 : Module.End R M).prodMap (p.2 : Module.End R N) :=
  coe_prodMap p.1 p.2

/-- **Faithfulness of `prodMapHom`**: for any semiring $R$ and left $R$-modules $M, N$,
`prodMapHom R M N` is injective. -/
theorem prodMapHom_injective : Function.Injective (prodMapHom R M N) := by
  rintro ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ hgh
  have hval := Units.val_inj.mpr hgh
  refine Prod.ext (Units.ext (LinearMap.ext fun x ↦ ?_)) (Units.ext (LinearMap.ext fun y ↦ ?_))
  · have hx := congr_arg Prod.fst (LinearMap.congr_fun hval (x, 0))
    simpa only [prodMapHom_apply, prodMap_apply] using hx
  · have hy := congr_arg Prod.snd (LinearMap.congr_fun hval (0, y))
    simpa only [prodMapHom_apply, prodMap_apply] using hy

end ProdMap

section ProdSwapCounterexample

/-- The coordinate-swap $\mathbb{Q}$-linear automorphism $\tau(x, y) = (y, x)$ in
$\mathrm{GL}_{\mathbb{Q}}(\mathbb{Q} \times \mathbb{Q})$. -/
def swapProdGL : GeneralLinearGroup ℚ (ℚ × ℚ) :=
  ofLinearEquiv (LinearEquiv.prodComm ℚ ℚ ℚ)

/-- Explicit definition of `swapProdGL` via `LinearEquiv.prodComm`. -/
theorem swapProdGL_def : swapProdGL = ofLinearEquiv (LinearEquiv.prodComm ℚ ℚ ℚ) := by
  rfl

/-- Pointwise evaluation of `swapProdGL` swaps coordinates. -/
@[simp, grind =]
theorem swapProdGL_apply (p : ℚ × ℚ) :
    (swapProdGL : Module.End ℚ (ℚ × ℚ)) p = p.swap := by
  rfl

/-- The coordinate-swap automorphism `swapProdGL` does not lie in the image of the diagonal block
product homomorphism `prodMapHom ℚ ℚ ℚ`. -/
theorem swapProdGL_notMem_range_prodMapHom :
    swapProdGL ∉ (prodMapHom ℚ ℚ ℚ).range := by
  rintro ⟨⟨g, h⟩, hgh⟩
  have h10 := congr_arg Prod.snd (LinearMap.congr_fun (Units.val_inj.mpr hgh) (1, 0))
  simp only [prodMapHom_apply, prodMap_apply, swapProdGL_apply, Prod.swap_prod_mk, map_zero,
    zero_ne_one] at h10

/-- `prodMapHom ℚ ℚ ℚ` is not surjective onto
$\mathrm{GL}_{\mathbb{Q}}(\mathbb{Q} \times \mathbb{Q})$. -/
theorem not_surjective_prodMapHom_rat :
    ¬ Function.Surjective (prodMapHom ℚ ℚ ℚ) := by
  intro hsurj
  exact swapProdGL_notMem_range_prodMapHom (hsurj swapProdGL)

end ProdSwapCounterexample

section PiMap

variable {R : Type*} {ι : Type*} {M : ι → Type*} [Semiring R]
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

variable (R M) in
/-- The indexed direct-product group homomorphism
$\Pi_I : (\prod_{i \in \iota} \mathrm{GL}_R(M_i)) \to \mathrm{GL}_R(\prod_{i \in \iota} M_i)$
acting coordinatewise via `LinearEquiv.piCongrRight`. -/
def piMapHom : (∀ i, GeneralLinearGroup R (M i)) →* GeneralLinearGroup R (∀ i, M i) where
  toFun g := ofLinearEquiv (LinearEquiv.piCongrRight fun i ↦ (g i).toLinearEquiv)
  map_one' := by
    ext f i
    simp
  map_mul' g h := by
    ext f i
    simp

/-- Explicit formula for `piMapHom` in terms of `LinearEquiv.piCongrRight`. -/
theorem piMapHom_def (g : ∀ i, GeneralLinearGroup R (M i)) :
    piMapHom R M g = ofLinearEquiv (LinearEquiv.piCongrRight fun i ↦ (g i).toLinearEquiv) := by
  rfl

/-- Coordinatewise evaluation of `piMapHom R M g` at `f : ∀ i, M i` and index `i : ι`. -/
@[simp, grind =]
theorem piMapHom_apply (g : ∀ i, GeneralLinearGroup R (M i)) (f : ∀ i, M i) (i : ι) :
    (piMapHom R M g : Module.End R (∀ i, M i)) f i = (g i : Module.End R (M i)) (f i) := by
  rfl

/-- **Faithfulness of `piMapHom`**: for any semiring $R$ and any family $(M_i)_{i \in \iota}$ of
left $R$-modules (with zero decidable-equality assumption on $\iota$), `piMapHom R M` is
injective. -/
theorem piMapHom_injective : Function.Injective (piMapHom R M) := by
  classical
  intro g h hgh
  have hval := Units.val_inj.mpr hgh
  funext i
  ext x
  have hi := congr_fun (LinearMap.congr_fun hval (Pi.single i x)) i
  simpa using hi

end PiMap

section TensorProduct

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

variable (R M N) in
/-- The external tensor-product group homomorphism
$\Theta_{R, M, N} : \mathrm{GL}_R(M) \times \mathrm{GL}_R(N) \to \mathrm{GL}_R(M \otimes_R N)$
packaging `LinearMap.GeneralLinearGroup.tensorProduct`. -/
def tensorProductHom :
    GeneralLinearGroup R M × GeneralLinearGroup R N →* GeneralLinearGroup R (M ⊗[R] N) where
  toFun p := tensorProduct p.1 p.2
  map_one' := tensorProduct_one
  map_mul' p q := tensorProduct_mul p.1 q.1 p.2 q.2

/-- Evaluating `tensorProductHom R M N` on `p` gives `tensorProduct p.1 p.2`. -/
@[simp, grind =]
theorem tensorProductHom_apply (p : GeneralLinearGroup R M × GeneralLinearGroup R N) :
    tensorProductHom R M N p = tensorProduct p.1 p.2 := by
  rfl

/-- Factorwise action of `tensorProductHom R M N p` on a pure tensor $m \otimes_R n$. -/
@[grind =]
theorem tensorProductHom_tmul (p : GeneralLinearGroup R M × GeneralLinearGroup R N)
    (m : M) (n : N) :
    (tensorProductHom R M N p : Module.End R (M ⊗[R] N)) (m ⊗ₜ[R] n) =
      (p.1 : Module.End R M) m ⊗ₜ[R] (p.2 : Module.End R N) n :=
  tensorProduct_tmul p.1 p.2 m n

/-- **Braided tensor symmetry compatibility**: conjugating `tensorProductHom R M N p` by the
canonical symmetry isomorphism $\sigma_{\otimes} : M \otimes_R N \xrightarrow{\sim} N \otimes_R M$
equals `tensorProductHom R N M p.swap`. -/
theorem congrLinearEquiv_comm_tensorProductHom
    (p : GeneralLinearGroup R M × GeneralLinearGroup R N) :
    congrLinearEquiv (TensorProduct.comm R M N) (tensorProductHom R M N p) =
      tensorProductHom R N M p.swap := by
  apply Units.ext
  apply TensorProduct.ext'
  intro n m
  simp

end TensorProduct

/-! ### 4. Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Non-tautology witness on $\mathbb{Q} \times \mathbb{Q}$: `swapProdGL` is an involution in
$\mathrm{GL}_{\mathbb{Q}}(\mathbb{Q} \times \mathbb{Q})$ that is **not** unipotent in
characteristic $0$. -/
theorem not_isUnipotent_swapProdGL : ¬ IsUnipotent swapProdGL := by
  rw [isUnipotent_def]
  rintro ⟨k, hk⟩
  have hpow : ∀ n : ℕ,
      (((swapProdGL : Module.End ℚ (ℚ × ℚ)) - 1) ^ (n + 1)) (1, 0) =
        ((-2 : ℚ) ^ n • (-1 : ℚ), (-2 : ℚ) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      refine Prod.ext ?_ ?_ <;> simp only [LinearMap.sub_apply, swapProdGL_apply,
        Prod.swap_prod_mk, Module.End.one_eq_id, LinearMap.id_apply, Prod.fst_sub, Prod.snd_sub,
        smul_eq_mul] <;> ring
  cases k with
  | zero =>
    have h0 := congr_arg Prod.fst (LinearMap.congr_fun hk (1, 0))
    norm_num at h0
  | succ k =>
    have hk2 := congr_arg Prod.snd (LinearMap.congr_fun hk (1, 0))
    rw [hpow k] at hk2
    exact pow_ne_zero k (by norm_num : (-2 : ℚ) ≠ 0) hk2

/-- Non-vacuity witness on $\mathbb{Z} \times \mathbb{Z}$: the elementary shear
$(x, y) \mapsto (x + y, y)$ is a non-identity unipotent element of
$\mathrm{GL}_{\mathbb{Z}}(\mathbb{Z} \times \mathbb{Z})$ whose scalar extension to
$\mathbb{Q} \otimes_{\mathbb{Z}} (\mathbb{Z} \times \mathbb{Z})$ remains non-identity and
unipotent. -/
theorem exists_ne_one_isUnipotent_glBaseChangeHom_int_rat :
    ∃ g : GeneralLinearGroup ℤ (ℤ × ℤ),
      g ≠ 1 ∧ IsUnipotent g ∧ glBaseChangeHom ℤ ℚ (ℤ × ℤ) g ≠ 1 ∧
        IsUnipotent (glBaseChangeHom ℤ ℚ (ℤ × ℤ) g) := by
  let shearMap : Module.End ℤ (ℤ × ℤ) :=
    LinearMap.id + (LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ)
  let unShearMap : Module.End ℤ (ℤ × ℤ) :=
    LinearMap.id - (LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ)
  let g : GeneralLinearGroup ℤ (ℤ × ℤ) :=
    { val := shearMap
      inv := unShearMap
      val_inv := LinearMap.ext fun p ↦ by simp [shearMap, unShearMap]
      inv_val := LinearMap.ext fun p ↦ by simp [shearMap, unShearMap] }
  have hg_ne : g ≠ 1 := by
    intro hg1
    have h01 := congr_arg Prod.fst (LinearMap.congr_fun (Units.val_inj.mpr hg1) (0, 1))
    simp [g, shearMap] at h01
  have hg_uni : IsUnipotent g := by
    rw [isUnipotent_def]
    refine ⟨2, LinearMap.ext fun p ↦ ?_⟩
    simp [g, shearMap, sq]
  have hinj : Function.Injective (glBaseChangeHom ℤ ℚ (ℤ × ℤ)) :=
    glBaseChangeHom_injective_of_free (RingHom.injective_int (algebraMap ℤ ℚ))
  refine ⟨g, hg_ne, hg_uni, ?_, IsUnipotent.glBaseChangeHom hg_uni⟩
  intro hbc
  exact hg_ne (hinj (hbc.trans (map_one (glBaseChangeHom ℤ ℚ (ℤ × ℤ))).symm))

end Witnesses

end PaperLib.LinearMap.GeneralLinearGroup
