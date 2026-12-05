module

public import PaperLib.CategoryTheory.Groupoid.PartialGroupoid
public import PaperLib.CategoryTheory.Groupoid.Semigroupoid.Basic

/-!
# Inverse Semigroupoids, Vagner–Preston Uniqueness, and the Natural Partial Order

This module develops two-sorted *inverse semigroupoids* (Tilson semigroupoids in which every arrow
admits a unique Vagner–Preston generalized inverse), establishing the Vagner–Preston–Cordeiro
characterization via regularity and commutativity of composable idempotents, the inversive and
idempotent calculus, automatic preservation of inverses along semigroupoid homomorphisms, the
four-way characterization and monotonicity laws of the canonical natural partial order, the
algebraic bridges to inverse semigroups, categorical groupoids, and Lawson–Renault partial
groupoids, and a concrete multi-object finite separation witness.

## Main declarations

- `PaperLib.CategoryTheory.Semigroupoid.IsInverseOf`,
  `PaperLib.CategoryTheory.Semigroupoid.IsRegular`,
  `PaperLib.CategoryTheory.Semigroupoid.IsInverse`,
  `PaperLib.CategoryTheory.Semigroupoid.isInverse_iff_isRegular_and_idempotents_comm`,
  `PaperLib.CategoryTheory.Semigroupoid.IsInverse.ofInv`: generalized inverses, regularity, inverse
  semigroupoids, and Vagner–Preston–Cordeiro uniqueness via commuting composable idempotents.
- `PaperLib.CategoryTheory.Semigroupoid.inv`, `PaperLib.CategoryTheory.Semigroupoid.invMulSelf`,
  `PaperLib.CategoryTheory.Semigroupoid.mulInvSelf`: unique generalized inverse $s^*$, source
  idempotent $s^* s$, and target idempotent $s s^*$, with `inv_mul`, `mul_isIdempotent`,
  `mul_comm_of_isIdempotent`, `conj_isIdempotent`, `inv_conj_isIdempotent`,
  `isIdentity_iff_unit_laws`, `Hom.map_inv`, and `instIsInverseOp`.
- `PaperLib.CategoryTheory.Semigroupoid.le`, `PaperLib.CategoryTheory.Semigroupoid.le_tfae`,
  `PaperLib.CategoryTheory.Semigroupoid.partialOrder`: canonical natural partial order $s \le t$,
  its four-way idempotent characterization, downward closure of idempotents `isIdempotent_of_le`,
  monotonicity laws, vertex idempotent meet bounds, and conjugation bounds.
- `PaperLib.CategoryTheory.Semigroupoid.instInverseSemigroupEndArrow`,
  `PaperLib.CategoryTheory.Semigroupoid.instIsInverseOfSemigroup`,
  `PaperLib.CategoryTheory.Semigroupoid.toInverseSemigroup`,
  `PaperLib.CategoryTheory.Semigroupoid.instIsInverseOfGroupoid`,
  `PaperLib.CategoryTheory.Semigroupoid.ofPartialGroupoid`,
  `PaperLib.CategoryTheory.Semigroupoid.instIsInverseOfPartialGroupoid`,
  `PaperLib.CategoryTheory.Semigroupoid.semilatticeLoopSemigroupoid`: vertex endomorphism
  inverse semigroups, algebraic and categorical bridges, and a `2`-object, `4`-arrow separation
  witness.

## References

- M. V. Lawson, *Inverse Semigroups: The Theory of Partial Symmetries*, World Scientific,
  River Edge, NJ, 1998, `ISBN 978-981-02-3316-7`.
- A. L. T. Paterson, *Groupoids, Inverse Semigroups, and their Operator Algebras*, Progr. Math.
  **170**, Birkhäuser, Boston, 1999, `doi:10.1007/978-1-4612-1774-9`.
- J. Kastl, "Inverse categories", in *Algebraische Modelle, Kategorien und Gruppoide*,
  Akademie-Verlag, Berlin, 1979, pp. 51–60, `doi:10.1515/9783112708651-006`.
- J. R. B. Cockett and S. Lack, "Restriction categories I: categories of partial maps",
  *Theoret. Comput. Sci.* **270** (2002), no. 1–2, 223–259, `doi:10.1016/s0304-3975(00)00382-0`.
- B. R. Tilson, "Categories as algebra: An essential ingredient in the theory of monoids",
  *J. Pure Appl. Algebra* **48** (1987), no. 1–2, 83–198, `doi:10.1016/0022-4049(87)90108-3`.
-/

public section

open _root_.CategoryTheory

namespace PaperLib.CategoryTheory

universe u v u₁ v₁ u₂ v₂

namespace Semigroupoid

/-! ### 1. Generalized Inverses, Regularity, and Inverse Semigroupoids -/

section GeneralizedInverses

variable {S : Type u} {Obj : Type v}

/-- An arrow `t : S` is a *generalized inverse* (or *inverse*) of `s : S` in `𝒮` if `(s, t)` and
`(t, s)` are both composable and satisfy the Vagner–Preston absorption laws `(st)s = s` and
`(ts)t = t`. -/
@[expose] def IsInverseOf (𝒮 : Semigroupoid S Obj) (s t : S) : Prop :=
  ∃ (hst : 𝒮.Comp s t) (hts : 𝒮.Comp t s),
    𝒮.mul (𝒮.mul s t hst) s ((𝒮.dom_mul hst).trans hts) = s ∧
    𝒮.mul (𝒮.mul t s hts) t ((𝒮.dom_mul hts).trans hst) = t

lemma isInverseOf_def (𝒮 : Semigroupoid S Obj) (s t : S) :
    𝒮.IsInverseOf s t = ∃ (hst : 𝒮.Comp s t) (hts : 𝒮.Comp t s),
      𝒮.mul (𝒮.mul s t hst) s ((𝒮.dom_mul hst).trans hts) = s ∧
      𝒮.mul (𝒮.mul t s hts) t ((𝒮.dom_mul hts).trans hst) = t := rfl

@[grind =] lemma isInverseOf_iff {𝒮 : Semigroupoid S Obj} {s t : S} :
    𝒮.IsInverseOf s t ↔ ∃ (hst : 𝒮.Comp s t) (hts : 𝒮.Comp t s),
      𝒮.mul (𝒮.mul s t hst) s ((𝒮.dom_mul hst).trans hts) = s ∧
      𝒮.mul (𝒮.mul t s hts) t ((𝒮.dom_mul hts).trans hst) = t := Iff.rfl

/-- Symmetry of the generalized inverse relation `IsInverseOf`. -/
lemma IsInverseOf.symm {𝒮 : Semigroupoid S Obj} {s t : S} (h : 𝒮.IsInverseOf s t) :
    𝒮.IsInverseOf t s := ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- If `t` is a generalized inverse of `s`, then `(s, t)` is composable. -/
lemma IsInverseOf.comp_left {𝒮 : Semigroupoid S Obj} {s t : S} (h : 𝒮.IsInverseOf s t) :
    𝒮.Comp s t := h.1

/-- If `t` is a generalized inverse of `s`, then `(t, s)` is composable. -/
lemma IsInverseOf.comp_right {𝒮 : Semigroupoid S Obj} {s t : S} (h : 𝒮.IsInverseOf s t) :
    𝒮.Comp t s := h.2.1

/-- Domain–codomain matching `dom s = cod t` for a generalized inverse pair. -/
lemma IsInverseOf.dom_eq_cod {𝒮 : Semigroupoid S Obj} {s t : S} (h : 𝒮.IsInverseOf s t) :
    𝒮.dom s = 𝒮.cod t := h.1

/-- Codomain–domain matching `cod s = dom t` for a generalized inverse pair. -/
lemma IsInverseOf.cod_eq_dom {𝒮 : Semigroupoid S Obj} {s t : S} (h : 𝒮.IsInverseOf s t) :
    𝒮.cod s = 𝒮.dom t := h.2.1.symm

/-- Left-associated absorption law `(st)s = s` for a generalized inverse `t` of `s`. -/
lemma IsInverseOf.mul_left_self {𝒮 : Semigroupoid S Obj} {s t : S} (h : 𝒮.IsInverseOf s t) :
    𝒮.mul (𝒮.mul s t h.comp_left) s ((𝒮.dom_mul h.comp_left).trans h.comp_right) = s := h.2.2.1

/-- Right-associated absorption law `s(ts) = s` for a generalized inverse `t` of `s`. -/
lemma IsInverseOf.mul_right_self {𝒮 : Semigroupoid S Obj} {s t : S} (h : 𝒮.IsInverseOf s t) :
    𝒮.mul s (𝒮.mul t s h.comp_right) (h.comp_left.trans (𝒮.cod_mul h.comp_right).symm) = s :=
  (𝒮.mul_assoc h.comp_left h.comp_right).symm.trans h.mul_left_self

/-- If `t` is a generalized inverse of `s`, then the target loop `st` is idempotent. -/
theorem IsInverseOf.isIdempotent_mul_left {𝒮 : Semigroupoid S Obj} {s t : S}
    (h : 𝒮.IsInverseOf s t) : 𝒮.IsIdempotent (𝒮.mul s t h.comp_left) :=
  ⟨(𝒮.dom_mul h.comp_left).trans (h.comp_right.trans (𝒮.cod_mul h.comp_left).symm),
    (𝒮.mul_assoc ((𝒮.dom_mul h.comp_left).trans h.comp_right) h.comp_left).symm.trans
      (𝒮.mul_congr h.mul_left_self rfl _ h.comp_left)⟩

/-- If `t` is a generalized inverse of `s`, then the source loop `ts` is idempotent. -/
theorem IsInverseOf.isIdempotent_mul_right {𝒮 : Semigroupoid S Obj} {s t : S}
    (h : 𝒮.IsInverseOf s t) : 𝒮.IsIdempotent (𝒮.mul t s h.comp_right) :=
  h.symm.isIdempotent_mul_left

/-- Every idempotent arrow in a semigroupoid is a generalized inverse of itself. -/
lemma IsIdempotent.isInverseOf_self {𝒮 : Semigroupoid S Obj} {e : S} (he : 𝒮.IsIdempotent e) :
    𝒮.IsInverseOf e e :=
  ⟨he.comp_self, he.comp_self, (𝒮.mul_congr he.mul_self rfl _ he.comp_self).trans he.mul_self,
    (𝒮.mul_congr he.mul_self rfl _ he.comp_self).trans he.mul_self⟩

/-- Composability of idempotent arrows in any semigroupoid is symmetric. -/
lemma comp_symm_of_isIdempotent {𝒮 : Semigroupoid S Obj} {e f : S}
    (he : 𝒮.IsIdempotent e) (hf : 𝒮.IsIdempotent f) (hef : 𝒮.Comp e f) : 𝒮.Comp f e :=
  hf.dom_eq_cod.trans (hef.symm.trans he.dom_eq_cod)

/-- Semigroupoid homomorphisms preserve generalized inverse pairs. -/
theorem Hom.map_isInverseOf {S₁ : Type u₁} {Obj₁ : Type v₁} {S₂ : Type u₂} {Obj₂ : Type v₂}
    {𝒮 : Semigroupoid S₁ Obj₁} {𝒯 : Semigroupoid S₂ Obj₂}
    (φ : Hom 𝒮 𝒯) {s t : S₁} (h : 𝒮.IsInverseOf s t) :
    𝒯.IsInverseOf (φ.toFun s) (φ.toFun t) :=
  ⟨φ.map_comp h.comp_left, φ.map_comp h.comp_right,
    (𝒯.mul_congr (φ.map_mul h.comp_left).symm rfl _ _).trans <|
      (φ.map_mul ((𝒮.dom_mul h.comp_left).trans h.comp_right)).symm.trans
        (congrArg φ.toFun h.mul_left_self),
    (𝒯.mul_congr (φ.map_mul h.comp_right).symm rfl _ _).trans <|
      (φ.map_mul ((𝒮.dom_mul h.comp_right).trans h.comp_left)).symm.trans
        (congrArg φ.toFun h.symm.mul_left_self)⟩

@[simp, grind =] lemma op_isInverseOf_iff (𝒮 : Semigroupoid S Obj) {s t : S} :
    𝒮.op.IsInverseOf s t ↔ 𝒮.IsInverseOf s t :=
  ⟨fun ⟨hst, hts, hs, ht⟩ ↦ ⟨hts.symm, hst.symm, (𝒮.mul_assoc hts.symm hst.symm).trans hs,
      (𝒮.mul_assoc hst.symm hts.symm).trans ht⟩,
   fun ⟨hst, hts, hs, ht⟩ ↦ ⟨hts.symm, hst.symm, (𝒮.mul_assoc hst hts).symm.trans hs,
      (𝒮.mul_assoc hts hst).symm.trans ht⟩⟩

/-- A Tilson semigroupoid `𝒮` is *regular* if every arrow admits at least one generalized
inverse. -/
@[expose] def IsRegular (𝒮 : Semigroupoid S Obj) : Prop := ∀ s : S, ∃ t : S, 𝒮.IsInverseOf s t

lemma isRegular_def (𝒮 : Semigroupoid S Obj) :
    𝒮.IsRegular = ∀ s : S, ∃ t : S, 𝒮.IsInverseOf s t := rfl

/-- A Tilson semigroupoid `𝒮` is an *inverse semigroupoid* if every arrow `s : S` admits a unique
generalized inverse `t : S`. -/
class IsInverse (𝒮 : Semigroupoid S Obj) : Prop where
  /-- Existence and uniqueness of generalized inverses for every arrow. -/
  existsUnique_inv : ∀ s : S, ∃! t : S, 𝒮.IsInverseOf s t

/-- Every inverse semigroupoid is regular. -/
lemma IsInverse.isRegular (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] : 𝒮.IsRegular :=
  fun s ↦ (IsInverse.existsUnique_inv (𝒮 := 𝒮) s).exists

end GeneralizedInverses

/-! ### 2. Inverse Operation, Source and Target Idempotents, and Vagner–Preston–Cordeiro -/

section InverseCalculus

variable {S : Type u} {Obj : Type v}

/-- The unique generalized inverse $s^*$ of an arrow `s : S` in an inverse semigroupoid `𝒮`. -/
@[expose] noncomputable def inv (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s : S) : S :=
  (IsInverse.existsUnique_inv (𝒮 := 𝒮) s).choose

/-- For every arrow `s : S` in an inverse semigroupoid, `𝒮.inv s` is a generalized inverse of
`s`. -/
theorem isInverseOf_inv (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s : S) :
    𝒮.IsInverseOf s (𝒮.inv s) := (IsInverse.existsUnique_inv (𝒮 := 𝒮) s).choose_spec.1

/-- Uniqueness of generalized inverses: if `t` is a generalized inverse of `s`, then
`𝒮.inv s = t`. -/
theorem inv_eq_of_isInverseOf {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {s t : S}
    (h : 𝒮.IsInverseOf s t) : 𝒮.inv s = t :=
  ((IsInverse.existsUnique_inv (𝒮 := 𝒮) s).choose_spec.2 t h).symm

/-- An arrow `t` is a generalized inverse of `s` in `𝒮` if and only if `t = 𝒮.inv s`. -/
theorem isInverseOf_iff_eq_inv {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {s t : S} :
    𝒮.IsInverseOf s t ↔ t = 𝒮.inv s :=
  ⟨fun h ↦ (𝒮.inv_eq_of_isInverseOf h).symm, fun h ↦ h ▸ 𝒮.isInverseOf_inv s⟩

/-- Domain of an inverse arrow: $d(s^*) = c(s)$. -/
@[simp, grind =] theorem dom_inv (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s : S) :
    𝒮.dom (𝒮.inv s) = 𝒮.cod s := (𝒮.isInverseOf_inv s).cod_eq_dom.symm

/-- Codomain of an inverse arrow: $c(s^*) = d(s)$. -/
@[simp, grind =] theorem cod_inv (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s : S) :
    𝒮.cod (𝒮.inv s) = 𝒮.dom s := (𝒮.isInverseOf_inv s).dom_eq_cod.symm

/-- Every arrow `s` is composable on the right with its inverse `𝒮.inv s`. -/
lemma comp_self_inv (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s : S) : 𝒮.Comp s (𝒮.inv s) :=
  (𝒮.isInverseOf_inv s).comp_left

/-- Every inverse `𝒮.inv s` is composable on the right with `s`. -/
lemma comp_inv_self (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s : S) : 𝒮.Comp (𝒮.inv s) s :=
  (𝒮.isInverseOf_inv s).comp_right

/-- The source idempotent loop $s^* s$ of an arrow `s` in an inverse semigroupoid `𝒮`. -/
@[expose] noncomputable def invMulSelf (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s : S) : S :=
  𝒮.mul (𝒮.inv s) s (𝒮.comp_inv_self s)

lemma invMulSelf_def (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s : S) :
    𝒮.invMulSelf s = 𝒮.mul (𝒮.inv s) s (𝒮.comp_inv_self s) := rfl

@[simp, grind =] lemma dom_invMulSelf (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s : S) :
    𝒮.dom (𝒮.invMulSelf s) = 𝒮.dom s := 𝒮.dom_mul (𝒮.comp_inv_self s)

@[simp, grind =] lemma cod_invMulSelf (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s : S) :
    𝒮.cod (𝒮.invMulSelf s) = 𝒮.dom s := (𝒮.cod_mul (𝒮.comp_inv_self s)).trans (𝒮.cod_inv s)

/-- The source loop $s^* s$ (`invMulSelf`) is idempotent. -/
theorem isIdempotent_invMulSelf (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s : S) :
    𝒮.IsIdempotent (𝒮.invMulSelf s) := (𝒮.isInverseOf_inv s).isIdempotent_mul_right

lemma invMulSelf_mem_idempotents (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s : S) :
    𝒮.invMulSelf s ∈ 𝒮.idempotents := 𝒮.isIdempotent_invMulSelf s

/-- The target idempotent loop $s s^*$ of an arrow `s` in an inverse semigroupoid `𝒮`. -/
@[expose] noncomputable def mulInvSelf (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s : S) : S :=
  𝒮.mul s (𝒮.inv s) (𝒮.comp_self_inv s)

lemma mulInvSelf_def (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s : S) :
    𝒮.mulInvSelf s = 𝒮.mul s (𝒮.inv s) (𝒮.comp_self_inv s) := rfl

@[simp, grind =] lemma dom_mulInvSelf (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s : S) :
    𝒮.dom (𝒮.mulInvSelf s) = 𝒮.cod s := (𝒮.dom_mul (𝒮.comp_self_inv s)).trans (𝒮.dom_inv s)

@[simp, grind =] lemma cod_mulInvSelf (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s : S) :
    𝒮.cod (𝒮.mulInvSelf s) = 𝒮.cod s := 𝒮.cod_mul (𝒮.comp_self_inv s)

/-- The target loop $s s^*$ (`mulInvSelf`) is idempotent. -/
theorem isIdempotent_mulInvSelf (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s : S) :
    𝒮.IsIdempotent (𝒮.mulInvSelf s) := (𝒮.isInverseOf_inv s).isIdempotent_mul_left

lemma mulInvSelf_mem_idempotents (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s : S) :
    𝒮.mulInvSelf s ∈ 𝒮.idempotents := 𝒮.isIdempotent_mulInvSelf s

/-- Generalized inversion is involutive: $(s^*)^* = s$. -/
@[simp, grind =] theorem inv_inv (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s : S) :
    𝒮.inv (𝒮.inv s) = s := 𝒮.inv_eq_of_isInverseOf (𝒮.isInverseOf_inv s).symm

@[simp, grind =] lemma invMulSelf_inv (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s : S) :
    𝒮.invMulSelf (𝒮.inv s) = 𝒮.mulInvSelf s := 𝒮.mul_congr (𝒮.inv_inv s) rfl _ _

@[simp, grind =] lemma mulInvSelf_inv (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s : S) :
    𝒮.mulInvSelf (𝒮.inv s) = 𝒮.invMulSelf s := 𝒮.mul_congr rfl (𝒮.inv_inv s) _ _

@[simp, grind =] lemma mul_mulInvSelf_self (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s : S)
    (h : 𝒮.Comp (𝒮.mulInvSelf s) s) : 𝒮.mul (𝒮.mulInvSelf s) s h = s :=
  (𝒮.isInverseOf_inv s).mul_left_self

@[simp, grind =] lemma mul_self_invMulSelf (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s : S)
    (h : 𝒮.Comp s (𝒮.invMulSelf s)) : 𝒮.mul s (𝒮.invMulSelf s) h = s :=
  (𝒮.isInverseOf_inv s).mul_right_self

@[simp, grind =] lemma mul_invMulSelf_inv (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s : S)
    (h : 𝒮.Comp (𝒮.invMulSelf s) (𝒮.inv s)) : 𝒮.mul (𝒮.invMulSelf s) (𝒮.inv s) h = 𝒮.inv s :=
  (𝒮.isInverseOf_inv s).symm.mul_left_self

@[simp, grind =] lemma mul_inv_mulInvSelf (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s : S)
    (h : 𝒮.Comp (𝒮.inv s) (𝒮.mulInvSelf s)) : 𝒮.mul (𝒮.inv s) (𝒮.mulInvSelf s) h = 𝒮.inv s :=
  (𝒮.isInverseOf_inv s).symm.mul_right_self

/-- Direct Vagner–Preston absorption `(s s*) s = s` on composable witnesses. -/
lemma mul_inv_mul_self (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s : S)
    (h₁ : 𝒮.Comp s (𝒮.inv s))
    (h₂ : 𝒮.Comp (𝒮.mul s (𝒮.inv s) h₁) s) :
    𝒮.mul (𝒮.mul s (𝒮.inv s) h₁) s h₂ = s := (𝒮.isInverseOf_inv s).mul_left_self

/-- Every idempotent arrow in an inverse semigroupoid is self-inverse: $e^* = e$. -/
theorem inv_eq_self_of_isIdempotent {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {e : S}
    (he : 𝒮.IsIdempotent e) : 𝒮.inv e = e := 𝒮.inv_eq_of_isInverseOf he.isInverseOf_self

@[simp] lemma invMulSelf_of_isIdempotent {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {e : S}
    (he : 𝒮.IsIdempotent e) : 𝒮.invMulSelf e = e :=
  (𝒮.mul_congr (𝒮.inv_eq_self_of_isIdempotent he) rfl _ he.comp_self).trans he.mul_self

@[simp] lemma mulInvSelf_of_isIdempotent {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {e : S}
    (he : 𝒮.IsIdempotent e) : 𝒮.mulInvSelf e = e :=
  (𝒮.mul_congr rfl (𝒮.inv_eq_self_of_isIdempotent he) _ he.comp_self).trans he.mul_self

private noncomputable def endArrowInv {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {u : Obj}
    (a : 𝒮.EndArrow u) : 𝒮.EndArrow u :=
  ⟨𝒮.inv a.1, (𝒮.dom_inv a.1).trans a.2.2, (𝒮.cod_inv a.1).trans a.2.1⟩

private lemma endArrow_eq_inv_of_isSemigroupInverse {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse]
    {u : Obj} {a b : 𝒮.EndArrow u} (h : IsSemigroupInverse a b) : b = endArrowInv a :=
  Subtype.ext (𝒮.inv_eq_of_isInverseOf ⟨a.2.1.trans b.2.2.symm, b.2.1.trans a.2.2.symm,
    congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩).symm

private lemma endArrow_isSemigroupInverse_inv {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {u : Obj}
    (a : 𝒮.EndArrow u) : IsSemigroupInverse a (endArrowInv a) :=
  ⟨Subtype.ext (𝒮.isInverseOf_inv a.1).mul_left_self,
   Subtype.ext (𝒮.isInverseOf_inv a.1).symm.mul_left_self⟩

/-- In an inverse semigroupoid, the product of two composable idempotents is idempotent. -/
theorem mul_isIdempotent {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {e f : S}
    (he : 𝒮.IsIdempotent e) (hf : 𝒮.IsIdempotent f) (hef : 𝒮.Comp e f) :
    𝒮.IsIdempotent (𝒮.mul e f hef) := by
  let e' : 𝒮.EndArrow (𝒮.dom e) := ⟨e, rfl, he.dom_eq_cod.symm⟩
  let f' : 𝒮.EndArrow (𝒮.dom e) := ⟨f, hf.dom_eq_cod.trans hef.symm, hef.symm⟩
  have hee' : e' * e' = e' := (endArrow_isIdempotentElem_iff e').mpr he
  have hff' : f' * f' = f' := (endArrow_isIdempotentElem_iff f').mpr hf
  let a := e' * f'
  let x := endArrowInv a
  have hax : IsSemigroupInverse a x := endArrow_isSemigroupInverse_inv a
  have hay1 : a * (f' * x * e') * a = a := by
    calc (e' * f') * (f' * x * e') * (e' * f')
      _ = e' * (f' * f') * x * (e' * e') * f' := by simp only [_root_.mul_assoc]
      _ = (e' * f') * x * (e' * f') := by rw [hff', hee']; simp only [_root_.mul_assoc]
      _ = e' * f' := hax.1
  have hay2 : (f' * x * e') * a * (f' * x * e') = f' * x * e' := by
    calc (f' * x * e') * (e' * f') * (f' * x * e')
      _ = f' * (x * ((e' * e') * (f' * f')) * x) * e' := by simp only [_root_.mul_assoc]
      _ = f' * (x * a * x) * e' := by rw [hee', hff']
      _ = f' * x * e' := by rw [hax.2]
  have hyx : f' * x * e' = x := endArrow_eq_inv_of_isSemigroupInverse ⟨hay1, hay2⟩
  have hxe : x * e' = x := by
    calc x * e' = (f' * x * e') * e' := congrArg (· * e') hyx.symm
      _ = f' * x * (e' * e') := by simp only [_root_.mul_assoc]
      _ = x := by rw [hee', hyx]
  have hxx : IsIdempotentElem x := by
    calc x * x = (x * e') * (f' * x * e') := congrArg₂ (· * ·) hxe.symm hyx.symm
      _ = (x * (e' * f') * x) * e' := by simp only [_root_.mul_assoc]
      _ = x := by rw [hax.2, hxe]
  have hx_idem : 𝒮.IsIdempotent x.1 := (endArrow_isIdempotentElem_iff x).mp hxx
  have ha_eq_x : 𝒮.mul e f hef = x.1 :=
    (𝒮.inv_inv a.1).symm.trans (𝒮.inv_eq_self_of_isIdempotent hx_idem)
  rwa [ha_eq_x]

/-- In an inverse semigroupoid, composable idempotents commute: $ef = fe$. -/
theorem mul_comm_of_isIdempotent {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {e f : S}
    (he : 𝒮.IsIdempotent e) (hf : 𝒮.IsIdempotent f) (hef : 𝒮.Comp e f) :
    𝒮.mul e f hef = 𝒮.mul f e (𝒮.comp_symm_of_isIdempotent he hf hef) := by
  have hfe : 𝒮.Comp f e := 𝒮.comp_symm_of_isIdempotent he hf hef
  let e' : 𝒮.EndArrow (𝒮.dom e) := ⟨e, rfl, he.dom_eq_cod.symm⟩
  let f' : 𝒮.EndArrow (𝒮.dom e) := ⟨f, hf.dom_eq_cod.trans hef.symm, hef.symm⟩
  have hee' : e' * e' = e' := (endArrow_isIdempotentElem_iff e').mpr he
  have hff' : f' * f' = f' := (endArrow_isIdempotentElem_iff f').mpr hf
  have hefef : (e' * f') * (e' * f') = e' * f' :=
    (endArrow_isIdempotentElem_iff (e' * f')).mpr (𝒮.mul_isIdempotent he hf hef)
  have hfefe : (f' * e') * (f' * e') = f' * e' :=
    (endArrow_isIdempotentElem_iff (f' * e')).mpr (𝒮.mul_isIdempotent hf he hfe)
  have hinv : IsSemigroupInverse (e' * f') (f' * e') :=
    ⟨by calc (e' * f') * (f' * e') * (e' * f')
          = e' * (f' * f') * (e' * e') * f' := by simp only [_root_.mul_assoc]
        _ = (e' * f') * (e' * f') := by rw [hff', hee']; simp only [_root_.mul_assoc]
        _ = e' * f' := hefef,
     by calc (f' * e') * (e' * f') * (f' * e')
          = f' * (e' * e') * (f' * f') * e' := by simp only [_root_.mul_assoc]
        _ = (f' * e') * (f' * e') := by rw [hee', hff']; simp only [_root_.mul_assoc]
        _ = f' * e' := hfefe⟩
  exact (𝒮.inv_eq_self_of_isIdempotent (𝒮.mul_isIdempotent he hf hef)).symm.trans
    (congrArg Subtype.val (endArrow_eq_inv_of_isSemigroupInverse hinv)).symm

private lemma eq_mul_of_isInverseOf_comm {𝒮 : Semigroupoid S Obj}
    (hcomm : ∀ ⦃e f : S⦄ (he : 𝒮.IsIdempotent e) (hf : 𝒮.IsIdempotent f) (hef : 𝒮.Comp e f),
      𝒮.mul e f hef = 𝒮.mul f e (𝒮.comp_symm_of_isIdempotent he hf hef))
    {s t t₀ : S} (ht : 𝒮.IsInverseOf s t) (ht₀ : 𝒮.IsInverseOf s t₀) :
    t = 𝒮.mul (𝒮.mul t₀ s ht₀.comp_right) t ((𝒮.dom_mul ht₀.comp_right).trans ht.comp_left) := by
  have hc_l : 𝒮.Comp (𝒮.mul t s ht.comp_right) (𝒮.mul t₀ s ht₀.comp_right) :=
    (𝒮.dom_mul ht.comp_right).trans (ht₀.dom_eq_cod.trans (𝒮.cod_mul ht₀.comp_right).symm)
  have h_st := ht.comp_left; have h_ts := ht.comp_right
  have h_st₀ := ht₀.comp_left; have h_t₀s := ht₀.comp_right
  have ht_mid : 𝒮.mul t (𝒮.mul (𝒮.mul s t₀ h_st₀) s (by grind)) (by grind) =
      𝒮.mul (𝒮.mul t s h_ts) (𝒮.mul t₀ s h_t₀s) hc_l :=
    (𝒮.mul_congr rfl (𝒮.mul_assoc h_st₀ h_t₀s) _ _).trans (𝒮.mul_assoc h_ts _).symm
  calc t = 𝒮.mul (𝒮.mul t s h_ts) t (by grind) := ht.symm.mul_left_self.symm
    _ = 𝒮.mul (𝒮.mul t (𝒮.mul (𝒮.mul s t₀ h_st₀) s _) (by grind)) t (by grind) :=
          𝒮.mul_congr (𝒮.mul_congr rfl ht₀.mul_left_self.symm _ _) rfl _ _
    _ = 𝒮.mul (𝒮.mul (𝒮.mul t s h_ts) (𝒮.mul t₀ s h_t₀s) hc_l) t (by grind) :=
          𝒮.mul_congr ht_mid rfl _ _
    _ = 𝒮.mul (𝒮.mul (𝒮.mul t₀ s h_t₀s) (𝒮.mul t s h_ts) (by grind)) t (by grind) :=
          𝒮.mul_congr (hcomm ht.isIdempotent_mul_right ht₀.isIdempotent_mul_right hc_l) rfl _ _
    _ = 𝒮.mul (𝒮.mul t₀ s h_t₀s) (𝒮.mul (𝒮.mul t s h_ts) t (by grind)) (by grind) :=
          𝒮.mul_assoc _ _
    _ = 𝒮.mul (𝒮.mul t₀ s h_t₀s) t _ := 𝒮.mul_congr rfl ht.symm.mul_left_self _ _

/-- Convenience constructor building `𝒮.IsInverse` from an explicit generalized inversion map
`inv : S → S` together with commutativity of composable idempotents. -/
theorem IsInverse.ofInv {𝒮 : Semigroupoid S Obj} (inv : S → S)
    (hinv : ∀ s : S, 𝒮.IsInverseOf s (inv s))
    (hcomm : ∀ ⦃e f : S⦄ (he : 𝒮.IsIdempotent e) (hf : 𝒮.IsIdempotent f) (hef : 𝒮.Comp e f),
      𝒮.mul e f hef = 𝒮.mul f e (𝒮.comp_symm_of_isIdempotent he hf hef)) :
    𝒮.IsInverse where
  existsUnique_inv s := ⟨inv s, hinv s, fun t ht ↦ by
    have hop_comm : ∀ ⦃e f : S⦄ (he : 𝒮.op.IsIdempotent e) (hf : 𝒮.op.IsIdempotent f)
        (hef : 𝒮.op.Comp e f), 𝒮.op.mul e f hef = 𝒮.op.mul f e
          (𝒮.op.comp_symm_of_isIdempotent he hf hef) := fun _ _ he hf hef ↦
      hcomm ((op_isIdempotent_iff 𝒮).mp hf) ((op_isIdempotent_iff 𝒮).mp he) hef.symm
    have ht_eq := eq_mul_of_isInverseOf_comm hcomm ht (hinv s)
    have ht₀_op := eq_mul_of_isInverseOf_comm hop_comm
      ((op_isInverseOf_iff 𝒮).mpr (hinv s)) ((op_isInverseOf_iff 𝒮).mpr ht)
    exact ht_eq.trans (ht₀_op.trans (𝒮.mul_assoc _ _).symm).symm⟩

/-- **Vagner–Preston–Cordeiro characterization for semigroupoids**: a Tilson semigroupoid `𝒮` is
an inverse semigroupoid if and only if `𝒮` is regular and composable idempotents commute. -/
theorem isInverse_iff_isRegular_and_idempotents_comm (𝒮 : Semigroupoid S Obj) :
    𝒮.IsInverse ↔ 𝒮.IsRegular ∧
      ∀ ⦃e f : S⦄ (he : 𝒮.IsIdempotent e) (hf : 𝒮.IsIdempotent f) (hef : 𝒮.Comp e f),
        𝒮.mul e f hef = 𝒮.mul f e (𝒮.comp_symm_of_isIdempotent he hf hef) :=
  ⟨fun _ ↦ ⟨IsInverse.isRegular 𝒮, fun _ _ he hf hef ↦ 𝒮.mul_comm_of_isIdempotent he hf hef⟩,
   fun ⟨hreg, hcomm⟩ ↦ IsInverse.ofInv (fun s ↦ (hreg s).choose) (fun s ↦ (hreg s).choose_spec)
     hcomm⟩

/-- Inversion reverses composability: if `(s, t)` is composable, then `(t*, s*)` is composable. -/
lemma comp_inv_rev {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {s t : S} (hst : 𝒮.Comp s t) :
    𝒮.Comp (𝒮.inv t) (𝒮.inv s) := (𝒮.dom_inv t).trans (hst.symm.trans (𝒮.cod_inv s).symm)

private lemma mul_inv_rev_absorption {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {s t : S}
    (hst : 𝒮.Comp s t) :
    let hts' := 𝒮.comp_inv_rev hst
    let hc1 : 𝒮.Comp (𝒮.mul s t hst) (𝒮.mul (𝒮.inv t) (𝒮.inv s) hts') := by grind
    let hc2 : 𝒮.Comp (𝒮.mul (𝒮.inv t) (𝒮.inv s) hts') (𝒮.mul s t hst) := by grind
    𝒮.mul (𝒮.mul (𝒮.mul s t hst) (𝒮.mul (𝒮.inv t) (𝒮.inv s) hts') hc1) (𝒮.mul s t hst)
      ((𝒮.dom_mul hc1).trans hc2) = 𝒮.mul s t hst := by
  intro hts' hc1 hc2
  have hcomm : 𝒮.Comp (𝒮.mulInvSelf t) (𝒮.invMulSelf s) := by grind
  have hs1 : 𝒮.mul t (𝒮.mul (𝒮.inv t) (𝒮.inv s) hts') (by grind) =
      𝒮.mul (𝒮.mulInvSelf t) (𝒮.inv s) (by grind) := (𝒮.mul_assoc (𝒮.comp_self_inv t) hts').symm
  have hs2 : 𝒮.mul (𝒮.inv s) (𝒮.mul s t hst) (by grind) =
      𝒮.mul (𝒮.invMulSelf s) t (by grind) := (𝒮.mul_assoc (𝒮.comp_inv_self s) hst).symm
  calc
    𝒮.mul (𝒮.mul (𝒮.mul s t hst) (𝒮.mul (𝒮.inv t) (𝒮.inv s) hts') hc1) (𝒮.mul s t hst) _
      = 𝒮.mul (𝒮.mul s (𝒮.mul t (𝒮.mul (𝒮.inv t) (𝒮.inv s) hts') (by grind)) (by grind))
          (𝒮.mul s t hst) (by grind) := 𝒮.mul_congr (𝒮.mul_assoc hst _) rfl _ _
    _ = 𝒮.mul s (𝒮.mul (𝒮.mul t (𝒮.mul (𝒮.inv t) (𝒮.inv s) hts') (by grind))
          (𝒮.mul s t hst) (by grind)) (by grind) := 𝒮.mul_assoc _ _
    _ = 𝒮.mul s (𝒮.mul (𝒮.mul (𝒮.mulInvSelf t) (𝒮.inv s) (by grind)) (𝒮.mul s t hst) (by grind))
          (by grind) := 𝒮.mul_congr rfl (𝒮.mul_congr hs1 rfl _ _) _ _
    _ = 𝒮.mul s (𝒮.mul (𝒮.mulInvSelf t) (𝒮.mul (𝒮.inv s) (𝒮.mul s t hst) (by grind)) (by grind))
          (by grind) := 𝒮.mul_congr rfl (𝒮.mul_assoc _ _) _ _
    _ = 𝒮.mul s (𝒮.mul (𝒮.mulInvSelf t) (𝒮.mul (𝒮.invMulSelf s) t (by grind)) (by grind))
          (by grind) := 𝒮.mul_congr rfl (𝒮.mul_congr rfl hs2 _ _) _ _
    _ = 𝒮.mul s (𝒮.mul (𝒮.mul (𝒮.mulInvSelf t) (𝒮.invMulSelf s) hcomm) t (by grind))
          (by grind) := 𝒮.mul_congr rfl (𝒮.mul_assoc _ _).symm _ _
    _ = 𝒮.mul s (𝒮.mul (𝒮.mul (𝒮.invMulSelf s) (𝒮.mulInvSelf t) (by grind)) t (by grind))
          (by grind) := 𝒮.mul_congr rfl (𝒮.mul_congr (𝒮.mul_comm_of_isIdempotent
            (𝒮.isIdempotent_mulInvSelf t) (𝒮.isIdempotent_invMulSelf s) hcomm) rfl _ _) _ _
    _ = 𝒮.mul s (𝒮.mul (𝒮.invMulSelf s) (𝒮.mul (𝒮.mulInvSelf t) t (by grind)) (by grind))
          (by grind) := 𝒮.mul_congr rfl (𝒮.mul_assoc _ _) _ _
    _ = 𝒮.mul (𝒮.mul s (𝒮.invMulSelf s) (by grind)) (𝒮.mul (𝒮.mulInvSelf t) t (by grind))
          (by grind) := (𝒮.mul_assoc _ _).symm
    _ = 𝒮.mul s t hst := 𝒮.mul_congr (𝒮.mul_self_invMulSelf s _) (𝒮.mul_mulInvSelf_self t _) _ hst

/-- Anti-multiplicativity of inversion on composable pairs: $(st)^* = t^* s^*$. -/
@[simp, grind =] theorem inv_mul {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {s t : S}
    (hst : 𝒮.Comp s t) :
    𝒮.inv (𝒮.mul s t hst) = 𝒮.mul (𝒮.inv t) (𝒮.inv s) (𝒮.comp_inv_rev hst) := by
  have hts' : 𝒮.Comp (𝒮.inv t) (𝒮.inv s) := 𝒮.comp_inv_rev hst
  refine 𝒮.inv_eq_of_isInverseOf ⟨by grind, by grind, mul_inv_rev_absorption hst, ?_⟩
  have h_inv_rev : 𝒮.mul (𝒮.inv (𝒮.inv s)) (𝒮.inv (𝒮.inv t)) (𝒮.comp_inv_rev hts') =
      𝒮.mul s t hst := 𝒮.mul_congr (𝒮.inv_inv s) (𝒮.inv_inv t) _ hst
  exact (𝒮.mul_congr (𝒮.mul_congr rfl h_inv_rev.symm _ _) rfl _ _).trans
    (mul_inv_rev_absorption hts')

/-- Conjugation closure of idempotents: if `e` is idempotent and `(s, e)` is composable, then
`s e s*` is idempotent. -/
theorem conj_isIdempotent {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {s e : S}
    (he : 𝒮.IsIdempotent e) (hse : 𝒮.Comp s e) :
    𝒮.IsIdempotent
      (𝒮.mul (𝒮.mul s e hse) (𝒮.inv s)
        ((𝒮.dom_mul hse).trans (he.dom_eq_cod.trans (hse.symm.trans (𝒮.cod_inv s).symm)))) := by
  have he_dom := he.dom_eq_cod
  have hinv : 𝒮.inv (𝒮.mul s e hse) = 𝒮.mul e (𝒮.inv s) (by grind) :=
    (𝒮.inv_mul hse).trans (𝒮.mul_congr (𝒮.inv_eq_self_of_isIdempotent he) rfl _ _)
  have heq : 𝒮.mulInvSelf (𝒮.mul s e hse) = 𝒮.mul (𝒮.mul s e hse) (𝒮.inv s) (by grind) := by
    rw [mulInvSelf_def]
    calc 𝒮.mul (𝒮.mul s e hse) (𝒮.inv (𝒮.mul s e hse)) _
      _ = 𝒮.mul (𝒮.mul s e hse) (𝒮.mul e (𝒮.inv s) (by grind)) (by grind) :=
            𝒮.mul_congr rfl hinv _ _
      _ = 𝒮.mul (𝒮.mul (𝒮.mul s e hse) e (by grind)) (𝒮.inv s) (by grind) := (𝒮.mul_assoc _ _).symm
      _ = 𝒮.mul (𝒮.mul s (𝒮.mul e e he.comp_self) (by grind)) (𝒮.inv s) (by grind) :=
            𝒮.mul_congr (𝒮.mul_assoc _ _) rfl _ _
      _ = 𝒮.mul (𝒮.mul s e hse) (𝒮.inv s) (by grind) :=
            𝒮.mul_congr (𝒮.mul_congr rfl he.mul_self _ hse) rfl _ _
  exact heq ▸ 𝒮.isIdempotent_mulInvSelf (𝒮.mul s e hse)

/-- Dual conjugation closure of idempotents: if `e` is idempotent and `(s*, e)` is composable,
then `s* e s` is idempotent. -/
theorem inv_conj_isIdempotent {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {s e : S}
    (he : 𝒮.IsIdempotent e) (hse : 𝒮.Comp (𝒮.inv s) e) :
    𝒮.IsIdempotent
      (𝒮.mul (𝒮.mul (𝒮.inv s) e hse) s
        ((𝒮.dom_mul hse).trans (he.dom_eq_cod.trans (hse.symm.trans (𝒮.dom_inv s))))) := by
  have h := 𝒮.conj_isIdempotent he hse
  rwa [𝒮.mul_congr rfl (𝒮.inv_inv s) _ _] at h

/-- In an inverse semigroupoid, an arrow `e` satisfying the left and right unit absorption laws is
automatically self-composable, and hence an identity arrow (`IsIdentity`). -/
theorem isIdentity_iff_unit_laws {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {e : S} :
    𝒮.IsIdentity e ↔
      (∀ (s : S) (hes : 𝒮.Comp e s), 𝒮.mul e s hes = s) ∧
      (∀ (t : S) (hte : 𝒮.Comp t e), 𝒮.mul t e hte = t) := by
  refine ⟨fun h ↦ ⟨fun _ hes ↦ h.mul_left hes, fun _ hte ↦ h.mul_right hte⟩, fun ⟨hl, hr⟩ ↦ ?_⟩
  have hee' : 𝒮.mul e (𝒮.inv e) (𝒮.comp_self_inv e) = 𝒮.inv e := hl (𝒮.inv e) (𝒮.comp_self_inv e)
  exact isIdentity_iff.mpr
    ⟨(𝒮.cod_inv e).symm.trans ((congrArg 𝒮.cod hee').symm.trans (𝒮.cod_mul _)), hl, hr⟩

/-- Semigroupoid homomorphisms between inverse semigroupoids automatically preserve generalized
inverses: $\varphi(s^*) = \varphi(s)^*$. -/
@[simp, grind =] theorem Hom.map_inv {S₁ : Type u₁} {Obj₁ : Type v₁} {S₂ : Type u₂} {Obj₂ : Type v₂}
    {𝒮 : Semigroupoid S₁ Obj₁} {𝒯 : Semigroupoid S₂ Obj₂} [𝒮.IsInverse] [𝒯.IsInverse]
    (φ : Hom 𝒮 𝒯) (s : S₁) : φ.toFun (𝒮.inv s) = 𝒯.inv (φ.toFun s) :=
  (𝒯.inv_eq_of_isInverseOf (φ.map_isInverseOf (𝒮.isInverseOf_inv s))).symm

@[simp, grind =] lemma Hom.map_invMulSelf {S₁ : Type u₁} {Obj₁ : Type v₁}
    {S₂ : Type u₂} {Obj₂ : Type v₂} {𝒮 : Semigroupoid S₁ Obj₁} {𝒯 : Semigroupoid S₂ Obj₂}
    [𝒮.IsInverse] [𝒯.IsInverse] (φ : Hom 𝒮 𝒯) (s : S₁) :
    φ.toFun (𝒮.invMulSelf s) = 𝒯.invMulSelf (φ.toFun s) :=
  (φ.map_mul _).trans (𝒯.mul_congr (φ.map_inv s) rfl _ _)

@[simp, grind =] lemma Hom.map_mulInvSelf {S₁ : Type u₁} {Obj₁ : Type v₁}
    {S₂ : Type u₂} {Obj₂ : Type v₂} {𝒮 : Semigroupoid S₁ Obj₁} {𝒯 : Semigroupoid S₂ Obj₂}
    [𝒮.IsInverse] [𝒯.IsInverse] (φ : Hom 𝒮 𝒯) (s : S₁) :
    φ.toFun (𝒮.mulInvSelf s) = 𝒯.mulInvSelf (φ.toFun s) :=
  (φ.map_mul _).trans (𝒯.mul_congr rfl (φ.map_inv s) _ _)

/-- The opposite semigroupoid `𝒮.op` of an inverse semigroupoid `𝒮` is an inverse semigroupoid. -/
instance instIsInverseOp (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] : 𝒮.op.IsInverse where
  existsUnique_inv s := by
    obtain ⟨t, ht, huniq⟩ := IsInverse.existsUnique_inv (𝒮 := 𝒮) s
    exact ⟨t, (op_isInverseOf_iff 𝒮).mpr ht, fun y hy ↦ huniq y ((op_isInverseOf_iff 𝒮).mp hy)⟩

/-- Generalized inversion in `𝒮.op` coincides with generalized inversion in `𝒮`. -/
@[simp, grind =] lemma op_inv (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s : S) :
    𝒮.op.inv s = 𝒮.inv s :=
  𝒮.op.inv_eq_of_isInverseOf ((op_isInverseOf_iff 𝒮).mpr (𝒮.isInverseOf_inv s))

@[simp, grind =] lemma op_invMulSelf (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s : S) :
    𝒮.op.invMulSelf s = 𝒮.mulInvSelf s := 𝒮.mul_congr rfl (𝒮.op_inv s) _ _

@[simp, grind =] lemma op_mulInvSelf (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s : S) :
    𝒮.op.mulInvSelf s = 𝒮.invMulSelf s := 𝒮.mul_congr (𝒮.op_inv s) rfl _ _

end InverseCalculus

/-! ### 3. The Canonical Natural Partial Order -/

section NaturalPartialOrder

variable {S : Type u} {Obj : Type v}

/-- The canonical *natural partial order* `s ≤ t` on an inverse semigroupoid `𝒮`, holding when
`dom s = dom t`, `cod s = cod t`, and $s = t(s^* s)$. -/
@[expose] def le (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s t : S) : Prop :=
  ∃ hd : 𝒮.dom s = 𝒮.dom t, 𝒮.cod s = 𝒮.cod t ∧
    s = 𝒮.mul t (𝒮.invMulSelf s) (hd.symm.trans (𝒮.cod_invMulSelf s).symm)

lemma le_def (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s t : S) :
    𝒮.le s t = ∃ hd : 𝒮.dom s = 𝒮.dom t, 𝒮.cod s = 𝒮.cod t ∧
      s = 𝒮.mul t (𝒮.invMulSelf s) (hd.symm.trans (𝒮.cod_invMulSelf s).symm) := rfl

@[grind =] lemma le_iff {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {s t : S} :
    𝒮.le s t ↔ ∃ hd : 𝒮.dom s = 𝒮.dom t, 𝒮.cod s = 𝒮.cod t ∧
      s = 𝒮.mul t (𝒮.invMulSelf s) (hd.symm.trans (𝒮.cod_invMulSelf s).symm) := Iff.rfl

/-- Comparable arrows in the natural partial order have equal domains. -/
lemma le_dom_eq {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {s t : S} (h : 𝒮.le s t) :
    𝒮.dom s = 𝒮.dom t := h.1

/-- Comparable arrows in the natural partial order have equal codomains. -/
lemma le_cod_eq {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {s t : S} (h : 𝒮.le s t) :
    𝒮.cod s = 𝒮.cod t := h.2.1

/-- Right-restriction equation $s = t(s^* s)$ witnessing `𝒮.le s t`. -/
lemma eq_mul_invMulSelf_of_le {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {s t : S} (h : 𝒮.le s t) :
    s = 𝒮.mul t (𝒮.invMulSelf s) ((le_dom_eq h).symm.trans (𝒮.cod_invMulSelf s).symm) := h.2.2

/-- Right-idempotent characterization of the natural partial order: $s \le t$ if and only if
$s = te$ for some idempotent $e \in E(\mathcal{S})$ composable with $t$. -/
theorem le_iff_exists_mul_idempotent {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {s t : S} :
    𝒮.le s t ↔ ∃ e : S, 𝒮.IsIdempotent e ∧ ∃ hte : 𝒮.Comp t e, s = 𝒮.mul t e hte := by
  constructor
  · exact fun ⟨hd, _, hs⟩ ↦
      ⟨𝒮.invMulSelf s, 𝒮.isIdempotent_invMulSelf s, hd.symm.trans (𝒮.cod_invMulSelf s).symm, hs⟩
  · rintro ⟨e, he, hte, rfl⟩
    have he_dom := he.dom_eq_cod
    refine ⟨by grind, 𝒮.cod_mul hte, ?_⟩
    have hc_te' : 𝒮.Comp (𝒮.invMulSelf t) e := by grind
    have hinv_te : 𝒮.inv (𝒮.mul t e hte) = 𝒮.mul e (𝒮.inv t) (by grind) :=
      (𝒮.inv_mul hte).trans (𝒮.mul_congr (𝒮.inv_eq_self_of_isIdempotent he) rfl _ _)
    have hs_in : 𝒮.mul (𝒮.inv t) (𝒮.mul t e hte) (by grind) =
        𝒮.mul (𝒮.invMulSelf t) e hc_te' := (𝒮.mul_assoc (𝒮.comp_inv_self t) hte).symm
    have hss : 𝒮.invMulSelf (𝒮.mul t e hte) =
        𝒮.mul e (𝒮.mul (𝒮.invMulSelf t) e hc_te') (by grind) := by
      rw [invMulSelf_def]
      exact (𝒮.mul_congr hinv_te rfl _ _).trans <|
        (𝒮.mul_assoc _ _).trans (𝒮.mul_congr rfl hs_in _ _)
    calc
      𝒮.mul t e hte
        = 𝒮.mul (𝒮.mul t (𝒮.invMulSelf t) (by grind)) (𝒮.mul e e he.comp_self) (by grind) :=
          (𝒮.mul_congr (𝒮.mul_self_invMulSelf t _) he.mul_self _ hte).symm
      _ = 𝒮.mul t (𝒮.mul (𝒮.invMulSelf t) (𝒮.mul e e he.comp_self) (by grind)) (by grind) :=
          𝒮.mul_assoc _ _
      _ = 𝒮.mul t (𝒮.mul (𝒮.mul (𝒮.invMulSelf t) e hc_te') e (by grind)) (by grind) :=
          𝒮.mul_congr rfl (𝒮.mul_assoc _ _).symm _ _
      _ = 𝒮.mul t (𝒮.mul (𝒮.mul e (𝒮.invMulSelf t) (by grind)) e (by grind)) (by grind) :=
          𝒮.mul_congr rfl (𝒮.mul_congr
            (𝒮.mul_comm_of_isIdempotent (𝒮.isIdempotent_invMulSelf t) he hc_te') rfl _ _) _ _
      _ = 𝒮.mul t (𝒮.mul e (𝒮.mul (𝒮.invMulSelf t) e hc_te') (by grind)) (by grind) :=
          𝒮.mul_congr rfl (𝒮.mul_assoc _ _) _ _
      _ = 𝒮.mul t (𝒮.invMulSelf (𝒮.mul t e hte)) _ := 𝒮.mul_congr rfl hss.symm _ _

private lemma exists_idempotent_mul_of_exists_mul_idempotent
    {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {s t : S} :
    (∃ e : S, 𝒮.IsIdempotent e ∧ ∃ hte : 𝒮.Comp t e, s = 𝒮.mul t e hte) →
      ∃ f : S, 𝒮.IsIdempotent f ∧ ∃ hft : 𝒮.Comp f t, s = 𝒮.mul f t hft := by
  rintro ⟨e, he, hte, rfl⟩
  have he_dom := he.dom_eq_cod
  have hc_conj : 𝒮.Comp (𝒮.mul t e hte) (𝒮.inv t) := by grind
  have hc_et : 𝒮.Comp (𝒮.invMulSelf t) e := by grind
  refine ⟨𝒮.mul (𝒮.mul t e hte) (𝒮.inv t) hc_conj, 𝒮.conj_isIdempotent he hte, by grind, ?_⟩
  calc
    𝒮.mul t e hte = 𝒮.mul (𝒮.mul t (𝒮.invMulSelf t) (by grind)) e (by grind) :=
        𝒮.mul_congr (𝒮.mul_self_invMulSelf t _).symm rfl hte _
    _ = 𝒮.mul t (𝒮.mul (𝒮.invMulSelf t) e hc_et) (by grind) := 𝒮.mul_assoc _ _
    _ = 𝒮.mul t (𝒮.mul e (𝒮.invMulSelf t) (by grind)) (by grind) :=
        𝒮.mul_congr rfl (𝒮.mul_comm_of_isIdempotent (𝒮.isIdempotent_invMulSelf t) he hc_et) _ _
    _ = 𝒮.mul (𝒮.mul t e hte) (𝒮.invMulSelf t) (by grind) := (𝒮.mul_assoc _ _).symm
    _ = 𝒮.mul (𝒮.mul (𝒮.mul t e hte) (𝒮.inv t) hc_conj) t (by grind) :=
        (𝒮.mul_assoc hc_conj (𝒮.comp_inv_self t)).symm

/-- Left-idempotent characterization of the natural partial order: $s \le t$ if and only if
$s = ft$ for some idempotent $f \in E(\mathcal{S})$ composable with $t$. -/
theorem le_iff_exists_idempotent_mul {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {s t : S} :
    𝒮.le s t ↔ ∃ f : S, 𝒮.IsIdempotent f ∧ ∃ hft : 𝒮.Comp f t, s = 𝒮.mul f t hft := by
  rw [le_iff_exists_mul_idempotent]
  refine ⟨exists_idempotent_mul_of_exists_mul_idempotent, fun ⟨f, hf, hft, hs⟩ ↦ ?_⟩
  obtain ⟨e, he, het, hse⟩ := exists_idempotent_mul_of_exists_mul_idempotent (𝒮 := 𝒮.op)
    ⟨f, (op_isIdempotent_iff 𝒮).mpr hf, hft.symm, hs⟩
  exact ⟨e, (op_isIdempotent_iff 𝒮).mp he, het.symm, hse⟩

@[simp, grind =] lemma op_le_iff (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] {s t : S} :
    𝒮.op.le s t ↔ 𝒮.le s t := by
  rw [le_iff_exists_mul_idempotent, le_iff_exists_idempotent_mul]
  exact ⟨fun ⟨f, hf, htf, hs⟩ ↦ ⟨f, (op_isIdempotent_iff 𝒮).mp hf, htf.symm, hs⟩,
    fun ⟨f, hf, hft, hs⟩ ↦ ⟨f, (op_isIdempotent_iff 𝒮).mpr hf, hft.symm, hs⟩⟩

/-- Left-restriction characterization of the natural partial order: $s \le t$ if and only if
`dom s = dom t`, `cod s = cod t`, and $s = (s s^*) t$. -/
theorem le_iff_eq_mulInvSelf_mul {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {s t : S} :
    𝒮.le s t ↔ ∃ hc : 𝒮.cod s = 𝒮.cod t, 𝒮.dom s = 𝒮.dom t ∧
      s = 𝒮.mul (𝒮.mulInvSelf s) t ((𝒮.dom_mulInvSelf s).trans hc) := by
  rw [← op_le_iff 𝒮, le_iff]
  exact ⟨fun ⟨hc, hd, hs⟩ ↦ ⟨hc, hd, hs.trans (𝒮.mul_congr (𝒮.op_invMulSelf s) rfl _ _)⟩,
    fun ⟨hc, hd, hs⟩ ↦ ⟨hc, hd, hs.trans (𝒮.mul_congr (𝒮.op_invMulSelf s).symm rfl _ _)⟩⟩

/-- **Four-way characterization of the natural partial order** on an inverse semigroupoid `𝒮`:
(1) `𝒮.le s t` ($s = t s^* s$), (2) $s = te$ for some $e \in E(\mathcal{S})$,
(3) $s = s s^* t$, and (4) $s = ft$ for some $f \in E(\mathcal{S})$. -/
theorem le_tfae (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s t : S) :
    List.TFAE
      [𝒮.le s t,
       ∃ e : S, 𝒮.IsIdempotent e ∧ ∃ hte : 𝒮.Comp t e, s = 𝒮.mul t e hte,
       ∃ hc : 𝒮.cod s = 𝒮.cod t, 𝒮.dom s = 𝒮.dom t ∧
         s = 𝒮.mul (𝒮.mulInvSelf s) t ((𝒮.dom_mulInvSelf s).trans hc),
       ∃ f : S, 𝒮.IsIdempotent f ∧ ∃ hft : 𝒮.Comp f t, s = 𝒮.mul f t hft] := by
  tfae_have 1 ↔ 2 := le_iff_exists_mul_idempotent
  tfae_have 1 ↔ 3 := le_iff_eq_mulInvSelf_mul
  tfae_have 1 ↔ 4 := le_iff_exists_idempotent_mul
  tfae_finish

/-- Reflexivity of the natural partial order on an inverse semigroupoid. -/
theorem le_refl (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (s : S) : 𝒮.le s s :=
  ⟨rfl, rfl, (𝒮.mul_self_invMulSelf s _).symm⟩

/-- Transitivity of the natural partial order on an inverse semigroupoid. -/
theorem le_trans {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {r s t : S}
    (hrs : 𝒮.le r s) (hst : 𝒮.le s t) : 𝒮.le r t := by
  obtain ⟨e₁, he₁, hse₁, rfl⟩ := le_iff_exists_mul_idempotent.mp hrs
  obtain ⟨e₂, he₂, hte₂, rfl⟩ := le_iff_exists_mul_idempotent.mp hst
  have he₂₁ : 𝒮.Comp e₂ e₁ := (𝒮.dom_mul hte₂).symm.trans hse₁
  exact le_iff_exists_mul_idempotent.mpr
    ⟨𝒮.mul e₂ e₁ he₂₁, 𝒮.mul_isIdempotent he₂ he₁ he₂₁,
      hte₂.trans (𝒮.cod_mul he₂₁).symm, 𝒮.mul_assoc hte₂ he₂₁⟩

/-- Antisymmetry of the natural partial order on an inverse semigroupoid. -/
theorem le_antisymm {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {s t : S}
    (hst : 𝒮.le s t) (hts : 𝒮.le t s) : s = t := by
  have hd := le_dom_eq hst
  have hc : 𝒮.Comp (𝒮.invMulSelf t) (𝒮.invMulSelf s) := by grind
  calc
    s = 𝒮.mul t (𝒮.invMulSelf s) (by grind) := eq_mul_invMulSelf_of_le hst
    _ = 𝒮.mul (𝒮.mul s (𝒮.invMulSelf t) (by grind)) (𝒮.invMulSelf s) (by grind) :=
        𝒮.mul_congr (eq_mul_invMulSelf_of_le hts) rfl _ _
    _ = 𝒮.mul s (𝒮.mul (𝒮.invMulSelf t) (𝒮.invMulSelf s) hc) (by grind) := 𝒮.mul_assoc _ _
    _ = 𝒮.mul s (𝒮.mul (𝒮.invMulSelf s) (𝒮.invMulSelf t) (by grind)) (by grind) :=
        𝒮.mul_congr rfl (𝒮.mul_comm_of_isIdempotent (𝒮.isIdempotent_invMulSelf t)
          (𝒮.isIdempotent_invMulSelf s) hc) _ _
    _ = 𝒮.mul (𝒮.mul s (𝒮.invMulSelf s) (by grind)) (𝒮.invMulSelf t) (by grind) :=
        (𝒮.mul_assoc _ _).symm
    _ = 𝒮.mul s (𝒮.invMulSelf t) (by grind) := 𝒮.mul_congr (𝒮.mul_self_invMulSelf s _) rfl _ _
    _ = t := (eq_mul_invMulSelf_of_le hts).symm

/-- Canonical `PartialOrder` structure on the arrow type `S` of an inverse semigroupoid `𝒮`. -/
@[expose, instance_reducible]
def partialOrder (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] : PartialOrder S where
  le := 𝒮.le
  le_refl := 𝒮.le_refl
  le_trans _ _ _ := 𝒮.le_trans
  le_antisymm _ _ := 𝒮.le_antisymm

/-- Downward closure of idempotents: any arrow `s ≤ e` below an idempotent `e` is idempotent. -/
theorem isIdempotent_of_le {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {s e : S}
    (hse : 𝒮.le s e) (he : 𝒮.IsIdempotent e) : 𝒮.IsIdempotent s := by
  rw [eq_mul_invMulSelf_of_le hse]
  exact 𝒮.mul_isIdempotent he (𝒮.isIdempotent_invMulSelf s) _

private lemma inv_mono {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {s t : S} (h : 𝒮.le s t) :
    𝒮.le (𝒮.inv s) (𝒮.inv t) := by
  obtain ⟨e, he, hte, rfl⟩ := le_iff_exists_mul_idempotent.mp h
  have hc_e_invt : 𝒮.Comp e (𝒮.inv t) := he.dom_eq_cod.trans (hte.symm.trans (𝒮.cod_inv t).symm)
  exact le_iff_exists_idempotent_mul.mpr
    ⟨e, he, hc_e_invt,
      (𝒮.inv_mul hte).trans (𝒮.mul_congr (𝒮.inv_eq_self_of_isIdempotent he) rfl _ hc_e_invt)⟩

/-- Generalized inversion preserves and reflects the natural partial order:
$s^* \le t^* \iff s \le t$. -/
@[simp, grind =] theorem inv_le_inv_iff {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {s t : S} :
    𝒮.le (𝒮.inv s) (𝒮.inv t) ↔ 𝒮.le s t :=
  ⟨fun h ↦ by simpa only [inv_inv] using inv_mono h, inv_mono⟩

/-- Composability transfers upward along the natural partial order. -/
lemma comp_of_le {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {s₁ t₁ s₂ t₂ : S}
    (h₁ : 𝒮.le s₁ t₁) (h₂ : 𝒮.le s₂ t₂) (hs : 𝒮.Comp s₁ s₂) : 𝒮.Comp t₁ t₂ :=
  (le_dom_eq h₁).symm.trans (hs.trans (le_cod_eq h₂))

/-- Partial multiplication is monotone with respect to the natural partial order. -/
theorem mul_le_mul {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {s₁ t₁ s₂ t₂ : S}
    (h₁ : 𝒮.le s₁ t₁) (h₂ : 𝒮.le s₂ t₂) (hs : 𝒮.Comp s₁ s₂) :
    𝒮.le (𝒮.mul s₁ s₂ hs) (𝒮.mul t₁ t₂ (𝒮.comp_of_le h₁ h₂ hs)) := by
  have ht : 𝒮.Comp t₁ t₂ := 𝒮.comp_of_le h₁ h₂ hs
  obtain ⟨e₁, he₁, ht₁e₁, rfl⟩ := le_iff_exists_mul_idempotent.mp h₁
  obtain ⟨e₂, he₂, ht₂e₂, rfl⟩ := le_iff_exists_mul_idempotent.mp h₂
  have he₁_dom := he₁.dom_eq_cod
  have hc_inv : 𝒮.Comp (𝒮.inv t₂) e₁ := by grind
  let c := 𝒮.mul (𝒮.mul (𝒮.inv t₂) e₁ hc_inv) t₂ (by grind)
  have hc_idem : 𝒮.IsIdempotent c := 𝒮.inv_conj_isIdempotent he₁ hc_inv
  have hce₂ : 𝒮.Comp c e₂ := by grind
  let g := 𝒮.mul c e₂ hce₂
  have hc_e₁t₂ : 𝒮.Comp e₁ (𝒮.mulInvSelf t₂) := by grind
  have he₁t₂_move : 𝒮.mul e₁ t₂ (by grind) = 𝒮.mul t₂ c (by grind) := by
    calc
      𝒮.mul e₁ t₂ (by grind)
        = 𝒮.mul e₁ (𝒮.mul (𝒮.mulInvSelf t₂) t₂ (by grind)) (by grind) :=
          𝒮.mul_congr rfl (𝒮.mul_mulInvSelf_self t₂ _).symm _ _
      _ = 𝒮.mul (𝒮.mul e₁ (𝒮.mulInvSelf t₂) hc_e₁t₂) t₂ (by grind) := (𝒮.mul_assoc _ _).symm
      _ = 𝒮.mul (𝒮.mul (𝒮.mulInvSelf t₂) e₁ (by grind)) t₂ (by grind) :=
          𝒮.mul_congr (𝒮.mul_comm_of_isIdempotent he₁ (𝒮.isIdempotent_mulInvSelf t₂) hc_e₁t₂)
            rfl _ _
      _ = 𝒮.mul (𝒮.mul t₂ (𝒮.mul (𝒮.inv t₂) e₁ hc_inv) (by grind)) t₂ (by grind) :=
          𝒮.mul_congr (𝒮.mul_assoc (𝒮.comp_self_inv t₂) hc_inv) rfl _ _
      _ = 𝒮.mul t₂ c (by grind) := 𝒮.mul_assoc _ _
  refine le_iff_exists_mul_idempotent.mpr
    ⟨g, 𝒮.mul_isIdempotent hc_idem he₂ hce₂, by grind, ?_⟩
  calc
    𝒮.mul (𝒮.mul t₁ e₁ ht₁e₁) (𝒮.mul t₂ e₂ ht₂e₂) hs
      = 𝒮.mul t₁ (𝒮.mul e₁ (𝒮.mul t₂ e₂ ht₂e₂) (by grind)) (by grind) := 𝒮.mul_assoc _ _
    _ = 𝒮.mul t₁ (𝒮.mul (𝒮.mul e₁ t₂ (by grind)) e₂ (by grind)) (by grind) :=
        𝒮.mul_congr rfl (𝒮.mul_assoc _ _).symm _ _
    _ = 𝒮.mul t₁ (𝒮.mul (𝒮.mul t₂ c (by grind)) e₂ (by grind)) (by grind) :=
        𝒮.mul_congr rfl (𝒮.mul_congr he₁t₂_move rfl _ _) _ _
    _ = 𝒮.mul t₁ (𝒮.mul t₂ g (by grind)) (by grind) := 𝒮.mul_congr rfl (𝒮.mul_assoc _ _) _ _
    _ = 𝒮.mul (𝒮.mul t₁ t₂ ht) g (by grind) := (𝒮.mul_assoc _ _).symm

/-- Right multiplication by a composable idempotent is decreasing: $se \le s$. -/
theorem mul_le_left_of_isIdempotent {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {s e : S}
    (he : 𝒮.IsIdempotent e) (hse : 𝒮.Comp s e) : 𝒮.le (𝒮.mul s e hse) s :=
  le_iff_exists_mul_idempotent.mpr ⟨e, he, hse, rfl⟩

/-- Left multiplication by a composable idempotent is decreasing: $et \le t$. -/
theorem mul_le_right_of_isIdempotent {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {e t : S}
    (he : 𝒮.IsIdempotent e) (het : 𝒮.Comp e t) : 𝒮.le (𝒮.mul e t het) t :=
  le_iff_exists_idempotent_mul.mpr ⟨e, he, het, rfl⟩

/-- Greatest-lower-bound property for vertex idempotents: if `e` is idempotent and `g ≤ e`,
`g ≤ f`, then `g ≤ ef`. -/
theorem le_mul_of_isIdempotent {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {g e f : S}
    (he : 𝒮.IsIdempotent e) (hge : 𝒮.le g e) (hgf : 𝒮.le g f)
    (hef : 𝒮.Comp e f := 𝒮.comp_of_le hge hgf (𝒮.isIdempotent_of_le hge he).comp_self) :
    𝒮.le g (𝒮.mul e f hef) := by
  have hg : 𝒮.IsIdempotent g := 𝒮.isIdempotent_of_le hge he
  have hgg := 𝒮.mul_le_mul hge hgf hg.comp_self
  rwa [hg.mul_self] at hgg

/-- Conjugation upper bound: $s e s^* \le s s^*$ whenever $e \in E(\mathcal{S})$ and $(s, e)$ is
composable. -/
theorem conj_le_mulInvSelf {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {s e : S}
    (he : 𝒮.IsIdempotent e) (hse : 𝒮.Comp s e) :
    𝒮.le (𝒮.mul (𝒮.mul s e hse) (𝒮.inv s)
      ((𝒮.dom_mul hse).trans (he.dom_eq_cod.trans (hse.symm.trans (𝒮.cod_inv s).symm))))
      (𝒮.mulInvSelf s) :=
  𝒮.mul_le_mul (𝒮.mul_le_left_of_isIdempotent he hse) (𝒮.le_refl (𝒮.inv s)) _

/-- Dual conjugation upper bound: $s^* e s \le s^* s$ whenever $e \in E(\mathcal{S})$ and
$(s^*, e)$ is composable. -/
theorem inv_conj_le_invMulSelf {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse] {s e : S}
    (he : 𝒮.IsIdempotent e) (hse : 𝒮.Comp (𝒮.inv s) e) :
    𝒮.le (𝒮.mul (𝒮.mul (𝒮.inv s) e hse) s
      ((𝒮.dom_mul hse).trans (he.dom_eq_cod.trans (hse.symm.trans (𝒮.dom_inv s)))))
      (𝒮.invMulSelf s) :=
  𝒮.mul_le_mul (𝒮.mul_le_left_of_isIdempotent he hse) (𝒮.le_refl s) _

/-- Semigroupoid homomorphisms between inverse semigroupoids are monotone for the natural partial
order. -/
theorem Hom.map_le {S₁ : Type u₁} {Obj₁ : Type v₁} {S₂ : Type u₂} {Obj₂ : Type v₂}
    {𝒮 : Semigroupoid S₁ Obj₁} {𝒯 : Semigroupoid S₂ Obj₂} [𝒮.IsInverse] [𝒯.IsInverse]
    (φ : Hom 𝒮 𝒯) {s t : S₁} (h : 𝒮.le s t) : 𝒯.le (φ.toFun s) (φ.toFun t) := by
  obtain ⟨e, he, hte, rfl⟩ := le_iff_exists_mul_idempotent.mp h
  exact le_iff_exists_mul_idempotent.mpr
    ⟨φ.toFun e, φ.map_isIdempotent he, φ.map_comp hte, φ.map_mul hte⟩

@[simp, grind =] lemma Iso.map_le_iff {S₁ : Type u₁} {Obj₁ : Type v₁}
    {S₂ : Type u₂} {Obj₂ : Type v₂} {𝒮 : Semigroupoid S₁ Obj₁} {𝒯 : Semigroupoid S₂ Obj₂}
    [𝒮.IsInverse] [𝒯.IsInverse] (e : Iso 𝒮 𝒯) {s t : S₁} :
    𝒯.le (e.arrowEquiv s) (e.arrowEquiv t) ↔ 𝒮.le s t :=
  ⟨fun h ↦ by simpa using e.symm.toHom.map_le h, e.toHom.map_le⟩

end NaturalPartialOrder

/-! ### 4. Bridges to Inverse Semigroups, Groupoids, and Partial Groupoids -/

section Bridges

/-- The vertex endomorphism loop space `𝒮.EndArrow u` of an inverse semigroupoid `𝒮` forms an
`InverseSemigroup`. -/
noncomputable instance instInverseSemigroupEndArrow {S : Type u} {Obj : Type v}
    (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] (u : Obj) : InverseSemigroup (𝒮.EndArrow u) where
  star a := ⟨𝒮.inv a.1, (𝒮.dom_inv a.1).trans a.2.2, (𝒮.cod_inv a.1).trans a.2.1⟩
  star_involutive a := Subtype.ext (𝒮.inv_inv a.1)
  star_mul a b := Subtype.ext (𝒮.inv_mul (a.2.1.trans b.2.2.symm))
  mul_star_mul_self a := Subtype.ext (𝒮.mul_inv_mul_self a.1 _ _)
  comm_of_idempotent {e f} he hf := Subtype.ext <|
    𝒮.mul_comm_of_isIdempotent ((endArrow_isIdempotentElem_iff e).mp he)
      ((endArrow_isIdempotentElem_iff f).mp hf) (e.2.1.trans f.2.2.symm)

@[simp, grind =] lemma endArrow_star_val {S : Type u} {Obj : Type v}
    (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] {u : Obj} (a : 𝒮.EndArrow u) :
    (star a).1 = 𝒮.inv a.1 := rfl

/-- The single-object semigroupoid `ofSemigroup S` of an `InverseSemigroup S` is an inverse
semigroupoid. -/
instance instIsInverseOfSemigroup (S : Type u) [InverseSemigroup S] :
    (ofSemigroup S : Semigroupoid S PUnit.{v + 1}).IsInverse :=
  IsInverse.ofInv star
    (fun s ↦ ⟨rfl, rfl, InverseSemigroup.mul_star_mul_self s,
      InverseSemigroup.star_mul_self_mul_star s⟩)
    (fun _ _ he hf _ ↦ InverseSemigroup.comm_of_idempotent
      (ofSemigroup_isIdempotent_iff.mp he) (ofSemigroup_isIdempotent_iff.mp hf))

/-- Generalized inversion on `ofSemigroup S` coincides with `star`. -/
@[simp, grind =] theorem ofSemigroup_inv (S : Type u) [InverseSemigroup S] (s : S) :
    (ofSemigroup S : Semigroupoid S PUnit.{v + 1}).inv s = star s :=
  (ofSemigroup S : Semigroupoid S PUnit.{v + 1}).inv_eq_of_isInverseOf
    ⟨rfl, rfl, InverseSemigroup.mul_star_mul_self s, InverseSemigroup.star_mul_self_mul_star s⟩

/-- The natural partial order on `ofSemigroup S` coincides with the standard inverse semigroup
order $s = t s^* s$. -/
theorem ofSemigroup_le_iff {S : Type u} [InverseSemigroup S] {s t : S} :
    (ofSemigroup S : Semigroupoid S PUnit.{v + 1}).le s t ↔ s = t * star s * s := by
  rw [le_iff]
  simp only [ofSemigroup_dom, ofSemigroup_cod, invMulSelf_def, ofSemigroup_mul, ofSemigroup_inv,
    true_and, exists_const, ← _root_.mul_assoc]

/-- Extract a canonical `InverseSemigroup S` structure from any inverse semigroupoid `𝒮` over a
subsingleton object carrier `[Subsingleton Obj]`. -/
@[expose, instance_reducible]
noncomputable def toInverseSemigroup {S : Type u} {Obj : Type v}
    (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] [Subsingleton Obj] : InverseSemigroup S :=
  let _ : Semigroup S := 𝒮.toSemigroup
  { 𝒮.toSemigroup with
    star := 𝒮.inv
    star_involutive := 𝒮.inv_inv
    star_mul := fun _ _ ↦ 𝒮.inv_mul (Subsingleton.elim _ _)
    mul_star_mul_self := fun s ↦ 𝒮.mul_inv_mul_self s _ _
    comm_of_idempotent := fun he hf ↦
      𝒮.mul_comm_of_isIdempotent ⟨Subsingleton.elim _ _, he⟩ ⟨Subsingleton.elim _ _, hf⟩
        (Subsingleton.elim _ _) }

@[simp] lemma toInverseSemigroup_star {S : Type u} {Obj : Type v}
    (𝒮 : Semigroupoid S Obj) [𝒮.IsInverse] [Subsingleton Obj] (s : S) :
    @Star.star S 𝒮.toInverseSemigroup.toStar s = 𝒮.inv s := rfl

/-- In any inverse semigroupoid whose idempotents are all identity arrows, the natural partial
order is discrete (`s ≤ t ↔ s = t`). -/
theorem le_iff_eq_of_forall_isIdempotent_isIdentity {S : Type u} {Obj : Type v}
    {𝒮 : Semigroupoid S Obj} [𝒮.IsInverse]
    (hid : ∀ e : S, 𝒮.IsIdempotent e → 𝒮.IsIdentity e) {s t : S} : 𝒮.le s t ↔ s = t :=
  ⟨fun h ↦ (eq_mul_invMulSelf_of_le h).trans
    ((hid _ (𝒮.isIdempotent_invMulSelf s)).mul_right _),
   fun h ↦ h ▸ 𝒮.le_refl s⟩

/-- In the arrow semigroupoid `ofCategory C` of a categorical groupoid `C`, the idempotent arrows
are precisely the object identities `⟨u, u, 𝟙 u⟩`. -/
theorem ofCategory_isIdempotent_iff_of_groupoid (C : Type u) [Groupoid.{v} C]
    {e : Σ X Y : C, X ⟶ Y} :
    (ofCategory C).IsIdempotent e ↔ ∃ u : C, e = ⟨u, u, 𝟙 u⟩ := by
  refine ⟨fun he ↦ ?_, fun ⟨u, hu⟩ ↦ hu ▸ (ofCategory_isIdentityOver C u).isIdentity.isIdempotent⟩
  rcases e with ⟨u, v, f⟩
  obtain ⟨huv, hm⟩ := isIdempotent_iff.mp he
  have huv' : u = v := huv; subst huv'
  refine ⟨u, ?_⟩
  rw [ofCategory_mul] at hm
  have hm2 : (⟨u, f ≫ eqToHom rfl ≫ f⟩ : Σ Y : C, u ⟶ Y) = ⟨u, f⟩ :=
    eq_of_heq (Sigma.mk.inj hm).2
  have hff : f ≫ eqToHom rfl ≫ f = f := eq_of_heq (Sigma.mk.inj hm2).2
  simp only [eqToHom_refl, Category.id_comp] at hff
  have hf_id : f = 𝟙 u := by
    calc f = 𝟙 u ≫ f := (Category.id_comp f).symm
      _ = (Groupoid.inv f ≫ f) ≫ f := by rw [Groupoid.inv_comp]
      _ = Groupoid.inv f ≫ (f ≫ f) := Category.assoc _ _ _
      _ = 𝟙 u := by rw [hff, Groupoid.inv_comp]
  subst hf_id; rfl

private lemma ofCategory_isInverseOf_groupoid (C : Type u) [Groupoid.{v} C]
    (s : Σ X Y : C, X ⟶ Y) :
    (ofCategory C).IsInverseOf s ⟨s.2.1, s.1, Groupoid.inv s.2.2⟩ := by
  rcases s with ⟨x, y, f⟩
  refine ⟨by grind, by grind, ?_, ?_⟩
  · exact ((ofCategory C).mul_congr (ofCategory_mul C _ _ _) rfl _ (by grind)).trans
      (by
        rw [ofCategory_mul]; dsimp only
        simp only [ofCategory_dom, Groupoid.inv_eq_inv, Sigma.mk.injEq, heq_eq_eq, true_and]
        change f ≫ eqToHom rfl ≫ _root_.CategoryTheory.inv f ≫ eqToHom rfl ≫ f = f; simp)
  · exact ((ofCategory C).mul_congr (ofCategory_mul C _ _ _) rfl _ (by grind)).trans
      (by rw [ofCategory_mul]; dsimp only; simp)

/-- The arrow semigroupoid `ofCategory C` of a categorical `Groupoid C` is an inverse
semigroupoid. -/
instance instIsInverseOfGroupoid (C : Type u) [Groupoid.{v} C] : (ofCategory C).IsInverse :=
  IsInverse.ofInv (fun s ↦ ⟨s.2.1, s.1, Groupoid.inv s.2.2⟩)
    (ofCategory_isInverseOf_groupoid C)
    (fun _ _ he hf hef ↦ by
      obtain ⟨u, rfl⟩ := (ofCategory_isIdempotent_iff_of_groupoid C).mp he
      obtain ⟨v, rfl⟩ := (ofCategory_isIdempotent_iff_of_groupoid C).mp hf
      have huv : u = v := hef; subst huv; rfl)

/-- Generalized inversion in `ofCategory C` for a groupoid `C` is categorical arrow inversion. -/
@[simp, grind =] theorem ofCategory_inv (C : Type u) [Groupoid.{v} C] (s : Σ X Y : C, X ⟶ Y) :
    (ofCategory C).inv s = ⟨s.2.1, s.1, Groupoid.inv s.2.2⟩ :=
  (ofCategory C).inv_eq_of_isInverseOf (ofCategory_isInverseOf_groupoid C s)

/-- The natural partial order on `ofCategory C` for a categorical groupoid `C` is discrete. -/
@[simp, grind =] theorem ofCategory_le_iff (C : Type u) [Groupoid.{v} C]
    {s t : Σ X Y : C, X ⟶ Y} : (ofCategory C).le s t ↔ s = t :=
  le_iff_eq_of_forall_isIdempotent_isIdentity fun _ he ↦ by
    obtain ⟨u, rfl⟩ := (ofCategory_isIdempotent_iff_of_groupoid C).mp he
    exact (ofCategory_isIdentityOver C u).isIdentity

/-- Canonical Tilson semigroupoid `ofPartialGroupoid 𝒢` associated to an algebraic
`PartialGroupoid 𝒢`, with arrow carrier `G` and object carrier `𝒢.identities`. -/
@[expose] noncomputable def ofPartialGroupoid {G : Type u} (𝒢 : PartialGroupoid G) :
    Semigroupoid G 𝒢.identities where
  dom g := ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩
  cod g := ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩
  mul g h hc := 𝒢.mul g h (𝒢.comp_iff_dom_eq_ran.mpr (congrArg Subtype.val hc))
  dom_mul _ := Subtype.ext (𝒢.dom_mul _)
  cod_mul _ := Subtype.ext (𝒢.ran_mul _)
  mul_assoc _ _ := (𝒢.mul_assoc _ _).symm

lemma ofPartialGroupoid_def {G : Type u} (𝒢 : PartialGroupoid G) :
    (ofPartialGroupoid 𝒢).dom = (fun g ↦ ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩) ∧
      (ofPartialGroupoid 𝒢).cod = (fun g ↦ ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩) := ⟨rfl, rfl⟩

@[simp, grind =] lemma ofPartialGroupoid_dom_val {G : Type u} (𝒢 : PartialGroupoid G) (g : G) :
    ((ofPartialGroupoid 𝒢).dom g).1 = 𝒢.dom g := rfl

@[simp, grind =] lemma ofPartialGroupoid_cod_val {G : Type u} (𝒢 : PartialGroupoid G) (g : G) :
    ((ofPartialGroupoid 𝒢).cod g).1 = 𝒢.ran g := rfl

@[simp, grind =] lemma ofPartialGroupoid_comp_iff {G : Type u} (𝒢 : PartialGroupoid G) {g h : G} :
    (ofPartialGroupoid 𝒢).Comp g h ↔ 𝒢.Comp g h := by
  rw [(ofPartialGroupoid 𝒢).comp_iff, Subtype.ext_iff, ofPartialGroupoid_dom_val,
    ofPartialGroupoid_cod_val, 𝒢.comp_iff_dom_eq_ran]

@[simp, grind =] lemma ofPartialGroupoid_mul {G : Type u} (𝒢 : PartialGroupoid G) (g h : G)
    (hc : (ofPartialGroupoid 𝒢).Comp g h) :
    (ofPartialGroupoid 𝒢).mul g h hc = 𝒢.mul g h ((ofPartialGroupoid_comp_iff 𝒢).mp hc) := rfl

/-- Each unit `u : 𝒢.identities` of a partial groupoid `𝒢` is the semigroupoid identity over `u`
in `ofPartialGroupoid 𝒢`. -/
theorem ofPartialGroupoid_isIdentityOver {G : Type u} (𝒢 : PartialGroupoid G)
    (u : 𝒢.identities) : (ofPartialGroupoid 𝒢).IsIdentityOver u u.1 :=
  isIdentityOver_iff.mpr
    ⟨Subtype.ext (𝒢.dom_eq_of_isIdentity u.2), Subtype.ext (𝒢.ran_eq_of_isIdentity u.2),
     fun _ hes ↦ 𝒢.mul_left_of_isIdentity u.2 ((ofPartialGroupoid_comp_iff 𝒢).mp hes),
     fun _ hte ↦ 𝒢.mul_right_of_isIdentity u.2 ((ofPartialGroupoid_comp_iff 𝒢).mp hte)⟩

/-- Idempotent arrows of `ofPartialGroupoid 𝒢` coincide with partial groupoid identities. -/
@[simp, grind =] theorem ofPartialGroupoid_isIdempotent_iff {G : Type u}
    (𝒢 : PartialGroupoid G) {e : G} : (ofPartialGroupoid 𝒢).IsIdempotent e ↔ 𝒢.IsIdentity e := by
  rw [isIdempotent_iff, 𝒢.isIdentity_iff_mul?_self_eq_some]
  refine ⟨fun ⟨hee, hm⟩ ↦ (𝒢.mul_eq_iff ((ofPartialGroupoid_comp_iff 𝒢).mp hee)).mp hm,
    fun h ↦ ⟨(ofPartialGroupoid_comp_iff 𝒢).mpr (𝒢.comp_iff_exists_mul?_eq_some.mpr ⟨e, h⟩),
      𝒢.mul_eq_of_mul?_eq_some h _⟩⟩

private lemma ofPartialGroupoid_isInverseOf {G : Type u} (𝒢 : PartialGroupoid G) (g : G) :
    (ofPartialGroupoid 𝒢).IsInverseOf g (𝒢.inv g) := by
  refine ⟨(ofPartialGroupoid_comp_iff 𝒢).mpr (𝒢.comp_self_inv g),
    (ofPartialGroupoid_comp_iff 𝒢).mpr (𝒢.comp_inv_self g), ?_, ?_⟩
  · simp only [ofPartialGroupoid_mul, 𝒢.mul_self_inv, 𝒢.mul_ran]
  · simp only [ofPartialGroupoid_mul, 𝒢.mul_inv_self]
    exact 𝒢.mul_left_of_isIdentity (𝒢.isIdentity_dom g) _

/-- The Tilson semigroupoid `ofPartialGroupoid 𝒢` of any algebraic `PartialGroupoid 𝒢` is an
inverse semigroupoid. -/
instance instIsInverseOfPartialGroupoid {G : Type u} (𝒢 : PartialGroupoid G) :
    (ofPartialGroupoid 𝒢).IsInverse :=
  IsInverse.ofInv 𝒢.inv (ofPartialGroupoid_isInverseOf 𝒢)
    (fun _ _ he hf hef ↦ by
      have heq := 𝒢.eq_of_isIdentity_comp ((ofPartialGroupoid_isIdempotent_iff 𝒢).mp he)
        ((ofPartialGroupoid_isIdempotent_iff 𝒢).mp hf) ((ofPartialGroupoid_comp_iff 𝒢).mp hef)
      subst heq; rfl)

/-- Generalized inversion in `ofPartialGroupoid 𝒢` coincides with partial groupoid inversion
`𝒢.inv`. -/
@[simp, grind =] theorem ofPartialGroupoid_inv {G : Type u} (𝒢 : PartialGroupoid G) (g : G) :
    (ofPartialGroupoid 𝒢).inv g = 𝒢.inv g :=
  (ofPartialGroupoid 𝒢).inv_eq_of_isInverseOf (ofPartialGroupoid_isInverseOf 𝒢 g)

/-- The natural partial order on `ofPartialGroupoid 𝒢` is discrete. -/
@[simp, grind =] theorem ofPartialGroupoid_le_iff {G : Type u} (𝒢 : PartialGroupoid G) {g h : G} :
    (ofPartialGroupoid 𝒢).le g h ↔ g = h :=
  le_iff_eq_of_forall_isIdempotent_isIdentity fun e he ↦
    (ofPartialGroupoid_isIdentityOver 𝒢
      ⟨e, (ofPartialGroupoid_isIdempotent_iff 𝒢).mp he⟩).isIdentity

end Bridges

/-! ### 5. Multi-Object Finite Separating Witness -/

section SeparatingWitness

/-- Concrete `2`-object, `4`-arrow inverse semigroupoid on `Fin 4` over `Bool` (`0` = $z_0$,
`1` = $e_0$, `2` = $f_0$ at vertex `false`, and `3` = $e_1$ at vertex `true`), with $s^2 = s$ for
all $s$ and $xy = 0$ for distinct loops $x, y \in \{0, 1, 2\}$. -/
@[expose] def semilatticeLoopSemigroupoid : Semigroupoid (Fin 4) Bool where
  dom x := decide (x = 3)
  cod x := decide (x = 3)
  mul x y _ := if x = y then x else 0
  dom_mul {x y} h := by split_ifs with hxy; · subst hxy; exact h
                        · revert x y h hxy; decide
  cod_mul {x y} h := by split_ifs with hxy; · rfl
                        · revert x y h hxy; decide
  mul_assoc {p s t} hps hst := by revert p s t hps hst; decide

lemma semilatticeLoopSemigroupoid_def :
    semilatticeLoopSemigroupoid.dom = (fun x : Fin 4 ↦ decide (x = 3)) ∧
      semilatticeLoopSemigroupoid.cod = (fun x : Fin 4 ↦ decide (x = 3)) := ⟨rfl, rfl⟩

@[simp, grind =] lemma semilatticeLoopSemigroupoid_dom (x : Fin 4) :
    semilatticeLoopSemigroupoid.dom x = decide (x = 3) := rfl

@[simp, grind =] lemma semilatticeLoopSemigroupoid_cod (x : Fin 4) :
    semilatticeLoopSemigroupoid.cod x = decide (x = 3) := rfl

@[simp, grind =] lemma semilatticeLoopSemigroupoid_mul (x y : Fin 4)
    (h : semilatticeLoopSemigroupoid.Comp x y) :
    semilatticeLoopSemigroupoid.mul x y h = if x = y then x else 0 := rfl

private lemma semilatticeLoopSemigroupoid_isInverseOf_self (s : Fin 4) :
    semilatticeLoopSemigroupoid.IsInverseOf s s := by
  refine ⟨by grind, by grind, ?_, ?_⟩ <;>
    · rw [semilatticeLoopSemigroupoid_mul, semilatticeLoopSemigroupoid_mul]; simp

/-- `semilatticeLoopSemigroupoid` is an inverse semigroupoid with self-inverse arrows. -/
instance instIsInverseSemilatticeLoopSemigroupoid : semilatticeLoopSemigroupoid.IsInverse :=
  IsInverse.ofInv id semilatticeLoopSemigroupoid_isInverseOf_self
    (fun x y _ _ _ ↦ by
      rw [semilatticeLoopSemigroupoid_mul, semilatticeLoopSemigroupoid_mul]
      by_cases h : x = y <;> simp [h, eq_comm])

@[simp, grind =] lemma semilatticeLoopSemigroupoid_inv (s : Fin 4) :
    semilatticeLoopSemigroupoid.inv s = s :=
  semilatticeLoopSemigroupoid.inv_eq_of_isInverseOf (semilatticeLoopSemigroupoid_isInverseOf_self s)

/-- Multiplication in `semilatticeLoopSemigroupoid` is genuinely partial: `(1, 0)` is composable
while `(1, 3)` is not. -/
theorem semilatticeLoopSemigroupoid_partial_composability :
    ((1 : Fin 4), (0 : Fin 4)) ∈ semilatticeLoopSemigroupoid.composablePairs ∧
      ((1 : Fin 4), (3 : Fin 4)) ∉ semilatticeLoopSemigroupoid.composablePairs :=
  ⟨rfl, by rw [mem_composablePairs_iff, semilatticeLoopSemigroupoid.comp_iff]; decide⟩

/-- Vertex `false` admits no identity arrow in `semilatticeLoopSemigroupoid`, so
`semilatticeLoopSemigroupoid` fails `HasIdentities` (and is not isomorphic to `ofCategory C` for
any category `C`). -/
theorem not_hasIdentities_semilatticeLoopSemigroupoid :
    ¬ semilatticeLoopSemigroupoid.HasIdentities := by
  intro h
  obtain ⟨e, he⟩ := h false
  obtain ⟨hdom, _, hl, _⟩ := isIdentityOver_iff.mp he
  rcases e with ⟨_ | _ | _ | _ | n, hn⟩
  · have h01 := hl 1 rfl; simp at h01
  · have h12 := hl 2 rfl; simp at h12
  · have h21 := hl 1 rfl; simp at h21
  · simp at hdom
  · omega

/-- The natural partial order on `semilatticeLoopSemigroupoid` is non-discrete: `0 < 1` and
`0 < 2` strictly. -/
theorem semilatticeLoopSemigroupoid_lt :
    (semilatticeLoopSemigroupoid.le 0 1 ∧ (0 : Fin 4) ≠ 1) ∧
      (semilatticeLoopSemigroupoid.le 0 2 ∧ (0 : Fin 4) ≠ 2) := by
  refine ⟨⟨⟨rfl, rfl, ?_⟩, by decide⟩, ⟨⟨rfl, rfl, ?_⟩, by decide⟩⟩ <;> simp [invMulSelf_def]

/-- `semilatticeLoopSemigroupoid` is not isomorphic to `ofCategory C` for any categorical
groupoid `C`. -/
theorem isEmpty_iso_semilatticeLoopSemigroupoid_ofCategory_groupoid
    (C : Type u) [Groupoid.{v} C] :
    IsEmpty (Iso semilatticeLoopSemigroupoid (ofCategory C)) :=
  ⟨fun e ↦ semilatticeLoopSemigroupoid_lt.1.2 <| e.arrowEquiv.injective <|
    (ofCategory_le_iff C).mp (e.map_le_iff.mpr semilatticeLoopSemigroupoid_lt.1.1)⟩

/-- `semilatticeLoopSemigroupoid` is not isomorphic to `ofPartialGroupoid 𝒢` for any algebraic
partial groupoid `𝒢`. -/
theorem isEmpty_iso_semilatticeLoopSemigroupoid_ofPartialGroupoid
    {G : Type u} (𝒢 : PartialGroupoid G) :
    IsEmpty (Iso semilatticeLoopSemigroupoid (ofPartialGroupoid 𝒢)) :=
  ⟨fun e ↦ semilatticeLoopSemigroupoid_lt.1.2 <| e.arrowEquiv.injective <|
    (ofPartialGroupoid_le_iff 𝒢).mp (e.map_le_iff.mpr semilatticeLoopSemigroupoid_lt.1.1)⟩

end SeparatingWitness

end Semigroupoid

end PaperLib.CategoryTheory
