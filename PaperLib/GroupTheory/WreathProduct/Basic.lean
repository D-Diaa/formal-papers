module

public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

import TauCeti.Algebra.GroupAction.Trivial

/-!
# Permutation Wreath Products, Free Actions, and Base Commutator Structure

This module develops free-action infrastructure around Mathlib's `IsCancelSMul` and the
disjoint-orbit-copy carrier `PaperLib.MulAction.OrbitCopy`, structural decompositions of the
permutation wreath product `TauCeti.PermutationWreathProduct D Q X := (X → D) ⋊[mulAutArrow] Q`,
subdirect powers of the regular wreath product `TauCeti.PermutationWreathProduct D Q Q`, and two
fundamental structural theorems when `D` is nonabelian simple and `Q` acts freely on `X`:
triviality of the center without finiteness hypotheses on `X`, and generation/containment of the
base group `PaperLib.PermutationWreathProduct.baseSubgroup` inside `[M, baseSubgroup]` for every
normal subgroup `M` projecting nontrivially onto `Q`. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.MulAction.OrbitCopy`, `PaperLib.MulAction.OrbitCopy.equivProd`,
  `PaperLib.MulAction.OrbitCopy.instIsCancelSMul`, `PaperLib.MulAction.OrbitCopy.instMulAction`:
  the `ι`-indexed disjoint union of left-regular copies of `G`, carrying a canonical free
  `G`-action.
* `PaperLib.PermutationWreathProduct.baseSubgroup`,
  `PaperLib.PermutationWreathProduct.baseMulEquiv`: the normal base subgroup `ker(rightHom)` and
  its canonical isomorphism to `X → D`.
* `PaperLib.PermutationWreathProduct.diagHom`, `PaperLib.PermutationWreathProduct.singleHom`:
  diagonal and single-coordinate base embeddings.
* `PaperLib.PermutationWreathProduct.comapRightHomMulEquiv`: identification of
  `TauCeti.PermutationWreathProduct D H X` with the preimage of `H : Subgroup Q` under `rightHom`.
* `PaperLib.PermutationWreathProduct.subdirectPowerSubgroup`,
  `PaperLib.PermutationWreathProduct.subdirectPowerMulEquivOfElem`: subdirect powers of regular
  wreath products with equal quotient projections, identified with
  `TauCeti.PermutationWreathProduct D Q (PaperLib.MulAction.OrbitCopy ι Q)`.

## Main results

* `PaperLib.IsCancelSMul.compHom`: pulling back a free action along an injective monoid
  homomorphism preserves `IsCancelSMul`.
* `PaperLib.MulAction.OrbitCopy.natCard_eq`: cardinality identity
  `Nat.card (OrbitCopy ι G) = Nat.card ι * Nat.card G`.
* `PaperLib.PermutationWreathProduct.diagHom_injective`,
  `PaperLib.PermutationWreathProduct.commute_diagHom_inr`,
  `PaperLib.PermutationWreathProduct.singleHom_injective`,
  `PaperLib.PermutationWreathProduct.inr_conj_singleHom`,
  `PaperLib.PermutationWreathProduct.commute_singleHom_of_ne`,
  `PaperLib.PermutationWreathProduct.iSup_range_singleHom`: injectivity, conjugation by
  `SemidirectProduct.inr`, commutation of disjoint coordinates, and generation of `baseSubgroup`
  for finite `X`.
* `PaperLib.PermutationWreathProduct.right_eq_iff_quotient_mk_baseSubgroup_eq`: equality of top
  `Q`-coordinates characterizes equality in the quotient modulo `baseSubgroup`.
* `PaperLib.PermutationWreathProduct.center_eq_bot`: triviality of the center when `D` is
  nonabelian simple, `X` is nonempty, and `Q` acts freely on `X`.
* `PaperLib.PermutationWreathProduct.range_singleHom_le_commutator_of_normal`,
  `PaperLib.PermutationWreathProduct.commutator_baseSubgroup_eq_of_normal_of_map_rightHom_ne_bot`,
  `PaperLib.PermutationWreathProduct.baseSubgroup_le_of_normal_of_map_rightHom_ne_bot`:
  commutator generation and containment of the base group in normal subgroups projecting
  nontrivially onto `Q`.
* `PaperLib.PermutationWreathProduct.center_ne_bot_of_trivial_action`,
  `PaperLib.PermutationWreathProduct.commutator_baseSubgroup_ne_of_trivial_action`: general
  trivial-action obstructions showing nontrivial center and failure of base commutator recovery.

## References

* P. M. Neumann, *On the structure of standard wreath products of groups*, Math. Z. **84** (1964),
  343–373, `doi:10.1007/bf01109904`.
* J. D. P. Meldrum, *Wreath Products of Groups and Semigroups*, Pitman Monographs and Surveys in
  Pure and Applied Mathematics, Longman, 1995.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics, vol. 163,
  Springer, 1996, `doi:10.1007/978-1-4612-0731-3`.
* D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in Mathematics,
  vol. 80, Springer, 1996, `doi:10.1007/978-1-4419-8594-1`.

## Tags

wreath product, permutation wreath product, free action, base subgroup, commutator
-/

public section

open scoped commutatorElement

namespace PaperLib

section FreeActionAndOrbitCopy

namespace IsCancelSMul

/-- Restricting a free monoid action along an injective monoid homomorphism preserves
freeness (`IsCancelSMul`). -/
theorem compHom {G H X : Type*} [Monoid G] [Monoid H] [MulAction H X] [IsCancelSMul H X]
    {f : G →* H} (hf : Function.Injective f) :
    let _ : MulAction G X := MulAction.compHom X f
    IsCancelSMul G X :=
  let _ : MulAction G X := MulAction.compHom X f
  { left_cancel' := fun g x y h ↦ IsLeftCancelSMul.left_cancel (f g) x y h
    right_cancel' := fun g₁ g₂ x h ↦ hf (_root_.IsCancelSMul.right_cancel (f g₁) (f g₂) x h) }

end IsCancelSMul

namespace MulAction

universe v w

/-- Disjoint union of `ι`-indexed copies of `G`, equipped with the componentwise left-regular
`G`-action `g • ⟨i, h⟩ = ⟨i, g * h⟩`. -/
@[ext]
structure OrbitCopy (ι : Type w) (G : Type v) where
  /-- The orbit index. -/
  fst : ι
  /-- The coordinate inside the `G`-orbit. -/
  snd : G
  deriving DecidableEq

namespace OrbitCopy

variable {ι : Type w} {G : Type v}

@[simp]
theorem mk_eta (p : OrbitCopy ι G) : (⟨p.fst, p.snd⟩ : OrbitCopy ι G) = p := rfl

section Mul

variable [Mul G]

/-- Componentwise left multiplication of `G` on `OrbitCopy ι G`. -/
instance instSMul : SMul G (OrbitCopy ι G) where
  smul g p := ⟨p.fst, g * p.snd⟩

@[simp, grind =]
theorem smul_fst (g : G) (p : OrbitCopy ι G) : (g • p).fst = p.fst := rfl

@[simp, grind =]
theorem smul_snd (g : G) (p : OrbitCopy ι G) : (g • p).snd = g * p.snd := rfl

@[simp]
theorem smul_mk (g : G) (i : ι) (h : G) :
    g • (⟨i, h⟩ : OrbitCopy ι G) = ⟨i, g * h⟩ := rfl

/-- When `G` is cancellative (in particular, a group), the componentwise left-regular action on
`OrbitCopy ι G` is free (`IsCancelSMul`). -/
instance instIsCancelSMul [IsCancelMul G] : IsCancelSMul G (OrbitCopy ι G) where
  left_cancel' _ _ _ h :=
    OrbitCopy.ext (by simpa using congrArg fst h) (mul_left_cancel (congrArg snd h))
  right_cancel' _ _ _ h := mul_right_cancel (congrArg snd h)

end Mul

/-- The monoid action of `G` on `OrbitCopy ι G` by componentwise left multiplication. -/
instance instMulAction [Monoid G] : MulAction G (OrbitCopy ι G) where
  one_smul p := by ext <;> simp
  mul_smul g₁ g₂ p := by ext <;> simp [mul_assoc]

/-- Canonical equivalence identifying `OrbitCopy ι G` with the product `ι × G`. -/
@[expose]
def equivProd : OrbitCopy ι G ≃ ι × G where
  toFun p := (p.fst, p.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equivProd_apply (p : OrbitCopy ι G) : equivProd p = (p.fst, p.snd) := rfl

@[simp, grind =]
theorem equivProd_symm_apply (p : ι × G) : equivProd.symm p = ⟨p.1, p.2⟩ := rfl

/-- An orbit copy is nonempty whenever both `ι` and `G` are nonempty. -/
instance instNonempty [Nonempty ι] [Nonempty G] : Nonempty (OrbitCopy ι G) :=
  ‹Nonempty ι›.elim fun i ↦ ‹Nonempty G›.elim fun g ↦ ⟨⟨i, g⟩⟩

/-- An orbit copy is finite whenever both `ι` and `G` are finite. -/
instance instFinite [Finite ι] [Finite G] : Finite (OrbitCopy ι G) :=
  Finite.of_equiv _ equivProd.symm

/-- The cardinality of `OrbitCopy ι G` equals `Nat.card ι * Nat.card G`. -/
theorem natCard_eq : Nat.card (OrbitCopy ι G) = Nat.card ι * Nat.card G := by
  rw [Nat.card_congr equivProd, Nat.card_prod]

end OrbitCopy

end MulAction

end FreeActionAndOrbitCopy

namespace PermutationWreathProduct

open _root_.TauCeti (PermutationWreathProduct)
open _root_.TauCeti.PermutationWreathProduct (mul_left inv_left)

universe u v w

section StructureAndSubdirect

variable {D : Type u} [Group D] {Q : Type v} [Group Q] {X : Type w} [MulAction Q X]

/-- The base subgroup of `PermutationWreathProduct D Q X`, defined as the kernel of
`SemidirectProduct.rightHom`. -/
@[expose]
def baseSubgroup : Subgroup (PermutationWreathProduct D Q X) := SemidirectProduct.rightHom.ker

/-- Definitional equality unfolding `baseSubgroup`. -/
theorem baseSubgroup_def :
    (baseSubgroup : Subgroup (PermutationWreathProduct D Q X)) =
      SemidirectProduct.rightHom.ker := rfl

/-- The base subgroup `baseSubgroup` is normal in `PermutationWreathProduct D Q X`. -/
instance instNormalBaseSubgroup : (baseSubgroup (D := D) (Q := Q) (X := X)).Normal :=
  SemidirectProduct.rightHom.normal_ker

@[simp, grind =]
theorem mem_baseSubgroup_iff (w : PermutationWreathProduct D Q X) :
    w ∈ (baseSubgroup : Subgroup (PermutationWreathProduct D Q X)) ↔ w.right = 1 := by
  simp [baseSubgroup_def]

/-- The base subgroup coincides with the range of `SemidirectProduct.inl`. -/
theorem baseSubgroup_eq_range_inl :
    (baseSubgroup : Subgroup (PermutationWreathProduct D Q X)) = SemidirectProduct.inl.range :=
  SemidirectProduct.range_inl_eq_ker_rightHom.symm

/-- Canonical group isomorphism identifying `baseSubgroup` with the function group `X → D`. -/
@[expose]
def baseMulEquiv :
    (baseSubgroup : Subgroup (PermutationWreathProduct D Q X)) ≃* (X → D) where
  toFun w := w.1.left
  invFun f := ⟨SemidirectProduct.inl f, (mem_baseSubgroup_iff _).mpr rfl⟩
  left_inv w := Subtype.ext (SemidirectProduct.ext rfl (mem_baseSubgroup_iff _ |>.mp w.2).symm)
  right_inv _ := rfl
  map_mul' a b := by ext x; simp [(mem_baseSubgroup_iff _).mp a.2]

@[simp, grind =]
theorem baseMulEquiv_apply (w : (baseSubgroup : Subgroup (PermutationWreathProduct D Q X))) :
    baseMulEquiv w = w.1.left := rfl

@[simp, grind =]
theorem baseMulEquiv_symm_apply (f : X → D) :
    (baseMulEquiv (D := D) (Q := Q) (X := X)).symm f =
      ⟨SemidirectProduct.inl f, (mem_baseSubgroup_iff _).mpr rfl⟩ := rfl

/-- The diagonal embedding `D →* PermutationWreathProduct D Q X` sending `d` to the constant
function `fun _ ↦ d` in the base subgroup. -/
@[expose]
def diagHom : D →* PermutationWreathProduct D Q X where
  toFun d := SemidirectProduct.inl fun _ ↦ d
  map_one' := by ext <;> rfl
  map_mul' _ _ := by ext <;> simp

/-- Evaluation formula unfolding `diagHom`. -/
theorem diagHom_apply (d : D) :
    diagHom (Q := Q) (X := X) d = SemidirectProduct.inl fun _ ↦ d := rfl

@[simp, grind =]
theorem diagHom_left (d : D) : (diagHom (Q := Q) (X := X) d).left = fun _ ↦ d := rfl

@[simp, grind =]
theorem diagHom_right (d : D) : (diagHom (Q := Q) (X := X) d).right = 1 := rfl

/-- When `X` is nonempty, `diagHom` is injective. -/
theorem diagHom_injective [Nonempty X] :
    Function.Injective (diagHom (D := D) (Q := Q) (X := X)) := fun _ _ h ↦
  ‹Nonempty X›.elim fun x ↦ congrArg (fun w ↦ w.left x) h

/-- Diagonal base elements commute with every element of `SemidirectProduct.inr`. -/
theorem commute_diagHom_inr (d : D) (q : Q) :
    Commute (diagHom (X := X) d) (SemidirectProduct.inr q) := by
  ext x <;> simp

/-- The single-coordinate base embedding `D →* PermutationWreathProduct D Q X` supported
at `x`. -/
@[expose]
def singleHom [DecidableEq X] (x : X) : D →* PermutationWreathProduct D Q X :=
  SemidirectProduct.inl.comp (MonoidHom.mulSingle (fun _ : X ↦ D) x)

/-- Definitional equality unfolding `singleHom`. -/
theorem singleHom_def [DecidableEq X] (x : X) :
    singleHom (D := D) (Q := Q) x =
      SemidirectProduct.inl.comp (MonoidHom.mulSingle (fun _ : X ↦ D) x) := rfl

/-- Base-coordinate description of `singleHom x d` as `Pi.mulSingle x d`. -/
theorem singleHom_left [DecidableEq X] (x : X) (d : D) :
    (singleHom (Q := Q) x d).left = Pi.mulSingle x d := rfl

@[simp, grind =]
theorem singleHom_left_self [DecidableEq X] (x : X) (d : D) :
    (singleHom (Q := Q) x d).left x = d := by
  rw [singleHom_left, Pi.mulSingle_eq_same]

@[simp]
theorem singleHom_left_of_ne [DecidableEq X] {x y : X} (h : y ≠ x) (d : D) :
    (singleHom (Q := Q) x d).left y = 1 := by
  rw [singleHom_left, Pi.mulSingle_eq_of_ne h]

@[simp, grind =]
theorem singleHom_right [DecidableEq X] (x : X) (d : D) :
    (singleHom (Q := Q) x d).right = 1 := rfl

/-- Every coordinate embedding `singleHom x` is injective. -/
theorem singleHom_injective [DecidableEq X] (x : X) :
    Function.Injective (singleHom (D := D) (Q := Q) x) := fun _ _ h ↦ by
  simpa using congrArg (fun w ↦ w.left x) h

/-- Conjugation by `SemidirectProduct.inr q` transports the single-coordinate subgroup at `x` to
the single-coordinate subgroup at `q • x`. -/
theorem inr_conj_singleHom [DecidableEq X] (q : Q) (x : X) (d : D) :
    SemidirectProduct.inr q * singleHom x d * (SemidirectProduct.inr q)⁻¹ =
      singleHom (q • x) d := by
  rw [singleHom_def, singleHom_def, MonoidHom.comp_apply, MonoidHom.comp_apply,
    MonoidHom.mulSingle_apply, MonoidHom.mulSingle_apply, ← map_inv,
    ← SemidirectProduct.inl_aut]
  congr 1
  funext y
  simp only [TauCeti.mulAutArrow_apply_apply_eq_apply_inv_smul]
  by_cases hy : y = q • x
  · subst hy; simp
  · have hne : q⁻¹ • y ≠ x := fun h ↦ hy (inv_smul_eq_iff.mp h)
    simp [hy, hne]

/-- Single-coordinate embeddings at distinct points commute elementwise. -/
theorem commute_singleHom_of_ne [DecidableEq X] {x y : X} (h : x ≠ y) (a b : D) :
    Commute (singleHom (Q := Q) x a) (singleHom (Q := Q) y b) := by
  ext z
  · by_cases hzx : z = x
    · subst hzx; simp [h]
    · by_cases hzy : z = y
      · subst hzy; simp [h.symm]
      · simp [hzx, hzy]
  · simp

/-- Over a finite index type `X`, the single-coordinate base subgroups generate `baseSubgroup`. -/
theorem iSup_range_singleHom [Finite X] [DecidableEq X] :
    (⨆ x : X, (singleHom (D := D) (Q := Q) x).range) = baseSubgroup := by
  refine le_antisymm (iSup_le fun _ ↦ ?_) fun w hw ↦ ?_
  · rintro _ ⟨_, rfl⟩; exact (mem_baseSubgroup_iff _).mpr rfl
  · have hleft : w.left ∈ (⨆ x : X, (singleHom (D := D) (Q := Q) x).range).comap
        SemidirectProduct.inl :=
      Subgroup.pi_mem_of_mulSingle_mem w.left fun x ↦
        Subgroup.mem_iSup_of_mem x ⟨w.left x, rfl⟩
    have hw_eq : SemidirectProduct.inl w.left = w := by
      ext <;> simp [(mem_baseSubgroup_iff _).mp hw]
    simpa [hw_eq] using hleft

/-- For a subgroup `H ≤ Q`, `PermutationWreathProduct D H X` is canonically isomorphic to the
preimage of `H` under `SemidirectProduct.rightHom`. -/
@[expose]
def comapRightHomMulEquiv (H : Subgroup Q) :
    PermutationWreathProduct D H X ≃*
      H.comap (SemidirectProduct.rightHom (N := X → D) (G := Q) (φ := mulAutArrow)) where
  toFun w := ⟨⟨w.left, (w.right : Q)⟩, by simp⟩
  invFun w := ⟨w.1.left, ⟨w.1.right, w.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := Subtype.ext <| by ext <;> simp [Subgroup.smul_def]

@[simp]
theorem comapRightHomMulEquiv_apply_coe_left (H : Subgroup Q)
    (w : PermutationWreathProduct D H X) :
    ((comapRightHomMulEquiv H w : PermutationWreathProduct D Q X)).left = w.left := rfl

@[simp]
theorem comapRightHomMulEquiv_apply_coe_right (H : Subgroup Q)
    (w : PermutationWreathProduct D H X) :
    ((comapRightHomMulEquiv H w : PermutationWreathProduct D Q X)).right = (w.right : Q) := rfl

@[simp]
theorem comapRightHomMulEquiv_symm_apply_left (H : Subgroup Q)
    (w : H.comap (SemidirectProduct.rightHom (N := X → D) (G := Q) (φ := mulAutArrow))) :
    ((comapRightHomMulEquiv H).symm w).left = w.1.left := rfl

@[simp]
theorem comapRightHomMulEquiv_symm_apply_right (H : Subgroup Q)
    (w : H.comap (SemidirectProduct.rightHom (N := X → D) (G := Q) (φ := mulAutArrow))) :
    (((comapRightHomMulEquiv H).symm w).right : Q) = w.1.right := rfl

/-- Two elements of `PermutationWreathProduct D Q X` have the same top `Q`-coordinate if and only
if they represent the same coset in the quotient modulo `baseSubgroup`. -/
theorem right_eq_iff_quotient_mk_baseSubgroup_eq (a b : PermutationWreathProduct D Q X) :
    a.right = b.right ↔
      (a : PermutationWreathProduct D Q X ⧸
        (baseSubgroup : Subgroup (PermutationWreathProduct D Q X))) = b := by
  rw [QuotientGroup.eq, mem_baseSubgroup_iff, SemidirectProduct.mul_right,
    SemidirectProduct.inv_right, inv_mul_eq_one, eq_comm]

end StructureAndSubdirect

section SubdirectPower

/-- The subdirect power subgroup of `ι → PermutationWreathProduct D Q Q` consisting of tuples
whose coordinates have a common top `Q`-component. -/
@[expose]
def subdirectPowerSubgroup (D : Type u) [Group D] (ι : Type w) (Q : Type v) [Group Q] :
    Subgroup (ι → PermutationWreathProduct D Q Q) where
  carrier := { f | ∀ i j, (f i).right = (f j).right }
  one_mem' _ _ := rfl
  mul_mem' hf hg i j := by simp [hf i j, hg i j]
  inv_mem' hf i j := by simp [hf i j]

/-- Definitional equality unfolding `subdirectPowerSubgroup`. -/
theorem subdirectPowerSubgroup_def (D : Type u) [Group D] (ι : Type w) (Q : Type v) [Group Q] :
    (subdirectPowerSubgroup D ι Q : Set (ι → PermutationWreathProduct D Q Q)) =
      { f | ∀ i j, (f i).right = (f j).right } := rfl

@[grind =]
theorem mem_subdirectPowerSubgroup_iff {D : Type u} [Group D] {ι : Type w} {Q : Type v} [Group Q]
    (f : ι → PermutationWreathProduct D Q Q) :
    f ∈ subdirectPowerSubgroup D ι Q ↔ ∀ i j, (f i).right = (f j).right := Iff.rfl

section

variable {D : Type u} [Group D] {Q : Type v} [Group Q]

/-- Anchoring at a chosen index `i₀ : ι`, the subdirect power `subdirectPowerSubgroup D ι Q` is
canonically isomorphic to `PermutationWreathProduct D Q (MulAction.OrbitCopy ι Q)`. -/
@[expose]
def subdirectPowerMulEquivOfElem {ι : Type w} (i₀ : ι) :
    subdirectPowerSubgroup D ι Q ≃* PermutationWreathProduct D Q (MulAction.OrbitCopy ι Q) where
  toFun f := ⟨fun p ↦ (f.1 p.fst).left p.snd, (f.1 i₀).right⟩
  invFun w := ⟨fun i ↦ ⟨fun q ↦ w.left ⟨i, q⟩, w.right⟩, fun _ _ ↦ rfl⟩
  left_inv f := Subtype.ext <| funext fun i ↦ SemidirectProduct.ext rfl (f.2 i₀ i)
  right_inv w := SemidirectProduct.ext rfl rfl
  map_mul' f g := by
    refine SemidirectProduct.ext (funext fun p ↦ ?_) rfl
    change ((f.1 * g.1) p.fst).left p.snd =
      (f.1 p.fst).left p.snd * (g.1 p.fst).left ((f.1 i₀).right⁻¹ * p.snd)
    rw [Pi.mul_apply, mul_left, smul_eq_mul, f.2 p.fst i₀]

@[simp, grind =]
theorem subdirectPowerMulEquivOfElem_apply_left {ι : Type w} (i₀ : ι)
    (f : subdirectPowerSubgroup D ι Q) (p : MulAction.OrbitCopy ι Q) :
    (subdirectPowerMulEquivOfElem i₀ f).left p = (f.1 p.fst).left p.snd := rfl

@[simp, grind =]
theorem subdirectPowerMulEquivOfElem_apply_right {ι : Type w} (i₀ : ι)
    (f : subdirectPowerSubgroup D ι Q) :
    (subdirectPowerMulEquivOfElem i₀ f).right = (f.1 i₀).right := rfl

@[simp, grind =]
theorem subdirectPowerMulEquivOfElem_symm_apply_coe {ι : Type w} (i₀ : ι)
    (w : PermutationWreathProduct D Q (MulAction.OrbitCopy ι Q)) (i : ι) :
    ((subdirectPowerMulEquivOfElem (D := D) i₀).symm w :
        ι → PermutationWreathProduct D Q Q) i =
      SemidirectProduct.inl (fun q ↦ w.left ⟨i, q⟩) * SemidirectProduct.inr w.right :=
  SemidirectProduct.mk_eq_inl_mul_inr w.right (fun q ↦ w.left ⟨i, q⟩)

end

end SubdirectPower

section CenterAndBaseCommutator

variable {D : Type u} [Group D] {Q : Type v} [Group Q] {X : Type w} [MulAction Q X]

/-- If `D` is nonabelian simple, `X` is nonempty, and `Q` acts freely on `X`, then the
permutation wreath product `PermutationWreathProduct D Q X` has trivial center. No finiteness
assumption on `X` is needed. -/
theorem center_eq_bot [Group.IsNonabelianSimple D] [Nonempty X] [IsCancelSMul Q X] :
    Subgroup.center (PermutationWreathProduct D Q X) = ⊥ := by
  classical
  rw [Subgroup.eq_bot_iff_forall]
  intro w hw
  rw [Subgroup.mem_center_iff] at hw
  have hw_right : w.right = 1 := by
    by_contra hq
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨d, hd⟩ := exists_ne (1 : D)
    have hne : w.right • x₀ ≠ x₀ := fun h ↦ hq (IsCancelSMul.eq_one_of_smul h)
    have hcomm := congrArg (fun z ↦ z.left (w.right • x₀)) (hw (singleHom x₀ d))
    simp only [mul_left, singleHom_right, inv_one, one_smul, singleHom_left_of_ne hne, one_mul,
      inv_smul_smul, singleHom_left_self] at hcomm
    exact hd (mul_left_cancel ((mul_one _).trans hcomm)).symm
  have hw_left : ∀ x : X, w.left x = 1 := by
    intro x
    have hcent : w.left x ∈ Subgroup.center D := by
      rw [Subgroup.mem_center_iff]
      intro d
      have hcomm := congrArg (fun z ↦ z.left x) (hw (singleHom x d))
      simpa [mul_left, hw_right] using hcomm
    rw [Group.IsNonabelianSimple.center_eq_bot, Subgroup.mem_bot] at hcent
    exact hcent
  exact SemidirectProduct.ext (funext hw_left) hw_right

/-- If `D` is nonabelian simple, `Q` acts freely on `X`, and `M` is a normal subgroup of
`PermutationWreathProduct D Q X` projecting nontrivially onto `Q`, then every single-coordinate
base subgroup `(singleHom x).range` is contained in `[M, baseSubgroup]`. No finiteness
assumption on `X` is needed. -/
theorem range_singleHom_le_commutator_of_normal [Group.IsNonabelianSimple D] [DecidableEq X]
    [IsCancelSMul Q X] {M : Subgroup (PermutationWreathProduct D Q X)} [M.Normal]
    (hM : M.map SemidirectProduct.rightHom ≠ ⊥) (x : X) :
    (singleHom (D := D) (Q := Q) x).range ≤ ⁅M, baseSubgroup⁆ := by
  obtain ⟨q, hqM, hq1⟩ :=
    (M.map SemidirectProduct.rightHom).bot_or_exists_ne_one.resolve_left hM
  obtain ⟨m, hmM, rfl⟩ := Subgroup.mem_map.mp hqM
  have hne : m.right • x ≠ x := fun h ↦ hq1 (IsCancelSMul.eq_one_of_smul h)
  have hconj (a : D) :
      m * singleHom (Q := Q) x a * m⁻¹ =
        singleHom (m.right • x) (m.left (m.right • x) * a * (m.left (m.right • x))⁻¹) := by
    ext y
    · simp only [mul_left, SemidirectProduct.mul_right, singleHom_right, mul_one,
        inv_left, smul_inv_smul]
      by_cases hy : y = m.right • x
      · subst hy
        simp
      · have hne' : m.right⁻¹ • y ≠ x := fun h ↦ hy (inv_smul_eq_iff.mp h)
        simp [hy, hne']
    · simp
  have hcomm_mem (b d : D) : singleHom (Q := Q) x ⁅b, d⁆ ∈ ⁅M, baseSubgroup⁆ := by
    let a : D := d⁻¹
    let c : D := m.left (m.right • x) * a * (m.left (m.right • x))⁻¹
    have hm_comm : ⁅m, singleHom (Q := Q) x a⁆ ∈ ⁅M, baseSubgroup⁆ :=
      Subgroup.commutator_mem_commutator hmM ((mem_baseSubgroup_iff _).mpr rfl)
    have hnorm : (⁅M, (baseSubgroup : Subgroup (PermutationWreathProduct D Q X))⁆).Normal :=
      inferInstance
    have hconj_in : singleHom (Q := Q) x b * ⁅m, singleHom (Q := Q) x a⁆ *
        (singleHom (Q := Q) x b)⁻¹ ∈ ⁅M, baseSubgroup⁆ :=
      hnorm.conj_mem _ hm_comm _
    have hdouble_in : ⁅singleHom (Q := Q) x b, ⁅m, singleHom (Q := Q) x a⁆⁆ ∈
        ⁅M, baseSubgroup⁆ :=
      (⁅M, baseSubgroup⁆).mul_mem hconj_in ((⁅M, baseSubgroup⁆).inv_mem hm_comm)
    have hm_comm_eq : ⁅m, singleHom (Q := Q) x a⁆ =
        singleHom (Q := Q) (m.right • x) c * singleHom x a⁻¹ := by
      rw [commutatorElement_def, hconj a, ← map_inv (singleHom (Q := Q) x) a]
    have hcomm_cw : Commute (singleHom (Q := Q) x b) (singleHom (m.right • x) c) :=
      commute_singleHom_of_ne hne.symm b c
    have hcomm_prod : Commute (singleHom (Q := Q) (m.right • x) c)
        (singleHom x ⁅b, a⁻¹⁆) :=
      commute_singleHom_of_ne hne c ⁅b, a⁻¹⁆
    have hdouble_eq : ⁅singleHom (Q := Q) x b, ⁅m, singleHom (Q := Q) x a⁆⁆ =
        singleHom x ⁅b, d⁆ := by
      rw [hm_comm_eq, commutatorElement_mul_right_eq_mul_conj, hcomm_cw.commutator_eq, one_mul,
        ← map_commutatorElement (singleHom (Q := Q) x) b a⁻¹,
        hcomm_prod.eq, mul_inv_cancel_right]
      simp [a]
    rwa [← hdouble_eq]
  have hcomm_le : commutator D ≤
      (⁅M, (baseSubgroup : Subgroup (PermutationWreathProduct D Q X))⁆).comap
        (singleHom (Q := Q) x) :=
    Subgroup.commutator_le.mpr fun b _ d _ ↦ hcomm_mem b d
  rw [Group.IsNonabelianSimple.commutator_eq_top, top_le_iff] at hcomm_le
  rintro _ ⟨d, rfl⟩
  exact Subgroup.mem_comap.mp (hcomm_le ▸ Subgroup.mem_top d)

/-- If `D` is nonabelian simple, `X` is finite, and `Q` acts freely on `X`, then for any normal
subgroup `M` of `PermutationWreathProduct D Q X` projecting nontrivially onto `Q`, the mutual
commutator `[M, baseSubgroup]` equals `baseSubgroup`. -/
theorem commutator_baseSubgroup_eq_of_normal_of_map_rightHom_ne_bot
    [Group.IsNonabelianSimple D] [Finite X] [IsCancelSMul Q X]
    {M : Subgroup (PermutationWreathProduct D Q X)} [M.Normal]
    (hM : M.map SemidirectProduct.rightHom ≠ ⊥) :
    ⁅M, (baseSubgroup : Subgroup (PermutationWreathProduct D Q X))⁆ = baseSubgroup := by
  classical
  refine le_antisymm (Subgroup.commutator_le_right M baseSubgroup) ?_
  nth_rw 1 [← iSup_range_singleHom (D := D) (Q := Q) (X := X)]
  exact iSup_le fun x ↦ range_singleHom_le_commutator_of_normal hM x

/-- Under the hypotheses of `commutator_baseSubgroup_eq_of_normal_of_map_rightHom_ne_bot`, every
normal subgroup `M` projecting nontrivially onto `Q` contains `baseSubgroup`. -/
theorem baseSubgroup_le_of_normal_of_map_rightHom_ne_bot
    [Group.IsNonabelianSimple D] [Finite X] [IsCancelSMul Q X]
    {M : Subgroup (PermutationWreathProduct D Q X)} [M.Normal]
    (hM : M.map SemidirectProduct.rightHom ≠ ⊥) :
    (baseSubgroup : Subgroup (PermutationWreathProduct D Q X)) ≤ M := by
  rw [← commutator_baseSubgroup_eq_of_normal_of_map_rightHom_ne_bot hM]
  exact Subgroup.commutator_le_left M baseSubgroup

end CenterAndBaseCommutator

section Witnesses

/-- Nontrivial separating witness for `IsCancelSMul`: the left-regular action of
`Equiv.Perm (Fin 3)` on itself is free, whereas its natural action on `Fin 3` is not free. -/
private theorem isCancelSMul_witness_perm_fin_three :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      IsCancelSMul (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) ∧
      ¬ IsCancelSMul (Equiv.Perm (Fin 3)) (Fin 3) := by
  refine ⟨⟨1, Equiv.swap 0 1, by decide⟩, inferInstance, fun h ↦ ?_⟩
  have h1 : Equiv.swap (1 : Fin 3) 2 = 1 :=
    _root_.IsCancelSMul.eq_one_of_smul (x := (0 : Fin 3)) (by decide)
  exact absurd h1 (by decide)

/-- Positive witness for `center_eq_bot`,
`commutator_baseSubgroup_eq_of_normal_of_map_rightHom_ne_bot`, and
`baseSubgroup_le_of_normal_of_map_rightHom_ne_bot`: in the wreath product of `A_5` by the
left-regular action of `Sym(3)`, the center is trivial and the proper normal subgroup
`(alternatingGroup (Fin 3)).comap rightHom` projects nontrivially onto `Sym(3)` and satisfies
`[M, baseSubgroup] = baseSubgroup ≤ M`. -/
private theorem permWreath_positive_witness :
    Subgroup.center
        (PermutationWreathProduct (alternatingGroup (Fin 5))
          (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))) = ⊥ ∧
      ∃ M : Subgroup
          (PermutationWreathProduct (alternatingGroup (Fin 5))
            (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))),
        M.Normal ∧ M ≠ ⊤ ∧ M.map SemidirectProduct.rightHom ≠ ⊥ ∧
          ⁅M, baseSubgroup⁆ =
            (baseSubgroup : Subgroup
              (PermutationWreathProduct (alternatingGroup (Fin 5))
                (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)))) ∧
          baseSubgroup ≤ M := by
  let W := PermutationWreathProduct (alternatingGroup (Fin 5))
    (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))
  let M : Subgroup W := (alternatingGroup (Fin 3)).comap SemidirectProduct.rightHom
  have hMmap : M.map SemidirectProduct.rightHom ≠ ⊥ := by
    intro hbot
    let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have hs_alt : s ∈ alternatingGroup (Fin 3) := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul,
        Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)]
      decide
    have hmem : s ∈ M.map SemidirectProduct.rightHom :=
      ⟨SemidirectProduct.inr s, hs_alt, SemidirectProduct.rightHom_inr s⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    exact absurd hmem (by decide)
  refine ⟨center_eq_bot, M, inferInstance, ?_, hMmap,
    commutator_baseSubgroup_eq_of_normal_of_map_rightHom_ne_bot hMmap,
    baseSubgroup_le_of_normal_of_map_rightHom_ne_bot hMmap⟩
  intro htop
  have hmem : SemidirectProduct.inr (Equiv.swap (0 : Fin 3) 1) ∈ M :=
    htop.symm ▸ Subgroup.mem_top _
  simp only [M, Subgroup.mem_comap, SemidirectProduct.rightHom_inr,
    Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)] at hmem
  exact absurd hmem (by decide)

/-- Sharpness witness for dropping `[Nonempty X]` in `center_eq_bot`: over `X = Empty`, a
`Multiplicative (ZMod 2)`-action exists and every such action satisfies all other hypotheses
(`Group.IsNonabelianSimple D`, `IsCancelSMul Q Empty`), yet the center of the wreath product
is nontrivial. -/
private theorem permWreath_sharpness_empty :
    Nonempty (MulAction (Multiplicative (ZMod 2)) Empty) ∧
      ∀ [MulAction (Multiplicative (ZMod 2)) Empty],
        IsCancelSMul (Multiplicative (ZMod 2)) Empty ∧
          Subgroup.center
            (PermutationWreathProduct (alternatingGroup (Fin 5))
              (Multiplicative (ZMod 2)) Empty) ≠ ⊥ := by
  refine ⟨⟨_root_.MulAction.compHom Empty (1 : Multiplicative (ZMod 2) →* Equiv.Perm Empty)⟩, ?_⟩
  intro _
  refine ⟨⟨fun _ _ x ↦ Empty.elim x⟩, fun hbot ↦ ?_⟩
  let q : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hmem : SemidirectProduct.inr q ∈ Subgroup.center
      (PermutationWreathProduct (alternatingGroup (Fin 5))
        (Multiplicative (ZMod 2)) Empty) := by
    rw [Subgroup.mem_center_iff]
    intro w
    ext x
    · exact Empty.elim x
    · simp [mul_comm]
  rw [hbot, Subgroup.mem_bot] at hmem
  have hq : q = 1 := by simpa [q] using congrArg SemidirectProduct.right hmem
  exact absurd hq (by decide)

/-- General obstruction showing that whenever a nontrivial commutative group `Q` acts trivially on
`X`, the wreath product `PermutationWreathProduct D Q X` has nontrivial center. -/
theorem center_ne_bot_of_trivial_action {D : Type u} [Group D] {Q : Type v} [Group Q]
    [IsMulCommutative Q] [Nontrivial Q] {X : Type w} [MulAction Q X]
    (htriv : ∀ (q : Q) (x : X), q • x = x) :
    Subgroup.center (PermutationWreathProduct D Q X) ≠ ⊥ := by
  intro hbot
  obtain ⟨q, hq1⟩ := exists_ne (1 : Q)
  have hmem : (SemidirectProduct.inr q : PermutationWreathProduct D Q X) ∈
      Subgroup.center (PermutationWreathProduct D Q X) := by
    rw [Subgroup.mem_center_iff]
    intro w
    ext x <;> simp [mul_left, htriv, mul_comm']
  rw [hbot, Subgroup.mem_bot] at hmem
  exact hq1 (congrArg SemidirectProduct.right hmem)

/-- General obstruction showing that whenever a nontrivial group `Q` acts trivially on a nonempty
type `X` and `D` is nontrivial, the normal subgroup `SemidirectProduct.inr.range` projects
nontrivially onto `Q` while satisfying `[M, baseSubgroup] ≠ baseSubgroup` and
`¬ baseSubgroup ≤ M`. -/
theorem commutator_baseSubgroup_ne_of_trivial_action {D : Type u} [Group D] [Nontrivial D]
    {Q : Type v} [Group Q] [Nontrivial Q] {X : Type w} [Nonempty X] [MulAction Q X]
    (htriv : ∀ (q : Q) (x : X), q • x = x) :
    ∃ M : Subgroup (PermutationWreathProduct D Q X),
      M.Normal ∧ M.map SemidirectProduct.rightHom ≠ ⊥ ∧
        ⁅M, baseSubgroup⁆ ≠
          (baseSubgroup : Subgroup (PermutationWreathProduct D Q X)) ∧
        ¬ baseSubgroup ≤ M := by
  let M : Subgroup (PermutationWreathProduct D Q X) := SemidirectProduct.inr.range
  have hMnorm : M.Normal := ⟨fun n hn g ↦ by
    obtain ⟨q, rfl⟩ := hn
    refine ⟨g.right * q * g.right⁻¹, ?_⟩
    ext x <;> simp [mul_left, htriv]⟩
  have hMmap : M.map SemidirectProduct.rightHom ≠ ⊥ := by
    intro hbot
    obtain ⟨q, hq1⟩ := exists_ne (1 : Q)
    have hqmem : q ∈ M.map SemidirectProduct.rightHom :=
      ⟨SemidirectProduct.inr q, ⟨q, rfl⟩, SemidirectProduct.rightHom_inr q⟩
    exact hq1 (by simpa [hbot] using hqmem)
  have hnotle : ¬ (baseSubgroup : Subgroup (PermutationWreathProduct D Q X)) ≤ M := by
    intro hle
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨d, hd1⟩ := exists_ne (1 : D)
    obtain ⟨q, hq⟩ := hle ((mem_baseSubgroup_iff (diagHom (Q := Q) (X := X) d)).mpr rfl)
    exact hd1 ((by simpa using congrArg (fun w ↦ w.left x₀) hq : (1 : D) = d).symm)
  exact ⟨M, hMnorm, hMmap,
    fun heq ↦ hnotle (heq ▸ Subgroup.commutator_le_left M baseSubgroup), hnotle⟩

/-- Sharpness witness for dropping `[IsCancelSMul Q X]` in `center_eq_bot` and
`commutator_baseSubgroup_eq_of_normal_of_map_rightHom_ne_bot`: equipping
`X = Multiplicative (ZMod 2)` with the trivial action `TauCeti.trivialMulDistribMulAction` of
`Q = Multiplicative (ZMod 2)` satisfies `[Nonempty X]`, `[Finite X]`, and
`[Group.IsNonabelianSimple (alternatingGroup (Fin 5))]`, yet violates `IsCancelSMul`,
`center_eq_bot`, `[M, baseSubgroup] = baseSubgroup`, and `baseSubgroup ≤ M`. -/
private theorem permWreath_sharpness_not_isCancelSMul :
    ¬ @IsCancelSMul (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
        (TauCeti.trivialMulDistribMulAction _ _).toSMul ∧
      @Subgroup.center
        (@PermutationWreathProduct (alternatingGroup (Fin 5)) _
          (Multiplicative (ZMod 2)) _ (Multiplicative (ZMod 2))
          (TauCeti.trivialMulDistribMulAction _ _).toMulAction) _ ≠ ⊥ ∧
      ∃ M : Subgroup
          (@PermutationWreathProduct (alternatingGroup (Fin 5)) _
            (Multiplicative (ZMod 2)) _ (Multiplicative (ZMod 2))
            (TauCeti.trivialMulDistribMulAction _ _).toMulAction),
        M.Normal ∧ M.map SemidirectProduct.rightHom ≠ ⊥ ∧
        ⁅M, @baseSubgroup (alternatingGroup (Fin 5)) _ (Multiplicative (ZMod 2)) _
          (Multiplicative (ZMod 2))
          (TauCeti.trivialMulDistribMulAction _ _).toMulAction⁆ ≠
          (@baseSubgroup (alternatingGroup (Fin 5)) _ (Multiplicative (ZMod 2)) _
            (Multiplicative (ZMod 2))
            (TauCeti.trivialMulDistribMulAction _ _).toMulAction) ∧
        ¬ @baseSubgroup (alternatingGroup (Fin 5)) _ (Multiplicative (ZMod 2)) _
          (Multiplicative (ZMod 2))
          (TauCeti.trivialMulDistribMulAction _ _).toMulAction ≤ M := by
  let _ : MulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) :=
    (TauCeti.trivialMulDistribMulAction _ _).toMulAction
  refine ⟨fun hc ↦ ?_,
    center_ne_bot_of_trivial_action (Q := Multiplicative (ZMod 2))
      (X := Multiplicative (ZMod 2)) fun _ _ ↦ rfl,
    commutator_baseSubgroup_ne_of_trivial_action (D := alternatingGroup (Fin 5))
      (Q := Multiplicative (ZMod 2)) (X := Multiplicative (ZMod 2)) fun _ _ ↦ rfl⟩
  have h1 : (Multiplicative.ofAdd (1 : ZMod 2)) = 1 :=
    @_root_.IsCancelSMul.eq_one_of_smul (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) _ _ hc
      (Multiplicative.ofAdd 1) (1 : Multiplicative (ZMod 2)) rfl
  exact absurd h1 (by decide)

/-- Sharpness witness for dropping `[Group.IsNonabelianSimple D]` while retaining
`[IsSimpleGroup D]`, `[Nontrivial D]`, `[Nonempty X]`, `[Finite X]`, and `[IsCancelSMul Q X]`:
taking `D = Q = X = Multiplicative (ZMod 2)` gives a nontrivial center and a normal subgroup
`M` projecting onto `Q` that fails `[M, baseSubgroup] = baseSubgroup` and `baseSubgroup ≤ M`. -/
private theorem permWreath_sharpness_abelian_simple :
    IsSimpleGroup (Multiplicative (ZMod 2)) ∧
      ¬ Group.IsNonabelianSimple (Multiplicative (ZMod 2)) ∧
      Subgroup.center (PermutationWreathProduct (Multiplicative (ZMod 2))
        (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) ≠ ⊥ ∧
      ∃ M : Subgroup (PermutationWreathProduct (Multiplicative (ZMod 2))
        (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))),
        M.Normal ∧ M.map SemidirectProduct.rightHom ≠ ⊥ ∧
        ⁅M, baseSubgroup⁆ ≠
          (baseSubgroup : Subgroup (PermutationWreathProduct (Multiplicative (ZMod 2))
            (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))) ∧
        ¬ baseSubgroup ≤ M := by
  let D := Multiplicative (ZMod 2)
  let d : D := Multiplicative.ofAdd 1
  have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsimp : IsSimpleGroup D := isSimpleGroup_of_prime_card <| by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hnot : ¬ Group.IsNonabelianSimple D := fun h ↦ h.not_isMulCommutative inferInstance
  have hcent : Subgroup.center (PermutationWreathProduct D D D) ≠ ⊥ := by
    intro hbot
    have hmem : diagHom (Q := D) (X := D) d ∈
        Subgroup.center (PermutationWreathProduct D D D) := by
      rw [Subgroup.mem_center_iff]
      intro w; ext x <;> simp [mul_left, mul_comm']
    rw [hbot, Subgroup.mem_bot] at hmem
    exact absurd (congrArg (fun w ↦ w.left 1) hmem) (by decide)
  let aug : PermutationWreathProduct D D D →* D :=
    { toFun := fun w ↦ ∏ x : D, w.left x
      map_one' := by simp
      map_mul' := fun a b ↦ by
        simp only [mul_left, Finset.prod_mul_distrib]
        congr 1; exact Fintype.prod_equiv (_root_.MulAction.toPerm a.right⁻¹) _ _ fun _ ↦ rfl }
  let M : Subgroup (PermutationWreathProduct D D D) := aug.ker
  have hMmap : M.map SemidirectProduct.rightHom ≠ ⊥ := by
    intro hbot
    have hqmem : d ∈ M.map SemidirectProduct.rightHom := by
      refine ⟨SemidirectProduct.inr d, ?_, SemidirectProduct.rightHom_inr d⟩
      change ∏ x : D, (SemidirectProduct.inr d : PermutationWreathProduct D D D).left x = 1
      simp
    exact absurd (by simpa [hbot] using hqmem) (by decide)
  have hnotle : ¬ (baseSubgroup : Subgroup (PermutationWreathProduct D D D)) ≤ M := by
    intro hle
    have hmem : singleHom (D := D) (Q := D) (1 : D) d ∈ M :=
      hle ((mem_baseSubgroup_iff _).mpr rfl)
    have haug : aug (singleHom (D := D) (Q := D) (1 : D) d) = d := by
      change (∏ x : D, (singleHom (D := D) (Q := D) (1 : D) d).left x) = d
      simp [singleHom_left]
    rw [MonoidHom.mem_ker, haug] at hmem
    exact absurd hmem (by decide)
  exact ⟨hsimp, hnot, hcent, M, aug.normal_ker, hMmap,
    fun heq ↦ hnotle (heq ▸ Subgroup.commutator_le_left M baseSubgroup), hnotle⟩

end Witnesses

end PermutationWreathProduct

end PaperLib
