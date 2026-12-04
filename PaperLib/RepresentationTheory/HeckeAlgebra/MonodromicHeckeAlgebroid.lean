/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Coxeter.MonodromicSystem
public import PaperLib.RepresentationTheory.HeckeAlgebra.IwahoriHecke
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.CategoryTheory.Linear.Basic

/-!
# Monodromic Hecke Algebroids

Let `cs : CoxeterSystem M W` be a Coxeter system on a group `W` with simple reflections indexed by
`B`, and let `O` be a type of monodromy parameters equipped with a right `W`-action encoded via
`MulAction Wᵐᵒᵖ O`. Over the integral Laurent polynomial ring $\mathbb{Z}[v, v^{-1}]$
(`LaurentPolynomial ℤ` with `v := LaurentPolynomial.T 1` and `vInv := LaurentPolynomial.T (-1)`),
this module constructs the **monodromic Hecke algebroid**
`IwahoriHeckeAlgebra.MonodromicHeckeAlgebroid cs O`, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Morphism Spaces and Standard Basis**: for `L L' : O`, `MonodromicHeckeHom cs L L'` is the
   free $\mathbb{Z}[v, v^{-1}]$-module `HBasis cs L L' →₀ ℤ[T;T⁻¹]` on
   `HBasis cs L L' := {w : W // w ∈ cs.monodromyHom L L'}`, with basis vectors `stdH cs L w` and
   `stdHOf cs w hw`.
2. **Right Simple Generators, Composition, and Linear Category Structure**: right multiplication
   `mulSimpleRight cs L L' s` satisfies the monodromic quadratic and braid relations (proved via
   commuting left and right monodromic regular operators on `W →₀ ℤ[T;T⁻¹]`), inducing the
   associative bilinear composition `heckeComp` and `Category`, `Preadditive`, and `Linear ℤ[T;T⁻¹]`
   instances on `MonodromicHeckeAlgebroid cs O`.

## Main definitions

* `IwahoriHeckeAlgebra.v`, `IwahoriHeckeAlgebra.vInv`: Laurent indeterminate `T 1` and its inverse
  `T (-1)` in `ℤ[T;T⁻¹]`.
* `IwahoriHeckeAlgebra.HBasis`, `IwahoriHeckeAlgebra.MonodromicHeckeHom`: indexing type of
  monodromy-compatible Coxeter elements `{w : W // w ∈ cs.monodromyHom L L'}` and the free
  `ℤ[T;T⁻¹]`-module `HBasis cs L L' →₀ ℤ[T;T⁻¹]`.
* `IwahoriHeckeAlgebra.stdH`, `IwahoriHeckeAlgebra.stdHOf`, `IwahoriHeckeAlgebra.basisStdH`:
  canonical standard basis vectors $H_w^L$ and the `Module.Basis` they form.
* `IwahoriHeckeAlgebra.homCast`, `IwahoriHeckeAlgebra.toFinsupp`: codomain transport along object
  equalities and canonical `ℤ[T;T⁻¹]`-linear embedding into `W →₀ ℤ[T;T⁻¹]`.
* `IwahoriHeckeAlgebra.mulSimpleRight`, `IwahoriHeckeAlgebra.heckeComp`,
  `IwahoriHeckeAlgebra.stdWord`: right simple multiplication operators, bilinear algebroid
  composition, and iterated word products of simple generators.
* `IwahoriHeckeAlgebra.MonodromicHeckeAlgebroid`,
  `IwahoriHeckeAlgebra.instCategoryMonodromicHeckeAlgebroid`,
  `IwahoriHeckeAlgebra.instPreadditiveMonodromicHeckeAlgebroid`,
  `IwahoriHeckeAlgebra.instLinearMonodromicHeckeAlgebroid`: bundled object wrapper carrying
  the `ℤ[T;T⁻¹]`-linear category structure.

## Main results

* `IwahoriHeckeAlgebra.toFinsupp_injective`, `IwahoriHeckeAlgebra.toFinsupp_stdHOf`,
  `IwahoriHeckeAlgebra.toFinsupp_stdH`: injectivity and basis characterization of the ambient
  embedding `toFinsupp`.
* `IwahoriHeckeAlgebra.mulSimpleRight_stdHOf_of_not_isRightDescent`,
  `IwahoriHeckeAlgebra.mulSimpleRight_stdHOf_of_isRightDescent_of_eq`,
  `IwahoriHeckeAlgebra.mulSimpleRight_stdHOf_of_isRightDescent_of_ne`: exact monodromic right
  simple multiplication rules on basis elements.
* `IwahoriHeckeAlgebra.heckeComp_stdHOf_one_right`,
  `IwahoriHeckeAlgebra.heckeComp_stdHOf_one_left`,
  `IwahoriHeckeAlgebra.heckeComp_simple_right`, `IwahoriHeckeAlgebra.mulSimpleRight_comp`,
  `IwahoriHeckeAlgebra.comp_assoc`: unit laws, generator compatibility, and associativity of
  `heckeComp`.
* `IwahoriHeckeAlgebra.comp_simple_simple_of_eq`, `IwahoriHeckeAlgebra.comp_simple_simple_of_ne`,
  `IwahoriHeckeAlgebra.comp_stdH_of_length_add`, `IwahoriHeckeAlgebra.stdWord_of_isReduced`,
  `IwahoriHeckeAlgebra.stdWord_braidWord`: monodromic quadratic relations, length-additive
  multiplication, reduced-word collapse, and Matsumoto braid invariance.

## References

* G. Lusztig and Z. Yun, *Endoscopy for Hecke categories, character sheaves and representations*,
  Forum Math. Pi **8** (2020), e12, `doi:10.1017/fmp.2020.9`.
* B. Elias and G. Williamson, *Soergel calculus*, Represent. Theory **20** (2016), 295–374,
  `doi:10.1090/ert/481`.
* D. Kazhdan and G. Lusztig, *Representations of Coxeter groups and Hecke algebras*,
  Invent. Math. **53** (1979), 165–184, `doi:10.1007/bf01390031`.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge Stud. Adv. Math., vol. 29,
  Cambridge Univ. Press, 1990, `doi:10.1017/cbo9780511623646`.

## Tags

Coxeter group, Iwahori–Hecke algebra, monodromic Hecke algebroid, braid relation
-/

public section

open scoped LaurentPolynomial
open CoxeterSystem Finsupp LaurentPolynomial

namespace IwahoriHeckeAlgebra

/-! ### 1. Laurent Parameter `v` and Morphism Spaces -/

section LaurentParameter

/-- The indeterminate `v = T` in `ℤ[T;T⁻¹]`. -/
noncomputable def v : ℤ[T;T⁻¹] :=
  LaurentPolynomial.T 1

/-- Definitional equality for `IwahoriHeckeAlgebra.v`. -/
theorem v_def : v = LaurentPolynomial.T 1 := by rfl

/-- The inverse indeterminate `v⁻¹ = T⁻¹` in `ℤ[T;T⁻¹]`. -/
noncomputable def vInv : ℤ[T;T⁻¹] :=
  LaurentPolynomial.T (-1)

/-- Definitional equality for `IwahoriHeckeAlgebra.vInv`. -/
theorem vInv_def : vInv = LaurentPolynomial.T (-1) := by rfl

/-- Right-inverse relation `v * vInv = 1`. -/
@[simp]
theorem v_mul_vInv : v * vInv = 1 := by
  rw [v_def, vInv_def, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]

/-- Left-inverse relation `vInv * v = 1`. -/
@[simp]
theorem vInv_mul_v : vInv * v = 1 := by
  rw [mul_comm, v_mul_vInv]

/-- Bar-involution sends `v` to `vInv`. -/
@[simp]
theorem invert_v : LaurentPolynomial.invert v = vInv := by
  rw [v_def, vInv_def, LaurentPolynomial.invert_T]

/-- Bar-involution sends `vInv` to `v`. -/
@[simp]
theorem invert_vInv : LaurentPolynomial.invert vInv = v := by
  rw [v_def, vInv_def, LaurentPolynomial.invert_T, neg_neg]

end LaurentParameter

section MorphismSpaces

variable {B W O : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [MulAction Wᵐᵒᵖ O]

/-- The indexing type of standard basis elements `{w : W // w ∈ cs.monodromyHom L L'}` from `L` to
`L'`. -/
abbrev HBasis (L L' : O) : Type _ :=
  {w : W // w ∈ cs.monodromyHom L L'}

/-- The morphism space `${}_{L}\mathcal{H}^{\mathrm{mon}}_{L'}(W, O)$ as the free
`ℤ[T;T⁻¹]`-module on `HBasis cs L L'`. -/
abbrev MonodromicHeckeHom (L L' : O) : Type _ :=
  HBasis cs L L' →₀ ℤ[T;T⁻¹]

/-- The standard basis vector $H_w^{L}$ in `MonodromicHeckeHom cs L (monAct L w)`. -/
noncomputable def stdH (L : O) (w : W) : MonodromicHeckeHom cs L (monAct L w) :=
  Finsupp.single ⟨w, (cs.mem_monodromyHom_iff L (monAct L w) w).mpr rfl⟩ 1

/-- Definitional equality for `IwahoriHeckeAlgebra.stdH`. -/
theorem stdH_def (L : O) (w : W) :
    stdH cs L w = Finsupp.single ⟨w, (cs.mem_monodromyHom_iff L (monAct L w) w).mpr rfl⟩ 1 := by
  rfl

/-- The standard basis vector $H_w^{L} \in {}_{L}\mathcal{H}^{\mathrm{mon}}_{L'}$ for a target
`L'` equipped with `hw : w ∈ cs.monodromyHom L L'`. -/
noncomputable def stdHOf {L L' : O} (w : W) (hw : w ∈ cs.monodromyHom L L') :
    MonodromicHeckeHom cs L L' :=
  Finsupp.single ⟨w, hw⟩ 1

/-- Definitional equality for `IwahoriHeckeAlgebra.stdHOf`. -/
theorem stdHOf_def {L L' : O} (w : W) (hw : w ∈ cs.monodromyHom L L') :
    stdHOf cs w hw = Finsupp.single ⟨w, hw⟩ 1 := by
  rfl

/-- Rewriting `stdHOf` at codomain `monAct L w` to `stdH cs L w`. -/
@[simp]
theorem stdHOf_monAct (L : O) (w : W) :
    stdHOf cs w ((cs.mem_monodromyHom_iff L (monAct L w) w).mpr rfl) = stdH cs L w := by
  rfl

/-- Pointwise evaluation of `stdHOf cs w hw`. -/
@[simp]
theorem stdHOf_apply {L L' : O} (w : W) (hw : w ∈ cs.monodromyHom L L') (x : HBasis cs L L') :
    stdHOf cs w hw x = (let _ := Classical.decEq W; if w = x.1 then 1 else 0) := by
  classical
  rw [stdHOf_def, Finsupp.single_apply]
  by_cases h : w = x.1 <;> simp [h, Subtype.ext_iff]

/-- Pointwise evaluation of `stdH cs L w`. -/
@[simp]
theorem stdH_apply (L : O) (w : W) (x : HBasis cs L (monAct L w)) :
    stdH cs L w x = (let _ := Classical.decEq W; if w = x.1 then 1 else 0) :=
  stdHOf_apply cs w _ x

/-- The canonical `ℤ[T;T⁻¹]`-basis `{stdHOf cs x.1 x.2}` of `MonodromicHeckeHom cs L L'`. -/
noncomputable def basisStdH (L L' : O) :
    Module.Basis (HBasis cs L L') ℤ[T;T⁻¹] (MonodromicHeckeHom cs L L') :=
  Finsupp.basisSingleOne

/-- Definitional equality for `IwahoriHeckeAlgebra.basisStdH`. -/
theorem basisStdH_def (L L' : O) :
    basisStdH cs L L' = Finsupp.basisSingleOne := by
  rfl

/-- Value of the canonical basis `basisStdH` at `x : HBasis cs L L'`. -/
@[simp]
theorem basisStdH_apply (L L' : O) (x : HBasis cs L L') :
    basisStdH cs L L' x = stdHOf cs x.1 x.2 := by
  rfl

/-- Linear equivalence transporting the codomain of `MonodromicHeckeHom cs L L₁` along `L₁ = L₂`.
-/
noncomputable def homCast {L L₁ L₂ : O} (h : L₁ = L₂) :
    MonodromicHeckeHom cs L L₁ ≃ₗ[ℤ[T;T⁻¹]] MonodromicHeckeHom cs L L₂ :=
  h ▸ LinearEquiv.refl ℤ[T;T⁻¹] (MonodromicHeckeHom cs L L₁)

/-- Definitional equality for `IwahoriHeckeAlgebra.homCast`. -/
theorem homCast_def {L L₁ L₂ : O} (h : L₁ = L₂) :
    homCast cs (L := L) h = h ▸ LinearEquiv.refl ℤ[T;T⁻¹] (MonodromicHeckeHom cs L L₁) := by
  rfl

/-- Codomain transport along `rfl` is the identity. -/
@[simp]
theorem homCast_rfl {L L₁ : O} (f : MonodromicHeckeHom cs L L₁) :
    homCast cs (rfl : L₁ = L₁) f = f := by
  rfl

/-- Composition of two codomain transports along `h₁` and `h₂`. -/
@[simp]
theorem homCast_trans {L L₁ L₂ L₃ : O} (h₁ : L₁ = L₂) (h₂ : L₂ = L₃)
    (f : MonodromicHeckeHom cs L L₁) :
    homCast cs h₂ (homCast cs h₁ f) = homCast cs (h₁.trans h₂) f := by
  subst h₁ h₂; rfl

/-- Symmetry of codomain transport `homCast`. -/
@[simp]
theorem homCast_symm {L L₁ L₂ : O} (h : L₁ = L₂) :
    (homCast cs (L := L) h).symm = homCast cs h.symm := by
  subst h; rfl

/-- Action of `homCast` on a standard basis vector `stdHOf`. -/
@[simp]
theorem homCast_stdHOf {L L₁ L₂ : O} (h : L₁ = L₂) (w : W) (hw : w ∈ cs.monodromyHom L L₁) :
    homCast cs h (stdHOf cs w hw) = stdHOf cs w (h ▸ hw) := by
  subst h; rfl

/-- Canonical embedding of `MonodromicHeckeHom cs L L'` into `W →₀ ℤ[T;T⁻¹]`. -/
noncomputable def toFinsupp (L L' : O) :
    MonodromicHeckeHom cs L L' →ₗ[ℤ[T;T⁻¹]] (W →₀ ℤ[T;T⁻¹]) :=
  Finsupp.lmapDomain ℤ[T;T⁻¹] ℤ[T;T⁻¹] (Subtype.val : HBasis cs L L' → W)

/-- Definitional equality for `IwahoriHeckeAlgebra.toFinsupp`. -/
theorem toFinsupp_def (L L' : O) :
    toFinsupp cs L L' =
      Finsupp.lmapDomain ℤ[T;T⁻¹] ℤ[T;T⁻¹] (Subtype.val : HBasis cs L L' → W) := by
  rfl

/-- `toFinsupp cs L L'` is injective. -/
theorem toFinsupp_injective (L L' : O) : Function.Injective (toFinsupp cs L L') := by
  intro f₁ f₂ h
  rw [toFinsupp_def, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply] at h
  exact Finsupp.mapDomain_injective Subtype.val_injective h

/-- Image of `stdHOf cs w hw` under `toFinsupp`. -/
@[simp]
theorem toFinsupp_stdHOf {L L' : O} (w : W) (hw : w ∈ cs.monodromyHom L L') :
    toFinsupp cs L L' (stdHOf cs w hw) = Finsupp.single w 1 := by
  rw [toFinsupp_def, stdHOf_def, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Image of `stdH cs L w` under `toFinsupp`. -/
@[simp]
theorem toFinsupp_stdH (L : O) (w : W) :
    toFinsupp cs L (monAct L w) (stdH cs L w) = Finsupp.single w 1 :=
  toFinsupp_stdHOf cs w _

/-- `toFinsupp` is invariant under codomain transport `homCast`. -/
@[simp]
theorem toFinsupp_homCast {L L₁ L₂ : O} (h : L₁ = L₂) (f : MonodromicHeckeHom cs L L₁) :
    toFinsupp cs L L₂ (homCast cs h f) = toFinsupp cs L L₁ f := by
  subst h; rfl

/-- Evaluation of `toFinsupp cs L L' f` at a group element `w ∈ cs.monodromyHom L L'`. -/
theorem toFinsupp_apply_of_mem {L L' : O} (f : MonodromicHeckeHom cs L L') {w : W}
    (hw : w ∈ cs.monodromyHom L L') :
    toFinsupp cs L L' f w = f ⟨w, hw⟩ := by
  rw [toFinsupp_def, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_apply' Set.univ f (by simp) Subtype.val_injective.injOn
    (Set.mem_univ ⟨w, hw⟩)

/-- Vanishing of `toFinsupp cs L L' f` outside `cs.monodromyHom L L'`. -/
theorem toFinsupp_apply_of_notMem {L L' : O} (f : MonodromicHeckeHom cs L L') {w : W}
    (hw : w ∉ cs.monodromyHom L L') :
    toFinsupp cs L L' f w = 0 := by
  rw [toFinsupp_def, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_of_notMem_range f w (fun ⟨⟨_, hu⟩, heq⟩ ↦ hw (heq ▸ hu))

/-- Nonzero support elements of `toFinsupp cs L L' f` lie in `cs.monodromyHom L L'`. -/
theorem mem_monodromyHom_of_toFinsupp_ne_zero {L L' : O} {f : MonodromicHeckeHom cs L L'} {w : W}
    (h : toFinsupp cs L L' f w ≠ 0) : w ∈ cs.monodromyHom L L' := by
  by_contra hnot; exact h (toFinsupp_apply_of_notMem cs f hnot)

end MorphismSpaces

/-! ### 2. Private Monodromic Regular Operators and Matsumoto Engine -/

section RegularOperators

variable {B W O : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [MulAction Wᵐᵒᵖ O]

private theorem monAct_simple_simple (L : O) (i : B) :
    monAct (monAct L (cs.simple i)) (cs.simple i) = L := by
  rw [← monAct_mul, cs.simple_mul_simple_self, monAct_one]

private noncomputable def monLeftOp (L : O) (i : B) :
    Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]) := by
  classical
  exact Finsupp.linearCombination ℤ[T;T⁻¹] fun w ↦
    (if cs.IsLeftDescent w i ∧ monAct L (cs.simple i) = L then
      (vInv - v) • Finsupp.single w 1
    else 0) + Finsupp.single (cs.simple i * w) 1

private noncomputable def monRightOp (L : O) (j : B) :
    Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]) := by
  classical
  exact Finsupp.linearCombination ℤ[T;T⁻¹] fun w ↦
    (if cs.IsRightDescent w j ∧ monAct L (w * cs.simple j) = monAct L w then
      (vInv - v) • Finsupp.single w 1
    else 0) + Finsupp.single (w * cs.simple j) 1

private theorem monLeftOp_single (L : O) (i : B) (w : W) (r : ℤ[T;T⁻¹]) :
    monLeftOp cs L i (Finsupp.single w r) =
      (let _ := Classical.decEq O
      if cs.IsLeftDescent w i ∧ monAct L (cs.simple i) = L then
        (vInv - v) • Finsupp.single w r
      else 0) + Finsupp.single (cs.simple i * w) r := by
  classical
  simp only [monLeftOp, Finsupp.linearCombination_single]
  split_ifs <;>
    simp only [smul_add, zero_add, Finsupp.smul_single, smul_eq_mul, mul_one, one_mul, mul_comm r]

private theorem monRightOp_single (L : O) (j : B) (w : W) (r : ℤ[T;T⁻¹]) :
    monRightOp cs L j (Finsupp.single w r) =
      (let _ := Classical.decEq O
      if cs.IsRightDescent w j ∧ monAct L (w * cs.simple j) = monAct L w then
        (vInv - v) • Finsupp.single w r
      else 0) + Finsupp.single (w * cs.simple j) r := by
  classical
  simp only [monRightOp, Finsupp.linearCombination_single]
  split_ifs <;>
    simp only [smul_add, zero_add, Finsupp.smul_single, smul_eq_mul, mul_one, one_mul, mul_comm r]

private theorem monLeftOp_single_of_not_isLeftDescent {L : O} {i : B} {w : W}
    (h : ¬cs.IsLeftDescent w i) (r : ℤ[T;T⁻¹]) :
    monLeftOp cs L i (Finsupp.single w r) = Finsupp.single (cs.simple i * w) r := by
  classical
  rw [monLeftOp_single]; simp [h]

private theorem monRightOp_single_of_not_isRightDescent {L : O} {j : B} {w : W}
    (h : ¬cs.IsRightDescent w j) (r : ℤ[T;T⁻¹]) :
    monRightOp cs L j (Finsupp.single w r) = Finsupp.single (w * cs.simple j) r := by
  classical
  rw [monRightOp_single]; simp [h]

private theorem monRightOp_mul_monLeftOp (L : O) (i j : B) :
    monRightOp cs (monAct L (cs.simple i)) j ∘ₗ monLeftOp cs L i =
      monLeftOp cs L i ∘ₗ monRightOp cs L j := by
  classical
  refine Finsupp.lhom_ext fun w r ↦ ?_
  simp only [LinearMap.comp_apply, monLeftOp_single, monRightOp_single, map_add]
  have hLsi : monAct (monAct L (cs.simple i)) (cs.simple i) = L := monAct_simple_simple cs L i
  have hl := cs.length_simple_mul w i
  have hr := cs.length_mul_simple w j
  have hlr := cs.length_simple_mul (w * cs.simple j) i
  have hrl := cs.length_mul_simple (cs.simple i * w) j
  have hkey := cs.simple_mul_eq_mul_simple_of_length_eq (i := i) (j := j) (w := w)
  rw [mul_assoc] at hrl hkey
  -- Split into the four monodromy stabilization cases `(L · s_i = L)` and `(L · w s_j = L · w)`.
  by_cases hmL : monAct L (cs.simple i) = L <;>
    by_cases hmR : monAct L (w * cs.simple j) = monAct L w
  · -- Case 1: both `s_i` at `L` and `s_j` at `L · w` stabilize the monodromy parameter.
    have hsw : monAct L (cs.simple i * w) = monAct L w := by rw [monAct_mul, hmL]
    have hswj : monAct L (cs.simple i * (w * cs.simple j)) = monAct L w := by
      rw [monAct_mul, hmL, hmR]
    by_cases h₁ : cs.IsLeftDescent w i <;> by_cases h₂ : cs.IsRightDescent w j <;>
      by_cases h₃ : cs.IsLeftDescent (w * cs.simple j) i <;>
      by_cases h₄ : cs.IsRightDescent (cs.simple i * w) j <;>
      simp only [hmL, hmR, hsw, hswj, h₁, h₂, h₃, h₄, and_self, and_true, ↓reduceIte,
        map_zero, map_smul, zero_add, mul_assoc, monLeftOp_single, monRightOp_single] <;>
      simp only [isLeftDescent_iff, isRightDescent_iff, mul_assoc] at h₁ h₂ h₃ h₄
    all_goals first
      | omega
      | rw [hkey (by omega) (by omega)]
      | (simp only [smul_add]; abel1)
  · -- Case 2: `L · s_i = L` and `L · w s_j ≠ L · w`, forcing `s_i w ≠ w s_j`.
    have hne : cs.simple i * w ≠ w * cs.simple j := by
      intro heq; apply hmR; rw [← heq, monAct_mul, hmL]
    rw [monAct_mul] at hmR
    by_cases h₁ : cs.IsLeftDescent w i <;> by_cases h₃ : cs.IsLeftDescent (w * cs.simple j) i
    · simp [hmL, hmR, h₁, h₃, monRightOp_single, mul_assoc]
    · simp only [isLeftDescent_iff] at h₁ h₃; exact absurd (hkey (by omega) (by omega)) hne
    · simp only [isLeftDescent_iff] at h₁ h₃; exact absurd (hkey (by omega) (by omega)) hne
    · simp [hmL, hmR, h₁, h₃, mul_assoc]
  · -- Case 3: `L · s_i ≠ L` and `L · w s_j = L · w`, forcing `s_i w ≠ w s_j`.
    have hne : cs.simple i * w ≠ w * cs.simple j := by
      intro heq; apply hmL
      calc monAct L (cs.simple i)
          = monAct (monAct L (cs.simple i * w)) w⁻¹ := by rw [← monAct_mul]; simp
        _ = monAct (monAct L (w * cs.simple j)) w⁻¹ := by rw [heq]
        _ = L := by rw [hmR]; simp
    rw [monAct_mul] at hmR
    by_cases h₂ : cs.IsRightDescent w j <;> by_cases h₄ : cs.IsRightDescent (cs.simple i * w) j
    · simp [hmL, hmR, hLsi, h₂, h₄, monLeftOp_single, mul_assoc]
    · simp only [isRightDescent_iff, mul_assoc] at h₂ h₄
      exact absurd (hkey (by omega) (by omega)) hne
    · simp only [isRightDescent_iff, mul_assoc] at h₂ h₄
      exact absurd (hkey (by omega) (by omega)) hne
    · simp [hmL, hmR, hLsi, h₂, h₄, mul_assoc]
  · -- Case 4: neither side stabilizes; both operators act purely by group multiplication.
    rw [monAct_mul] at hmR
    simp [hmL, hmR, hLsi, mul_assoc]

private noncomputable def monRightWordOp (L : O) (ω : List B) :
    Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]) :=
  (ω.reverse.map (monRightOp cs L)).prod

private theorem monRightWordOp_nil (L : O) : monRightWordOp cs L [] = 1 := by
  simp [monRightWordOp]

private theorem monRightWordOp_append (L : O) (ω₁ ω₂ : List B) :
    monRightWordOp cs L (ω₁ ++ ω₂) = monRightWordOp cs L ω₂ * monRightWordOp cs L ω₁ := by
  simp [monRightWordOp]

private theorem monRightWordOp_concat (L : O) (ω : List B) (j : B) :
    monRightWordOp cs L (ω ++ [j]) = monRightOp cs L j * monRightWordOp cs L ω := by
  simp [monRightWordOp]

private theorem monRightWordOp_mul_monLeftOp (L : O) (i : B) (ω : List B) :
    monRightWordOp cs (monAct L (cs.simple i)) ω ∘ₗ monLeftOp cs L i =
      monLeftOp cs L i ∘ₗ monRightWordOp cs L ω := by
  induction ω using List.reverseRecOn with
  | nil => simp [monRightWordOp_nil]; rfl
  | append_singleton ω j ih =>
    rw [monRightWordOp_concat, monRightWordOp_concat, Module.End.mul_eq_comp,
      Module.End.mul_eq_comp, LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc,
      monRightOp_mul_monLeftOp, LinearMap.comp_assoc]

private theorem ext_of_commute_monLeftOp
    {F G : O → Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])}
    (hF : ∀ L i, F (monAct L (cs.simple i)) ∘ₗ monLeftOp cs L i = monLeftOp cs L i ∘ₗ F L)
    (hG : ∀ L i, G (monAct L (cs.simple i)) ∘ₗ monLeftOp cs L i = monLeftOp cs L i ∘ₗ G L)
    (h1 : ∀ L, F L (Finsupp.single 1 1) = G L (Finsupp.single 1 1)) :
    ∀ L, F L = G L := by
  intro L
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  induction hn : cs.length w using Nat.strong_induction_on generalizing L w with
  | _ n ih =>
    by_cases hw : w = 1
    · rw [hw, h1 L]
    -- Step 1: Extract a left descent `i` of `w` by taking a right descent of `w⁻¹`.
    obtain ⟨i, hi_inv⟩ := cs.exists_rightDescent_of_ne_one (inv_ne_one.mpr hw)
    have hsinv : (cs.simple i)⁻¹ = cs.simple i :=
      inv_eq_of_mul_eq_one_right (cs.simple_mul_simple_self i)
    have hlen_inv := cs.length_mul_simple w⁻¹ i
    have hlt_inv : cs.length (w⁻¹ * cs.simple i) < cs.length w⁻¹ := hi_inv
    have hi_len : cs.length (cs.simple i * w) + 1 = cs.length w := by
      rw [← cs.length_inv (cs.simple i * w), mul_inv_rev, hsinv, ← cs.length_inv w]
      omega
    have hi : cs.IsLeftDescent w i := cs.isLeftDescent_iff.mpr hi_len
    have hi' : ¬cs.IsLeftDescent (cs.simple i * w) i :=
      cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hi
    -- Step 2: Lift `e_w = monLeftOp cs (L · s_i) i e_{s_i w}` and apply left intertwining.
    let L' := monAct L (cs.simple i)
    have hL' : monAct L' (cs.simple i) = L := monAct_simple_simple cs L i
    have hsingle : Finsupp.single w (1 : ℤ[T;T⁻¹]) =
        monLeftOp cs L' i (Finsupp.single (cs.simple i * w) 1) := by
      rw [monLeftOp_single_of_not_isLeftDescent cs hi', cs.simple_mul_simple_cancel_left]
    have hFL := LinearMap.congr_fun (hF L' i) (Finsupp.single (cs.simple i * w) 1)
    have hGL := LinearMap.congr_fun (hG L' i) (Finsupp.single (cs.simple i * w) 1)
    rw [hL'] at hFL hGL
    rw [hsingle]
    change F L (monLeftOp cs L' i _) = G L (monLeftOp cs L' i _)
    rw [← LinearMap.comp_apply, hFL, LinearMap.comp_apply, ih _ (hn ▸ hi) L' _ rfl,
      ← LinearMap.comp_apply, ← hGL, LinearMap.comp_apply]

private theorem monRightWordOp_apply_single_one (L : O) {ω : List B} (hω : cs.IsReduced ω) :
    monRightWordOp cs L ω (Finsupp.single 1 1) = Finsupp.single (cs.wordProd ω) 1 := by
  induction ω using List.reverseRecOn with
  | nil => simp [monRightWordOp_nil]
  | append_singleton ω j ih =>
    have hω' : cs.IsReduced ω := by simpa using hω.take ω.length
    have hj : ¬cs.IsRightDescent (cs.wordProd ω) j := by
      rw [cs.not_isRightDescent_iff, ← cs.wordProd_singleton, ← cs.wordProd_append,
        hω.eq, hω'.eq, List.length_append, List.length_singleton]
    rw [monRightWordOp_concat, mul_apply_eq_comp, ih hω',
      monRightOp_single_of_not_isRightDescent cs hj, cs.wordProd_append, cs.wordProd_singleton]

private theorem monRightWordOp_eq_of_isReduced (L : O) {ω ω' : List B}
    (hω : cs.IsReduced ω) (hω' : cs.IsReduced ω') (hprod : cs.wordProd ω = cs.wordProd ω') :
    monRightWordOp cs L ω = monRightWordOp cs L ω' := by
  refine ext_of_commute_monLeftOp cs
    (F := fun L' ↦ monRightWordOp cs L' ω) (G := fun L' ↦ monRightWordOp cs L' ω')
    (fun L' i ↦ monRightWordOp_mul_monLeftOp cs L' i ω)
    (fun L' i ↦ monRightWordOp_mul_monLeftOp cs L' i ω') (fun L' ↦ ?_) L
  rw [monRightWordOp_apply_single_one cs L' hω, monRightWordOp_apply_single_one cs L' hω', hprod]

private noncomputable def monRightAction (L : O) (y : W) :
    Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]) :=
  monRightWordOp cs L (cs.exists_isReduced y).choose

private theorem monRightAction_wordProd (L : O) {ω : List B} (hω : cs.IsReduced ω) :
    monRightAction cs L (cs.wordProd ω) = monRightWordOp cs L ω := by
  have hspec := (cs.exists_isReduced (cs.wordProd ω)).choose_spec
  exact monRightWordOp_eq_of_isReduced cs L hspec.1 hω hspec.2.symm

private theorem monRightAction_one (L : O) : monRightAction cs L (1 : W) = 1 := by
  rw [← cs.wordProd_nil, monRightAction_wordProd cs L (by simp [CoxeterSystem.IsReduced]),
    monRightWordOp_nil]

private theorem monRightAction_simple (L : O) (j : B) :
    monRightAction cs L (cs.simple j) = monRightOp cs L j := by
  rw [← cs.wordProd_singleton, monRightAction_wordProd cs L (by simp [CoxeterSystem.IsReduced])]
  simp [monRightWordOp]

private theorem monRightAction_mul_simple_of_not_isRightDescent (L : O) {y : W} {j : B}
    (hy : ¬cs.IsRightDescent y j) :
    monRightAction cs L (y * cs.simple j) = monRightOp cs L j * monRightAction cs L y := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced y
  have hred : cs.IsReduced (ω ++ [j]) := by
    rw [CoxeterSystem.IsReduced, cs.wordProd_append, cs.wordProd_singleton,
      cs.not_isRightDescent_iff.mp hy, hω.eq, List.length_append, List.length_singleton]
  rw [← cs.wordProd_singleton (i := j), ← cs.wordProd_append, monRightAction_wordProd cs L hred,
    monRightAction_wordProd cs L hω, monRightWordOp_concat]

private theorem monRightAction_apply_single_one (L : O) (y : W) :
    monRightAction cs L y (Finsupp.single 1 1) = Finsupp.single y 1 := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced y
  rw [monRightAction_wordProd cs L hω, monRightWordOp_apply_single_one cs L hω]

private theorem monRightOp_apply (L : O) (j : B) (g : W →₀ ℤ[T;T⁻¹]) (w : W) :
    monRightOp cs L j g w =
      (let _ := Classical.decEq O
      let _ := cs.instDecidableIsRightDescent w j
      if cs.IsRightDescent w j ∧ monAct L (w * cs.simple j) = monAct L w then
        (vInv - v) * g w
      else 0) + g (w * cs.simple j) := by
  classical
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add g₁ g₂ hg₁ hg₂ =>
    simp only [map_add, Finsupp.add_apply, hg₁, hg₂]
    split_ifs <;> [rw [mul_add]; skip] <;> abel1
  | single u r =>
    have heq : u * cs.simple j = w ↔ u = w * cs.simple j :=
      ⟨fun h ↦ by rw [← h, cs.simple_mul_simple_cancel_right],
       fun h ↦ by rw [h, cs.simple_mul_simple_cancel_right]⟩
    have hne : w ≠ w * cs.simple j := by
      intro h; exact cs.simple_ne_one j (mul_left_cancel (a := w) (by simpa using h.symm))
    simp only [monRightOp_single, Finsupp.add_apply, apply_ite (fun f : W →₀ ℤ[T;T⁻¹] ↦ f w),
      Finsupp.zero_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    by_cases huw : u = w
    · subst huw; simp [hne, Ne.symm hne]
    · by_cases husw : u = w * cs.simple j
      · subst husw; simp [huw]
      · simp [huw, husw, heq]

private theorem mem_monodromyHom_of_monRightOp {L L' : O} {j : B}
    {g : W →₀ ℤ[T;T⁻¹]} (hg : ∀ w, g w ≠ 0 → w ∈ cs.monodromyHom L L')
    {w : W} (hw : monRightOp cs L j g w ≠ 0) :
    w ∈ cs.monodromyHom L (monAct L' (cs.simple j)) := by
  classical
  have hshift (hw' : g (w * cs.simple j) ≠ 0) :
      w ∈ cs.monodromyHom L (monAct L' (cs.simple j)) := by
    rw [cs.mem_monodromyHom_iff]
    calc monAct L w = monAct (monAct L (w * cs.simple j)) (cs.simple j) := by
          rw [← monAct_mul, cs.simple_mul_simple_cancel_right]
      _ = monAct L' (cs.simple j) := by
          rw [(cs.mem_monodromyHom_iff L L' _).mp (hg _ hw')]
  rw [monRightOp_apply] at hw
  split_ifs at hw with hcond
  · by_cases h1 : g w = 0
    · rw [h1, mul_zero, zero_add] at hw
      exact hshift hw
    · have hwL' := (cs.mem_monodromyHom_iff L L' w).mp (hg w h1)
      rw [cs.mem_monodromyHom_iff, ← hcond.2, monAct_mul, hwL']
  · rw [zero_add] at hw
    exact hshift hw

private theorem mem_monodromyHom_of_monRightWordOp {L L' : O} (ω : List B)
    {g : W →₀ ℤ[T;T⁻¹]} (hg : ∀ w, g w ≠ 0 → w ∈ cs.monodromyHom L L')
    {w : W} (hw : monRightWordOp cs L ω g w ≠ 0) :
    w ∈ cs.monodromyHom L (monAct L' (cs.wordProd ω)) := by
  induction ω using List.reverseRecOn generalizing w with
  | nil =>
    simp only [monRightWordOp_nil, one_apply_eq_self, cs.wordProd_nil, monAct_one] at hw ⊢
    exact hg w hw
  | append_singleton ω j ih =>
    rw [monRightWordOp_concat, mul_apply_eq_comp] at hw
    have h' := mem_monodromyHom_of_monRightOp cs (fun _ h ↦ ih h) hw
    rwa [cs.wordProd_append, cs.wordProd_singleton, monAct_mul]

private theorem mem_monodromyHom_of_monRightAction {L L' L'' : O} {y : W}
    (hy : y ∈ cs.monodromyHom L' L'') {g : W →₀ ℤ[T;T⁻¹]}
    (hg : ∀ w, g w ≠ 0 → w ∈ cs.monodromyHom L L')
    {w : W} (hw : monRightAction cs L y g w ≠ 0) :
    w ∈ cs.monodromyHom L L'' := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced y
  rw [monRightAction_wordProd cs L hω] at hw
  rw [← (cs.mem_monodromyHom_iff L' L'' _).mp hy]
  exact mem_monodromyHom_of_monRightWordOp cs ω hg hw

private theorem monRightOp_mul_monRightOp_eq_of_mem {L L' : O} (j : B)
    {g : W →₀ ℤ[T;T⁻¹]} (hg : ∀ w, g w ≠ 0 → w ∈ cs.monodromyHom L L') :
    monRightOp cs L j (monRightOp cs L j g) =
      (let _ := Classical.decEq O
      if monAct L' (cs.simple j) = L' then
        (vInv - v) • monRightOp cs L j g + g
      else g) := by
  classical
  by_cases hstab : monAct L' (cs.simple j) = L'
  · -- Case 1: `s_j` stabilizes `L'`, giving the quadratic relation `(v⁻¹ - v) R_j g + g`.
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hstab h)]
    refine Finsupp.ext fun w ↦ ?_
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, monRightOp_apply]
    by_cases hzero : g w = 0 ∧ g (w * cs.simple j) = 0
    · simp [hzero.1, hzero.2]
    · have hact : monAct L (w * cs.simple j) = monAct L w := by
        rw [not_and_or] at hzero
        rcases hzero with hgw | hgws
        · rw [monAct_mul, (cs.mem_monodromyHom_iff L L' _).mp (hg _ hgw), hstab]
        · have hL' : monAct L (w * cs.simple j) = L' :=
            (cs.mem_monodromyHom_iff L L' _).mp (hg _ hgws)
          calc monAct L (w * cs.simple j)
              = monAct (monAct L (w * cs.simple j)) (cs.simple j) := by rw [hL', hstab]
            _ = monAct L w := by rw [← monAct_mul, cs.simple_mul_simple_cancel_right]
      by_cases hd : cs.IsRightDescent w j
      · have hd' : ¬cs.IsRightDescent (w * cs.simple j) j :=
          cs.isRightDescent_iff_not_isRightDescent_mul.mp hd
        simp [hact, hd, hd', cs.simple_mul_simple_cancel_right]
      · have hd' : cs.IsRightDescent (w * cs.simple j) j := by
          rwa [cs.isRightDescent_iff_not_isRightDescent_mul, cs.simple_mul_simple_cancel_right]
        simp [hact, hd, hd', cs.simple_mul_simple_cancel_right]
  · -- Case 2: `L' · s_j ≠ L'`, so `R_j^2 g = g`.
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hstab)]
    refine Finsupp.ext fun w ↦ ?_
    simp only [monRightOp_apply]
    by_cases hgw : g w = 0
    · by_cases hgws : g (w * cs.simple j) = 0
      · simp [hgw, hgws]
      · have hL' : monAct L (w * cs.simple j) = L' :=
          (cs.mem_monodromyHom_iff L L' _).mp (hg _ hgws)
        have h1 : monAct (monAct L w) (cs.simple j) ≠ monAct L w := by
          intro heq
          have hLw : monAct L w = L' := by rw [← hL', monAct_mul, heq]
          exact hstab (by rw [← hLw, heq, hLw])
        have h2 : monAct L w ≠ monAct (monAct L w) (cs.simple j) := ne_comm.mp h1
        simp [hgw, h1, h2, cs.simple_mul_simple_cancel_right]
    · have hL' : monAct L w = L' := (cs.mem_monodromyHom_iff L L' _).mp (hg _ hgw)
      have h1 : monAct (monAct L w) (cs.simple j) ≠ monAct L w := by rw [hL']; exact hstab
      have h2 : monAct L w ≠ monAct (monAct L w) (cs.simple j) := ne_comm.mp h1
      simp [h1, h2, cs.simple_mul_simple_cancel_right]

end RegularOperators

/-! ### 3. Right Simple Multiplication, Composition, and Category Structure -/

section AlgebroidStructure

variable {B W O : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [MulAction Wᵐᵒᵖ O]

private noncomputable def ofFinsuppSupport {L L' : O} (g : W →₀ ℤ[T;T⁻¹])
    (_hg : ∀ w, g w ≠ 0 → w ∈ cs.monodromyHom L L') : MonodromicHeckeHom cs L L' where
  support := by classical exact g.support.subtype (fun w ↦ w ∈ cs.monodromyHom L L')
  toFun x := g x.1
  mem_support_toFun x := by classical simp only [Finset.mem_subtype, Finsupp.mem_support_iff]

private theorem toFinsupp_ofFinsuppSupport {L L' : O} (g : W →₀ ℤ[T;T⁻¹])
    (hg : ∀ w, g w ≠ 0 → w ∈ cs.monodromyHom L L') :
    toFinsupp cs L L' (ofFinsuppSupport cs g hg) = g := by
  refine Finsupp.ext fun w ↦ ?_
  by_cases hw : w ∈ cs.monodromyHom L L'
  · rw [toFinsupp_apply_of_mem cs _ hw]; rfl
  · rw [toFinsupp_apply_of_notMem cs _ hw]
    exact (not_not.mp (mt (hg w) hw)).symm

/-- Right multiplication by a simple generator `s : B` from `MonodromicHeckeHom cs L L'` to
`MonodromicHeckeHom cs L (monAct L' (cs.simple s))`. -/
noncomputable def mulSimpleRight (L L' : O) (s : B) :
    MonodromicHeckeHom cs L L' →ₗ[ℤ[T;T⁻¹]]
      MonodromicHeckeHom cs L (monAct L' (cs.simple s)) :=
  Finsupp.linearCombination ℤ[T;T⁻¹] fun x : HBasis cs L L' ↦
    let _ := cs.instDecidableIsRightDescent x.1 s
    let _ := Classical.decEq O
    (if h : cs.IsRightDescent x.1 s ∧ monAct L' (cs.simple s) = L' then
      (vInv - v) • stdHOf cs x.1 (by simp [h.2])
    else 0) + stdHOf cs (x.1 * cs.simple s) (by
      rw [cs.mem_monodromyHom_iff, monAct_mul, (cs.mem_monodromyHom_iff L L' x.1).mp x.2])

/-- Definitional equality for `IwahoriHeckeAlgebra.mulSimpleRight`. -/
theorem mulSimpleRight_def (L L' : O) (s : B) :
    mulSimpleRight cs L L' s =
      Finsupp.linearCombination ℤ[T;T⁻¹] fun x : HBasis cs L L' ↦
        let _ := cs.instDecidableIsRightDescent x.1 s
        let _ := Classical.decEq O
        (if h : cs.IsRightDescent x.1 s ∧ monAct L' (cs.simple s) = L' then
          (vInv - v) • stdHOf cs x.1 (by simp [h.2])
        else 0) + stdHOf cs (x.1 * cs.simple s) (by
          rw [cs.mem_monodromyHom_iff, monAct_mul, (cs.mem_monodromyHom_iff L L' x.1).mp x.2]) := by
  rfl

private theorem single_eq_smul_stdHOf {L L' : O} (x : HBasis cs L L') (c : ℤ[T;T⁻¹]) :
    Finsupp.single x c = c • stdHOf cs x.1 x.2 := by
  rw [stdHOf_def, Finsupp.smul_single, smul_eq_mul, mul_one]

private theorem toFinsupp_mulSimpleRight (L L' : O) (s : B) (f : MonodromicHeckeHom cs L L') :
    toFinsupp cs L (monAct L' (cs.simple s)) (mulSimpleRight cs L L' s f) =
      monRightOp cs L s (toFinsupp cs L L' f) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single x c =>
    have hact : monAct L x.1 = L' := (cs.mem_monodromyHom_iff L L' x.1).mp x.2
    rw [single_eq_smul_stdHOf, map_smul, map_smul, map_smul, map_smul]; congr 1
    rw [toFinsupp_stdHOf, mulSimpleRight_def, stdHOf_def, Finsupp.linearCombination_single,
      one_smul, monRightOp_single]
    simp only [map_add, toFinsupp_stdHOf, monAct_mul, hact]
    split_ifs <;> simp

/-- Action of right simple multiplication `mulSimpleRight cs L L' s` when `s` is not a right
descent of `x`. -/
theorem mulSimpleRight_stdHOf_of_not_isRightDescent {L L' : O} {x : W}
    (hx : x ∈ cs.monodromyHom L L') {s : B} (hs : ¬cs.IsRightDescent x s) :
    mulSimpleRight cs L L' s (stdHOf cs x hx) =
      stdHOf cs (x * cs.simple s) (by
        rw [cs.mem_monodromyHom_iff, monAct_mul, (cs.mem_monodromyHom_iff L L' x).mp hx]) := by
  apply toFinsupp_injective cs
  rw [toFinsupp_mulSimpleRight, toFinsupp_stdHOf, toFinsupp_stdHOf,
    monRightOp_single_of_not_isRightDescent cs hs]

/-- Action of right simple multiplication `mulSimpleRight cs L L' s` when `s` is a right descent
of `x` and stabilizes `L'`. -/
theorem mulSimpleRight_stdHOf_of_isRightDescent_of_eq {L L' : O} {x : W}
    (hx : x ∈ cs.monodromyHom L L') {s : B} (hs : cs.IsRightDescent x s)
    (hstab : monAct L' (cs.simple s) = L') :
    mulSimpleRight cs L L' s (stdHOf cs x hx) =
      (vInv - v) • stdHOf cs x (by simpa [hstab] using hx) +
        stdHOf cs (x * cs.simple s) (by
          rw [cs.mem_monodromyHom_iff, monAct_mul, (cs.mem_monodromyHom_iff L L' x).mp hx]) := by
  apply toFinsupp_injective cs
  have hact : monAct L (x * cs.simple s) = monAct L x := by
    rw [monAct_mul, (cs.mem_monodromyHom_iff L L' x).mp hx, hstab]
  simp only [toFinsupp_mulSimpleRight, map_add, map_smul, toFinsupp_stdHOf]
  rw [monRightOp_single]
  simp [hs, hact]

/-- Action of right simple multiplication `mulSimpleRight cs L L' s` when `s` is a right descent
of `x` and does not stabilize `L'`. -/
theorem mulSimpleRight_stdHOf_of_isRightDescent_of_ne {L L' : O} {x : W}
    (hx : x ∈ cs.monodromyHom L L') {s : B} (hs : cs.IsRightDescent x s)
    (hne : monAct L' (cs.simple s) ≠ L') :
    mulSimpleRight cs L L' s (stdHOf cs x hx) =
      stdHOf cs (x * cs.simple s) (by
        rw [cs.mem_monodromyHom_iff, monAct_mul, (cs.mem_monodromyHom_iff L L' x).mp hx]) := by
  apply toFinsupp_injective cs
  have hact : monAct (monAct L x) (cs.simple s) ≠ monAct L x := by
    rw [(cs.mem_monodromyHom_iff L L' x).mp hx]; exact hne
  rw [toFinsupp_mulSimpleRight, toFinsupp_stdHOf, toFinsupp_stdHOf, monRightOp_single, monAct_mul]
  simp [hs, hact]

private noncomputable def mulWordRightHom {L L' L'' : O} (y : W)
    (hy : y ∈ cs.monodromyHom L' L'') :
    MonodromicHeckeHom cs L L' →ₗ[ℤ[T;T⁻¹]] MonodromicHeckeHom cs L L'' where
  toFun f := ofFinsuppSupport cs (monRightAction cs L y (toFinsupp cs L L' f))
    (fun _ hw ↦ mem_monodromyHom_of_monRightAction cs (L' := L') hy
      (fun _ h ↦ mem_monodromyHom_of_toFinsupp_ne_zero cs h) hw)
  map_add' f₁ f₂ := by
    apply toFinsupp_injective cs; simp only [toFinsupp_ofFinsuppSupport, map_add]
  map_smul' c f := by
    apply toFinsupp_injective cs
    simp only [toFinsupp_ofFinsuppSupport, RingHom.id_apply, map_smul]

private theorem toFinsupp_mulWordRightHom {L L' L'' : O} (y : W)
    (hy : y ∈ cs.monodromyHom L' L'') (f : MonodromicHeckeHom cs L L') :
    toFinsupp cs L L'' (mulWordRightHom cs y hy f) =
      monRightAction cs L y (toFinsupp cs L L' f) :=
  toFinsupp_ofFinsuppSupport cs (monRightAction cs L y (toFinsupp cs L L' f))
    (fun _ hw ↦ mem_monodromyHom_of_monRightAction cs (L' := L') hy
      (fun _ h ↦ mem_monodromyHom_of_toFinsupp_ne_zero cs h) hw)

/-- Bilinear composition `heckeComp cs` in the monodromic Hecke algebroid. -/
noncomputable def heckeComp {L L' L'' : O} :
    MonodromicHeckeHom cs L L' →ₗ[ℤ[T;T⁻¹]]
      MonodromicHeckeHom cs L' L'' →ₗ[ℤ[T;T⁻¹]] MonodromicHeckeHom cs L L'' :=
  LinearMap.flip
    (Finsupp.linearCombination ℤ[T;T⁻¹] fun y : HBasis cs L' L'' ↦ mulWordRightHom cs y.1 y.2)

private theorem toFinsupp_comp_stdHOf_right {L L' L'' : O} (f : MonodromicHeckeHom cs L L')
    (y : W) (hy : y ∈ cs.monodromyHom L' L'') :
    toFinsupp cs L L'' (heckeComp cs f (stdHOf cs y hy)) =
      monRightAction cs L y (toFinsupp cs L L' f) := by
  rw [heckeComp, LinearMap.flip_apply, stdHOf_def, Finsupp.linearCombination_single, one_smul,
    toFinsupp_mulWordRightHom]

/-- Right identity law for `heckeComp` with `H_1^{L'}`. -/
@[simp]
theorem heckeComp_stdHOf_one_right {L L' : O} (f : MonodromicHeckeHom cs L L') :
    heckeComp cs f (stdHOf cs 1 (cs.one_mem_monodromyHom L')) = f := by
  apply toFinsupp_injective cs
  rw [toFinsupp_comp_stdHOf_right, monRightAction_one, one_apply_eq_self]

/-- Left identity law for `heckeComp` with `H_1^L`. -/
@[simp]
theorem heckeComp_stdHOf_one_left {L L' : O} (g : MonodromicHeckeHom cs L L') :
    heckeComp cs (stdHOf cs 1 (cs.one_mem_monodromyHom L)) g = g := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add g₁ g₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single y c =>
    rw [single_eq_smul_stdHOf, map_smul]; congr 1
    apply toFinsupp_injective cs
    rw [toFinsupp_comp_stdHOf_right, toFinsupp_stdHOf, toFinsupp_stdHOf,
      monRightAction_apply_single_one]

/-- Ambient `toFinsupp` right unit identity for any proof `h1 : 1 ∈ cs.monodromyHom L' L''`. -/
theorem toFinsupp_comp_stdHOf_one_right {L L' L'' : O}
    (f : MonodromicHeckeHom cs L L') (h1 : (1 : W) ∈ cs.monodromyHom L' L'') :
    toFinsupp cs L L'' (heckeComp cs f (stdHOf cs 1 h1)) = toFinsupp cs L L' f := by
  have hL : L' = L'' := (monAct_one L').symm.trans ((cs.mem_monodromyHom_iff L' L'' 1).mp h1)
  subst hL; rw [heckeComp_stdHOf_one_right]

/-- Ambient `toFinsupp` left unit identity for any proof `h1 : 1 ∈ cs.monodromyHom L L'`. -/
theorem toFinsupp_comp_stdHOf_one_left {L L' L'' : O}
    (h1 : (1 : W) ∈ cs.monodromyHom L L') (g : MonodromicHeckeHom cs L' L'') :
    toFinsupp cs L L'' (heckeComp cs (stdHOf cs 1 h1) g) = toFinsupp cs L' L'' g := by
  have hL : L = L' := (monAct_one L).symm.trans ((cs.mem_monodromyHom_iff L L' 1).mp h1)
  subst hL; rw [heckeComp_stdHOf_one_left]

/-- Right composition with a standard simple generator `H_s^{L'}` agrees with `mulSimpleRight`. -/
@[simp]
theorem heckeComp_simple_right {L L' : O} (f : MonodromicHeckeHom cs L L') (s : B) :
    heckeComp cs f (stdH cs L' (cs.simple s)) = mulSimpleRight cs L L' s f := by
  apply toFinsupp_injective cs
  rw [← stdHOf_monAct, toFinsupp_comp_stdHOf_right, monRightAction_simple,
    toFinsupp_mulSimpleRight]

/-- Right codomain transport `homCast` commutes with `heckeComp`. -/
@[simp]
theorem heckeComp_homCast_right {L L' L₁ L₂ : O} (h : L₁ = L₂)
    (f : MonodromicHeckeHom cs L L') (g : MonodromicHeckeHom cs L' L₁) :
    heckeComp cs f (homCast cs h g) = homCast cs h (heckeComp cs f g) := by
  subst h; rfl

/-- Transport across an intermediate object equality `h : L₁ = L₂` inside `heckeComp`, verified via
`toFinsupp` equality on the right factor. -/
theorem comp_homCast_left_of_toFinsupp {L₀ L₁ L₂ L₃ : O} (h : L₁ = L₂)
    (f : MonodromicHeckeHom cs L₀ L₁) (g₁ : MonodromicHeckeHom cs L₁ L₃)
    (g₂ : MonodromicHeckeHom cs L₂ L₃)
    (hg : toFinsupp cs L₁ L₃ g₁ = toFinsupp cs L₂ L₃ g₂) :
    heckeComp cs (homCast cs h f) g₂ = heckeComp cs f g₁ := by
  subst h
  have : g₁ = g₂ := toFinsupp_injective cs _ _ hg
  subst this; rfl

private theorem mulSimpleRight_comp_stdHOf {L L' L'' : O} (f : MonodromicHeckeHom cs L L')
    (y : W) (hy : y ∈ cs.monodromyHom L' L'') (j : B) :
    mulSimpleRight cs L L'' j (heckeComp cs f (stdHOf cs y hy)) =
      heckeComp cs f (mulSimpleRight cs L' L'' j (stdHOf cs y hy)) := by
  classical
  apply toFinsupp_injective cs
  rw [toFinsupp_mulSimpleRight, toFinsupp_comp_stdHOf_right]
  by_cases hj : cs.IsRightDescent y j
  · let y' := y * cs.simple j
    have hy' : y' ∈ cs.monodromyHom L' (monAct L'' (cs.simple j)) := by
      rw [cs.mem_monodromyHom_iff, monAct_mul, (cs.mem_monodromyHom_iff L' L'' y).mp hy]
    have hnj : ¬cs.IsRightDescent y' j := cs.isRightDescent_iff_not_isRightDescent_mul.mp hj
    have hact_y : monRightAction cs L y = monRightOp cs L j * monRightAction cs L y' := by
      have hy_eq : y = y' * cs.simple j := by simp [y', cs.simple_mul_simple_cancel_right]
      rw [hy_eq]
      exact monRightAction_mul_simple_of_not_isRightDescent cs L hnj
    have hmul := monRightOp_mul_monRightOp_eq_of_mem cs j
      (g := monRightAction cs L y' (toFinsupp cs L L' f))
      (fun _ hw ↦ mem_monodromyHom_of_monRightAction cs hy'
        (fun _ h ↦ mem_monodromyHom_of_toFinsupp_ne_zero cs h) hw)
    have hstab_iff : monAct (monAct L'' (cs.simple j)) (cs.simple j) = monAct L'' (cs.simple j) ↔
        monAct L'' (cs.simple j) = L'' := by
      rw [monAct_simple_simple, eq_comm]
    rw [hact_y, mul_apply_eq_comp, hmul]
    by_cases hstab : monAct L'' (cs.simple j) = L''
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hstab_iff.mpr hstab) h),
        mulSimpleRight_stdHOf_of_isRightDescent_of_eq cs hy hj hstab, map_add, map_smul,
        map_add, map_smul, toFinsupp_comp_stdHOf_right, toFinsupp_comp_stdHOf_right,
        hact_y, mul_apply_eq_comp]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hstab_iff.mp h) hstab),
        mulSimpleRight_stdHOf_of_isRightDescent_of_ne cs hy hj hstab,
        toFinsupp_comp_stdHOf_right]
  · rw [← mul_apply_eq_comp, ← monRightAction_mul_simple_of_not_isRightDescent cs L hj,
      mulSimpleRight_stdHOf_of_not_isRightDescent cs hy hj, toFinsupp_comp_stdHOf_right]

/-- Right multiplication by a simple generator commutes with composition on the left. -/
theorem mulSimpleRight_comp {L L' L'' : O} (f : MonodromicHeckeHom cs L L')
    (g : MonodromicHeckeHom cs L' L'') (j : B) :
    mulSimpleRight cs L L'' j (heckeComp cs f g) =
      heckeComp cs f (mulSimpleRight cs L' L'' j g) := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add g₁ g₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single y c =>
    rw [single_eq_smul_stdHOf, map_smul, map_smul, map_smul, map_smul,
      mulSimpleRight_comp_stdHOf]

/-- Associativity of bilinear composition `heckeComp` in the monodromic Hecke algebroid. -/
theorem comp_assoc {L₁ L₂ L₃ L₄ : O} (f : MonodromicHeckeHom cs L₁ L₂)
    (g : MonodromicHeckeHom cs L₂ L₃) (h : MonodromicHeckeHom cs L₃ L₄) :
    heckeComp cs (heckeComp cs f g) h = heckeComp cs f (heckeComp cs g h) := by
  induction h using Finsupp.induction_linear with
  | zero => simp
  | add h₁ h₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single z c =>
    rcases z with ⟨z, hz⟩
    rw [single_eq_smul_stdHOf, map_smul, map_smul, map_smul]; congr 1
    clear c
    -- Strong induction on Coxeter length `cs.length z` of the rightmost basis index `z`.
    induction hn : cs.length z using Nat.strong_induction_on generalizing L₄ z with
    | _ n ih =>
      by_cases hz1 : z = 1
      · -- Base case: `z = 1` reduces to `heckeComp_stdHOf_one_right`.
        subst hz1
        have hL4 : L₃ = L₄ :=
          (monAct_one L₃).symm.trans ((cs.mem_monodromyHom_iff L₃ L₄ 1).mp hz)
        subst hL4; simp
      -- Inductive step: factor `H_z = mulSimpleRight j (H_{z s_j})` via a right descent `j`.
      obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hz1
      let z' := z * cs.simple j
      have hnj : ¬cs.IsRightDescent z' j := cs.isRightDescent_iff_not_isRightDescent_mul.mp hj
      have hz' : z' ∈ cs.monodromyHom L₃ (monAct L₄ (cs.simple j)) := by
        rw [cs.mem_monodromyHom_iff, monAct_mul, (cs.mem_monodromyHom_iff L₃ L₄ z).mp hz]
      have hlt : cs.length z' < n := by rw [← hn]; exact hj
      have hstep : stdHOf cs z hz =
          homCast cs (monAct_simple_simple cs L₄ j)
            (mulSimpleRight cs L₃ (monAct L₄ (cs.simple j)) j (stdHOf cs z' hz')) := by
        apply toFinsupp_injective cs
        rw [toFinsupp_homCast, mulSimpleRight_stdHOf_of_not_isRightDescent cs hz' hnj,
          toFinsupp_stdHOf, toFinsupp_stdHOf, cs.simple_mul_simple_cancel_right]
      rw [hstep, heckeComp_homCast_right, heckeComp_homCast_right, ← mulSimpleRight_comp,
        ← mulSimpleRight_comp, ih (cs.length z') hlt z' hz' rfl, heckeComp_homCast_right,
        mulSimpleRight_comp]

/-- Composition `H_x^L ∘ H_s^{L · x} = H_{x s}^L` when `s` is not a right descent of `x`. -/
theorem comp_stdH_simple_of_not_isRightDescent (L : O) {x : W} {s : B}
    (hs : ¬cs.IsRightDescent x s) :
    heckeComp cs (stdH cs L x) (stdH cs (monAct L x) (cs.simple s)) =
      homCast cs (monAct_mul L x (cs.simple s)) (stdH cs L (x * cs.simple s)) := by
  rw [heckeComp_simple_right]
  apply toFinsupp_injective cs
  rw [← stdHOf_monAct, mulSimpleRight_stdHOf_of_not_isRightDescent cs _ hs, toFinsupp_homCast,
    toFinsupp_stdHOf, toFinsupp_stdH]

/-- Quadratic composition rule for `H_x^L ∘ H_s^{L · x}` when `s` is a right descent of `x` and
stabilizes `L · x`. -/
theorem comp_stdH_simple_of_isRightDescent_of_eq (L : O) {x : W} {s : B}
    (hs : cs.IsRightDescent x s) (hstab : monAct (monAct L x) (cs.simple s) = monAct L x) :
    heckeComp cs (stdH cs L x) (stdH cs (monAct L x) (cs.simple s)) =
      (vInv - v) • homCast cs hstab.symm (stdH cs L x) +
        homCast cs (monAct_mul L x (cs.simple s)) (stdH cs L (x * cs.simple s)) := by
  rw [heckeComp_simple_right]
  apply toFinsupp_injective cs
  rw [← stdHOf_monAct, mulSimpleRight_stdHOf_of_isRightDescent_of_eq cs _ hs hstab]
  simp [toFinsupp_homCast]

/-- Composition rule `H_x^L ∘ H_s^{L · x} = H_{x s}^L` when `s` is a right descent of `x` and
does not stabilize `L · x`. -/
theorem comp_stdH_simple_of_isRightDescent_of_ne (L : O) {x : W} {s : B}
    (hs : cs.IsRightDescent x s) (hne : monAct (monAct L x) (cs.simple s) ≠ monAct L x) :
    heckeComp cs (stdH cs L x) (stdH cs (monAct L x) (cs.simple s)) =
      homCast cs (monAct_mul L x (cs.simple s)) (stdH cs L (x * cs.simple s)) := by
  rw [heckeComp_simple_right]
  apply toFinsupp_injective cs
  rw [← stdHOf_monAct, mulSimpleRight_stdHOf_of_isRightDescent_of_ne cs _ hs hne,
    toFinsupp_homCast, toFinsupp_stdHOf, toFinsupp_stdH]

/-- Monodromic quadratic relation `H_s^L ∘ H_s^{L · s} = (v⁻¹ - v) H_s^L + H_1^L` when
`L · s = L`. -/
theorem comp_simple_simple_of_eq {L : O} {s : B} (hstab : monAct L (cs.simple s) = L) :
    heckeComp cs (stdH cs L (cs.simple s)) (stdH cs (monAct L (cs.simple s)) (cs.simple s)) =
      (vInv - v) •
          homCast cs (by rw [hstab, hstab] :
              monAct L (cs.simple s) = monAct (monAct L (cs.simple s)) (cs.simple s))
            (stdH cs L (cs.simple s)) +
        stdHOf cs (L := L) (L' := monAct (monAct L (cs.simple s)) (cs.simple s)) 1
          (by simp [← monAct_mul, cs.simple_mul_simple_self]) := by
  have hs : cs.IsRightDescent (cs.simple s) s := by
    simp [CoxeterSystem.IsRightDescent, cs.simple_mul_simple_self]
  rw [comp_stdH_simple_of_isRightDescent_of_eq cs L hs (by rw [hstab, hstab])]
  apply toFinsupp_injective cs; simp [cs.simple_mul_simple_self]

/-- Monodromic quadratic relation `H_s^L ∘ H_s^{L · s} = H_1^L` when `L · s ≠ L`. -/
theorem comp_simple_simple_of_ne {L : O} {s : B} (hne : monAct L (cs.simple s) ≠ L) :
    heckeComp cs (stdH cs L (cs.simple s)) (stdH cs (monAct L (cs.simple s)) (cs.simple s)) =
      stdHOf cs (L := L) (L' := monAct (monAct L (cs.simple s)) (cs.simple s)) 1
        (by simp [← monAct_mul, cs.simple_mul_simple_self]) := by
  have hs : cs.IsRightDescent (cs.simple s) s := by
    simp [CoxeterSystem.IsRightDescent, cs.simple_mul_simple_self]
  have hne' : monAct (monAct L (cs.simple s)) (cs.simple s) ≠ monAct L (cs.simple s) := by
    rw [monAct_simple_simple]; exact ne_comm.mp hne
  rw [comp_stdH_simple_of_isRightDescent_of_ne cs L hs hne']
  apply toFinsupp_injective cs; simp [cs.simple_mul_simple_self]

/-- Length-additive multiplication rule `H_x^L ∘ H_y^{L · x} = H_{x y}^L` whenever
`cs.length (x * y) = cs.length x + cs.length y`. -/
theorem comp_stdH_of_length_add (L : O) {x y : W}
    (hlen : cs.length (x * y) = cs.length x + cs.length y) :
    heckeComp cs (stdH cs L x) (stdH cs (monAct L x) y) =
      homCast cs (monAct_mul L x y) (stdH cs L (x * y)) := by
  obtain ⟨ωx, hx, rfl⟩ := cs.exists_isReduced x
  obtain ⟨ωy, hy, rfl⟩ := cs.exists_isReduced y
  have hred : cs.IsReduced (ωx ++ ωy) := by
    rw [CoxeterSystem.IsReduced, cs.wordProd_append, hlen, hx.eq, hy.eq, List.length_append]
  apply toFinsupp_injective cs
  rw [← stdHOf_monAct cs (monAct L (cs.wordProd ωx)) (cs.wordProd ωy),
    toFinsupp_comp_stdHOf_right, toFinsupp_stdH, toFinsupp_homCast, toFinsupp_stdH,
    ← monRightAction_apply_single_one cs L (cs.wordProd ωx),
    monRightAction_wordProd cs L hx, monRightAction_wordProd cs L hy,
    ← mul_apply_eq_comp, ← monRightWordOp_append, ← monRightAction_wordProd cs L hred,
    monRightAction_apply_single_one, cs.wordProd_append]

/-- Iterated product of standard simple generators along a word `ω : List B` starting at `L`. -/
@[expose] noncomputable def stdWord (L : O) :
    (ω : List B) → MonodromicHeckeHom cs L (monAct L (cs.wordProd ω))
  | [] => homCast cs (by simp) (stdH cs L 1)
  | s :: ω =>
    homCast cs (by simp)
      (heckeComp cs (stdH cs L (cs.simple s)) (stdWord (monAct L (cs.simple s)) ω))

/-- Value of `stdWord cs L` on the empty word `[]`. -/
@[simp]
theorem stdWord_nil (L : O) :
    stdWord cs L [] = homCast cs (by simp) (stdH cs L 1) := by
  rfl

/-- Unfolding recurrence for `stdWord cs L (s :: ω)`. -/
@[simp]
theorem stdWord_cons (L : O) (s : B) (ω : List B) :
    stdWord cs L (s :: ω) =
      homCast cs (by simp)
        (heckeComp cs (stdH cs L (cs.simple s)) (stdWord cs (monAct L (cs.simple s)) ω)) := by
  rfl

/-- Congruence of `toFinsupp (stdWord cs L ω)` under object equality `L₁ = L₂`. -/
theorem toFinsupp_stdWord_congr {L₁ L₂ : O} (h : L₁ = L₂) (ω : List B) :
    toFinsupp cs L₁ (monAct L₁ (cs.wordProd ω)) (stdWord cs L₁ ω) =
      toFinsupp cs L₂ (monAct L₂ (cs.wordProd ω)) (stdWord cs L₂ ω) := by
  subst h; rfl

/-- Multiplicativity of `stdWord` under word concatenation `u ++ w`. -/
theorem stdWord_append (L : O) (u w : List B) :
    stdWord cs L (u ++ w) =
      homCast cs (by simp)
        (heckeComp cs (stdWord cs L u) (stdWord cs (monAct L (cs.wordProd u)) w)) := by
  induction u generalizing L with
  | nil =>
    apply toFinsupp_injective cs
    rw [toFinsupp_homCast]
    have h0 : monAct L (1 : W) = monAct L (cs.wordProd ([] : List B)) := by simp
    rw [stdWord_nil, comp_homCast_left_of_toFinsupp cs h0 (stdH cs L 1)
      (homCast cs (by simp) (stdWord cs (monAct L (1 : W)) w))
      (stdWord cs (monAct L (cs.wordProd [])) w)
      (by rw [toFinsupp_homCast, toFinsupp_stdWord_congr cs h0]),
      ← stdHOf_monAct, toFinsupp_comp_stdHOf_one_left, toFinsupp_homCast]
    exact toFinsupp_stdWord_congr cs (monAct_one L).symm w
  | cons s u ih =>
    apply toFinsupp_injective cs
    rw [toFinsupp_homCast]
    have hsu : monAct (monAct L (cs.simple s)) (cs.wordProd u) =
        monAct L (cs.wordProd (s :: u)) := by simp
    change toFinsupp cs L (monAct L (cs.wordProd ((s :: u) ++ w)))
        (homCast cs (by simp)
          (heckeComp cs (stdH cs L (cs.simple s))
            (stdWord cs (monAct L (cs.simple s)) (u ++ w)))) =
      _
    rw [toFinsupp_homCast, ih (monAct L (cs.simple s)), heckeComp_homCast_right,
      toFinsupp_homCast, ← comp_assoc]
    rw [stdWord_cons cs L s u, comp_homCast_left_of_toFinsupp cs hsu
      (heckeComp cs (stdH cs L (cs.simple s)) (stdWord cs (monAct L (cs.simple s)) u))
      (homCast cs (by rw [hsu])
        (stdWord cs (monAct (monAct L (cs.simple s)) (cs.wordProd u)) w))
      (stdWord cs (monAct L (cs.wordProd (s :: u))) w)
      (by rw [toFinsupp_homCast, toFinsupp_stdWord_congr cs hsu]),
      heckeComp_homCast_right, toFinsupp_homCast]

/-- For a reduced word `ω`, `stdWord cs L ω` collapses to `stdH cs L (cs.wordProd ω)`. -/
theorem stdWord_of_isReduced (L : O) {ω : List B} (hω : cs.IsReduced ω) :
    stdWord cs L ω = stdH cs L (cs.wordProd ω) := by
  induction ω generalizing L with
  | nil => apply toFinsupp_injective cs; simp [stdWord_nil]
  | cons s ω ih =>
    have hω' : cs.IsReduced ω := by simpa using hω.drop 1
    have hlen : cs.length (cs.simple s * cs.wordProd ω) =
        cs.length (cs.simple s) + cs.length (cs.wordProd ω) := by
      rw [← cs.wordProd_cons, hω.eq, hω'.eq, cs.length_simple, List.length_cons, add_comm]
    rw [stdWord_cons, ih (monAct L (cs.simple s)) hω', comp_stdH_of_length_add cs L hlen]
    apply toFinsupp_injective cs; simp [cs.wordProd_cons]

/-- Monodromic braid relation: the two braid-word products along `braidWord M i j` and
`braidWord M j i` coincide. -/
theorem stdWord_braidWord (L : O) (i j : B) :
    stdWord cs L (braidWord M i j) =
      homCast cs (by rw [cs.wordProd_braidWord_eq j i]) (stdWord cs L (braidWord M j i)) := by
  rw [stdWord_of_isReduced cs L (cs.isReduced_braidWord i j),
    stdWord_of_isReduced cs L (cs.isReduced_braidWord j i)]
  apply toFinsupp_injective cs; simp [cs.wordProd_braidWord_eq i j]

end AlgebroidStructure

/-- Wrapper type of objects of the monodromic Hecke algebroid attached to `cs` and `O`. -/
@[ext]
structure MonodromicHeckeAlgebroid {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (O : Type*) [MulAction Wᵐᵒᵖ O] where
  /-- Underlying monodromy parameter in `O`. -/
  obj : O

section AlgebroidCategory

open CategoryTheory

variable {B W O : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [MulAction Wᵐᵒᵖ O]

/-- Reassembling `MonodromicHeckeAlgebroid.mk X.obj` yields `X`. -/
theorem MonodromicHeckeAlgebroid.mk_obj (X : MonodromicHeckeAlgebroid cs O) :
    MonodromicHeckeAlgebroid.mk X.obj = X := by
  rfl

/-- Category structure on `MonodromicHeckeAlgebroid cs O` with composition `heckeComp cs`. -/
noncomputable instance instCategoryMonodromicHeckeAlgebroid :
    CategoryTheory.Category (MonodromicHeckeAlgebroid cs O) where
  Hom X Y := MonodromicHeckeHom cs X.obj Y.obj
  id X := stdHOf cs 1 (cs.one_mem_monodromyHom X.obj)
  comp f g := heckeComp cs f g
  id_comp f := heckeComp_stdHOf_one_left cs f
  comp_id f := heckeComp_stdHOf_one_right cs f
  assoc f g h := comp_assoc cs f g h

/-- Explicit description of the identity morphism `𝟙 X` in `MonodromicHeckeAlgebroid cs O`. -/
theorem MonodromicHeckeAlgebroid.id_eq (X : MonodromicHeckeAlgebroid cs O) :
    (𝟙 X : X ⟶ X) = stdHOf cs 1 (cs.one_mem_monodromyHom X.obj) := by
  rfl

/-- Explicit description of categorical composition `f ≫ g` in `MonodromicHeckeAlgebroid cs O`. -/
theorem MonodromicHeckeAlgebroid.comp_eq {X Y Z : MonodromicHeckeAlgebroid cs O}
    (f : X ⟶ Y) (g : Y ⟶ Z) : f ≫ g = heckeComp cs f g := by
  rfl

/-- Preadditive structure on `MonodromicHeckeAlgebroid cs O`. -/
noncomputable instance instPreadditiveMonodromicHeckeAlgebroid :
    CategoryTheory.Preadditive (MonodromicHeckeAlgebroid cs O) where
  homGroup _ _ := inferInstanceAs (AddCommGroup (MonodromicHeckeHom cs _ _))
  add_comp _ _ _ f₁ f₂ g := LinearMap.congr_fun ((heckeComp cs).map_add f₁ f₂) g
  comp_add _ _ _ f g₁ g₂ := (heckeComp cs f).map_add g₁ g₂

/-- `ℤ[T;T⁻¹]`-linear category structure on `MonodromicHeckeAlgebroid cs O`. -/
noncomputable instance instLinearMonodromicHeckeAlgebroid :
    CategoryTheory.Linear ℤ[T;T⁻¹] (MonodromicHeckeAlgebroid cs O) where
  homModule _ _ := inferInstanceAs (Module ℤ[T;T⁻¹] (MonodromicHeckeHom cs _ _))
  smul_comp _ _ _ c f g := LinearMap.congr_fun ((heckeComp cs).map_smul c f) g
  comp_smul _ _ _ f c g := (heckeComp cs f).map_smul c g

end AlgebroidCategory

end IwahoriHeckeAlgebra
