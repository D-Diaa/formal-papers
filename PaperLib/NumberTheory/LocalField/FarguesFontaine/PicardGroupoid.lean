/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.CentralSimple.ReducedCharpoly
public import PaperLib.NumberTheory.LocalField.FarguesFontaine.VectorBundle
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Basic
public import TauCeti.NumberTheory.LocalField.NormalizedValuation

import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.Quaternion.CentralSimple
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.LocalField.Quaternion.Examples

/-!
# Picard $v$-Groupoids, Two-Term Complex Cohomology, and Banach–Colmez Dualizing Characters

Reusable categorical, homological, and arithmetic infrastructure for Picard $v$-groupoids
$\mathcal{P}(\mathcal{E}^*)$ and Banach–Colmez dualizing complexes on the Fargues–Fontaine curve,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and building on
`PaperLib.NumberTheory.LocalField.FarguesFontaine.VectorBundle`,
`PaperLib.Algebra.CentralSimple.ReducedCharpoly`, `TauCeti.CategoryTheory.Groupoid`, and
`TauCeti.NumberTheory.LocalField.NormalizedValuation`:

1. **Two-term complexes, cohomological shift `[1]`, and adjunction criteria**:
   two-term cochain complexes `twoTermComplex d` supported in degrees `-1` and `0` in an abelian or
   zero-morphism category, canonical shift isomorphisms `shiftOneHomologyNegOneIso`
   ($\mathcal{H}^{-1}(\mathcal{E}[1]) \cong \mathcal{H}^0(\mathcal{E})$) and
   `shiftOneHomologyZeroIso` ($\mathcal{H}^0(\mathcal{E}[1]) \cong \mathcal{H}^1(\mathcal{E})$),
   concentration of single complexes `singleZeroShiftOneHomologyNegOneIso`, and categorical
   fully-faithful pullback / $Rf_! Rf^! \xrightarrow{\sim} \mathrm{id}$ characterizations.
2. **Picard groupoids $\mathcal{P}(\mathcal{E}^*) = [\mathcal{H}^0(\mathcal{E}^*) /
   \mathcal{H}^{-1}(\mathcal{E}^*)]$**:
   the canonical translation action `PicardObj d` and action groupoid `PicardGroupoid d` attached to
   homomorphism $d : H^{-1} \to^+ H^0$, identifying morphisms with elements of $H^{-1}$
   translating $y_1$ to $y_2$, vertex automorphisms with $\ker d$, isomorphism classes with
   $\mathrm{coker}\,d = H^0 / \mathrm{im}\,d$, and specializing at $d = 0$ to classifying stacks
   $[*/H^{-1}]$ (when $H^0 = 0$) and discrete bases $H^0$ (when $H^{-1} = 0$).
3. **Banach–Colmez slope cohomology dimensions and dualizing shifts on `SlopeBundle`**:
   positive, zero, nonnegative, and negative slope-regime predicates on `SlopeBundle`,
   Banach–Colmez $\ell$-dimensions `SlopeBundle.h0Dim` and `SlopeBundle.h1Dim`, Euler–Poincaré
   identity `h0Dim_sub_h1Dim` ($\dim \mathcal{H}^0 - \dim \mathcal{H}^1 = \deg(\mathcal{E})$),
   Picard dimension `picardDim = -deg(E)` and dualizing shift `picardDualizingShift = -2*deg(E)`,
   and $(\mathbb{A}_C^{nr})^\diamond$ degree recurrences under $\lambda \mapsto \lambda \pm 1$.
4. **Local-field norm, reduced-norm characters, and shifted-character dualizing calculus**:
   the $\Lambda^\times$-valued local norm character `localNormChar` extending
   `TauCeti.normalizedValuation` (whenever the residue-field cardinality is a unit in $\Lambda$),
   composition `reducedNormChar` with `TauCeti.Algebra.reducedNormUnits`, matrix determinant and
   opposite-algebra compatibilities, the commutative group `ShiftedCharacter G Λ` of
   degree-shifted characters $\chi[s]$, explicit Banach–Colmez dualizing characters for
   $\mathcal{H}^0(\mathcal{O}(\lambda)^n)$, $[*/\mathcal{H}^0(\mathcal{O}(\lambda)^n)]$, and
   $\mathcal{H}^1(\mathcal{O}(\lambda)^n)$ across $\lambda > 0$, $\lambda = 0$, and $\lambda < 0$,
   and unification in $K_{\mathcal{P}(\mathcal{E}[1])} \cong |\det(\cdot)|[-2\deg(\mathcal{E})]$.

## Main definitions

- `PaperLib.FarguesFontaine.twoTermComplex`,
  `PaperLib.FarguesFontaine.shiftOneHomologyIso`,
  `PaperLib.FarguesFontaine.shiftOneHomologyNegOneIso`,
  `PaperLib.FarguesFontaine.shiftOneHomologyZeroIso`,
  `PaperLib.FarguesFontaine.singleZeroShiftOneHomologyNegOneIso`.
- `PaperLib.FarguesFontaine.PicardObj`, `PaperLib.FarguesFontaine.PicardGroupoid`,
  `PaperLib.FarguesFontaine.PicardGroupoid.of`,
  `PaperLib.FarguesFontaine.PicardGroupoid.homEquiv`,
  `PaperLib.FarguesFontaine.PicardGroupoid.stabilizerMulEquivKer`,
  `PaperLib.FarguesFontaine.PicardGroupoid.autMulEquivKer`,
  `PaperLib.FarguesFontaine.PicardGroupoid.isomorphismClassesEquivQuot`,
  `PaperLib.FarguesFontaine.PicardGroupoid.autMulEquivOfZero`,
  `PaperLib.FarguesFontaine.PicardGroupoid.equivSingleObjOfSubsingleton`,
  `PaperLib.FarguesFontaine.PicardGroupoid.equivDiscreteOfSubsingleton`.
- `PaperLib.FarguesFontaine.SlopeBundle.HasPositiveSlopes`,
  `PaperLib.FarguesFontaine.SlopeBundle.HasZeroSlopes`,
  `PaperLib.FarguesFontaine.SlopeBundle.HasNonnegSlopes`,
  `PaperLib.FarguesFontaine.SlopeBundle.HasNegativeSlopes`,
  `PaperLib.FarguesFontaine.SlopeBundle.h0Dim`,
  `PaperLib.FarguesFontaine.SlopeBundle.h1Dim`,
  `PaperLib.FarguesFontaine.SlopeBundle.picardDim`,
  `PaperLib.FarguesFontaine.SlopeBundle.picardDualizingShift`.
- `PaperLib.FarguesFontaine.localNormChar`, `PaperLib.FarguesFontaine.reducedNormChar`,
  `PaperLib.FarguesFontaine.ShiftedCharacter`,
  `PaperLib.FarguesFontaine.ShiftedCharacter.pureShift`,
  `PaperLib.FarguesFontaine.ShiftedCharacter.comap`,
  `PaperLib.FarguesFontaine.bcH0Pushforward`, `PaperLib.FarguesFontaine.bcH0Pullback`,
  `PaperLib.FarguesFontaine.bcClassifyingPushforward`,
  `PaperLib.FarguesFontaine.bcClassifyingPullback`,
  `PaperLib.FarguesFontaine.bcH1Pushforward`, `PaperLib.FarguesFontaine.bcH1Pullback`.

## Main results

- `PaperLib.FarguesFontaine.isZero_singleZeroShiftOne_homology_zero`,
  `PaperLib.FarguesFontaine.fullyFaithful_of_isIso_unit`,
  `PaperLib.FarguesFontaine.isIso_counit_iff_fullyFaithful`.
- `PaperLib.FarguesFontaine.SlopeBundle.h0Dim_sub_h1Dim`,
  `PaperLib.FarguesFontaine.SlopeBundle.picardDim_eq_h1Dim_sub_h0Dim`,
  `PaperLib.FarguesFontaine.SlopeBundle.picardDualizingShift_eq_decomp`,
  `PaperLib.FarguesFontaine.SlopeBundle.degree_isoclinic_add_one`,
  `PaperLib.FarguesFontaine.SlopeBundle.degree_isoclinic_sub_one`.
- `PaperLib.FarguesFontaine.localNormChar_irreducible`,
  `PaperLib.FarguesFontaine.localNormChar_eq_one_of_valuation_eq_one`,
  `PaperLib.FarguesFontaine.reducedNormChar_matrix`,
  `PaperLib.FarguesFontaine.reducedNormChar_conj`,
  `PaperLib.FarguesFontaine.picardDualizing_isoclinic_eq`,
  `PaperLib.FarguesFontaine.picardDualizing_slopeBundle_factorization`,
  `PaperLib.FarguesFontaine.picardDualizing_three_part_factorization`.

## References

- L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge $p$-adique*,
  Astérisque **406** (2018), 1–382, doi:10.24033/ast.1056.
- P. Colmez and J.-M. Fontaine, *Construction des représentations $p$-adiques semi-stables*,
  Invent. Math. **140** (2000), 1–43, doi:10.1007/s002220000042.
- J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics **67**, Springer-Verlag (1979),
  doi:10.1007/978-1-4757-5673-9.
- J.-P. Serre, *Galois Cohomology*, Springer (1997), doi:10.1007/978-3-642-59141-9.
- J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, Springer (2008),
  doi:10.1007/978-3-540-37889-1.
- J. W. S. Cassels, *Local Fields*, London Mathematical Society Student Texts, Cambridge
  University Press (1986), doi:10.1017/cbo9781139171885.
-/

public section

open scoped BigOperators _root_.Quaternion

namespace PaperLib.FarguesFontaine

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.TauCeti.Algebra _root_.ValuativeRel _root_.IsNonarchimedeanLocalField

/-! ### Section 1: Two-Term Complexes, Shift Identities, and Adjunction Criteria -/

section TwoTermComplexes

variable {C : Type*} [Category C]

section ZeroMorphisms

open ZeroObject

variable [HasZeroMorphisms C] [HasZeroObject C]

/-- A two-term cochain complex $\{\mathcal{E}^{-1} \xrightarrow{d} \mathcal{E}^0\}$ supported in
cohomological degrees `-1` and `0`. -/
@[expose] noncomputable def twoTermComplex {A B : C} (d : A ⟶ B) : CochainComplex C ℤ where
  X i := if i = -1 then A else if i = 0 then B else 0
  d i j :=
    if h : i = -1 ∧ j = 0 then
      eqToHom (by simp [h.1]) ≫ d ≫ eqToHom (by simp [h.2])
    else 0
  shape i j hij := by
    by_cases h : i = -1 ∧ j = 0
    · exfalso; exact hij (by rcases h with ⟨rfl, rfl⟩; decide)
    · simp [h]
  d_comp_d' i j k _ _ := by
    by_cases h₁ : i = -1 ∧ j = 0 <;> by_cases h₂ : j = -1 ∧ k = 0
    · exfalso; omega
    · simp [h₁]
    · simp [h₂]
    · simp [h₁]

@[simp] theorem twoTermComplex_X_neg_one {A B : C} (d : A ⟶ B) :
    (twoTermComplex d).X (-1) = A := rfl

@[simp] theorem twoTermComplex_X_zero {A B : C} (d : A ⟶ B) :
    (twoTermComplex d).X 0 = B := by simp [twoTermComplex]

@[simp] theorem twoTermComplex_X_of_ne {A B : C} (d : A ⟶ B) {i : ℤ}
    (h1 : i ≠ -1) (h0 : i ≠ 0) : (twoTermComplex d).X i = 0 := by simp [twoTermComplex, h1, h0]

@[simp] theorem twoTermComplex_d_neg_one_zero {A B : C} (d : A ⟶ B) :
    (twoTermComplex d).d (-1) 0 = d := by simp [twoTermComplex]

end ZeroMorphisms

section Abelian

variable [Abelian C]

/-- General cohomological shift isomorphism $\mathcal{H}^i(K[1]) \cong \mathcal{H}^{i+1}(K)$ for
any cochain complex `K` in an abelian category. -/
@[expose] noncomputable def shiftOneHomologyIso (K : CochainComplex C ℤ) (i : ℤ) :
    (K⟦(1 : ℤ)⟧).homology i ≅ K.homology (i + 1) :=
  ((HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftIso 1 i (i + 1) (by omega)).app K

/-- Definitional unfolding of `shiftOneHomologyIso`. -/
lemma shiftOneHomologyIso_def (K : CochainComplex C ℤ) (i : ℤ) :
    shiftOneHomologyIso K i =
      ((HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftIso 1 i (i + 1) (by omega)).app K :=
  rfl

/-- Identification $\mathcal{H}^{-1}(\mathcal{E}[1]) \cong \mathcal{H}^0(\mathcal{E})$ for the
shift by `[1]` of a cochain complex. -/
@[expose] noncomputable def shiftOneHomologyNegOneIso (K : CochainComplex C ℤ) :
    (K⟦(1 : ℤ)⟧).homology (-1) ≅ K.homology 0 :=
  shiftOneHomologyIso K (-1) ≪≫ eqToIso (by ring_nf)

/-- Identification $\mathcal{H}^0(\mathcal{E}[1]) \cong \mathcal{H}^1(\mathcal{E})$ for the
shift by `[1]` of a cochain complex. -/
@[expose] noncomputable def shiftOneHomologyZeroIso (K : CochainComplex C ℤ) :
    (K⟦(1 : ℤ)⟧).homology 0 ≅ K.homology 1 :=
  shiftOneHomologyIso K 0 ≪≫ eqToIso (by ring_nf)

/-- For a single object `E` placed in cohomological degree `0`, the `-1`-st cohomology of `E[1]`
recovers `E`: $\mathcal{H}^{-1}(E[1]) \cong E$. -/
@[expose] noncomputable def singleZeroShiftOneHomologyNegOneIso (E : C) :
    (((CochainComplex.singleFunctor C 0).obj E)⟦(1 : ℤ)⟧).homology (-1) ≅ E :=
  shiftOneHomologyNegOneIso ((CochainComplex.singleFunctor C 0).obj E) ≪≫
    HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 E

/-- For a single object `E` placed in cohomological degree `0`, the `0`-th cohomology of `E[1]`
vanishes: $\mathcal{H}^0(E[1]) \cong 0$. -/
theorem isZero_singleZeroShiftOne_homology_zero (E : C) :
    IsZero ((((CochainComplex.singleFunctor C 0).obj E)⟦(1 : ℤ)⟧).homology 0) :=
  IsZero.of_iso
    (HomologicalComplex.isZero_single_obj_homology (.up ℤ) 0 E 1 (by decide))
    (shiftOneHomologyZeroIso ((CochainComplex.singleFunctor C 0).obj E))

end Abelian

section AdjunctionCriteria

variable {D : Type*} [Category D]

/-- When the unit of an adjunction $f^* \dashv f_*$ is an isomorphism, the pullback functor $f^*$
is full and faithful. -/
theorem fullyFaithful_of_isIso_unit {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [IsIso adj.unit] :
    L.Full ∧ L.Faithful :=
  ⟨adj.fullyFaithfulLOfIsIsoUnit.full, adj.fullyFaithfulLOfIsIsoUnit.faithful⟩

/-- The counit adjunction morphism $Rf_! Rf^! A \to A$ is an isomorphism everywhere if and only
if $Rf^!$ is full and faithful. -/
theorem isIso_counit_iff_fullyFaithful {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    IsIso adj.counit ↔ R.Full ∧ R.Faithful := by
  constructor
  · intro _; exact ⟨adj.fullyFaithfulROfIsIsoCounit.full, adj.fullyFaithfulROfIsIsoCounit.faithful⟩
  · rintro ⟨_, _⟩; exact Adjunction.counit_isIso_of_R_fully_faithful adj

end AdjunctionCriteria

end TwoTermComplexes

/-! ### Section 2: Picard Groupoids of Two-Term Cohomology Morphisms -/

section PicardGroupoids

/-- Carrier of objects in the Picard groupoid $\mathcal{P}(\mathcal{E}^*)$ associated to an
additive homomorphism $d : H^{-1} \to^+ H^0$, wrapping elements $y \in H^0$. -/
@[ext]
structure PicardObj {HNeg HZero : Type*} [AddCommGroup HNeg] [AddCommGroup HZero]
    (d : HNeg →+ HZero) where
  /-- Underlying `0`-cohomology element $y \in H^0$. -/
  val : HZero

namespace PicardObj

variable {HNeg HZero : Type*} [AddCommGroup HNeg] [AddCommGroup HZero] (d : HNeg →+ HZero)

/-- Canonical translation action of `Multiplicative HNeg` on `PicardObj d`, given by
$x \cdot y = d(x) + y$. -/
instance instMulAction : MulAction (Multiplicative HNeg) (PicardObj d) where
  smul x y := ⟨d (Multiplicative.toAdd x) + y.val⟩
  one_smul y := by ext; change d 0 + y.val = y.val; simp
  mul_smul x₁ x₂ y := by
    ext
    change d (Multiplicative.toAdd x₁ + Multiplicative.toAdd x₂) + y.val =
      d (Multiplicative.toAdd x₁) + (d (Multiplicative.toAdd x₂) + y.val)
    rw [map_add, add_assoc]

@[simp, grind =] theorem val_smul (x : Multiplicative HNeg) (y : PicardObj d) :
    (x • y).val = d (Multiplicative.toAdd x) + y.val := rfl

@[simp] theorem val_mk (y : HZero) : ({ val := y } : PicardObj d).val = y := rfl

end PicardObj

/-- The Picard groupoid $\mathcal{P}(d) := [H^0 / H^{-1}]$ associated to an additive homomorphism
$d : H^{-1} \to^+ H^0$, realized canonically as
`ActionCategory (Multiplicative HNeg) (PicardObj d)`. -/
abbrev PicardGroupoid {HNeg HZero : Type*} [AddCommGroup HNeg] [AddCommGroup HZero]
    (d : HNeg →+ HZero) :=
  ActionCategory (Multiplicative HNeg) (PicardObj d)

namespace PicardGroupoid

variable {HNeg HZero : Type*} [AddCommGroup HNeg] [AddCommGroup HZero] (d : HNeg →+ HZero)

/-- Embed an element $y \in H^0$ as an object of `PicardGroupoid d`. -/
abbrev of (y : HZero) : PicardGroupoid d :=
  ActionCategory.objEquiv (Multiplicative HNeg) (PicardObj d) ⟨y⟩

/-- Definitional unfolding of `PicardGroupoid.of`. -/
lemma of_def (y : HZero) :
    of d y = ActionCategory.objEquiv (Multiplicative HNeg) (PicardObj d) ⟨y⟩ := rfl

@[simp, grind =] lemma of_back (y : HZero) : (of d y).back = ⟨y⟩ := rfl

/-- Explicit bijection between morphisms `of d y₁ ⟶ of d y₂` in `PicardGroupoid d` and elements
$x \in H^{-1}$ satisfying $d(x) + y_1 = y_2$. -/
@[expose] def homEquiv {y₁ y₂ : HZero} :
    (of d y₁ ⟶ of d y₂) ≃ { x : HNeg // d x + y₁ = y₂ } where
  toFun f := ⟨Multiplicative.toAdd f.hom, congrArg PicardObj.val (ActionCategory.hom_smul f)⟩
  invFun x := Functor.Elements.homMk (Multiplicative.ofAdd x.1) (by
    change (Multiplicative.ofAdd x.1 : Multiplicative HNeg) • (⟨y₁⟩ : PicardObj d) = ⟨y₂⟩
    ext; exact x.2)
  left_inv _ := Functor.Elements.hom_ext rfl
  right_inv _ := Subtype.ext rfl

@[simp, grind =] lemma homEquiv_apply_coe {y₁ y₂ : HZero} (f : of d y₁ ⟶ of d y₂) :
    ((homEquiv d f : { x : HNeg // d x + y₁ = y₂ }) : HNeg) = Multiplicative.toAdd f.hom := rfl

/-- Stabilizer at any object `⟨y⟩ : PicardObj d` equals `Multiplicative d.ker`. -/
@[expose] def stabilizerMulEquivKer (y : HZero) :
    MulAction.stabilizer (Multiplicative HNeg) (⟨y⟩ : PicardObj d) ≃*
      Multiplicative d.ker where
  toFun x := Multiplicative.ofAdd ⟨Multiplicative.toAdd (x : Multiplicative HNeg), by
    have hx : d (Multiplicative.toAdd (x : Multiplicative HNeg)) + y = y :=
      congrArg PicardObj.val x.2
    exact add_right_cancel (b := y) (by simpa using hx)⟩
  invFun x := ⟨Multiplicative.ofAdd ((Multiplicative.toAdd x : d.ker) : HNeg), by
    ext
    change d ((Multiplicative.toAdd x : d.ker) : HNeg) + y = y
    rw [AddMonoidHom.mem_ker.mp (Multiplicative.toAdd x).2, zero_add]⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- The automorphism group of any object `of d y` in `PicardGroupoid d` is multiplicatively
equivalent to `Multiplicative d.ker`. -/
@[expose] noncomputable def autMulEquivKer (y : HZero) :
    Aut (of d y) ≃* Multiplicative d.ker :=
  (ActionCategory.stabilizerMulEquivAut (Multiplicative HNeg) (⟨y⟩ : PicardObj d)).symm.trans
    (stabilizerMulEquivKer d y)

/-- Coarse isomorphism classes of `PicardGroupoid d` are equivalent to the cokernel quotient
$H^0 / \mathrm{im}(d)$. -/
@[expose] noncomputable def isomorphismClassesEquivQuot :
    _root_.Quotient (isIsomorphicSetoid (PicardGroupoid d)) ≃ HZero ⧸ d.range :=
  (ActionCategory.orbitQuotientEquivIsomorphismClasses
    (Multiplicative HNeg) (PicardObj d)).symm.trans
    (Quotient.congr (Equiv.mk PicardObj.val (fun y ↦ ⟨y⟩)
      (fun ⟨_⟩ ↦ rfl) (fun _ ↦ rfl)) (fun ⟨y₁⟩ ⟨y₂⟩ ↦ by
      constructor
      · rintro ⟨x, hx⟩
        rw [QuotientAddGroup.leftRel_apply]
        have h : d (Multiplicative.toAdd x) + y₂ = y₁ := congrArg PicardObj.val hx
        refine ⟨-Multiplicative.toAdd x, ?_⟩
        change d (-Multiplicative.toAdd x) = -y₁ + y₂
        rw [map_neg, ← h]; abel
      · rintro h
        rw [QuotientAddGroup.leftRel_apply] at h
        obtain ⟨x, hx⟩ := h
        refine ⟨Multiplicative.ofAdd (-x), ?_⟩
        ext; change d (-x) + y₂ = y₁
        have hx' : d x = -y₁ + y₂ := hx
        rw [map_neg, hx']; abel))

/-- When $d = 0$ (as for $\mathcal{E}[1]$), the automorphism group of every object in
`PicardGroupoid 0` is `Multiplicative HNeg`. -/
@[expose] noncomputable def autMulEquivOfZero (y : HZero) :
    Aut (of (0 : HNeg →+ HZero) y) ≃* Multiplicative HNeg :=
  (autMulEquivKer (0 : HNeg →+ HZero) y).trans
    { toFun := fun x ↦ Multiplicative.ofAdd ((Multiplicative.toAdd x : (0 : HNeg →+ HZero).ker) :
        HNeg)
      invFun := fun x ↦ Multiplicative.ofAdd ⟨Multiplicative.toAdd x, by simp⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }

/-- When $d = 0$ and $H^0$ is trivial ($\mathcal{H}^1(\mathcal{E}) = *$), `PicardGroupoid 0` is
equivalent to the classifying groupoid `[*/H⁻¹] = SingleObj (Multiplicative HNeg)`. -/
@[expose] noncomputable def equivSingleObjOfSubsingleton [Subsingleton HZero] :
    PicardGroupoid (0 : HNeg →+ HZero) ≌ SingleObj (Multiplicative HNeg) where
  functor :=
    { obj := fun _ ↦ SingleObj.star (Multiplicative HNeg)
      map := fun f ↦ f.hom
      map_id := fun _ ↦ rfl
      map_comp := fun f g ↦ ActionCategory.comp_hom f g }
  inverse :=
    { obj := fun _ ↦ of (0 : HNeg →+ HZero) 0
      map := fun x ↦ Functor.Elements.homMk (x : Multiplicative HNeg) (by
        let g : Multiplicative HNeg := x
        change g • (⟨0⟩ : PicardObj (0 : HNeg →+ HZero)) = ⟨0⟩
        ext; simp)
      map_id := fun _ ↦ Functor.Elements.hom_ext rfl
      map_comp := fun _ _ ↦ Functor.Elements.hom_ext rfl }
  unitIso := NatIso.ofComponents
    (fun X ↦ eqToIso (ActionCategory.back_injective (by ext; exact Subsingleton.elim _ _)))
    (fun {X Y} f ↦ Functor.Elements.hom_ext (by
      dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map, eqToIso]
      rw [ActionCategory.comp_hom, ActionCategory.comp_hom, ActionCategory.eqToHom_hom,
        ActionCategory.eqToHom_hom]
      let g : Multiplicative HNeg := f.hom
      change (1 : Multiplicative HNeg) * g = g * 1
      simp))
  counitIso := Iso.refl _
  functor_unitIso_comp X := by
    dsimp only [NatIso.ofComponents, eqToIso, Iso.refl, NatTrans.id_app, Functor.comp_obj]
    rw [ActionCategory.eqToHom_hom]
    simp; rfl

/-- When $d = 0$ and $H^{-1}$ is trivial ($\mathcal{H}^0(\mathcal{E}) = *$), `PicardGroupoid 0`
is equivalent to the discrete category on $H^0$. -/
@[expose] noncomputable def equivDiscreteOfSubsingleton [Subsingleton HNeg] :
    PicardGroupoid (0 : HNeg →+ HZero) ≌ Discrete HZero where
  functor :=
    { obj := fun X ↦ ⟨X.back.val⟩
      map := fun {X Y} f ↦ Discrete.eqToHom (by
        let g : Multiplicative HNeg := f.hom
        have hs : (g • ActionCategory.back X).val = (ActionCategory.back Y).val :=
          congrArg PicardObj.val (ActionCategory.hom_smul f)
        have _ : Subsingleton (Multiplicative HNeg) := Equiv.subsingleton Multiplicative.toAdd
        have h1 : g = 1 := Subsingleton.elim _ _
        rwa [h1, one_smul] at hs)
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  inverse :=
    { obj := fun y ↦ of (0 : HNeg →+ HZero) y.as
      map := fun {y₁ y₂} f ↦ eqToHom (congrArg (of (0 : HNeg →+ HZero)) (Discrete.eq_of_hom f))
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ Functor.Elements.hom_ext (by
        have _ : Subsingleton (Multiplicative HNeg) := Equiv.subsingleton Multiplicative.toAdd
        exact Subsingleton.elim (α := Multiplicative HNeg) _ _) }
  unitIso := NatIso.ofComponents
    (fun X ↦ eqToIso (ActionCategory.back_injective (by ext; rfl)))
    (fun {X Y} f ↦ Functor.Elements.hom_ext (by
      have _ : Subsingleton (Multiplicative HNeg) := Equiv.subsingleton Multiplicative.toAdd
      exact Subsingleton.elim (α := Multiplicative HNeg) _ _))
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {_ _} _ ↦ Subsingleton.elim _ _)
  functor_unitIso_comp _ := Subsingleton.elim _ _

end PicardGroupoid

end PicardGroupoids

/-! ### Section 3: Slope-Sign Regimes and Banach–Colmez Dimensions on `SlopeBundle` -/

namespace SlopeBundle

noncomputable section

/-- Predicate asserting that every Harder–Narasimhan slope of `E` is strictly positive
($\mathcal{H}^1(\mathcal{E}) = *$ and $\mathcal{E} = \mathcal{E}^{>0}$). -/
@[expose] def HasPositiveSlopes (E : SlopeBundle) : Prop := ∀ lam ∈ E.hnSupport, 0 < lam

/-- Predicate asserting that every Harder–Narasimhan slope of `E` is zero
($\mathcal{E} = \mathcal{E}^{=0} \cong \mathcal{O}_{X_F}^{\oplus r}$). -/
@[expose] def HasZeroSlopes (E : SlopeBundle) : Prop := ∀ lam ∈ E.hnSupport, lam = 0

/-- Predicate asserting that every Harder–Narasimhan slope of `E` is nonnegative
($\mathcal{H}^1(\mathcal{E}) = *$ and $\mathcal{E} = \mathcal{E}^{\ge 0}$). -/
@[expose] def HasNonnegSlopes (E : SlopeBundle) : Prop := ∀ lam ∈ E.hnSupport, 0 ≤ lam

/-- Predicate asserting that every Harder–Narasimhan slope of `E` is strictly negative
($\mathcal{H}^0(\mathcal{E}) = *$ and $\mathcal{E} = \mathcal{E}^{<0}$). -/
@[expose] def HasNegativeSlopes (E : SlopeBundle) : Prop := ∀ lam ∈ E.hnSupport, lam < 0

lemma hasPositiveSlopes_def (E : SlopeBundle) :
    E.HasPositiveSlopes = (∀ lam ∈ E.hnSupport, 0 < lam) := rfl
lemma hasZeroSlopes_def (E : SlopeBundle) :
    E.HasZeroSlopes = (∀ lam ∈ E.hnSupport, lam = 0) := rfl
lemma hasNonnegSlopes_def (E : SlopeBundle) :
    E.HasNonnegSlopes = (∀ lam ∈ E.hnSupport, 0 ≤ lam) := rfl
lemma hasNegativeSlopes_def (E : SlopeBundle) :
    E.HasNegativeSlopes = (∀ lam ∈ E.hnSupport, lam < 0) := rfl

@[grind =] lemma hasPositiveSlopes_iff_posPart_eq_self {E : SlopeBundle} :
    E.HasPositiveSlopes ↔ E.posPart = E := by
  rw [hasPositiveSlopes_def, posPart_def, filterSlopes_eq_self_iff]
@[grind =] lemma hasZeroSlopes_iff_zeroPart_eq_self {E : SlopeBundle} :
    E.HasZeroSlopes ↔ E.zeroPart = E := by
  rw [hasZeroSlopes_def, zeroPart_def, filterSlopes_eq_self_iff]
@[grind =] lemma hasNonnegSlopes_iff_nonnegPart_eq_self {E : SlopeBundle} :
    E.HasNonnegSlopes ↔ E.nonnegPart = E := by
  rw [hasNonnegSlopes_def, nonnegPart_def, filterSlopes_eq_self_iff]
@[grind =] lemma hasNegativeSlopes_iff_negPart_eq_self {E : SlopeBundle} :
    E.HasNegativeSlopes ↔ E.negPart = E := by
  rw [hasNegativeSlopes_def, negPart_def, filterSlopes_eq_self_iff]

theorem hasNonnegSlopes_iff_negPart_eq_zero {E : SlopeBundle} :
    E.HasNonnegSlopes ↔ E.negPart = 0 := by
  rw [hasNonnegSlopes_def, negPart_def, filterSlopes_eq_zero_iff]; simp only [not_lt]

theorem hasNegativeSlopes_iff_nonnegPart_eq_zero {E : SlopeBundle} :
    E.HasNegativeSlopes ↔ E.nonnegPart = 0 := by
  rw [hasNegativeSlopes_def, nonnegPart_def, filterSlopes_eq_zero_iff]; simp only [not_le]

@[simp] lemma hasPositiveSlopes_posPart (E : SlopeBundle) :
    E.posPart.HasPositiveSlopes := fun _ h ↦ (mem_hnSupport_posPart_iff.mp h).1
@[simp] lemma hasZeroSlopes_zeroPart (E : SlopeBundle) :
    E.zeroPart.HasZeroSlopes := fun _ h ↦ (mem_hnSupport_zeroPart_iff.mp h).1
@[simp] lemma hasNonnegSlopes_nonnegPart (E : SlopeBundle) :
    E.nonnegPart.HasNonnegSlopes := fun _ h ↦ (mem_hnSupport_nonnegPart_iff.mp h).1
@[simp] lemma hasNegativeSlopes_negPart (E : SlopeBundle) :
    E.negPart.HasNegativeSlopes := fun _ h ↦ (mem_hnSupport_negPart_iff.mp h).1

theorem hasPositiveSlopes_isoclinic_iff {lam : ℚ} {n : ℕ} (hn : n ≠ 0) :
    (isoclinic lam n).HasPositiveSlopes ↔ 0 < lam := by
  rw [hasPositiveSlopes_def, hnSupport_isoclinic hn]; simp

theorem hasZeroSlopes_isoclinic_iff {lam : ℚ} {n : ℕ} (hn : n ≠ 0) :
    (isoclinic lam n).HasZeroSlopes ↔ lam = 0 := by
  rw [hasZeroSlopes_def, hnSupport_isoclinic hn]; simp

theorem hasNonnegSlopes_isoclinic_iff {lam : ℚ} {n : ℕ} (hn : n ≠ 0) :
    (isoclinic lam n).HasNonnegSlopes ↔ 0 ≤ lam := by
  rw [hasNonnegSlopes_def, hnSupport_isoclinic hn]; simp

theorem hasNegativeSlopes_isoclinic_iff {lam : ℚ} {n : ℕ} (hn : n ≠ 0) :
    (isoclinic lam n).HasNegativeSlopes ↔ lam < 0 := by
  rw [hasNegativeSlopes_def, hnSupport_isoclinic hn]; simp

/-- The $\ell$-dimension $\dim \mathcal{H}^0(\mathcal{E}) = \deg(\mathcal{E}^{>0}) \ge 0$ of
the absolute Banach–Colmez space $\mathcal{H}^0(\mathcal{E})$. -/
@[expose] def h0Dim (E : SlopeBundle) : ℤ := E.posPart.degree

/-- The $\ell$-dimension $\dim \mathcal{H}^1(\mathcal{E}) = -\deg(\mathcal{E}^{<0}) \ge 0$ of
the absolute Banach–Colmez space $\mathcal{H}^1(\mathcal{E})$. -/
@[expose] def h1Dim (E : SlopeBundle) : ℤ := -E.negPart.degree

/-- The virtual $\ell$-dimension $\dim \mathcal{P}(\mathcal{E}[1]) = -\deg(\mathcal{E})$ of the
Picard $v$-groupoid $\mathcal{P}(\mathcal{E}[1])$. -/
@[expose] def picardDim (E : SlopeBundle) : ℤ := -E.degree

/-- The cohomological shift $-2\deg(\mathcal{E})$ appearing in the dualizing complex
$K_{\mathcal{P}(\mathcal{E}[1])} \cong |\det(\cdot)|[-2\deg(\mathcal{E})]$. -/
@[expose] def picardDualizingShift (E : SlopeBundle) : ℤ := -2 * E.degree

lemma h0Dim_def (E : SlopeBundle) : E.h0Dim = E.posPart.degree := rfl
lemma h1Dim_def (E : SlopeBundle) : E.h1Dim = -E.negPart.degree := rfl
lemma picardDim_def (E : SlopeBundle) : E.picardDim = -E.degree := rfl
lemma picardDualizingShift_def (E : SlopeBundle) : E.picardDualizingShift = -2 * E.degree := rfl

@[simp, grind =] lemma h0Dim_zero : (0 : SlopeBundle).h0Dim = 0 := by simp [h0Dim_def]
@[simp, grind =] lemma h1Dim_zero : (0 : SlopeBundle).h1Dim = 0 := by simp [h1Dim_def]
@[simp, grind =] lemma picardDim_zero : (0 : SlopeBundle).picardDim = 0 := by simp [picardDim_def]
@[simp, grind =] lemma picardDualizingShift_zero : (0 : SlopeBundle).picardDualizingShift = 0 := by
  simp [picardDualizingShift_def]

@[simp, grind =] lemma h0Dim_add (E₁ E₂ : SlopeBundle) :
    (E₁ + E₂).h0Dim = E₁.h0Dim + E₂.h0Dim := by simp [h0Dim_def]

@[simp, grind =] lemma h1Dim_add (E₁ E₂ : SlopeBundle) :
    (E₁ + E₂).h1Dim = E₁.h1Dim + E₂.h1Dim := by simp [h1Dim_def]; ring

@[simp, grind =] lemma picardDim_add (E₁ E₂ : SlopeBundle) :
    (E₁ + E₂).picardDim = E₁.picardDim + E₂.picardDim := by simp [picardDim_def]; ring

@[simp, grind =] lemma picardDualizingShift_add (E₁ E₂ : SlopeBundle) :
    (E₁ + E₂).picardDualizingShift = E₁.picardDualizingShift + E₂.picardDualizingShift := by
  simp [picardDualizingShift_def]; ring

theorem h0Dim_nonneg (E : SlopeBundle) : 0 ≤ E.h0Dim := E.degree_posPart_nonneg
theorem h1Dim_nonneg (E : SlopeBundle) : 0 ≤ E.h1Dim := neg_nonneg.mpr E.degree_negPart_nonpos

theorem h0Dim_eq_zero_of_hasNegativeSlopes {E : SlopeBundle} (hE : E.HasNegativeSlopes) :
    E.h0Dim = 0 := by
  rw [h0Dim_def, posPart_def, (filterSlopes_eq_zero_iff _).mpr fun lam hl ↦
    not_lt.mpr (hE lam hl).le, degree_zero]

theorem h1Dim_eq_zero_of_hasNonnegSlopes {E : SlopeBundle} (hE : E.HasNonnegSlopes) :
    E.h1Dim = 0 := by
  rw [h1Dim_def, hasNonnegSlopes_iff_negPart_eq_zero.mp hE, degree_zero, neg_zero]

@[simp, grind =] theorem h0Dim_isoclinic (lam : ℚ) (n : ℕ) :
    (isoclinic lam n).h0Dim = if 0 < lam then (n : ℤ) * lam.num else 0 := by
  rw [h0Dim_def, posPart_isoclinic]; split_ifs with h <;> simp

@[simp, grind =] theorem h1Dim_isoclinic (lam : ℚ) (n : ℕ) :
    (isoclinic lam n).h1Dim = if lam < 0 then -((n : ℤ) * lam.num) else 0 := by
  rw [h1Dim_def, negPart_isoclinic]; split_ifs with h <;> simp

@[simp, grind =] theorem picardDim_isoclinic (lam : ℚ) (n : ℕ) :
    (isoclinic lam n).picardDim = -((n : ℤ) * lam.num) := by simp [picardDim_def]

@[simp, grind =] theorem picardDualizingShift_isoclinic (lam : ℚ) (n : ℕ) :
    (isoclinic lam n).picardDualizingShift = -2 * ((n : ℤ) * lam.num) := by
  simp [picardDualizingShift_def]

/-- Riemann–Roch / Euler–Poincaré dimension identity for Fargues–Fontaine vector bundles:
$\dim \mathcal{H}^0(\mathcal{E}) - \dim \mathcal{H}^1(\mathcal{E}) = \deg(\mathcal{E})$. -/
theorem h0Dim_sub_h1Dim (E : SlopeBundle) : E.h0Dim - E.h1Dim = E.degree := by
  rw [h0Dim_def, h1Dim_def, sub_neg_eq_add, ← degree_eq_posPart_add_negPart]

/-- The virtual $\ell$-dimension of $\mathcal{P}(\mathcal{E}[1])$ equals
$\dim \mathcal{H}^1(\mathcal{E}) - \dim \mathcal{H}^0(\mathcal{E})$. -/
theorem picardDim_eq_h1Dim_sub_h0Dim (E : SlopeBundle) : E.picardDim = E.h1Dim - E.h0Dim := by
  rw [picardDim_def, ← h0Dim_sub_h1Dim]; ring

/-- Factorization of the Picard dualizing shift $-2\deg(\mathcal{E})$ across the three slope-sign
pieces $\mathcal{E}^{<0}$, $\mathcal{E}^{>0}$, and $\mathcal{E}^{=0}$. -/
theorem picardDualizingShift_eq_decomp (E : SlopeBundle) :
    E.picardDualizingShift =
      E.negPart.picardDualizingShift + E.posPart.picardDualizingShift +
        E.zeroPart.picardDualizingShift := by
  conv_lhs => rw [eq_posPart_add_zeroPart_add_negPart E]
  simp only [picardDualizingShift_add]
  ring

/-- Degree shift under $\lambda \mapsto \lambda + 1$ for an isoclinic bundle
$\mathcal{O}(\lambda)^{\oplus n}$, corresponding to the exact sequence
$0 \to \mathcal{O}(\lambda)^n \to \mathcal{O}(\lambda + 1)^n \to i_{\infty *} C^{nr} \to 0$. -/
theorem degree_isoclinic_add_one (lam : ℚ) (n : ℕ) :
    (isoclinic (lam + 1) n).degree =
      (isoclinic lam n).degree + (n : ℤ) * (lam.den : ℤ) := by
  have h1 : isoclinic (lam + 1) n = (isoclinic lam n).twist 1 :=
    (twist_isoclinic lam n 1).symm
  rw [h1, degree_twist, rank_isoclinic]
  push_cast
  ring

/-- Degree shift under $\lambda \mapsto \lambda - 1$ for an isoclinic bundle
$\mathcal{O}(\lambda)^{\oplus n}$. -/
theorem degree_isoclinic_sub_one (lam : ℚ) (n : ℕ) :
    (isoclinic (lam - 1) n).degree =
      (isoclinic lam n).degree - (n : ℤ) * (lam.den : ℤ) := by
  have h := degree_isoclinic_add_one (lam - 1) n
  have hden : (lam - 1).den = lam.den := by
    simpa [sub_eq_add_neg] using Rat.add_intCast_den lam (-1)
  rw [sub_add_cancel, hden] at h
  linarith

end

end SlopeBundle

/-! ### Section 4: Local-Field Norm, Reduced-Norm Characters, and Dualizing Identities -/

section CharactersAndDualizing

noncomputable section

/-- The normalized local-field norm character $|\cdot|_F : F^\times \to^\times \Lambda^\times$,
sending $x \in F^\times$ to $q^{-v_F(x)}$ whenever $q = \# k_F$ is a unit in $\Lambda$. -/
@[expose] def localNormChar (F Λ : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CommRing Λ] (hq : IsUnit (Nat.card 𝓀[F] : Λ)) :
    Fˣ →* Λˣ where
  toFun x := hq.unit ^ (-Multiplicative.toAdd (TauCeti.normalizedValuation F x))
  map_one' := by simp
  map_mul' _ _ := by simp only [map_mul, toAdd_mul, neg_add, zpow_add]

lemma localNormChar_def (F Λ : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CommRing Λ] (hq : IsUnit (Nat.card 𝓀[F] : Λ)) (x : Fˣ) :
    localNormChar F Λ hq x =
      hq.unit ^ (-Multiplicative.toAdd (TauCeti.normalizedValuation F x)) := rfl

@[simp, grind =] theorem localNormChar_apply {F Λ : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CommRing Λ]
    (hq : IsUnit (Nat.card 𝓀[F] : Λ)) (x : Fˣ) :
    (localNormChar F Λ hq x : Λ) =
      ((hq.unit ^ (-Multiplicative.toAdd (TauCeti.normalizedValuation F x)) : Λˣ) : Λ) := rfl

/-- At a uniformizer $\pi$ of $\mathcal{O}_F$, $|\pi|_F = q^{-1}$ in $\Lambda^\times$. -/
theorem localNormChar_irreducible {F Λ : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CommRing Λ] (hq : IsUnit (Nat.card 𝓀[F] : Λ))
    {π : 𝒪[F]} (hπ : Irreducible π) (x : Fˣ) (hx : (x : F) = π) :
    localNormChar F Λ hq x = hq.unit⁻¹ := by
  have hx' : x = Units.mk0 (π : F) (fun h ↦ hπ.ne_zero (Subtype.ext h)) := Units.ext hx
  rw [localNormChar_def, hx', TauCeti.normalizedValuation_irreducible hπ, toAdd_ofAdd,
    zpow_neg_one]

/-- On units of valuation `1` ($\mathcal{O}_F^\times$), the local norm character is trivial. -/
theorem localNormChar_eq_one_of_valuation_eq_one {F Λ : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CommRing Λ]
    (hq : IsUnit (Nat.card 𝓀[F] : Λ)) {x : Fˣ} (hx : valuation F (x : F) = 1) :
    localNormChar F Λ hq x = 1 := by
  rw [localNormChar_def, (TauCeti.normalizedValuation_eq_one_iff x).mpr hx, toAdd_one, neg_zero,
    zpow_zero]

/-- The reduced-norm character $|\mathrm{Nrd}_{A/F}(\cdot)|_F : A^\times \to^\times \Lambda^\times$
of a finite-dimensional central simple $F$-algebra $A$. -/
@[expose] def reducedNormChar (F A Λ : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Ring A] [Algebra F A] [Algebra.IsCentral F A]
    [IsSimpleRing A] [FiniteDimensional F A] [CommRing Λ]
    (hq : IsUnit (Nat.card 𝓀[F] : Λ)) : Aˣ →* Λˣ :=
  (localNormChar F Λ hq).comp (reducedNormUnits F A)

lemma reducedNormChar_def (F A Λ : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Ring A] [Algebra F A] [Algebra.IsCentral F A]
    [IsSimpleRing A] [FiniteDimensional F A] [CommRing Λ]
    (hq : IsUnit (Nat.card 𝓀[F] : Λ)) (a : Aˣ) :
    reducedNormChar F A Λ hq a = localNormChar F Λ hq (reducedNormUnits F A a) := rfl

@[simp, grind =] theorem reducedNormChar_matrix {F Λ : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CommRing Λ]
    (hq : IsUnit (Nat.card 𝓀[F] : Λ)) {n : ℕ} [NeZero n]
    (M : (Matrix (Fin n) (Fin n) F)ˣ) :
    reducedNormChar F (Matrix (Fin n) (Fin n) F) Λ hq M =
      localNormChar F Λ hq (Units.map Matrix.detMonoidHom M) := by
  rw [reducedNormChar_def]; congr 1; ext; simp

@[simp, grind =] theorem reducedNormChar_conj {F A Λ : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Ring A] [Algebra F A]
    [Algebra.IsCentral F A] [IsSimpleRing A] [FiniteDimensional F A] [CommRing Λ]
    (hq : IsUnit (Nat.card 𝓀[F] : Λ)) (u a : Aˣ) :
    reducedNormChar F A Λ hq (u * a * u⁻¹) = reducedNormChar F A Λ hq a := by simp [map_mul]

/-- A $\Lambda$-valued character $\chi : G \to^\times \Lambda^\times$ paired with a cohomological
shift $[s]$ ($s \in \mathbb{Z}$), modeling equivariant invertible objects $\chi[s] \in D([*/G],
\Lambda)$ under derived tensor product. -/
@[ext]
structure ShiftedCharacter (G Λ : Type*) [Group G] [CommRing Λ] where
  /-- Underlying multiplicative character $G \to^\times \Lambda^\times$. -/
  char : G →* Λˣ
  /-- Cohomological shift integer $s$ in $\chi[s]$. -/
  shift : ℤ

namespace ShiftedCharacter

variable {G H Λ : Type*} [Group G] [Group H] [CommRing Λ]

/-- Derived tensor product $\chi_1[s_1] \otimes \chi_2[s_2] = (\chi_1 \cdot \chi_2)[s_1 + s_2]$
on `ShiftedCharacter G Λ`. -/
instance instCommGroup : CommGroup (ShiftedCharacter G Λ) where
  mul x y := ⟨x.char * y.char, x.shift + y.shift⟩
  mul_assoc a b c :=
    ShiftedCharacter.ext (mul_assoc a.char b.char c.char) (add_assoc a.shift b.shift c.shift)
  one := ⟨1, 0⟩
  one_mul x := ShiftedCharacter.ext (one_mul x.char) (zero_add x.shift)
  mul_one x := ShiftedCharacter.ext (mul_one x.char) (add_zero x.shift)
  inv x := ⟨x.char⁻¹, -x.shift⟩
  inv_mul_cancel x := ShiftedCharacter.ext (inv_mul_cancel x.char) (neg_add_cancel x.shift)
  mul_comm x y := ShiftedCharacter.ext (mul_comm x.char y.char) (add_comm x.shift y.shift)

@[simp, grind =] lemma one_char : (1 : ShiftedCharacter G Λ).char = 1 := rfl
@[simp, grind =] lemma one_shift : (1 : ShiftedCharacter G Λ).shift = 0 := rfl
@[simp, grind =] lemma mul_char (x y : ShiftedCharacter G Λ) :
    (x * y).char = x.char * y.char := rfl
@[simp, grind =] lemma mul_shift (x y : ShiftedCharacter G Λ) :
    (x * y).shift = x.shift + y.shift := rfl
@[simp, grind =] lemma inv_char (x : ShiftedCharacter G Λ) : x⁻¹.char = x.char⁻¹ := rfl
@[simp, grind =] lemma inv_shift (x : ShiftedCharacter G Λ) : x⁻¹.shift = -x.shift := rfl

/-- Pure cohomological shift $\Lambda[s]$ with trivial group action. -/
@[expose] def pureShift (s : ℤ) : ShiftedCharacter G Λ := ⟨1, s⟩

@[simp, grind =] lemma pureShift_char (s : ℤ) : (pureShift (G := G) (Λ := Λ) s).char = 1 := rfl
@[simp, grind =] lemma pureShift_shift (s : ℤ) : (pureShift (G := G) (Λ := Λ) s).shift = s := rfl

lemma pureShift_add (s₁ s₂ : ℤ) :
    pureShift (G := G) (Λ := Λ) (s₁ + s₂) = pureShift s₁ * pureShift s₂ := by
  refine ShiftedCharacter.ext ?_ rfl
  exact MonoidHom.ext fun _ ↦ (mul_one (1 : Λˣ)).symm

/-- Pullback of shifted characters along a group homomorphism $\varphi : H \to^\times G$. -/
@[expose] def comap (φ : H →* G) : ShiftedCharacter G Λ →* ShiftedCharacter H Λ where
  toFun x := ⟨x.char.comp φ, x.shift⟩
  map_one' := by ext1 <;> rfl
  map_mul' _ _ := by ext1 <;> rfl

@[simp, grind =] lemma comap_char (φ : H →* G) (x : ShiftedCharacter G Λ) :
    (comap φ x).char = x.char.comp φ := rfl
@[simp, grind =] lemma comap_shift (φ : H →* G) (x : ShiftedCharacter G Λ) :
    (comap φ x).shift = x.shift := rfl

end ShiftedCharacter

section BanachColmezCharacters

variable (F D Λ : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Ring D] [Algebra F D] [Algebra.IsCentral F D]
  [IsSimpleRing D] [FiniteDimensional F D] [CommRing Λ]
  (hq : IsUnit (Nat.card 𝓀[F] : Λ))

/-- Compactly supported cohomology $f_{\lambda,n,!}\Lambda \cong |\mathrm{Nrd}(\cdot)|[-2dn]$ of
$\mathcal{H}^0(\mathcal{O}(\lambda)^n)$ for $\lambda = d/r > 0$. -/
@[expose] def bcH0Pushforward (d : ℤ) (n : ℕ) [NeZero n] :
    ShiftedCharacter (Matrix (Fin n) (Fin n) D)ˣ Λ :=
  ⟨reducedNormChar F (Matrix (Fin n) (Fin n) D) Λ hq, -2 * d * (n : ℤ)⟩

/-- Dualizing complex $f_{\lambda,n}^!\Lambda \cong |\mathrm{Nrd}(\cdot)|^{-1}[2dn]$ of
$\mathcal{H}^0(\mathcal{O}(\lambda)^n)$ for $\lambda = d/r > 0$. -/
@[expose] def bcH0Pullback (d : ℤ) (n : ℕ) [NeZero n] :
    ShiftedCharacter (Matrix (Fin n) (Fin n) D)ˣ Λ :=
  (bcH0Pushforward F D Λ hq d n)⁻¹

/-- Compactly supported cohomology $g_{\lambda,n,!}\Lambda \cong |\mathrm{Nrd}(\cdot)|^{-1}[2dn]$
of the classifying stack $[*/\mathcal{H}^0(\mathcal{O}(\lambda)^n)]$ for $\lambda \ge 0$. -/
@[expose] def bcClassifyingPushforward (d : ℤ) (n : ℕ) [NeZero n] :
    ShiftedCharacter (Matrix (Fin n) (Fin n) D)ˣ Λ :=
  bcH0Pullback F D Λ hq d n

/-- Dualizing complex $g_{\lambda,n}^!\Lambda \cong |\mathrm{Nrd}(\cdot)|[-2dn]$ of the
classifying stack $[*/\mathcal{H}^0(\mathcal{O}(\lambda)^n)]$ for $\lambda \ge 0$. -/
@[expose] def bcClassifyingPullback (d : ℤ) (n : ℕ) [NeZero n] :
    ShiftedCharacter (Matrix (Fin n) (Fin n) D)ˣ Λ :=
  bcH0Pushforward F D Λ hq d n

/-- Compactly supported cohomology $h_{\lambda,n,!}\Lambda \cong |\mathrm{Nrd}(\cdot)|^{-1}[2dn]$
of $\mathcal{H}^1(\mathcal{O}(\lambda)^n)$ for $\lambda = d/r < 0$. -/
@[expose] def bcH1Pushforward (d : ℤ) (n : ℕ) [NeZero n] :
    ShiftedCharacter (Matrix (Fin n) (Fin n) D)ˣ Λ :=
  ⟨(reducedNormChar F (Matrix (Fin n) (Fin n) D) Λ hq)⁻¹, 2 * d * (n : ℤ)⟩

/-- Dualizing complex $h_{\lambda,n}^!\Lambda \cong |\mathrm{Nrd}(\cdot)|[-2dn]$ of
$\mathcal{H}^1(\mathcal{O}(\lambda)^n)$ for $\lambda = d/r < 0$. -/
@[expose] def bcH1Pullback (d : ℤ) (n : ℕ) [NeZero n] :
    ShiftedCharacter (Matrix (Fin n) (Fin n) D)ˣ Λ :=
  (bcH1Pushforward F D Λ hq d n)⁻¹

@[simp, grind =] lemma bcH0Pushforward_char (d : ℤ) (n : ℕ) [NeZero n] :
    (bcH0Pushforward F D Λ hq d n).char =
      reducedNormChar F (Matrix (Fin n) (Fin n) D) Λ hq := rfl

@[simp, grind =] lemma bcH0Pushforward_shift (d : ℤ) (n : ℕ) [NeZero n] :
    (bcH0Pushforward F D Λ hq d n).shift = -2 * d * (n : ℤ) := rfl

@[simp, grind =] lemma bcClassifyingPullback_eq_bcH0Pushforward (d : ℤ) (n : ℕ) [NeZero n] :
    bcClassifyingPullback F D Λ hq d n = bcH0Pushforward F D Λ hq d n := rfl

@[simp, grind =] lemma bcH1Pullback_eq_bcH0Pushforward (d : ℤ) (n : ℕ) [NeZero n] :
    bcH1Pullback F D Λ hq d n = bcH0Pushforward F D Λ hq d n := by
  refine ShiftedCharacter.ext ?_ ?_
  · exact MonoidHom.ext fun g ↦ Units.ext (by simp [bcH1Pullback, bcH1Pushforward, bcH0Pushforward])
  · simp [bcH1Pullback, bcH1Pushforward, bcH0Pushforward]

/-- Slope-translation induction for $(\mathbb{A}_C^{nr})^\diamond$: shifting
$|\mathrm{Nrd}(\cdot)|^{-1}[2(d-r)n]$ by the affine-space dualizing complex $\Lambda[2nr]$ gives
$|\mathrm{Nrd}(\cdot)|^{-1}[2dn]$. -/
theorem bcH0Pullback_step_add (d r : ℤ) (n : ℕ) [NeZero n] :
    bcH0Pullback F D Λ hq (d - r) n *
        ShiftedCharacter.pureShift (2 * (n : ℤ) * r) =
      bcH0Pullback F D Λ hq d n := by
  refine ShiftedCharacter.ext ?_ ?_
  · exact MonoidHom.ext fun g ↦ Units.ext (by simp [bcH0Pullback])
  · simp [bcH0Pullback]; ring

theorem bcH1Pullback_step_add (d r : ℤ) (n : ℕ) [NeZero n] :
    bcH1Pullback F D Λ hq (d + r) n *
        ShiftedCharacter.pureShift (2 * (n : ℤ) * r) =
      bcH1Pullback F D Λ hq d n := by
  refine ShiftedCharacter.ext ?_ ?_
  · exact MonoidHom.ext fun g ↦ Units.ext (by simp [bcH1Pullback, bcH1Pushforward])
  · simp [bcH1Pullback, bcH1Pushforward]; ring

/-- Unified Picard dualizing identity for an isoclinic bundle $\mathcal{O}(\lambda)^{\oplus n}$
($\lambda = d/r$ in lowest terms, $n \ge 1$): both $[*/\mathcal{H}^0(\mathcal{O}(\lambda)^n)]$
(for $\lambda \ge 0$) and $\mathcal{H}^1(\mathcal{O}(\lambda)^n)$ (for $\lambda < 0$) have
dualizing character $|\mathrm{Nrd}_{M_n(D_{-\lambda})/F}(\cdot)|[-2\deg(\mathcal{O}(\lambda)^n)]$.
-/
theorem picardDualizing_isoclinic_eq (d : ℤ) {r : ℕ} (hr : 0 < r)
    (hcop : Nat.Coprime d.natAbs r) (n : ℕ) [NeZero n] :
    bcClassifyingPullback F D Λ hq d n =
        ⟨reducedNormChar F (Matrix (Fin n) (Fin n) D) Λ hq,
          (SlopeBundle.isoclinic (d / r : ℚ) n).picardDualizingShift⟩ ∧
      bcH1Pullback F D Λ hq d n =
        ⟨reducedNormChar F (Matrix (Fin n) (Fin n) D) Λ hq,
          (SlopeBundle.isoclinic (d / r : ℚ) n).picardDualizingShift⟩ := by
  have hnum : ((d : ℚ) / (r : ℚ)).num = d := by
    let q : ℚ := ⟨d, r, hr.ne', hcop⟩
    simpa [q] using congrArg Rat.num (Rat.num_div_den q)
  have hshift :
      (SlopeBundle.isoclinic ((d : ℚ) / (r : ℚ)) n).picardDualizingShift = -2 * d * (n : ℤ) := by
    rw [SlopeBundle.picardDualizingShift_isoclinic, hnum]; ring
  rw [hshift]
  exact ⟨by ext1 <;> rfl, by rw [bcH1Pullback_eq_bcH0Pushforward]; ext1 <;> rfl⟩

end BanachColmezCharacters

/-- General Künneth / direct-sum factorization of $K_{\mathcal{P}(\mathcal{E}[1])} \cong
|\det(\cdot)|[-2\deg(\mathcal{E})]$ over `lam ∈ E.hnSupport`. -/
theorem picardDualizing_slopeBundle_factorization {G Λ : Type*} [Group G] [CommRing Λ]
    (E : SlopeBundle) (block : ℚ → ShiftedCharacter G Λ) (detChar : G →* Λˣ)
    (hchar : (∏ lam ∈ E.hnSupport, (block lam).char) = detChar)
    (hshift : ∀ lam ∈ E.hnSupport,
      (block lam).shift = (SlopeBundle.isoclinic lam (E.multiplicity lam)).picardDualizingShift) :
    (∏ lam ∈ E.hnSupport, block lam) = ⟨detChar, E.picardDualizingShift⟩ := by
  ext1
  · have hm : ∀ s : Finset ℚ, (∏ lam ∈ s, block lam).char = ∏ lam ∈ s, (block lam).char := by
      classical
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.prod_insert ha, ih]
    rw [hm, hchar]
  · have hs : ∀ s : Finset ℚ, (∏ lam ∈ s, block lam).shift = ∑ lam ∈ s, (block lam).shift := by
      classical
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    have hdeg : E.degree =
        ∑ lam ∈ E.hnSupport, (SlopeBundle.isoclinic lam (E.multiplicity lam)).degree := by
      conv_lhs => rw [SlopeBundle.directSum_classification E]
      rw [SlopeBundle.degree_sum]
    rw [hs, Finset.sum_congr rfl hshift]
    simp only [SlopeBundle.picardDualizingShift_def, hdeg, Finset.mul_sum]

/-- Three-part factorization of $K_{\mathcal{P}(\mathcal{E}[1])}$ across
$\mathcal{E}^{<0}$, $\mathcal{E}^{>0}$, and $\mathcal{E}^{=0}$. -/
theorem picardDualizing_three_part_factorization {G Λ : Type*} [Group G] [CommRing Λ]
    (E : SlopeBundle) (detNeg detPos detZero : G →* Λˣ) :
    (⟨detNeg, E.negPart.picardDualizingShift⟩ : ShiftedCharacter G Λ) *
        ⟨detPos, E.posPart.picardDualizingShift⟩ *
        ⟨detZero, E.zeroPart.picardDualizingShift⟩ =
      ⟨detNeg * detPos * detZero, E.picardDualizingShift⟩ := by
  ext1 <;> simp [← SlopeBundle.picardDualizingShift_eq_decomp]

end

end CharactersAndDualizing

/-! ### Section 5: Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/- Concrete `[Nontrivial]` witnesses for Picard groupoids, Banach–Colmez dimensions, and
reduced-norm dualizing characters over $\mathbb{Z}$ and $\mathbb{Q}_2$. -/
example :
    (∃ d : ℤ →+ ℤ,
      Nonempty (Aut (PicardGroupoid.of d 0) ≃* Multiplicative ℤ) ∧
      Nonempty (_root_.Quotient (isIsomorphicSetoid (PicardGroupoid d)) ≃ ℤ)) ∧
    (∃ d : ℤ →+ ℤ,
      Subsingleton (Aut (PicardGroupoid.of d 0)) ∧
      ¬ IsIsomorphic (PicardGroupoid.of d 0) (PicardGroupoid.of d 1)) ∧
    (∃ E : SlopeBundle,
      E.h0Dim = 2 ∧ E.h1Dim = 1 ∧ E.degree = 1 ∧ E.picardDim = -1 ∧
      E.picardDualizingShift = -2 ∧ ¬ E.HasNonnegSlopes ∧ ¬ E.HasNegativeSlopes) ∧
    (∃ (D : Type) (_ : DivisionRing D) (_ : Algebra ℚ_[2] D) (_ : Algebra.IsCentral ℚ_[2] D)
      (_ : FiniteDimensional ℚ_[2] D) (hq : IsUnit (Nat.card 𝓀[ℚ_[2]] : ℚ)) (x : Dˣ),
      deg ℚ_[2] D = 2 ∧ reducedNormChar ℚ_[2] D ℚ hq x = Units.mk0 (1 / 2 : ℚ) (by norm_num)) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨⟨0, ⟨PicardGroupoid.autMulEquivOfZero 0⟩,
    ⟨(PicardGroupoid.isomorphismClassesEquivQuot 0).trans ?_⟩⟩, ?_, ?_, ?_⟩
  · rw [AddMonoidHom.range_zero]; exact (QuotientAddGroup.quotientBot).toEquiv
  · refine ⟨2 • AddMonoidHom.id ℤ, ?_, ?_⟩
    · have hsub : Subsingleton (Multiplicative (2 • AddMonoidHom.id ℤ).ker) := by
        refine ⟨fun a b ↦ Multiplicative.toAdd.injective (Subtype.ext ?_)⟩
        have ha := (Multiplicative.toAdd a).2
        have hb := (Multiplicative.toAdd b).2
        simp only [AddMonoidHom.mem_ker, AddMonoidHom.smul_apply, AddMonoidHom.id_apply,
          nsmul_eq_mul, Nat.cast_ofNat, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at ha hb
        exact ha.trans hb.symm
      exact Equiv.subsingleton (PicardGroupoid.autMulEquivKer (2 • AddMonoidHom.id ℤ) 0).toEquiv
    · intro ⟨e⟩
      have hx := (PicardGroupoid.homEquiv (2 • AddMonoidHom.id ℤ) e.hom).2
      simp only [AddMonoidHom.smul_apply, AddMonoidHom.id_apply, nsmul_eq_mul,
        Nat.cast_ofNat, add_zero] at hx
      omega
  · refine ⟨SlopeBundle.isoclinic (1 / 2) 2 + SlopeBundle.isoclinic (-1 / 3) 1,
      by norm_num [SlopeBundle.h0Dim_add, SlopeBundle.h0Dim_isoclinic],
      by norm_num [SlopeBundle.h1Dim_add, SlopeBundle.h1Dim_isoclinic],
      by norm_num [SlopeBundle.degree_add, SlopeBundle.degree_isoclinic],
      by norm_num [SlopeBundle.picardDim_add, SlopeBundle.picardDim_isoclinic],
      by norm_num [SlopeBundle.picardDualizingShift_add,
        SlopeBundle.picardDualizingShift_isoclinic],
      fun h ↦ by
        have hle := h (-1 / 3) (by
          rw [SlopeBundle.hnSupport_add, SlopeBundle.hnSupport_isoclinic Nat.one_ne_zero]; simp)
        norm_num at hle,
      fun h ↦ by
        have hlt := h (1 / 2) (by
          rw [SlopeBundle.hnSupport_add, SlopeBundle.hnSupport_isoclinic (by decide)]; simp)
        norm_num at hlt⟩
  · let instDiv : DivisionRing ℍ[ℚ_[2], (2 : ℚ_[2]), (5 : ℚ_[2])] :=
      DivisionRing.ofIsUnitOrEqZero fun x ↦ by
        by_cases hx : x = 0
        · exact Or.inr hx
        · exact Or.inl (TauCeti.isUnit_of_ne_zero_two_five_padicTwo hx)
    let instCent : Algebra.IsCentral ℚ_[2] ℍ[ℚ_[2], (2 : ℚ_[2]), (5 : ℚ_[2])] :=
      TauCeti.QuaternionAlgebra.isCentral_of_j_sq_ne_zero_or_discr_ne_zero (Or.inl (by norm_num))
    let hq : IsUnit (Nat.card 𝓀[ℚ_[2]] : ℚ) := by
      rw [Padic.natCard_residueField]; exact isUnit_iff_ne_zero.mpr (by norm_num)
    let iQ : ℍ[ℚ_[2], (2 : ℚ_[2]), (5 : ℚ_[2])] := ⟨0, 1, 0, 0⟩
    have hiQ : iQ ≠ 0 := fun h ↦ one_ne_zero (congrArg QuaternionAlgebra.imI h)
    let xQ : ℍ[ℚ_[2], (2 : ℚ_[2]), (5 : ℚ_[2])]ˣ :=
      (TauCeti.isUnit_of_ne_zero_two_five_padicTwo hiQ).unit
    refine ⟨ℍ[ℚ_[2], (2 : ℚ_[2]), (5 : ℚ_[2])], instDiv, inferInstance, instCent, inferInstance,
      hq, xQ, deg_eq_of_finrank_eq_sq (by rw [_root_.QuaternionAlgebra.finrank_eq_four]; norm_num),
      ?_⟩
    have hnrd : reducedNorm ℚ_[2] ℍ[ℚ_[2], (2 : ℚ_[2]), (5 : ℚ_[2])] iQ = -2 := by
      rw [reducedNorm_quaternionAlgebra, _root_.QuaternionAlgebra.normForm_apply_coordinates]
      simp [iQ]
    have hval : TauCeti.normalizedValuation ℚ_[2]
        (reducedNormUnits ℚ_[2] ℍ[ℚ_[2], (2 : ℚ_[2]), (5 : ℚ_[2])] xQ) =
        Multiplicative.ofAdd 1 := by
      have hu : reducedNormUnits ℚ_[2] ℍ[ℚ_[2], (2 : ℚ_[2]), (5 : ℚ_[2])] xQ =
          -(Units.mk0 (2 : ℚ_[2]) (by norm_num)) :=
        Units.ext (by simpa [val_reducedNormUnits, xQ] using hnrd)
      rw [hu, TauCeti.normalizedValuation_neg]
      simpa using TauCeti.normalizedValuation_irreducible (K := ℚ_[2])
        (TauCeti.Padic.irreducible_natCast_self 2)
    have hqu : hq.unit = Units.mk0 (2 : ℚ) (by norm_num) := Units.ext (by
      change (Nat.card 𝓀[ℚ_[2]] : ℚ) = 2; rw [Padic.natCard_residueField]; norm_num)
    apply Units.ext
    rw [reducedNormChar_def, localNormChar_apply, hval, toAdd_ofAdd, hqu]
    norm_num

end Witnesses

end PaperLib.FarguesFontaine
