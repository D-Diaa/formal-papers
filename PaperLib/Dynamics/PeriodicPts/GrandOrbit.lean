/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.PeriodicPts.SemigroupPreperiodic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Data.Finset.Basic

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Abel

/-!
# Grand Orbits of Endomorphism Semigroups, Left Ore Partitions, and Subgroup-Coset Return Sets

This module develops grand orbits of discrete endomorphism semigroups
(`PaperLib.Dynamics.SameGrandOrbit`, `PaperLib.Dynamics.grandOrbit`), left Ore endomorphism
semigroups (`PaperLib.Dynamics.IsLeftOreSemigroup`) under which grand orbits form an equivalence
relation and partition the phase space, explicit realizations for commuting endomorphism families
and affine homothety-translation semigroups on modules over commutative domains
(`PaperLib.Dynamics.homothetySubmoduleGen`), non-Ore transitivity sharpness on a three-element
phase space (`PaperLib.Dynamics.nonOreWitnessGen`), and shifted subgroup-coset subsets of
$\mathbb{N}^r$ (`PaperLib.Dynamics.natSubgroupCoset`,
`PaperLib.Dynamics.IsFiniteUnionNatSubgroupCoset`) governing return-time sets of commuting
multi-endomorphism systems (`PaperLib.Dynamics.commutingReturnSet`).

## Main definitions

- `PaperLib.Dynamics.SameGrandOrbit`, `PaperLib.Dynamics.grandOrbit`: grand-orbit relation and
  grand-orbit set $\{y \in V \mid \exists u, v,\, \Phi_\varphi(u)(x) = \Phi_\varphi(v)(y)\}$ of a
  generator family $\varphi : \alpha \to V \to V$.
- `PaperLib.Dynamics.IsLeftOreSemigroup`, `PaperLib.Dynamics.grandOrbitSetoid`: left Ore
  common-multiple condition on `Dynamics.generatedSemigroup` and induced grand-orbit setoid.
- `PaperLib.Dynamics.homothetySubmoduleGen`: semigroup generators on an $R$-module $M$ given by
  nonzero scalar homotheties and translations from a submodule $\Lambda \le M$.
- `PaperLib.Dynamics.nonOreWitnessGen`: finite sharpness generator family on `Fin 3` witnessing
  failure of grand-orbit transitivity without the left Ore property.
- `PaperLib.Dynamics.natSubgroupCoset`, `PaperLib.Dynamics.IsFiniteUnionNatSubgroupCoset`:
  Bell–Ghioca–Tucker shifted subgroup-coset subsets $\gamma + (H \cap \mathbb{N}^r) \subseteq
  \mathbb{N}^r$ and finite unions thereof.
- `PaperLib.Dynamics.commutingIter`, `PaperLib.Dynamics.commutingReturnSet`: multi-iterate
  operator $(\Phi_0^{[n_0]} \circ \cdots \circ \Phi_{r-1}^{[n_{r-1}]})(\alpha)$ and return-time
  set in $\mathbb{N}^r$.

## Main results

- `PaperLib.Dynamics.SameGrandOrbit.trans_of_isLeftOreSemigroup`,
  `PaperLib.Dynamics.equivalence_sameGrandOrbit`,
  `PaperLib.Dynamics.grandOrbit_eq_grandOrbit_iff`,
  `PaperLib.Dynamics.disjoint_grandOrbit_of_notMem`: equivalence and partition properties of grand
  orbits under `PaperLib.Dynamics.IsLeftOreSemigroup`.
- `PaperLib.Dynamics.evalWord_comp_comm`, `PaperLib.Dynamics.isLeftOreSemigroup_of_commute`:
  pairwise commutativity of generators implies the left Ore condition.
- `PaperLib.Dynamics.not_trans_sameGrandOrbit_nonOreWitnessGen`,
  `PaperLib.Dynamics.not_isLeftOreSemigroup_nonOreWitnessGen`: non-Ore transitivity sharpness on
  `Fin 3`.
- `PaperLib.Dynamics.mem_generatedSemigroup_homothetySubmoduleGen_iff`,
  `PaperLib.Dynamics.isLeftOreSemigroup_homothetySubmoduleGen`,
  `PaperLib.Dynamics.sameGrandOrbit_homothetySubmoduleGen_iff`: affine dilation characterization,
  left Ore property, and linear-relation grand-orbit criterion for
  `PaperLib.Dynamics.homothetySubmoduleGen`.
- `PaperLib.Dynamics.IsFiniteUnionNatSubgroupCoset.of_finite`,
  `PaperLib.Dynamics.isFiniteUnionNatSubgroupCoset_iUnion`,
  `PaperLib.Dynamics.commutingIter_add_of_commute`,
  `PaperLib.Dynamics.isFiniteUnionNatSubgroupCoset_commutingReturnSet_of_finite`: closure
  properties of shifted subgroup cosets, finite-set inclusion, additive iteration law for commuting
  tuples, and finite return-time membership.

## References

- J. P. Bell, D. Ghioca, and T. J. Tucker, *The Dynamical Mordell-Lang Conjecture* (2016),
  Mathematical Surveys and Monographs 210, American Mathematical Society, Providence, RI, Question
  3.6.0.1.
- J. M. Howie, *Fundamentals of Semigroup Theory* (1995), London Mathematical Society Monographs,
  New Series 12, Oxford University Press, Ch. 1, ISBN 0-19-851194-9.
- [T. Y. Lam, *Lectures on Modules and Rings*][lam_1999] (1999), Graduate Texts in Mathematics 189,
  Springer New York, NY, Section 10, doi:10.1007/978-1-4612-0525-8.
- [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. I, Sections 2--5,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
- Ø. Ore, *Linear equations in non-commutative fields* (1931), Annals of Mathematics 32(3),
  463--477, Section 1.

## Tags

grand orbit, left Ore semigroup, endomorphism semigroup, homothety translation, subgroup coset,
Dynamical Mordell-Lang
-/

public section

namespace PaperLib.Dynamics

open _root_.Dynamics

section GrandOrbit

variable {V α : Type*}

/-- Two points $x, y \in V$ lie in the same grand orbit of a generator family
$\varphi : \alpha \to V \to V$ if some pair of words $u, v \in \mathrm{List}\,\alpha$ satisfies
$\mathrm{evalWord}\,\varphi\,u\,x = \mathrm{evalWord}\,\varphi\,v\,y$. -/
@[expose] def SameGrandOrbit (φ : α → V → V) (x y : V) : Prop :=
  ∃ u v : List α, evalWord φ u x = evalWord φ v y

/-- Definitional equality for `PaperLib.Dynamics.SameGrandOrbit`. -/
lemma sameGrandOrbit_def (φ : α → V → V) (x y : V) :
    SameGrandOrbit φ x y = ∃ u v : List α, evalWord φ u x = evalWord φ v y :=
  rfl

/-- Logical characterization of `PaperLib.Dynamics.SameGrandOrbit`. -/
theorem sameGrandOrbit_iff (φ : α → V → V) (x y : V) :
    SameGrandOrbit φ x y ↔ ∃ u v : List α, evalWord φ u x = evalWord φ v y :=
  Iff.rfl

/-- Characterization of `PaperLib.Dynamics.SameGrandOrbit` in terms of
`Dynamics.generatedSemigroup`. -/
theorem sameGrandOrbit_iff_generatedSemigroup (φ : α → V → V) (x y : V) :
    SameGrandOrbit φ x y ↔
      ∃ f ∈ generatedSemigroup φ, ∃ g ∈ generatedSemigroup φ, f x = g y := by
  constructor
  · rintro ⟨u, v, huv⟩
    exact ⟨evalWord φ u, evalWord_mem_generatedSemigroup φ u,
      evalWord φ v, evalWord_mem_generatedSemigroup φ v, huv⟩
  · rintro ⟨f, ⟨u, rfl⟩, g, ⟨v, rfl⟩, huv⟩
    exact ⟨u, v, huv⟩

/-- The grand orbit $GO_\varphi(x) = \{y \in V \mid \mathrm{SameGrandOrbit}\,\varphi\,x\,y\}$ of
$x \in V$ under the semigroup generated by $\varphi : \alpha \to V \to V$. -/
@[expose] def grandOrbit (φ : α → V → V) (x : V) : Set V :=
  {y | SameGrandOrbit φ x y}

/-- Definitional equality for `PaperLib.Dynamics.grandOrbit`. -/
lemma grandOrbit_def (φ : α → V → V) (x : V) :
    grandOrbit φ x = {y | SameGrandOrbit φ x y} :=
  rfl

/-- Membership characterization for `PaperLib.Dynamics.grandOrbit`. -/
@[simp, grind =]
theorem mem_grandOrbit_iff (φ : α → V → V) (x y : V) :
    y ∈ grandOrbit φ x ↔ SameGrandOrbit φ x y :=
  Iff.rfl

/-- Reflexivity of `PaperLib.Dynamics.SameGrandOrbit`. -/
theorem SameGrandOrbit.refl (φ : α → V → V) (x : V) : SameGrandOrbit φ x x :=
  ⟨[], [], rfl⟩

/-- Symmetry of `PaperLib.Dynamics.SameGrandOrbit`. -/
theorem SameGrandOrbit.symm {φ : α → V → V} {x y : V} (h : SameGrandOrbit φ x y) :
    SameGrandOrbit φ y x := by
  rcases h with ⟨u, v, huv⟩
  exact ⟨v, u, huv.symm⟩

/-- Every point belongs to its own grand orbit. -/
theorem self_mem_grandOrbit (φ : α → V → V) (x : V) : x ∈ grandOrbit φ x :=
  SameGrandOrbit.refl φ x

/-- Every grand orbit is nonempty (witnessed by its basepoint). -/
theorem grandOrbit_nonempty (φ : α → V → V) (x : V) : (grandOrbit φ x).Nonempty :=
  ⟨x, self_mem_grandOrbit φ x⟩

/-- Symmetry of grand-orbit membership: $y \in GO_\varphi(x) \iff x \in GO_\varphi(y)$. -/
theorem mem_grandOrbit_comm (φ : α → V → V) (x y : V) :
    y ∈ grandOrbit φ x ↔ x ∈ grandOrbit φ y :=
  ⟨SameGrandOrbit.symm, SameGrandOrbit.symm⟩

/-- Every composite word image `evalWord φ u x` belongs to `grandOrbit φ x`. -/
theorem evalWord_mem_grandOrbit (φ : α → V → V) (u : List α) (x : V) :
    evalWord φ u x ∈ grandOrbit φ x :=
  ⟨u, [], rfl⟩

/-- The forward semigroup orbit `semigroupOrbit φ x` is contained in `grandOrbit φ x`. -/
theorem semigroupOrbit_subset_grandOrbit (φ : α → V → V) (x : V) :
    semigroupOrbit φ x ⊆ grandOrbit φ x := by
  rintro y ⟨u, rfl⟩
  exact evalWord_mem_grandOrbit φ u x

/-- Applying any generator $\varphi(i)$ stays in the grand orbit of $x$. -/
theorem apply_mem_grandOrbit (φ : α → V → V) (i : α) (x : V) :
    φ i x ∈ grandOrbit φ x :=
  ⟨[i], [], rfl⟩

/-- Every point $x$ lies in the grand orbit of $\varphi(i)(x)$. -/
theorem mem_grandOrbit_apply (φ : α → V → V) (i : α) (x : V) :
    x ∈ grandOrbit φ (φ i x) :=
  (apply_mem_grandOrbit φ i x).symm

/-- A generator family $\varphi : \alpha \to V \to V$ generates a **left Ore semigroup** if every
pair of maps $f, g \in \mathrm{generatedSemigroup}\,\varphi$ admits common left multiples
$u \circ f = v \circ g$ with $u, v \in \mathrm{generatedSemigroup}\,\varphi$. -/
@[expose] def IsLeftOreSemigroup (φ : α → V → V) : Prop :=
  ∀ f ∈ generatedSemigroup φ, ∀ g ∈ generatedSemigroup φ,
    ∃ u ∈ generatedSemigroup φ, ∃ v ∈ generatedSemigroup φ, u ∘ f = v ∘ g

/-- Definitional equality for `PaperLib.Dynamics.IsLeftOreSemigroup`. -/
lemma isLeftOreSemigroup_def (φ : α → V → V) :
    IsLeftOreSemigroup φ =
      (∀ f ∈ generatedSemigroup φ, ∀ g ∈ generatedSemigroup φ,
        ∃ u ∈ generatedSemigroup φ, ∃ v ∈ generatedSemigroup φ, u ∘ f = v ∘ g) :=
  rfl

/-- Logical characterization of `PaperLib.Dynamics.IsLeftOreSemigroup`. -/
theorem isLeftOreSemigroup_iff (φ : α → V → V) :
    IsLeftOreSemigroup φ ↔
      ∀ f ∈ generatedSemigroup φ, ∀ g ∈ generatedSemigroup φ,
        ∃ u ∈ generatedSemigroup φ, ∃ v ∈ generatedSemigroup φ, u ∘ f = v ∘ g :=
  Iff.rfl

/-- Under `PaperLib.Dynamics.IsLeftOreSemigroup`, `PaperLib.Dynamics.SameGrandOrbit` is
transitive. -/
theorem SameGrandOrbit.trans_of_isLeftOreSemigroup {φ : α → V → V}
    (hOre : IsLeftOreSemigroup φ) {x y z : V}
    (hxy : SameGrandOrbit φ x y) (hyz : SameGrandOrbit φ y z) :
    SameGrandOrbit φ x z := by
  rw [sameGrandOrbit_iff_generatedSemigroup] at hxy hyz ⊢
  rcases hxy with ⟨f₁, hf₁, g₁, hg₁, h1⟩
  rcases hyz with ⟨f₂, hf₂, g₂, hg₂, h2⟩
  obtain ⟨u, hu, v, hv, huv⟩ := hOre g₁ hg₁ f₂ hf₂
  refine ⟨u ∘ f₁, comp_mem_generatedSemigroup hu hf₁,
    v ∘ g₂, comp_mem_generatedSemigroup hv hg₂, ?_⟩
  calc (u ∘ f₁) x = u (g₁ y) := by simp only [Function.comp_apply, h1]
    _ = (v ∘ f₂) y := congrFun huv y
    _ = (v ∘ g₂) z := by simp only [Function.comp_apply, h2]

/-- Under `PaperLib.Dynamics.IsLeftOreSemigroup`, `PaperLib.Dynamics.SameGrandOrbit` is an
equivalence relation. -/
theorem equivalence_sameGrandOrbit {φ : α → V → V} (hOre : IsLeftOreSemigroup φ) :
    Equivalence (SameGrandOrbit φ) :=
  ⟨SameGrandOrbit.refl φ, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans_of_isLeftOreSemigroup hOre h₂⟩

/-- Setoid of grand orbits attached to a left Ore generator family $\varphi$. -/
@[expose] def grandOrbitSetoid {φ : α → V → V} (hOre : IsLeftOreSemigroup φ) : Setoid V where
  r := SameGrandOrbit φ
  iseqv := equivalence_sameGrandOrbit hOre

/-- Relation characterization for `PaperLib.Dynamics.grandOrbitSetoid`. -/
@[simp]
theorem grandOrbitSetoid_rel {φ : α → V → V} (hOre : IsLeftOreSemigroup φ) (x y : V) :
    (grandOrbitSetoid hOre).r x y ↔ SameGrandOrbit φ x y :=
  Iff.rfl

/-- Under `PaperLib.Dynamics.IsLeftOreSemigroup`, two grand orbits coincide iff one basepoint
belongs to the other's grand orbit. -/
theorem grandOrbit_eq_grandOrbit_iff {φ : α → V → V} (hOre : IsLeftOreSemigroup φ) {x y : V} :
    grandOrbit φ x = grandOrbit φ y ↔ y ∈ grandOrbit φ x := by
  constructor
  · intro heq
    rw [heq]
    exact self_mem_grandOrbit φ y
  · intro hxy
    ext z
    exact ⟨fun hxz ↦ hxy.symm.trans_of_isLeftOreSemigroup hOre hxz,
      fun hyz ↦ hxy.trans_of_isLeftOreSemigroup hOre hyz⟩

/-- Under `PaperLib.Dynamics.IsLeftOreSemigroup`, distinct grand orbits are disjoint. -/
theorem disjoint_grandOrbit_of_notMem {φ : α → V → V} (hOre : IsLeftOreSemigroup φ) {x y : V}
    (hnot : y ∉ grandOrbit φ x) :
    Disjoint (grandOrbit φ x) (grandOrbit φ y) :=
  Set.disjoint_left.mpr fun _ hzx hzy ↦
    hnot (hzx.trans_of_isLeftOreSemigroup hOre hzy.symm)

private lemma gen_comp_evalWord_comm {φ : α → V → V}
    (hcomm : ∀ i j, φ i ∘ φ j = φ j ∘ φ i) (i : α) :
    ∀ v : List α, φ i ∘ evalWord φ v = evalWord φ v ∘ φ i
  | [] => rfl
  | j :: v => by
    rw [evalWord_cons, ← Function.comp_assoc, hcomm i j, Function.comp_assoc,
      gen_comp_evalWord_comm hcomm i v, Function.comp_assoc]

/-- Pairwise commuting generators produce pairwise commuting composite words. -/
theorem evalWord_comp_comm {φ : α → V → V} (hcomm : ∀ i j, φ i ∘ φ j = φ j ∘ φ i) :
    ∀ u v : List α, evalWord φ u ∘ evalWord φ v = evalWord φ v ∘ evalWord φ u
  | [], _ => rfl
  | i :: u, v => by
    rw [evalWord_cons, Function.comp_assoc, evalWord_comp_comm hcomm u v,
      ← Function.comp_assoc, gen_comp_evalWord_comm hcomm i v, Function.comp_assoc]

/-- Every pairwise commuting generator family satisfies `PaperLib.Dynamics.IsLeftOreSemigroup`. -/
theorem isLeftOreSemigroup_of_commute {φ : α → V → V}
    (hcomm : ∀ i j, φ i ∘ φ j = φ j ∘ φ i) :
    IsLeftOreSemigroup φ := by
  rintro f ⟨u, rfl⟩ g ⟨v, rfl⟩
  exact ⟨evalWord φ v, evalWord_mem_generatedSemigroup φ v,
    evalWord φ u, evalWord_mem_generatedSemigroup φ u, evalWord_comp_comm hcomm v u⟩

/-- Two-generator family on `Fin 3` witnessing non-transitivity of `SameGrandOrbit` when the left
Ore property fails: `false` maps `(0, 1, 2) ↦ (0, 0, 2)` and `true` maps `(0, 1, 2) ↦ (0, 2, 2)`. -/
@[expose] def nonOreWitnessGen : Bool → Fin 3 → Fin 3
  | false, 1 => 0
  | true, 1 => 2
  | _, x => x

private lemma evalWord_nonOreWitnessGen_zero :
    ∀ u : List Bool, evalWord nonOreWitnessGen u 0 = 0
  | [] => rfl
  | b :: u => by
    cases b <;> rw [evalWord_cons_apply, evalWord_nonOreWitnessGen_zero u] <;> rfl

private lemma evalWord_nonOreWitnessGen_two :
    ∀ u : List Bool, evalWord nonOreWitnessGen u 2 = 2
  | [] => rfl
  | b :: u => by
    cases b <;> rw [evalWord_cons_apply, evalWord_nonOreWitnessGen_two u] <;> rfl

/-- Sharpness witness: on `Fin 3`, `SameGrandOrbit nonOreWitnessGen` relates `0` to `1` and `1` to
`2`, yet does not relate `0` to `2`. -/
theorem not_trans_sameGrandOrbit_nonOreWitnessGen :
    SameGrandOrbit nonOreWitnessGen 0 1 ∧
      SameGrandOrbit nonOreWitnessGen 1 2 ∧
      ¬ SameGrandOrbit nonOreWitnessGen 0 2 := by
  refine ⟨⟨[false], [false], rfl⟩, ⟨[true], [true], rfl⟩, ?_⟩
  rintro ⟨u, v, huv⟩
  rw [evalWord_nonOreWitnessGen_zero u, evalWord_nonOreWitnessGen_two v] at huv
  exact absurd huv (by decide)

/-- Consequently, `PaperLib.Dynamics.nonOreWitnessGen` does not satisfy
`PaperLib.Dynamics.IsLeftOreSemigroup`. -/
theorem not_isLeftOreSemigroup_nonOreWitnessGen :
    ¬ IsLeftOreSemigroup nonOreWitnessGen := by
  intro hOre
  obtain ⟨h01, h12, hnot02⟩ := not_trans_sameGrandOrbit_nonOreWitnessGen
  exact hnot02 (h01.trans_of_isLeftOreSemigroup hOre h12)

end GrandOrbit

section HomothetySubmodule

section Defs

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Generator family on an $R$-module $M$ indexed by $\{r \in R \mid r \ne 0\} \oplus \Lambda$ for
a submodule $\Lambda \le M$: `Sum.inl r` acts by homothety $x \mapsto r \cdot x$ and `Sum.inr v`
acts by translation $x \mapsto x + v$. -/
@[expose] def homothetySubmoduleGen (Λ : Submodule R M) : {r : R // r ≠ 0} ⊕ Λ → M → M
  | Sum.inl r => fun x ↦ r.1 • x
  | Sum.inr v => fun x ↦ x + v.1

/-- Action of a nonzero scalar homothety generator `Sum.inl r`. -/
@[simp, grind =]
theorem homothetySubmoduleGen_inl (Λ : Submodule R M) (r : {r : R // r ≠ 0}) (x : M) :
    homothetySubmoduleGen Λ (Sum.inl r) x = r.1 • x :=
  rfl

/-- Action of a submodule translation generator `Sum.inr v`. -/
@[simp, grind =]
theorem homothetySubmoduleGen_inr (Λ : Submodule R M) (v : Λ) (x : M) :
    homothetySubmoduleGen Λ (Sum.inr v) x = x + v.1 :=
  rfl

end Defs

section Domain

variable {R M : Type*} [CommRing R] [NoZeroDivisors R] [Nontrivial R] [AddCommGroup M] [Module R M]

private lemma evalWord_homothetySubmoduleGen_form (Λ : Submodule R M) :
    ∀ u : List ({r : R // r ≠ 0} ⊕ Λ),
      ∃ (a : R) (_ : a ≠ 0) (w : M) (_ : w ∈ Λ),
        evalWord (homothetySubmoduleGen Λ) u = fun x ↦ a • x + w
  | [] => ⟨1, one_ne_zero, 0, Λ.zero_mem, funext fun x ↦ by simp only [evalWord_nil_apply,
      one_smul, add_zero]⟩
  | Sum.inl r :: u => by
    obtain ⟨a, ha, w, hw, ih⟩ := evalWord_homothetySubmoduleGen_form Λ u
    refine ⟨r.1 * a, mul_ne_zero r.2 ha, r.1 • w, Λ.smul_mem r.1 hw, funext fun x ↦ ?_⟩
    rw [evalWord_cons_apply, ih, homothetySubmoduleGen_inl, smul_add, mul_smul]
  | Sum.inr v :: u => by
    obtain ⟨a, ha, w, hw, ih⟩ := evalWord_homothetySubmoduleGen_form Λ u
    refine ⟨a, ha, w + v.1, Λ.add_mem hw v.2, funext fun x ↦ ?_⟩
    rw [evalWord_cons_apply, ih, homothetySubmoduleGen_inr, add_assoc]

/-- Exact characterization of the affine semigroup generated by
`PaperLib.Dynamics.homothetySubmoduleGen Λ`: a map $f : M \to M$ belongs to
`generatedSemigroup (homothetySubmoduleGen Λ)` iff $f(x) = a \cdot x + w$ for some
$a \in R \setminus \{0\}$ and $w \in \Lambda$. -/
theorem mem_generatedSemigroup_homothetySubmoduleGen_iff (Λ : Submodule R M) {f : M → M} :
    f ∈ generatedSemigroup (homothetySubmoduleGen Λ) ↔
      ∃ a : R, a ≠ 0 ∧ ∃ w ∈ Λ, f = fun x ↦ a • x + w := by
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨a, ha, w, hw, heq⟩ := evalWord_homothetySubmoduleGen_form Λ u
    exact ⟨a, ha, w, hw, heq⟩
  · rintro ⟨a, ha, w, hw, rfl⟩
    refine ⟨[Sum.inr ⟨w, hw⟩, Sum.inl ⟨a, ha⟩], funext fun x ↦ ?_⟩
    simp only [evalWord_cons_apply, evalWord_nil_apply, homothetySubmoduleGen_inl,
      homothetySubmoduleGen_inr]

/-- Over a commutative nontrivial ring without zero divisors,
`PaperLib.Dynamics.homothetySubmoduleGen Λ` satisfies `PaperLib.Dynamics.IsLeftOreSemigroup`. -/
theorem isLeftOreSemigroup_homothetySubmoduleGen (Λ : Submodule R M) :
    IsLeftOreSemigroup (homothetySubmoduleGen Λ) := by
  intro f₁ hf₁ f₂ hf₂
  rw [mem_generatedSemigroup_homothetySubmoduleGen_iff] at hf₁ hf₂
  rcases hf₁ with ⟨a₁, ha₁, w₁, hw₁, rfl⟩
  rcases hf₂ with ⟨a₂, ha₂, w₂, hw₂, rfl⟩
  refine ⟨fun x ↦ a₂ • x + a₁ • w₂,
    (mem_generatedSemigroup_homothetySubmoduleGen_iff Λ).mpr
      ⟨a₂, ha₂, a₁ • w₂, Λ.smul_mem a₁ hw₂, rfl⟩,
    fun x ↦ a₁ • x + a₂ • w₁,
    (mem_generatedSemigroup_homothetySubmoduleGen_iff Λ).mpr
      ⟨a₁, ha₁, a₂ • w₁, Λ.smul_mem a₂ hw₁, rfl⟩, ?_⟩
  ext x
  change a₂ • (a₁ • x + w₁) + a₁ • w₂ = a₁ • (a₂ • x + w₂) + a₂ • w₁
  rw [smul_add, smul_add, smul_smul, smul_smul, mul_comm a₂ a₁]
  abel

/-- Algebraic characterization of grand-orbit equivalence under
`PaperLib.Dynamics.homothetySubmoduleGen Λ`: $x$ and $y$ lie in the same grand orbit iff
$a \cdot x - b \cdot y \in \Lambda$ for some nonzero scalars $a, b \in R \setminus \{0\}$. -/
theorem sameGrandOrbit_homothetySubmoduleGen_iff (Λ : Submodule R M) (x y : M) :
    SameGrandOrbit (homothetySubmoduleGen Λ) x y ↔
      ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ a • x - b • y ∈ Λ := by
  rw [sameGrandOrbit_iff_generatedSemigroup]
  constructor
  · rintro ⟨f, hf, g, hg, hfg⟩
    rw [mem_generatedSemigroup_homothetySubmoduleGen_iff] at hf hg
    rcases hf with ⟨a, ha, w₁, hw₁, rfl⟩
    rcases hg with ⟨b, hb, w₂, hw₂, rfl⟩
    dsimp only at hfg
    refine ⟨a, b, ha, hb, ?_⟩
    have hsub : a • x - b • y = w₂ - w₁ := by
      calc a • x - b • y = (a • x + w₁) - b • y - w₁ := by abel
        _ = (b • y + w₂) - b • y - w₁ := by rw [hfg]
        _ = w₂ - w₁ := by abel
    rw [hsub]
    exact Λ.sub_mem hw₂ hw₁
  · rintro ⟨a, b, ha, hb, hmem⟩
    refine ⟨fun z ↦ a • z + 0,
      (mem_generatedSemigroup_homothetySubmoduleGen_iff Λ).mpr ⟨a, ha, 0, Λ.zero_mem, rfl⟩,
      fun z ↦ b • z + (a • x - b • y),
      (mem_generatedSemigroup_homothetySubmoduleGen_iff Λ).mpr ⟨b, hb, _, hmem, rfl⟩, ?_⟩
    change a • x + 0 = b • y + (a • x - b • y)
    abel

end Domain

end HomothetySubmodule

section NatSubgroupCoset

/-- The shifted subgroup-coset subset $\gamma + (H \cap \mathbb{N}^r) \subseteq \mathbb{N}^r$
associated to $\gamma : \mathrm{Fin}\,r \to \mathbb{N}$ and an additive subgroup
$H \le (\mathrm{Fin}\,r \to \mathbb{Z})$. -/
@[expose] def natSubgroupCoset {r : ℕ} (γ : Fin r → ℕ) (H : AddSubgroup (Fin r → ℤ)) :
    Set (Fin r → ℕ) :=
  {n | ∃ h : Fin r → ℕ, (fun i ↦ (h i : ℤ)) ∈ H ∧ n = γ + h}

/-- Definitional equality for `PaperLib.Dynamics.natSubgroupCoset`. -/
lemma natSubgroupCoset_def {r : ℕ} (γ : Fin r → ℕ) (H : AddSubgroup (Fin r → ℤ)) :
    natSubgroupCoset γ H = {n | ∃ h : Fin r → ℕ, (fun i ↦ (h i : ℤ)) ∈ H ∧ n = γ + h} :=
  rfl

/-- Membership characterization for `PaperLib.Dynamics.natSubgroupCoset`. -/
theorem mem_natSubgroupCoset_iff {r : ℕ} {γ n : Fin r → ℕ} {H : AddSubgroup (Fin r → ℤ)} :
    n ∈ natSubgroupCoset γ H ↔ ∃ h : Fin r → ℕ, (fun i ↦ (h i : ℤ)) ∈ H ∧ n = γ + h :=
  Iff.rfl

/-- Every base vector $\gamma$ belongs to its own shifted subgroup coset `natSubgroupCoset γ H`. -/
@[simp]
theorem self_mem_natSubgroupCoset {r : ℕ} (γ : Fin r → ℕ) (H : AddSubgroup (Fin r → ℤ)) :
    γ ∈ natSubgroupCoset γ H :=
  ⟨0, H.zero_mem, (add_zero γ).symm⟩

/-- Every shifted subgroup coset `natSubgroupCoset γ H` is nonempty. -/
theorem natSubgroupCoset_nonempty {r : ℕ} (γ : Fin r → ℕ) (H : AddSubgroup (Fin r → ℤ)) :
    (natSubgroupCoset γ H).Nonempty :=
  ⟨γ, self_mem_natSubgroupCoset γ H⟩

/-- Monotonicity of `PaperLib.Dynamics.natSubgroupCoset` in the subgroup argument. -/
@[gcongr]
theorem natSubgroupCoset_mono {r : ℕ} (γ : Fin r → ℕ) {H₁ H₂ : AddSubgroup (Fin r → ℤ)}
    (h : H₁ ≤ H₂) :
    natSubgroupCoset γ H₁ ⊆ natSubgroupCoset γ H₂ :=
  fun _ ⟨hvec, hh, hn⟩ ↦ ⟨hvec, h hh, hn⟩

/-- With the trivial subgroup $\bot$, `natSubgroupCoset γ ⊥` is the singleton $\{\gamma\}$. -/
@[simp]
theorem natSubgroupCoset_bot {r : ℕ} (γ : Fin r → ℕ) :
    natSubgroupCoset γ ⊥ = {γ} := by
  ext n
  simp only [mem_natSubgroupCoset_iff, AddSubgroup.mem_bot, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, hh, rfl⟩
    have h0 : h = 0 := funext fun i ↦ Int.ofNat.inj (congrFun hh i)
    rw [h0, add_zero]
  · rintro rfl
    exact ⟨0, funext fun _ ↦ rfl, (add_zero _).symm⟩

/-- With $\gamma = 0$ and $H = \top$, `natSubgroupCoset 0 ⊤` is all of $\mathbb{N}^r$. -/
@[simp]
theorem natSubgroupCoset_zero_top (r : ℕ) :
    natSubgroupCoset (0 : Fin r → ℕ) ⊤ = Set.univ := by
  ext n
  simp only [mem_natSubgroupCoset_iff, AddSubgroup.mem_top, true_and, zero_add, Set.mem_univ,
    iff_true]
  exact ⟨n, rfl⟩

/-- A subset $S \subseteq \mathbb{N}^r$ is a **finite union of shifted subgroup cosets**
$\gamma + (H \cap \mathbb{N}^r)$ (the target class of the commuting multi-endomorphism Dynamical
Mordell–Lang problem, Bell–Ghioca–Tucker Question 3.6.0.1). -/
@[expose] def IsFiniteUnionNatSubgroupCoset {r : ℕ} (S : Set (Fin r → ℕ)) : Prop :=
  ∃ I : Finset ((Fin r → ℕ) × AddSubgroup (Fin r → ℤ)),
    S = ⋃ p ∈ I, natSubgroupCoset p.1 p.2

/-- Definitional equality for `PaperLib.Dynamics.IsFiniteUnionNatSubgroupCoset`. -/
lemma isFiniteUnionNatSubgroupCoset_def {r : ℕ} (S : Set (Fin r → ℕ)) :
    IsFiniteUnionNatSubgroupCoset S =
      ∃ I : Finset ((Fin r → ℕ) × AddSubgroup (Fin r → ℤ)),
        S = ⋃ p ∈ I, natSubgroupCoset p.1 p.2 :=
  rfl

/-- Logical characterization of `PaperLib.Dynamics.IsFiniteUnionNatSubgroupCoset`. -/
theorem isFiniteUnionNatSubgroupCoset_iff {r : ℕ} (S : Set (Fin r → ℕ)) :
    IsFiniteUnionNatSubgroupCoset S ↔
      ∃ I : Finset ((Fin r → ℕ) × AddSubgroup (Fin r → ℤ)),
        S = ⋃ p ∈ I, natSubgroupCoset p.1 p.2 :=
  Iff.rfl

/-- The empty set is a finite union of shifted subgroup cosets in $\mathbb{N}^r$. -/
theorem isFiniteUnionNatSubgroupCoset_empty (r : ℕ) :
    IsFiniteUnionNatSubgroupCoset (∅ : Set (Fin r → ℕ)) :=
  ⟨∅, by simp⟩

/-- The full orthant $\mathbb{N}^r$ is a finite union of shifted subgroup cosets. -/
theorem isFiniteUnionNatSubgroupCoset_univ (r : ℕ) :
    IsFiniteUnionNatSubgroupCoset (Set.univ : Set (Fin r → ℕ)) :=
  ⟨{(0, ⊤)}, by simp⟩

/-- Every single shifted subgroup coset belongs to
`PaperLib.Dynamics.IsFiniteUnionNatSubgroupCoset`. -/
theorem isFiniteUnionNatSubgroupCoset_natSubgroupCoset {r : ℕ} (γ : Fin r → ℕ)
    (H : AddSubgroup (Fin r → ℤ)) :
    IsFiniteUnionNatSubgroupCoset (natSubgroupCoset γ H) :=
  ⟨{(γ, H)}, by simp⟩

/-- Every singleton $\{\gamma\} \subseteq \mathbb{N}^r$ is a finite union of shifted subgroup
cosets. -/
theorem isFiniteUnionNatSubgroupCoset_singleton {r : ℕ} (γ : Fin r → ℕ) :
    IsFiniteUnionNatSubgroupCoset ({γ} : Set (Fin r → ℕ)) := by
  rw [← natSubgroupCoset_bot γ]
  exact isFiniteUnionNatSubgroupCoset_natSubgroupCoset γ ⊥

/-- Binary unions preserve `PaperLib.Dynamics.IsFiniteUnionNatSubgroupCoset`. -/
theorem IsFiniteUnionNatSubgroupCoset.union {r : ℕ} {S₁ S₂ : Set (Fin r → ℕ)}
    (h₁ : IsFiniteUnionNatSubgroupCoset S₁) (h₂ : IsFiniteUnionNatSubgroupCoset S₂) :
    IsFiniteUnionNatSubgroupCoset (S₁ ∪ S₂) := by
  classical
  rcases h₁ with ⟨I₁, rfl⟩
  rcases h₂ with ⟨I₂, rfl⟩
  refine ⟨I₁ ∪ I₂, ?_⟩
  ext x
  simp [or_and_right, exists_or]

/-- Arbitrary `Finset`-indexed unions preserve `PaperLib.Dynamics.IsFiniteUnionNatSubgroupCoset`. -/
theorem isFiniteUnionNatSubgroupCoset_biUnion {r : ℕ} {ι : Type*} (s : Finset ι)
    {g : ι → Set (Fin r → ℕ)} (hg : ∀ i ∈ s, IsFiniteUnionNatSubgroupCoset (g i)) :
    IsFiniteUnionNatSubgroupCoset (⋃ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hempty : (⋃ i ∈ (∅ : Finset ι), g i) = ∅ := by simp
    rw [hempty]
    exact isFiniteUnionNatSubgroupCoset_empty r
  | @insert a s _ ih =>
    have hsplit : (⋃ i ∈ insert a s, g i) = g a ∪ ⋃ i ∈ s, g i := by
      ext x
      simp
    rw [hsplit]
    exact (hg a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Arbitrary `Finite`-indexed unions preserve `PaperLib.Dynamics.IsFiniteUnionNatSubgroupCoset`. -/
theorem isFiniteUnionNatSubgroupCoset_iUnion {r : ℕ} {ι : Type*} [Finite ι]
    {g : ι → Set (Fin r → ℕ)} (hg : ∀ i, IsFiniteUnionNatSubgroupCoset (g i)) :
    IsFiniteUnionNatSubgroupCoset (⋃ i, g i) := by
  let _ := Fintype.ofFinite ι
  have heq : (⋃ i, g i) = ⋃ i ∈ Finset.univ, g i := by simp
  rw [heq]
  exact isFiniteUnionNatSubgroupCoset_biUnion Finset.univ fun i _ ↦ hg i

/-- Every finite subset $S \subseteq \mathbb{N}^r$ is a finite union of shifted subgroup cosets
(with trivial subgroups $H = \bot$). -/
theorem IsFiniteUnionNatSubgroupCoset.of_finite {r : ℕ} {S : Set (Fin r → ℕ)} (hS : S.Finite) :
    IsFiniteUnionNatSubgroupCoset S := by
  classical
  have heq : S = ⋃ γ ∈ hS.toFinset, ({γ} : Set (Fin r → ℕ)) := by
    ext n
    simp
  rw [heq]
  exact isFiniteUnionNatSubgroupCoset_biUnion hS.toFinset fun γ _ ↦
    isFiniteUnionNatSubgroupCoset_singleton γ

/-- Composite multi-iterate $(\Phi_0^{[n_0]} \circ \cdots \circ \Phi_{r-1}^{[n_{r-1}]})(\alpha)$
of an $r$-tuple of self-maps $\Phi : \mathrm{Fin}\,r \to X \to X$ along $n : \mathrm{Fin}\,r \to
\mathbb{N}$. -/
@[expose] def commutingIter {X : Type*} {r : ℕ} (Φ : Fin r → X → X) (n : Fin r → ℕ)
    (α : X) : X :=
  (List.ofFn fun i : Fin r ↦ (Φ i)^[n i]).foldr (fun f x ↦ f x) α

/-- Definitional equality for `PaperLib.Dynamics.commutingIter`. -/
lemma commutingIter_def {X : Type*} {r : ℕ} (Φ : Fin r → X → X) (n : Fin r → ℕ) (α : X) :
    commutingIter Φ n α = (List.ofFn fun i : Fin r ↦ (Φ i)^[n i]).foldr (fun f x ↦ f x) α :=
  rfl

/-- Base case `r = 0` for `PaperLib.Dynamics.commutingIter`. -/
@[simp]
theorem commutingIter_zero {X : Type*} (Φ : Fin 0 → X → X) (n : Fin 0 → ℕ) (α : X) :
    commutingIter Φ n α = α :=
  rfl

/-- Step equation for `PaperLib.Dynamics.commutingIter` on `Fin (r + 1)`. -/
@[simp]
theorem commutingIter_succ {X : Type*} {r : ℕ} (Φ : Fin (r + 1) → X → X)
    (n : Fin (r + 1) → ℕ) (α : X) :
    commutingIter Φ n α =
      (Φ 0)^[n 0] (commutingIter (fun i ↦ Φ i.succ) (fun i ↦ n i.succ) α) := by
  simp [commutingIter, List.ofFn_succ]

/-- Evaluating `PaperLib.Dynamics.commutingIter` at exponent vector `0` acts as the identity. -/
@[simp]
theorem commutingIter_zero_vec {X : Type*} :
    ∀ {r : ℕ} (Φ : Fin r → X → X) (α : X), commutingIter Φ 0 α = α
  | 0, _, α => rfl
  | r + 1, Φ, α => by
    rw [commutingIter_succ, Pi.zero_apply, Function.iterate_zero_apply]
    exact commutingIter_zero_vec (fun i ↦ Φ i.succ) α

private lemma commute_commutingIter_left {X : Type*} {f : X → X} :
    ∀ {r : ℕ} {Φ : Fin r → X → X} (_ : ∀ i, Function.Commute f (Φ i)) (n : Fin r → ℕ),
      Function.Commute f (commutingIter Φ n)
  | 0, _, _, _ => fun _ ↦ rfl
  | r + 1, Φ, hcomm, n => by
    intro x
    rw [commutingIter_succ, commutingIter_succ]
    have h0 := (hcomm 0).iterate_right (n 0)
    have htail := commute_commutingIter_left (fun i ↦ hcomm i.succ) (fun i ↦ n i.succ)
    exact (h0 _).trans (congrArg ((Φ 0)^[n 0]) (htail x))

/-- For pairwise commuting self-maps, `PaperLib.Dynamics.commutingIter` is additive in the
multi-index exponent vector. -/
theorem commutingIter_add_of_commute {X : Type*} :
    ∀ {r : ℕ} {Φ : Fin r → X → X} (_ : ∀ i j, Function.Commute (Φ i) (Φ j))
      (m n : Fin r → ℕ) (α : X),
      commutingIter Φ (m + n) α = commutingIter Φ m (commutingIter Φ n α)
  | 0, _, _, _, _, α => rfl
  | r + 1, Φ, hcomm, m, n, α => by
    rw [commutingIter_succ, commutingIter_succ, commutingIter_succ]
    have ih := commutingIter_add_of_commute (fun i j ↦ hcomm i.succ j.succ)
      (fun i ↦ m i.succ) (fun i ↦ n i.succ) α
    change (Φ 0)^[m 0 + n 0]
        (commutingIter (fun i ↦ Φ i.succ) ((fun i ↦ m i.succ) + (fun i ↦ n i.succ)) α) =
      (Φ 0)^[m 0] (commutingIter (fun i ↦ Φ i.succ) (fun i ↦ m i.succ)
        ((Φ 0)^[n 0] (commutingIter (fun i ↦ Φ i.succ) (fun i ↦ n i.succ) α)))
    rw [ih, Function.iterate_add_apply]
    have hshift := (commute_commutingIter_left (fun i ↦ hcomm 0 i.succ)
      (fun i ↦ m i.succ)).iterate_left (n 0)
    exact congrArg ((Φ 0)^[m 0]) (hshift _)

/-- Return-time set $\{n \in \mathbb{N}^r \mid
(\Phi_0^{[n_0]} \cdots \Phi_{r-1}^{[n_{r-1}]})(\alpha) \in V\}$ of a tuple of self-maps $\Phi$
into a target subset $V \subseteq X$. -/
@[expose] def commutingReturnSet {X : Type*} {r : ℕ} (Φ : Fin r → X → X) (α : X)
    (V : Set X) : Set (Fin r → ℕ) :=
  {n | commutingIter Φ n α ∈ V}

/-- Membership characterization for `PaperLib.Dynamics.commutingReturnSet`. -/
@[simp, grind =]
theorem mem_commutingReturnSet_iff {X : Type*} {r : ℕ} {Φ : Fin r → X → X} {α : X} {V : Set X}
    {n : Fin r → ℕ} :
    n ∈ commutingReturnSet Φ α V ↔ commutingIter Φ n α ∈ V :=
  Iff.rfl

/-- Whenever `PaperLib.Dynamics.commutingReturnSet Φ α V` is finite, it satisfies
`PaperLib.Dynamics.IsFiniteUnionNatSubgroupCoset`. -/
theorem isFiniteUnionNatSubgroupCoset_commutingReturnSet_of_finite {X : Type*} {r : ℕ}
    {Φ : Fin r → X → X} {α : X} {V : Set X}
    (hfin : (commutingReturnSet Φ α V).Finite) :
    IsFiniteUnionNatSubgroupCoset (commutingReturnSet Φ α V) :=
  IsFiniteUnionNatSubgroupCoset.of_finite hfin

end NatSubgroupCoset

-- Non-vacuity and separation checks on `ℤ × ℤ` homothety-translations and `ℕ²` shifted cosets.
example :
    let Λ : Submodule ℤ (ℤ × ℤ) :=
      { carrier := {(0, 0)}
        zero_mem' := rfl
        add_mem' := by rintro a b rfl rfl; rfl
        smul_mem' := by rintro c a rfl; exact Prod.ext (mul_zero c) (mul_zero c) }
    SameGrandOrbit (homothetySubmoduleGen Λ) (2, 0) (3, 0) ∧
      ¬ SameGrandOrbit (homothetySubmoduleGen Λ) (1, 0) (0, 1) := by
  intro Λ
  refine ⟨?_, ?_⟩
  · rw [sameGrandOrbit_homothetySubmoduleGen_iff]
    exact ⟨3, 2, by decide, by decide, show (3 : ℤ) • (2, 0) - (2 : ℤ) • (3, 0) = (0, 0) from rfl⟩
  · rw [sameGrandOrbit_homothetySubmoduleGen_iff]
    rintro ⟨a, b, ha, _, hmem⟩
    have heq : a • ((1 : ℤ), (0 : ℤ)) - b • ((0 : ℤ), (1 : ℤ)) = (0, 0) :=
      Set.mem_singleton_iff.mp hmem
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_sub_mk, sub_zero, zero_sub,
      Prod.mk.injEq] at heq
    exact ha heq.1

example :
    let γ : Fin 2 → ℕ := fun i ↦ if i = 0 then 1 else 2
    let H : AddSubgroup (Fin 2 → ℤ) :=
      { carrier := {v | v 0 % 2 = 0 ∧ v 1 = 0}
        zero_mem' := ⟨rfl, rfl⟩
        add_mem' := fun {a b} ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ ↦
          ⟨by simp only [Pi.add_apply]; omega, by simp only [Pi.add_apply, ha1, hb1, add_zero]⟩
        neg_mem' := fun {a} ⟨ha0, ha1⟩ ↦
          ⟨by simp only [Pi.neg_apply]; omega, by simp only [Pi.neg_apply, ha1, neg_zero]⟩ }
    let w1 : Fin 2 → ℕ := fun i ↦ if i = 0 then 3 else 2
    let w2 : Fin 2 → ℕ := fun i ↦ if i = 0 then 2 else 2
    γ ∈ natSubgroupCoset γ H ∧
      w1 ∈ natSubgroupCoset γ H ∧
      w2 ∉ natSubgroupCoset γ H := by
  intro γ H w1 w2
  refine ⟨self_mem_natSubgroupCoset γ H, ?_, ?_⟩
  · refine ⟨fun i ↦ if i = 0 then 2 else 0, ⟨rfl, rfl⟩, funext fun i ↦ ?_⟩
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  · rintro ⟨h, ⟨h0_mod, _⟩, hsum⟩
    have h0 : 2 = 1 + h 0 := congrFun hsum 0
    have h1 : h 0 = 1 := by omega
    have hmod : (h 0 : ℤ) % 2 = 0 := h0_mod
    rw [h1] at hmod
    revert hmod
    decide

end PaperLib.Dynamics
