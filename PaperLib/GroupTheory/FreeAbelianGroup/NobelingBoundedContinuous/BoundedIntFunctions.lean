/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.Topology.Category.Profinite.Basic
public import Mathlib.Topology.LocallyConstant.Algebra

import Mathlib.RingTheory.Int.Basic
import Mathlib.Topology.Category.Profinite.Nobeling.Induction
import TauCeti.LinearAlgebra.FreeModule.PID

/-!
# Nöbeling's Theorem for Bounded Integer-Valued Functions and Free Abelian Subgroups

This module develops the theory of the `ℤ`-module
`PaperLib.GroupTheory.FreeAbelianGroup.boundedIntFunctions X` of bounded integer-valued functions on
an arbitrary type `X`, establishes its canonical `ℤ`-linear equivalence with the module
`LocallyConstant (Profinite.of (Ultrafilter X)) ℤ` of locally constant integer-valued functions on
the Stone–Čech compactification `Ultrafilter X`, and deduces Nöbeling's theorem with an explicit
`{0, 1}`-valued (characteristic-function) basis as well as the freeness of every subgroup of a free
abelian group. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.GroupTheory.FreeAbelianGroup.IsBoundedInt`: predicate asserting that `f : X → ℤ`
  is uniformly bounded in absolute value (equivalently, has finite range).
* `PaperLib.GroupTheory.FreeAbelianGroup.boundedIntFunctions`: the `ℤ`-submodule of `X → ℤ`
  consisting of bounded integer-valued functions.
* `PaperLib.GroupTheory.FreeAbelianGroup.constBoundedInt`,
  `PaperLib.GroupTheory.FreeAbelianGroup.constBoundedIntLinearMap`: constant bounded
  integer-valued functions and the associated `ℤ`-linear inclusion.
* `PaperLib.GroupTheory.FreeAbelianGroup.indicatorBoundedInt`: `{0, 1}`-valued indicator
  functions in `boundedIntFunctions X`.
* `PaperLib.GroupTheory.FreeAbelianGroup.boundedIntFunctionsComap`,
  `PaperLib.GroupTheory.FreeAbelianGroup.boundedIntFunctionsCongr`,
  `PaperLib.GroupTheory.FreeAbelianGroup.boundedIntFunctionsEquivPi`: contravariant pullback,
  bijection-induced `ℤ`-linear equivalence, and finite-domain identification with `X → ℤ`.
* `PaperLib.GroupTheory.FreeAbelianGroup.boundedIntFunctionsEquivLocallyConstantUltrafilter`:
  canonical `ℤ`-linear equivalence between `boundedIntFunctions X` and
  `LocallyConstant (Profinite.of (Ultrafilter X)) ℤ`.
* `PaperLib.GroupTheory.FreeAbelianGroup.profiniteNobelingBasis`,
  `PaperLib.GroupTheory.FreeAbelianGroup.nobelingBasis`: explicit `ℤ`-bases whose elements
  are `{0, 1}`-valued clopen / subset indicator functions.
* `PaperLib.GroupTheory.FreeAbelianGroup.profiniteContinuousMapEquivLocallyConstant`: canonical
  `ℤ`-linear equivalence `C(S, ℤ) ≃ₗ[ℤ] LocallyConstant S ℤ` for profinite `S`.
* `PaperLib.GroupTheory.FreeAbelianGroup.addSubgroupEquivToIntSubmodule`: canonical `ℤ`-linear
  equivalence `H ≃ₗ[ℤ] H.toIntSubmodule` for an additive subgroup `H`.

## Main results

* `PaperLib.GroupTheory.FreeAbelianGroup.isBoundedInt_iff_finite_range`,
  `PaperLib.GroupTheory.FreeAbelianGroup.boundedIntFunctions_eq_top_iff_finite`: finite-range
  characterization of boundedness and equality with `X → ℤ` if and only if `X` is finite.
* `PaperLib.GroupTheory.FreeAbelianGroup.profinite_clopenIndicator_nobelingBasis`:
  existence of a clopen-indicator basis for `LocallyConstant S ℤ` for any `S : Profinite`.
* `PaperLib.GroupTheory.FreeAbelianGroup.characteristicFlag_binaryValued_nobelingBasis`:
  existence of a `{0, 1}`-valued indicator basis for `boundedIntFunctions X` over `ℤ`.
* `PaperLib.GroupTheory.FreeAbelianGroup.nobelingTheorem_boundedZValuedFunctions_isFree`,
  `PaperLib.GroupTheory.FreeAbelianGroup.nobelingTheorem_profinite_continuousMap_isFree`:
  Nöbeling's theorem for `boundedIntFunctions X` and `C(S, ℤ)`.
* `PaperLib.GroupTheory.FreeAbelianGroup.freeAbelian_subgroup_isFreeAbelian_wellOrder`,
  `PaperLib.GroupTheory.FreeAbelianGroup.freeAbelianGroup_subgroup_isFree`,
  `PaperLib.GroupTheory.FreeAbelianGroup.freeAbelianGroup_subgroup_equiv_freeAbelianGroup`,
  `PaperLib.GroupTheory.FreeAbelianGroup.freeAbelian_of_injective_addMonoidHom`:
  every additive subgroup of a free abelian group (and any abelian group embedding into one)
  is free abelian, derived via `Submodule.free_of_isPrincipalIdealRing` over `ℤ`.

## References

* G. Nöbeling, *Verallgemeinerung eines Satzes von Herrn E. Specker*, Invent. Math. **6** (1968),
  41–55.
* [P. Scholze, *Lectures on Condensed Mathematics*][scholze2019condensed] (2019), Theorem 5.4.
* [R. C. Walker, *The Stone-Čech compactification*][walker1974] (1974), Ergebnisse der
  Mathematik und ihrer Grenzgebiete 83, Springer-Verlag, Berlin, Zbl 0292.54001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics,
  Springer New York, NY, Ch. III, Section 7 (Theorem 7.1), doi:10.1007/978-1-4613-0041-0,
  ISBN 978-0-387-95385-4.

## Tags

Nobeling theorem, bounded functions, ultrafilter, Stone-Cech compactification, profinite space,
free abelian group
-/

public section

namespace PaperLib.GroupTheory.FreeAbelianGroup

universe u v w

/-! ### Section 1: Bounded integer-valued functions -/

section BoundedInt

/-- A function `f : X → ℤ` is bounded if there exists `M : ℕ` with `|f x| ≤ M` for all `x`. -/
def IsBoundedInt {X : Type u} (f : X → ℤ) : Prop :=
  ∃ M : ℕ, ∀ x : X, |f x| ≤ M

/-- Unfolding characterization of `IsBoundedInt`. -/
theorem isBoundedInt_iff {X : Type u} (f : X → ℤ) :
    IsBoundedInt f ↔ ∃ M : ℕ, ∀ x : X, |f x| ≤ M :=
  Iff.rfl

/-- A function `f : X → ℤ` is bounded if and only if its range is finite. -/
theorem isBoundedInt_iff_finite_range {X : Type u} (f : X → ℤ) :
    IsBoundedInt f ↔ (Set.range f).Finite := by
  constructor
  · rintro ⟨M, hM⟩
    refine (Set.finite_Icc (-(M : ℤ)) (M : ℤ)).subset ?_
    rintro _ ⟨x, rfl⟩
    exact abs_le.mp (hM x)
  · intro hfin
    by_cases hne : (hfin.toFinset.image Int.natAbs).Nonempty
    · refine ⟨(hfin.toFinset.image Int.natAbs).max' hne, fun x ↦ ?_⟩
      have hx : (f x).natAbs ∈ hfin.toFinset.image Int.natAbs :=
        Finset.mem_image.mpr ⟨f x, hfin.mem_toFinset.mpr ⟨x, rfl⟩, rfl⟩
      have hle : (f x).natAbs ≤ (hfin.toFinset.image Int.natAbs).max' hne :=
        Finset.le_max' _ _ hx
      rw [← Int.natCast_natAbs]
      exact_mod_cast hle
    · refine ⟨0, fun x ↦ ?_⟩
      exfalso
      exact hne ⟨(f x).natAbs, Finset.mem_image.mpr ⟨f x, hfin.mem_toFinset.mpr ⟨x, rfl⟩, rfl⟩⟩

/-- The constant zero function `0 : X → ℤ` is bounded. -/
@[simp]
theorem isBoundedInt_zero (X : Type u) : IsBoundedInt (0 : X → ℤ) :=
  ⟨0, fun _ ↦ by simp⟩

/-- Every constant integer-valued function on `X` is bounded. -/
@[simp]
theorem isBoundedInt_const {X : Type u} (c : ℤ) : IsBoundedInt (Function.const X c) :=
  ⟨c.natAbs, fun _ ↦ by simp [Function.const]⟩

/-- Negation preserves `IsBoundedInt`. -/
theorem isBoundedInt_neg {X : Type u} {f : X → ℤ} (hf : IsBoundedInt f) :
    IsBoundedInt (-f) := by
  rcases hf with ⟨M, hM⟩
  exact ⟨M, fun x ↦ by simpa [Pi.neg_apply, abs_neg] using hM x⟩

/-- Negation equivalence for `IsBoundedInt`. -/
@[simp]
theorem isBoundedInt_neg_iff {X : Type u} (f : X → ℤ) :
    IsBoundedInt (-f) ↔ IsBoundedInt f :=
  ⟨fun h ↦ by simpa using isBoundedInt_neg h, isBoundedInt_neg⟩

/-- Pointwise addition preserves `IsBoundedInt`. -/
theorem isBoundedInt_add {X : Type u} {f g : X → ℤ} (hf : IsBoundedInt f)
    (hg : IsBoundedInt g) : IsBoundedInt (f + g) := by
  rcases hf with ⟨Mf, hMf⟩
  rcases hg with ⟨Mg, hMg⟩
  refine ⟨Mf + Mg, fun x ↦ ?_⟩
  have h1 := abs_add_le (f x) (g x)
  have h2 := hMf x
  have h3 := hMg x
  change |f x + g x| ≤ ((Mf + Mg : ℕ) : ℤ)
  push_cast
  linarith

/-- Pointwise subtraction preserves `IsBoundedInt`. -/
theorem isBoundedInt_sub {X : Type u} {f g : X → ℤ} (hf : IsBoundedInt f)
    (hg : IsBoundedInt g) : IsBoundedInt (f - g) := by
  simpa [sub_eq_add_neg] using isBoundedInt_add hf (isBoundedInt_neg hg)

/-- Integer scalar multiplication preserves `IsBoundedInt`. -/
theorem isBoundedInt_smul {X : Type u} (c : ℤ) {f : X → ℤ} (hf : IsBoundedInt f) :
    IsBoundedInt (c • f) := by
  rcases hf with ⟨M, hM⟩
  refine ⟨c.natAbs * M, fun x ↦ ?_⟩
  have hle : |f x| ≤ M := hM x
  have hmul : |c| * |f x| ≤ |c| * (M : ℤ) :=
    mul_le_mul_of_nonneg_left hle (abs_nonneg c)
  simpa [Pi.smul_apply, zsmul_eq_mul, abs_mul, Int.natCast_natAbs, Nat.cast_mul] using hmul

/-- Pointwise multiplication preserves `IsBoundedInt`. -/
theorem isBoundedInt_mul {X : Type u} {f g : X → ℤ} (hf : IsBoundedInt f)
    (hg : IsBoundedInt g) : IsBoundedInt (f * g) := by
  rcases hf with ⟨Mf, hMf⟩
  rcases hg with ⟨Mg, hMg⟩
  refine ⟨Mf * Mg, fun x ↦ ?_⟩
  have h1 : |f x| ≤ Mf := hMf x
  have h2 : |g x| ≤ Mg := hMg x
  have hmul : |f x| * |g x| ≤ (Mf : ℤ) * (Mg : ℤ) :=
    mul_le_mul h1 h2 (abs_nonneg _) (Nat.cast_nonneg _)
  simpa [Pi.mul_apply, abs_mul, Nat.cast_mul] using hmul

/-- The `{0, 1}`-valued indicator function of any subset `S : Set X` is bounded. -/
@[simp]
theorem isBoundedInt_indicator_one {X : Type u} (S : Set X) :
    IsBoundedInt (S.indicator (fun _ ↦ (1 : ℤ))) := by
  refine ⟨1, fun x ↦ ?_⟩
  by_cases hx : x ∈ S <;> simp [Set.indicator, hx]

/-- Precomposition preserves `IsBoundedInt`. -/
theorem isBoundedInt_comp {X : Type u} {Y : Type v} {f : Y → ℤ} (hf : IsBoundedInt f)
    (g : X → Y) : IsBoundedInt (f ∘ g) := by
  rcases hf with ⟨M, hM⟩
  exact ⟨M, fun x ↦ hM (g x)⟩

/-- Domination in absolute value by a bounded function implies `IsBoundedInt`. -/
theorem isBoundedInt_of_abs_le {X : Type u} {f g : X → ℤ} (hg : IsBoundedInt g)
    (h : ∀ x : X, |f x| ≤ |g x|) : IsBoundedInt f := by
  rcases hg with ⟨M, hM⟩
  exact ⟨M, fun x ↦ le_trans (h x) (hM x)⟩

/-- Every function `X → ℤ` on a finite type `X` is bounded. -/
@[simp]
theorem isBoundedInt_of_finite {X : Type u} [Finite X] (f : X → ℤ) : IsBoundedInt f :=
  (isBoundedInt_iff_finite_range f).mpr (Set.finite_range f)

/-- The `ℤ`-submodule of `X → ℤ` consisting of all bounded integer-valued functions. -/
def boundedIntFunctions (X : Type u) : Submodule ℤ (X → ℤ) where
  carrier := {f : X → ℤ | IsBoundedInt f}
  zero_mem' := isBoundedInt_zero X
  add_mem' := fun hf hg ↦ isBoundedInt_add hf hg
  smul_mem' := fun c _ hf ↦ isBoundedInt_smul c hf

/-- Membership characterization for `boundedIntFunctions X`. -/
theorem mem_boundedIntFunctions_iff {X : Type u} {f : X → ℤ} :
    f ∈ boundedIntFunctions X ↔ ∃ M : ℕ, ∀ x : X, |f x| ≤ M :=
  Iff.rfl

/-- Equivalence between `f ∈ boundedIntFunctions X` and `IsBoundedInt f`. -/
theorem mem_boundedIntFunctions_iff_isBoundedInt {X : Type u} {f : X → ℤ} :
    f ∈ boundedIntFunctions X ↔ IsBoundedInt f :=
  Iff.rfl

/-- A function belongs to `boundedIntFunctions X` if and only if its range is finite. -/
theorem mem_boundedIntFunctions_iff_finite_range {X : Type u} {f : X → ℤ} :
    f ∈ boundedIntFunctions X ↔ (Set.range f).Finite :=
  isBoundedInt_iff_finite_range f

/-- Monotonicity of `boundedIntFunctions X` under pointwise absolute-value domination. -/
theorem boundedIntFunctions_mono_of_abs_le {X : Type u} {f g : X → ℤ}
    (hg : g ∈ boundedIntFunctions X) (h : ∀ x : X, |f x| ≤ |g x|) :
    f ∈ boundedIntFunctions X :=
  isBoundedInt_of_abs_le hg h

/-- Pointwise product of two functions in `boundedIntFunctions X` lies in
`boundedIntFunctions X`. -/
theorem boundedIntFunctions_mul_mem {X : Type u} {f g : X → ℤ}
    (hf : f ∈ boundedIntFunctions X) (hg : g ∈ boundedIntFunctions X) :
    f * g ∈ boundedIntFunctions X :=
  isBoundedInt_mul hf hg

/-- When `X` is finite, `boundedIntFunctions X` equals the whole space `X → ℤ`. -/
@[simp]
theorem boundedIntFunctions_eq_top_of_finite (X : Type u) [Finite X] :
    boundedIntFunctions X = ⊤ := by
  ext f
  simp only [Submodule.mem_top, iff_true]
  exact isBoundedInt_of_finite f

/-- `boundedIntFunctions X` equals `X → ℤ` if and only if `X` is finite. -/
theorem boundedIntFunctions_eq_top_iff_finite (X : Type u) :
    boundedIntFunctions X = ⊤ ↔ Finite X := by
  refine ⟨fun htop ↦ ?_, fun _ ↦ boundedIntFunctions_eq_top_of_finite X⟩
  by_contra hnf
  have : Infinite X := not_finite_iff_infinite.mp hnf
  classical
  let emb : ℕ ↪ X := Infinite.natEmbedding X
  let f : X → ℤ := Function.extend emb (fun n : ℕ ↦ (n : ℤ)) 0
  have hf : f ∈ boundedIntFunctions X := htop ▸ Submodule.mem_top
  rcases mem_boundedIntFunctions_iff.mp hf with ⟨M, hM⟩
  have hbound := hM (emb (M + 1))
  have hval : f (emb (M + 1)) = ((M + 1 : ℕ) : ℤ) :=
    emb.injective.extend_apply (fun n : ℕ ↦ (n : ℤ)) 0 (M + 1)
  rw [hval] at hbound
  have habs : |((M + 1 : ℕ) : ℤ)| = (M : ℤ) + 1 := by
    push_cast
    exact abs_of_nonneg (by positivity)
  rw [habs] at hbound
  omega

/-- The constant function `x ↦ c` viewed as an element of `boundedIntFunctions X`. -/
def constBoundedInt (X : Type u) (c : ℤ) : boundedIntFunctions X :=
  ⟨Function.const X c, isBoundedInt_const c⟩

/-- Underlying function coercion for `constBoundedInt`. -/
theorem coe_constBoundedInt (X : Type u) (c : ℤ) :
    (constBoundedInt X c : X → ℤ) = Function.const X c := by
  rfl

/-- Evaluating `constBoundedInt X c` at any point yields `c`. -/
@[simp]
theorem constBoundedInt_apply (X : Type u) (c : ℤ) (x : X) :
    (constBoundedInt X c : X → ℤ) x = c := by
  rfl

/-- `constBoundedInt X 0` is the zero element of `boundedIntFunctions X`. -/
@[simp]
theorem constBoundedInt_zero (X : Type u) :
    constBoundedInt X 0 = 0 := by
  ext x
  simp

/-- Pointwise addition of constant bounded integer functions. -/
@[simp]
theorem constBoundedInt_add (X : Type u) (a b : ℤ) :
    constBoundedInt X (a + b) = constBoundedInt X a + constBoundedInt X b := by
  ext x
  simp

/-- Pointwise negation of a constant bounded integer function. -/
@[simp]
theorem constBoundedInt_neg (X : Type u) (a : ℤ) :
    constBoundedInt X (-a) = -constBoundedInt X a := by
  ext x
  simp

/-- Pointwise subtraction of constant bounded integer functions. -/
@[simp]
theorem constBoundedInt_sub (X : Type u) (a b : ℤ) :
    constBoundedInt X (a - b) = constBoundedInt X a - constBoundedInt X b := by
  ext x
  simp

/-- Integer scalar multiplication on constant bounded integer functions. -/
@[simp]
theorem constBoundedInt_smul (X : Type u) (c a : ℤ) :
    constBoundedInt X (c * a) = c • constBoundedInt X a := by
  ext x
  simp

/-- When `X` is nonempty, `boundedIntFunctions X` is nontrivial. -/
instance instNontrivialBoundedIntFunctions (X : Type u) [Nonempty X] :
    Nontrivial (boundedIntFunctions X) := by
  refine ⟨⟨constBoundedInt X 1, 0, fun h ↦ ?_⟩⟩
  inhabit X
  have hpt := congrArg (fun f : boundedIntFunctions X ↦ (f : X → ℤ) default) h
  simp at hpt

/-- The `ℤ`-linear inclusion `ℤ →ₗ[ℤ] boundedIntFunctions X` sending `c` to the constant `c`. -/
def constBoundedIntLinearMap (X : Type u) : ℤ →ₗ[ℤ] boundedIntFunctions X where
  toFun := constBoundedInt X
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Applying `constBoundedIntLinearMap X` to `c` produces `constBoundedInt X c`. -/
@[simp]
theorem constBoundedIntLinearMap_apply (X : Type u) (c : ℤ) :
    constBoundedIntLinearMap X c = constBoundedInt X c := by
  rfl

/-- The `{0, 1}`-valued indicator function of a subset `S : Set X` in `boundedIntFunctions X`. -/
noncomputable def indicatorBoundedInt {X : Type u} (S : Set X) : boundedIntFunctions X :=
  ⟨S.indicator (fun _ ↦ (1 : ℤ)), isBoundedInt_indicator_one S⟩

/-- Underlying function coercion for `indicatorBoundedInt`. -/
theorem coe_indicatorBoundedInt {X : Type u} (S : Set X) :
    (indicatorBoundedInt S : X → ℤ) = S.indicator (fun _ ↦ (1 : ℤ)) := by
  rfl

/-- Evaluating `indicatorBoundedInt S` at `x`. -/
theorem indicatorBoundedInt_apply {X : Type u} (S : Set X) (x : X) :
    (indicatorBoundedInt S : X → ℤ) x = S.indicator (fun _ ↦ (1 : ℤ)) x := by
  rfl

/-- Evaluating `indicatorBoundedInt S` at an element of `S` yields `1`. -/
@[simp]
theorem indicatorBoundedInt_apply_of_mem {X : Type u} {S : Set X} {x : X} (hx : x ∈ S) :
    (indicatorBoundedInt S : X → ℤ) x = 1 := by
  rw [indicatorBoundedInt_apply]
  exact Set.indicator_of_mem hx _

/-- Evaluating `indicatorBoundedInt S` at an element outside `S` yields `0`. -/
@[simp]
theorem indicatorBoundedInt_apply_of_notMem {X : Type u} {S : Set X} {x : X} (hx : x ∉ S) :
    (indicatorBoundedInt S : X → ℤ) x = 0 := by
  rw [indicatorBoundedInt_apply]
  exact Set.indicator_of_notMem hx _

/-- Every indicator function `indicatorBoundedInt S` takes values only in `{0, 1}`. -/
theorem indicatorBoundedInt_zero_or_one {X : Type u} (S : Set X) (x : X) :
    (indicatorBoundedInt S : X → ℤ) x = 0 ∨ (indicatorBoundedInt S : X → ℤ) x = 1 := by
  by_cases hx : x ∈ S
  · exact Or.inr (indicatorBoundedInt_apply_of_mem hx)
  · exact Or.inl (indicatorBoundedInt_apply_of_notMem hx)

/-- The indicator of the empty set is `0`. -/
@[simp]
theorem indicatorBoundedInt_empty (X : Type u) :
    indicatorBoundedInt (∅ : Set X) = 0 := by
  ext x
  simp

/-- The indicator of `Set.univ` is the constant function `1`. -/
@[simp]
theorem indicatorBoundedInt_univ (X : Type u) :
    indicatorBoundedInt (Set.univ : Set X) = constBoundedInt X 1 := by
  ext x
  simp

/-- The map `S ↦ indicatorBoundedInt S` on subsets `S : Set X` is injective. -/
theorem indicatorBoundedInt_injective (X : Type u) :
    Function.Injective (indicatorBoundedInt (X := X)) := by
  intro S T h
  ext x
  have hx := congrArg (fun k : boundedIntFunctions X ↦ (k : X → ℤ) x) h
  by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> simp [hxS, hxT] at hx ⊢

/-- Complement identity `1_{Sᶜ} = 1 - 1_S` in `boundedIntFunctions X`. -/
theorem indicatorBoundedInt_compl {X : Type u} (S : Set X) :
    indicatorBoundedInt Sᶜ = constBoundedInt X 1 - indicatorBoundedInt S := by
  ext x
  by_cases hx : x ∈ S <;> simp [hx]

/-- Inclusion–exclusion identity `1_{S ∪ T} + 1_{S ∩ T} = 1_S + 1_T` in `boundedIntFunctions X`. -/
theorem indicatorBoundedInt_union_add_inter {X : Type u} (S T : Set X) :
    indicatorBoundedInt (S ∪ T) + indicatorBoundedInt (S ∩ T) =
      indicatorBoundedInt S + indicatorBoundedInt T := by
  ext x
  by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> simp [hxS, hxT]

/-- Disjoint union additivity `1_{S ∪ T} = 1_S + 1_T` when `Disjoint S T`. -/
theorem indicatorBoundedInt_union_of_disjoint {X : Type u} {S T : Set X} (hST : Disjoint S T) :
    indicatorBoundedInt (S ∪ T) = indicatorBoundedInt S + indicatorBoundedInt T := by
  have hinter : S ∩ T = ∅ := hST.inter_eq
  have h := indicatorBoundedInt_union_add_inter S T
  rw [hinter, indicatorBoundedInt_empty, add_zero] at h
  exact h

/-- Contravariant pullback of bounded integer-valued functions along `g : X → Y`. -/
def boundedIntFunctionsComap {X : Type u} {Y : Type v} (g : X → Y) :
    boundedIntFunctions Y →ₗ[ℤ] boundedIntFunctions X where
  toFun f := ⟨(f : Y → ℤ) ∘ g, isBoundedInt_comp f.2 g⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- Evaluation of `boundedIntFunctionsComap g f` at `x`. -/
@[simp]
theorem boundedIntFunctionsComap_apply {X : Type u} {Y : Type v} (g : X → Y)
    (f : boundedIntFunctions Y) (x : X) :
    (boundedIntFunctionsComap g f : X → ℤ) x = (f : Y → ℤ) (g x) := by
  rfl

/-- Pullback along the identity map is the identity linear map. -/
@[simp]
theorem boundedIntFunctionsComap_id (X : Type u) :
    boundedIntFunctionsComap (id : X → X) = LinearMap.id := by
  ext f x
  rfl

/-- Contravariant functoriality of `boundedIntFunctionsComap` under composition. -/
theorem boundedIntFunctionsComap_comp {X : Type u} {Y : Type v} {Z : Type w}
    (h : Y → Z) (g : X → Y) :
    boundedIntFunctionsComap (h ∘ g) =
      (boundedIntFunctionsComap g).comp (boundedIntFunctionsComap h) := by
  ext f x
  rfl

/-- Pullback sends constant functions to constant functions. -/
@[simp]
theorem boundedIntFunctionsComap_const {X : Type u} {Y : Type v} (g : X → Y) (c : ℤ) :
    boundedIntFunctionsComap g (constBoundedInt Y c) = constBoundedInt X c := by
  ext x
  rfl

/-- Pullback sends the indicator of `S` to the indicator of the preimage `g ⁻¹' S`. -/
@[simp]
theorem boundedIntFunctionsComap_indicator {X : Type u} {Y : Type v} (g : X → Y) (S : Set Y) :
    boundedIntFunctionsComap g (indicatorBoundedInt S) = indicatorBoundedInt (g ⁻¹' S) := by
  ext x
  by_cases hx : g x ∈ S <;> simp [hx]

/-- Pullback along a surjective map is injective. -/
theorem boundedIntFunctionsComap_injective_of_surjective {X : Type u} {Y : Type v}
    {g : X → Y} (hg : Function.Surjective g) :
    Function.Injective (boundedIntFunctionsComap g) := by
  intro f₁ f₂ h
  ext y
  rcases hg y with ⟨x, rfl⟩
  exact congrArg (fun k : boundedIntFunctions X ↦ (k : X → ℤ) x) h

/-- Pullback along an injective map is surjective. -/
theorem boundedIntFunctionsComap_surjective_of_injective {X : Type u} {Y : Type v}
    {g : X → Y} (hg : Function.Injective g) :
    Function.Surjective (boundedIntFunctionsComap g) := by
  classical
  intro f
  let F : Y → ℤ := fun y ↦ if hy : ∃ x : X, g x = y then (f : X → ℤ) hy.choose else 0
  have hF : IsBoundedInt F := by
    rcases f.2 with ⟨M, hM⟩
    refine ⟨M, fun y ↦ ?_⟩
    dsimp [F]
    split_ifs with hy
    · exact hM hy.choose
    · simp
  refine ⟨⟨F, hF⟩, ?_⟩
  ext x
  change (if hy : ∃ x' : X, g x' = g x then (f : X → ℤ) hy.choose else 0) = (f : X → ℤ) x
  split_ifs with hy
  · exact congrArg (f : X → ℤ) (hg hy.choose_spec)
  · exact absurd ⟨x, rfl⟩ hy

/-- The `ℤ`-linear equivalence `boundedIntFunctions X ≃ₗ[ℤ] boundedIntFunctions Y`
induced by a bijection `e : X ≃ Y`. -/
def boundedIntFunctionsCongr {X : Type u} {Y : Type v} (e : X ≃ Y) :
    boundedIntFunctions X ≃ₗ[ℤ] boundedIntFunctions Y :=
  LinearEquiv.ofLinearMap
    (boundedIntFunctionsComap e.symm)
    (boundedIntFunctionsComap e)
    (by ext f y; simp)
    (by ext f x; simp)

/-- Evaluation of `boundedIntFunctionsCongr e f` at `y`. -/
@[simp]
theorem boundedIntFunctionsCongr_apply {X : Type u} {Y : Type v} (e : X ≃ Y)
    (f : boundedIntFunctions X) (y : Y) :
    (boundedIntFunctionsCongr e f : Y → ℤ) y = (f : X → ℤ) (e.symm y) := by
  rfl

/-- Evaluation of `(boundedIntFunctionsCongr e).symm f` at `x`. -/
@[simp]
theorem boundedIntFunctionsCongr_symm_apply {X : Type u} {Y : Type v} (e : X ≃ Y)
    (f : boundedIntFunctions Y) (x : X) :
    ((boundedIntFunctionsCongr e).symm f : X → ℤ) x = (f : Y → ℤ) (e x) := by
  rfl

/-- Transport of indicator functions under `boundedIntFunctionsCongr`. -/
@[simp]
theorem boundedIntFunctionsCongr_indicator {X : Type u} {Y : Type v} (e : X ≃ Y) (S : Set X) :
    boundedIntFunctionsCongr e (indicatorBoundedInt S) = indicatorBoundedInt (e '' S) := by
  ext y
  by_cases hy : e.symm y ∈ S
  · simp [hy]
  · simp [hy]

/-- On a finite type `X`, `boundedIntFunctions X` is canonically `ℤ`-linearly equivalent
to `X → ℤ`. -/
def boundedIntFunctionsEquivPi (X : Type u) [Finite X] :
    boundedIntFunctions X ≃ₗ[ℤ] (X → ℤ) :=
  (LinearEquiv.ofEq _ _ (boundedIntFunctions_eq_top_of_finite X)).trans Submodule.topEquiv

/-- Forward evaluation of `boundedIntFunctionsEquivPi`. -/
@[simp]
theorem boundedIntFunctionsEquivPi_apply (X : Type u) [Finite X]
    (f : boundedIntFunctions X) (x : X) :
    boundedIntFunctionsEquivPi X f x = (f : X → ℤ) x := by
  rfl

/-- Inverse evaluation of `boundedIntFunctionsEquivPi`. -/
@[simp]
theorem boundedIntFunctionsEquivPi_symm_apply (X : Type u) [Finite X]
    (f : X → ℤ) (x : X) :
    ((boundedIntFunctionsEquivPi X).symm f : X → ℤ) x = f x := by
  rfl

end BoundedInt

/-! ### Section 2: Stone–Čech equivalence with `LocallyConstant (Profinite.of (Ultrafilter X)) ℤ` -/

section StoneCech

/-- Restriction of a locally constant function on `Ultrafilter X` along `pure : X → Ultrafilter X`
yields a bounded integer-valued function on `X`. -/
private def locallyConstantRestrictPure (X : Type u) :
    LocallyConstant (Profinite.of (Ultrafilter X)) ℤ →ₗ[ℤ] boundedIntFunctions X where
  toFun g :=
    ⟨fun x ↦ g (pure x), by
      rw [mem_boundedIntFunctions_iff_finite_range]
      refine g.range_finite.subset ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨pure x, rfl⟩⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

private theorem locallyConstantRestrictPure_injective (X : Type u) :
    Function.Injective (locallyConstantRestrictPure X) := by
  intro g₁ g₂ h
  have hcont₁ : Continuous (g₁ : Ultrafilter X → ℤ) := g₁.isLocallyConstant.continuous
  have hcont₂ : Continuous (g₂ : Ultrafilter X → ℤ) := g₂.isLocallyConstant.continuous
  have hcomp : (g₁ : Ultrafilter X → ℤ) ∘ pure = (g₂ : Ultrafilter X → ℤ) ∘ pure := by
    funext x
    exact congrArg (fun k : boundedIntFunctions X ↦ (k : X → ℤ) x) h
  have heq : (g₁ : Ultrafilter X → ℤ) = (g₂ : Ultrafilter X → ℤ) :=
    denseRange_pure.equalizer hcont₁ hcont₂ hcomp
  exact LocallyConstant.ext (congrFun heq)

private theorem locallyConstantRestrictPure_surjective (X : Type u) :
    Function.Surjective (locallyConstantRestrictPure X) := by
  intro f
  have hfin : (Set.range (f : X → ℤ)).Finite :=
    mem_boundedIntFunctions_iff_finite_range.mp f.2
  let K := Set.range (f : X → ℤ)
  have : Finite K := hfin.to_subtype
  let : TopologicalSpace K := ⊥
  have : DiscreteTopology K := ⟨rfl⟩
  have : CompactSpace K := Finite.compactSpace
  let fK : X → K := fun x ↦ ⟨(f : X → ℤ) x, ⟨x, rfl⟩⟩
  have hcontK : Continuous (Ultrafilter.extend fK) := continuous_ultrafilter_extend fK
  have hlcK : IsLocallyConstant (Ultrafilter.extend fK) :=
    (IsLocallyConstant.iff_continuous _).mpr hcontK
  have hlc : IsLocallyConstant (fun u : Profinite.of (Ultrafilter X) ↦
      (Ultrafilter.extend fK u).1) :=
    hlcK.comp Subtype.val
  refine ⟨⟨fun u ↦ (Ultrafilter.extend fK u).1, hlc⟩, ?_⟩
  ext x
  change (Ultrafilter.extend fK (pure x)).1 = (f : X → ℤ) x
  rw [ultrafilter_extend_pure]

/-- Canonical `ℤ`-linear equivalence between bounded integer-valued functions on `X` and
locally constant integer-valued functions on the Stone–Čech compactification
`Profinite.of (Ultrafilter X)`. -/
noncomputable def boundedIntFunctionsEquivLocallyConstantUltrafilter (X : Type u) :
    boundedIntFunctions X ≃ₗ[ℤ] LocallyConstant (Profinite.of (Ultrafilter X)) ℤ :=
  (LinearEquiv.ofBijective (locallyConstantRestrictPure X)
    ⟨locallyConstantRestrictPure_injective X, locallyConstantRestrictPure_surjective X⟩).symm

/-- Inverse evaluation of `boundedIntFunctionsEquivLocallyConstantUltrafilter` at `x : X`. -/
@[simp]
theorem boundedIntFunctionsEquivLocallyConstantUltrafilter_symm_apply (X : Type u)
    (g : LocallyConstant (Profinite.of (Ultrafilter X)) ℤ) (x : X) :
    ((boundedIntFunctionsEquivLocallyConstantUltrafilter X).symm g : X → ℤ) x = g (pure x) := by
  rfl

/-- Evaluation of `boundedIntFunctionsEquivLocallyConstantUltrafilter X f` at a principal
ultrafilter `pure x`. -/
@[simp]
theorem boundedIntFunctionsEquivLocallyConstantUltrafilter_apply_pure (X : Type u)
    (f : boundedIntFunctions X) (x : X) :
    boundedIntFunctionsEquivLocallyConstantUltrafilter X f (pure x) = (f : X → ℤ) x := by
  have h := (boundedIntFunctionsEquivLocallyConstantUltrafilter X).symm_apply_apply f
  exact congrArg (fun k : boundedIntFunctions X ↦ (k : X → ℤ) x) h

/-- Uniqueness of the Stone–Čech extension from its values on principal ultrafilters. -/
theorem boundedIntFunctionsEquivLocallyConstantUltrafilter_eq_of_pure {X : Type u}
    {f : boundedIntFunctions X} {g : LocallyConstant (Profinite.of (Ultrafilter X)) ℤ}
    (h : ∀ x : X, g (pure x) = (f : X → ℤ) x) :
    boundedIntFunctionsEquivLocallyConstantUltrafilter X f = g := by
  apply (boundedIntFunctionsEquivLocallyConstantUltrafilter X).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  ext x
  exact (h x).symm

/-- Constant functions correspond to constant locally constant functions under the Stone–Čech
equivalence. -/
@[simp]
theorem boundedIntFunctionsEquivLocallyConstantUltrafilter_const (X : Type u) (c : ℤ) :
    boundedIntFunctionsEquivLocallyConstantUltrafilter X (constBoundedInt X c) =
      LocallyConstant.const (Profinite.of (Ultrafilter X)) c :=
  boundedIntFunctionsEquivLocallyConstantUltrafilter_eq_of_pure fun _ ↦ rfl

/-- Ultrafilter-limit characterization of the Stone–Čech extension:
`boundedIntFunctionsEquivLocallyConstantUltrafilter X f u = c` if and only if
the fiber `{x | f x = c}` belongs to the ultrafilter `u`. -/
theorem boundedIntFunctionsEquivLocallyConstantUltrafilter_apply_eq_iff (X : Type u)
    (f : boundedIntFunctions X) (u : Ultrafilter X) (c : ℤ) :
    boundedIntFunctionsEquivLocallyConstantUltrafilter X f u = c ↔
      {x : X | (f : X → ℤ) x = c} ∈ u := by
  set g := boundedIntFunctionsEquivLocallyConstantUltrafilter X f
  have hfwd : ∀ d : ℤ, g u = d → {x : X | (f : X → ℤ) x = d} ∈ u := by
    intro d hd
    have hopen : IsOpen (g ⁻¹' {d}) := g.isLocallyConstant.isOpen_fiber d
    have hmem : g ⁻¹' {d} ∈ nhds (u : Profinite.of (Ultrafilter X)) :=
      hopen.mem_nhds hd
    have hcomap : pure ⁻¹' (g ⁻¹' {d}) ∈ u := Ultrafilter.tendsto_pure_self u hmem
    convert hcomap using 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, g]
    rw [boundedIntFunctionsEquivLocallyConstantUltrafilter_apply_pure]
  refine ⟨hfwd c, fun hcu ↦ ?_⟩
  have hgu : {x : X | (f : X → ℤ) x = g u} ∈ u := hfwd (g u) rfl
  have hinter : ({x : X | (f : X → ℤ) x = c} ∩ {x : X | (f : X → ℤ) x = g u}) ∈ u :=
    Filter.inter_mem hcu hgu
  rcases u.nonempty_of_mem hinter with ⟨x, hxc, hxg⟩
  exact hxg.symm.trans hxc

/-- Under the Stone–Čech equivalence, the indicator of `S : Set X` corresponds to the
indicator of the basic clopen set `{v : Ultrafilter X | S ∈ v}`. -/
theorem boundedIntFunctionsEquivLocallyConstantUltrafilter_indicator_apply (X : Type u)
    (S : Set X) (u : Ultrafilter X) :
    boundedIntFunctionsEquivLocallyConstantUltrafilter X (indicatorBoundedInt S) u =
      ({v : Ultrafilter X | S ∈ v}).indicator (fun _ ↦ (1 : ℤ)) u := by
  rcases Ultrafilter.mem_or_compl_mem u S with hS | hSc
  · rw [Set.indicator_of_mem (s := {v : Ultrafilter X | S ∈ v}) hS,
      boundedIntFunctionsEquivLocallyConstantUltrafilter_apply_eq_iff]
    convert hS using 1
    ext x
    by_cases hx : x ∈ S <;> simp [hx]
  · have hnot : S ∉ u := Ultrafilter.compl_mem_iff_notMem.mp hSc
    rw [Set.indicator_of_notMem (s := {v : Ultrafilter X | S ∈ v}) hnot,
      boundedIntFunctionsEquivLocallyConstantUltrafilter_apply_eq_iff]
    convert hSc using 1
    ext x
    by_cases hx : x ∈ S <;> simp [hx]

/-- Any `{0, 1}`-valued locally constant function on `Ultrafilter X` pulls back to an
indicator function in `boundedIntFunctions X`. -/
theorem boundedIntFunctionsEquivLocallyConstantUltrafilter_symm_eq_indicator_of_binary
    {X : Type u} (g : LocallyConstant (Profinite.of (Ultrafilter X)) ℤ)
    (hbin : ∀ u : Profinite.of (Ultrafilter X), g u = 0 ∨ g u = 1) :
    (boundedIntFunctionsEquivLocallyConstantUltrafilter X).symm g =
      indicatorBoundedInt {x : X | g (pure x) = 1} := by
  ext x
  rw [boundedIntFunctionsEquivLocallyConstantUltrafilter_symm_apply, indicatorBoundedInt_apply]
  rcases hbin (pure x) with h0 | h1
  · have hne : g (pure x) ≠ 1 := by omega
    rw [h0, Set.indicator_of_notMem]
    simpa using hne
  · rw [h1, Set.indicator_of_mem]
    exact h1

end StoneCech

/-! ### Section 3: `{0, 1}`-valued Nöbeling basis and Nöbeling's theorem -/

section NobelingBasis

/-- Bundled well-ordering on the type of clopen subsets of a profinite space `S`. -/
private structure ClopenWellOrder (S : Profinite.{u}) where
  lin : LinearOrder {C : Set S // IsClopen C}
  wf : @WellFoundedLT {C : Set S // IsClopen C} lin.toLT

/-- Chosen well-ordering on the clopen subsets of `S`. -/
private noncomputable def clopenWellOrder (S : Profinite.{u}) : ClopenWellOrder S :=
  ⟨Classical.choose (exists_wellFoundedLT {C : Set S // IsClopen C}),
    Classical.choose_spec (exists_wellFoundedLT {C : Set S // IsClopen C})⟩

/-- Explicit index type for the Nöbeling clopen-indicator basis of `LocallyConstant S ℤ`. -/
noncomputable def profiniteNobelingBasisIndex (S : Profinite.{u}) : Type u :=
  @Profinite.NobelingProof.GoodProducts {C : Set S // IsClopen C}
    (Set.range (Profinite.Nobeling.ι S)) (clopenWellOrder S).lin

/-- Explicit Nöbeling `ℤ`-basis for `LocallyConstant S ℤ` for any `S : Profinite.{u}`,
constructed by transporting `Profinite.NobelingProof.GoodProducts.Basis` along the
canonical closed embedding `S → ({C // IsClopen C} → Bool)`. -/
noncomputable def profiniteNobelingBasis (S : Profinite.{u}) :
    Module.Basis (profiniteNobelingBasisIndex S) ℤ (LocallyConstant S ℤ) :=
  (@Profinite.NobelingProof.GoodProducts.Basis {C : Set S // IsClopen C}
    (Set.range (Profinite.Nobeling.ι S)) (clopenWellOrder S).lin (clopenWellOrder S).wf
    (Profinite.Nobeling.isClosedEmbedding S).isClosed_range).map
    (LocallyConstant.congrLeftₗ ℤ
      (Profinite.Nobeling.isClosedEmbedding S).isEmbedding.toHomeomorph).symm

/-- Every basis element of `profiniteNobelingBasis S` is the `{0, 1}`-valued indicator
function of a clopen subset of `S`. -/
theorem profiniteNobelingBasis_eq_clopen_indicator (S : Profinite.{u})
    (i : profiniteNobelingBasisIndex S) :
    ∃ U : Set S, IsClopen U ∧ ⇑(profiniteNobelingBasis S i) = U.indicator (fun _ ↦ (1 : ℤ)) := by
  let l : @Profinite.NobelingProof.GoodProducts {C : Set S // IsClopen C}
      (Set.range (Profinite.Nobeling.ι S)) (clopenWellOrder S).lin := i
  have hclopen : IsClopen (⋂ c ∈ l.1.val, c.1) :=
    l.1.val.finite_toSet.isClopen_biInter fun c _ ↦ c.2
  refine ⟨⋂ c ∈ l.1.val, c.1, hclopen, ?_⟩
  ext s
  let B₀ := @Profinite.NobelingProof.GoodProducts.Basis {C : Set S // IsClopen C}
    (Set.range (Profinite.Nobeling.ι S)) (clopenWellOrder S).lin (clopenWellOrder S).wf
    (Profinite.Nobeling.isClosedEmbedding S).isClosed_range
  let e : LocallyConstant (Set.range (Profinite.Nobeling.ι S)) ℤ ≃ₗ[ℤ] LocallyConstant S ℤ :=
    (LocallyConstant.congrLeftₗ ℤ
      (Profinite.Nobeling.isClosedEmbedding S).isEmbedding.toHomeomorph).symm
  have hmap : profiniteNobelingBasis S i = e (B₀ l) :=
    Module.Basis.map_apply B₀ e l
  have hB₀ : B₀ l = @Profinite.NobelingProof.GoodProducts.eval {C : Set S // IsClopen C}
      (Set.range (Profinite.Nobeling.ι S)) (clopenWellOrder S).lin l :=
    Module.Basis.mk_apply
      (@Profinite.NobelingProof.GoodProducts.linearIndependent {C : Set S // IsClopen C}
        (Set.range (Profinite.Nobeling.ι S)) (clopenWellOrder S).lin (clopenWellOrder S).wf
        (Profinite.Nobeling.isClosedEmbedding S).isClosed_range)
      (@Profinite.NobelingProof.GoodProducts.span {C : Set S // IsClopen C}
        (Set.range (Profinite.Nobeling.ι S)) (clopenWellOrder S).lin (clopenWellOrder S).wf
        (Profinite.Nobeling.isClosedEmbedding S).isClosed_range) l
  have hbasis : profiniteNobelingBasis S i s =
      (@Profinite.NobelingProof.GoodProducts.eval {C : Set S // IsClopen C}
        (Set.range (Profinite.Nobeling.ι S)) (clopenWellOrder S).lin l)
        ⟨Profinite.Nobeling.ι S s, ⟨s, rfl⟩⟩ := by
    rw [hmap, hB₀]
    rfl
  rw [hbasis]
  change (@Profinite.NobelingProof.Products.eval {C : Set S // IsClopen C}
    (Set.range (Profinite.Nobeling.ι S)) (clopenWellOrder S).lin l.1)
      ⟨Profinite.Nobeling.ι S s, ⟨s, rfl⟩⟩ = _
  rw [@Profinite.NobelingProof.Products.eval_eq {C : Set S // IsClopen C}
    (Set.range (Profinite.Nobeling.ι S)) (clopenWellOrder S).lin l.1]
  classical
  by_cases hs : s ∈ ⋂ c ∈ l.1.val, c.1
  · rw [Set.indicator_of_mem hs]
    have hcond : ∀ c, c ∈ l.1.val → Profinite.Nobeling.ι S s c = true := by
      intro c hc
      have hsc : s ∈ c.1 := (Set.mem_iInter₂.mp hs) c hc
      simp [Profinite.Nobeling.ι, hsc]
    split_ifs with h
    · rfl
    · exact absurd hcond h
  · rw [Set.indicator_of_notMem hs]
    have hcond : ¬ ∀ c, c ∈ l.1.val → Profinite.Nobeling.ι S s c = true := by
      intro hall
      apply hs
      refine Set.mem_iInter₂.mpr fun c hc ↦ ?_
      have hdec := hall c hc
      simpa [Profinite.Nobeling.ι] using hdec
    split_ifs with h
    · exact absurd h hcond
    · rfl

/-- Profinite clopen-indicator Nöbeling basis theorem: for every `S : Profinite.{u}`,
`LocallyConstant S ℤ` admits a `ℤ`-basis consisting of `{0, 1}`-valued indicator functions
of clopen subsets of `S`. -/
theorem profinite_clopenIndicator_nobelingBasis (S : Profinite.{u}) :
    ∃ (ι : Type u) (B : Module.Basis ι ℤ (LocallyConstant S ℤ)),
      ∀ i : ι, ∃ U : Set S, IsClopen U ∧ ⇑(B i) = U.indicator (fun _ ↦ (1 : ℤ)) :=
  ⟨profiniteNobelingBasisIndex S, profiniteNobelingBasis S,
    profiniteNobelingBasis_eq_clopen_indicator S⟩

/-- Explicit index type for the `{0, 1}`-valued Nöbeling basis of `boundedIntFunctions X`. -/
noncomputable def nobelingBasisIndex (X : Type u) : Type u :=
  profiniteNobelingBasisIndex (Profinite.of (Ultrafilter X))

/-- Explicit Nöbeling `ℤ`-basis for `boundedIntFunctions X`, obtained by transporting
`profiniteNobelingBasis (Profinite.of (Ultrafilter X))` along the canonical Stone–Čech
equivalence `boundedIntFunctionsEquivLocallyConstantUltrafilter`. -/
noncomputable def nobelingBasis (X : Type u) :
    Module.Basis (nobelingBasisIndex X) ℤ (boundedIntFunctions X) :=
  (profiniteNobelingBasis (Profinite.of (Ultrafilter X))).map
    (boundedIntFunctionsEquivLocallyConstantUltrafilter X).symm

/-- Every basis element of `nobelingBasis X` is the `{0, 1}`-valued indicator function
of a subset `S : Set X`. -/
theorem nobelingBasis_eq_indicator (X : Type u) (i : nobelingBasisIndex X) :
    ∃ S : Set X, nobelingBasis X i = indicatorBoundedInt S := by
  rcases profiniteNobelingBasis_eq_clopen_indicator (Profinite.of (Ultrafilter X)) i with
    ⟨U, _, hU⟩
  refine ⟨pure ⁻¹' U, ?_⟩
  ext x
  change ((boundedIntFunctionsEquivLocallyConstantUltrafilter X).symm
    (profiniteNobelingBasis (Profinite.of (Ultrafilter X)) i) : X → ℤ) x =
      (pure ⁻¹' U).indicator (fun _ ↦ (1 : ℤ)) x
  rw [boundedIntFunctionsEquivLocallyConstantUltrafilter_symm_apply]
  have hx := congrFun hU (pure x)
  rw [hx]
  by_cases hmem : pure x ∈ U <;> simp [hmem]

/-- Every basis element of `nobelingBasis X` takes values strictly in `{0, 1}`. -/
theorem nobelingBasis_zero_or_one (X : Type u) (i : nobelingBasisIndex X) (x : X) :
    (nobelingBasis X i : X → ℤ) x = 0 ∨ (nobelingBasis X i : X → ℤ) x = 1 := by
  rcases nobelingBasis_eq_indicator X i with ⟨S, hS⟩
  rw [hS]
  exact indicatorBoundedInt_zero_or_one S x

/-- **Characteristic-flag `{0, 1}`-valued Nöbeling basis theorem**: for every type `X`,
the `ℤ`-module `boundedIntFunctions X` of bounded integer-valued functions on `X` admits
a `ℤ`-basis whose every element is a `{0, 1}`-valued indicator function
`indicatorBoundedInt S` (i.e., `S.indicator (fun _ ↦ (1 : ℤ))`) of a subset `S : Set X`. -/
theorem characteristicFlag_binaryValued_nobelingBasis (X : Type u) :
    ∃ (ι : Type u) (B : Module.Basis ι ℤ (boundedIntFunctions X)),
      ∀ i : ι, ∃ S : Set X, B i = indicatorBoundedInt S :=
  ⟨nobelingBasisIndex X, nobelingBasis X, nobelingBasis_eq_indicator X⟩

/-- Function-level form of `characteristicFlag_binaryValued_nobelingBasis`: every basis
element coerces to `S.indicator (fun _ ↦ (1 : ℤ))` for some `S : Set X`. -/
theorem characteristicFlag_indicator_nobelingBasis (X : Type u) :
    ∃ (ι : Type u) (B : Module.Basis ι ℤ (boundedIntFunctions X)),
      ∀ i : ι, ∃ S : Set X, (B i : X → ℤ) = S.indicator (fun _ ↦ (1 : ℤ)) := by
  rcases characteristicFlag_binaryValued_nobelingBasis X with ⟨ι, B, hB⟩
  refine ⟨ι, B, fun i ↦ ?_⟩
  rcases hB i with ⟨S, hS⟩
  exact ⟨S, by rw [hS, coe_indicatorBoundedInt]⟩

/-- The `{0, 1}`-valued indicator functions generate `boundedIntFunctions X` over `ℤ`. -/
theorem boundedIntFunctions_eq_span_indicators (X : Type u) :
    Submodule.span ℤ (Set.range (indicatorBoundedInt (X := X))) = ⊤ := by
  rw [eq_top_iff, ← (nobelingBasis X).span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  rcases nobelingBasis_eq_indicator X i with ⟨S, hS⟩
  exact ⟨S, hS.symm⟩

/-- **Nöbeling's theorem for bounded integer-valued functions**: for every type `X : Type u`,
the `ℤ`-module `boundedIntFunctions X` is free. -/
theorem nobelingTheorem_boundedZValuedFunctions_isFree (X : Type u) :
    Module.Free ℤ (boundedIntFunctions X) :=
  Module.Free.of_basis (nobelingBasis X)

/-- Scoped `Module.Free` instance for `boundedIntFunctions X`. -/
scoped instance instModuleFreeBoundedIntFunctions (X : Type u) :
    Module.Free ℤ (boundedIntFunctions X) :=
  nobelingTheorem_boundedZValuedFunctions_isFree X

/-- Existence of a `ℤ`-basis for `boundedIntFunctions X`. -/
theorem nobelingTheorem_boundedZValuedFunctions_nonempty_basis (X : Type u) :
    Nonempty (Module.Basis (nobelingBasisIndex X) ℤ (boundedIntFunctions X)) :=
  ⟨nobelingBasis X⟩

/-- Existence of a `ℤ`-basis for `LocallyConstant S ℤ` for any `S : Profinite.{u}`. -/
theorem nobelingTheorem_profinite_locallyConstant_nonempty_basis (S : Profinite.{u}) :
    Nonempty (Module.Basis (profiniteNobelingBasisIndex S) ℤ (LocallyConstant S ℤ)) :=
  ⟨profiniteNobelingBasis S⟩

/-- Canonical `ℤ`-linear equivalence `C(S, ℤ) ≃ₗ[ℤ] LocallyConstant S ℤ` for every profinite space
`S : Profinite.{u}`, where `ℤ` carries its discrete topology. -/
def profiniteContinuousMapEquivLocallyConstant (S : Profinite.{u}) :
    C(S, ℤ) ≃ₗ[ℤ] LocallyConstant S ℤ where
  toFun f := ⟨f, (IsLocallyConstant.iff_continuous f).mpr f.continuous⟩
  invFun g := g.toContinuousMap
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forward evaluation of `profiniteContinuousMapEquivLocallyConstant`. -/
@[simp]
theorem profiniteContinuousMapEquivLocallyConstant_apply (S : Profinite.{u}) (f : C(S, ℤ))
    (s : S) : profiniteContinuousMapEquivLocallyConstant S f s = f s := by
  rfl

/-- Inverse evaluation of `profiniteContinuousMapEquivLocallyConstant`. -/
@[simp]
theorem profiniteContinuousMapEquivLocallyConstant_symm_apply (S : Profinite.{u})
    (g : LocallyConstant S ℤ) (s : S) :
    (profiniteContinuousMapEquivLocallyConstant S).symm g s = g s := by
  rfl

/-- **Nöbeling's theorem for continuous integer-valued functions on profinite spaces**:
for every profinite space `S : Profinite.{u}`, the abelian group `C(S, ℤ)` of continuous
integer-valued functions on `S` is a free `ℤ`-module. -/
theorem nobelingTheorem_profinite_continuousMap_isFree (S : Profinite.{u}) :
    Module.Free ℤ C(S, ℤ) :=
  Module.Free.of_equiv (profiniteContinuousMapEquivLocallyConstant S).symm

end NobelingBasis

/-! ### Section 4: Subgroups of free abelian groups are free abelian -/

section FreeAbelianSubgroups

/-- Canonical `ℤ`-linear equivalence between an `AddSubgroup M` and its corresponding
`ℤ`-submodule `H.toIntSubmodule`. -/
def addSubgroupEquivToIntSubmodule {M : Type u} [AddCommGroup M] (H : AddSubgroup M) :
    H ≃ₗ[ℤ] H.toIntSubmodule where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forward evaluation of `addSubgroupEquivToIntSubmodule`. -/
@[simp]
theorem addSubgroupEquivToIntSubmodule_apply {M : Type u} [AddCommGroup M]
    (H : AddSubgroup M) (x : H) :
    ((addSubgroupEquivToIntSubmodule H x : H.toIntSubmodule) : M) = (x : M) := by
  rfl

/-- Inverse evaluation of `addSubgroupEquivToIntSubmodule`. -/
@[simp]
theorem addSubgroupEquivToIntSubmodule_symm_apply {M : Type u} [AddCommGroup M]
    (H : AddSubgroup M) (x : H.toIntSubmodule) :
    (((addSubgroupEquivToIntSubmodule H).symm x : H) : M) = (x : M) := by
  rfl

/-- **Subgroup theorem for free abelian groups (well-ordering proof)**: every additive
subgroup `H : AddSubgroup M` of a free abelian group `M` (`Module.Free ℤ M`) is free
abelian (`Module.Free ℤ H`). -/
theorem freeAbelian_subgroup_isFreeAbelian_wellOrder {M : Type u} [AddCommGroup M]
    [Module.Free ℤ M] (H : AddSubgroup M) : Module.Free ℤ H := by
  have : Module.Free ℤ H.toIntSubmodule := Submodule.free_of_isPrincipalIdealRing H.toIntSubmodule
  exact Module.Free.of_equiv (addSubgroupEquivToIntSubmodule H).symm

/-- Every additive subgroup of `FreeAbelianGroup X` is a free `ℤ`-module. -/
theorem freeAbelianGroup_subgroup_isFree (X : Type u) (H : AddSubgroup (FreeAbelianGroup X)) :
    Module.Free ℤ H :=
  freeAbelian_subgroup_isFreeAbelian_wellOrder H

/-- Every additive subgroup `H` of `FreeAbelianGroup X` is additively isomorphic to
`FreeAbelianGroup Y` for some generating type `Y : Type u`. -/
theorem freeAbelianGroup_subgroup_equiv_freeAbelianGroup (X : Type u)
    (H : AddSubgroup (FreeAbelianGroup X)) :
    ∃ Y : Type u, Nonempty (H ≃+ FreeAbelianGroup Y) := by
  have : Module.Free ℤ H := freeAbelianGroup_subgroup_isFree X H
  let B := Module.Free.chooseBasis ℤ H
  refine ⟨Module.Free.ChooseBasisIndex ℤ H, ?_⟩
  exact ⟨B.repr.toAddEquiv.trans (FreeAbelianGroup.equivFinsupp _).symm⟩

/-- Every additive group embedding into a free abelian group is free abelian. -/
theorem freeAbelian_of_injective_addMonoidHom {M : Type u} {N : Type v}
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    (f : M →+ N) (hf : Function.Injective f) : Module.Free ℤ M := by
  have : Module.Free ℤ f.range := freeAbelian_subgroup_isFreeAbelian_wellOrder f.range
  exact Module.Free.of_equiv (AddEquiv.ofBijective f.rangeRestrict
    ⟨fun a b h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩).toIntLinearEquiv.symm

/-- `boundedIntFunctions X` is additively isomorphic to
`FreeAbelianGroup (nobelingBasisIndex X)`. -/
theorem boundedIntFunctions_equiv_freeAbelianGroup (X : Type u) :
    Nonempty (boundedIntFunctions X ≃+ FreeAbelianGroup (nobelingBasisIndex X)) :=
  ⟨(nobelingBasis X).repr.toAddEquiv.trans (FreeAbelianGroup.equivFinsupp _).symm⟩

/-- Every `ℤ`-submodule of `boundedIntFunctions X` is free over `ℤ`. -/
theorem boundedIntFunctions_submodule_isFree (X : Type u)
    (N : Submodule ℤ (boundedIntFunctions X)) : Module.Free ℤ N := by
  have : Module.Free ℤ (boundedIntFunctions X) :=
    nobelingTheorem_boundedZValuedFunctions_isFree X
  exact Submodule.free_of_isPrincipalIdealRing N

/-- Every additive subgroup of `boundedIntFunctions X` is free abelian. -/
theorem boundedIntFunctions_addSubgroup_isFree (X : Type u)
    (H : AddSubgroup (boundedIntFunctions X)) : Module.Free ℤ H := by
  have : Module.Free ℤ (boundedIntFunctions X) :=
    nobelingTheorem_boundedZValuedFunctions_isFree X
  exact freeAbelian_subgroup_isFreeAbelian_wellOrder H

/-- Every `ℤ`-submodule of `X → ℤ` consisting of bounded functions is free over `ℤ`. -/
theorem boundedIntFunctions_submodule_of_pi_isFree (X : Type u)
    (N : Submodule ℤ (X → ℤ)) (hN : N ≤ boundedIntFunctions X) : Module.Free ℤ N := by
  have : Module.Free ℤ (boundedIntFunctions X) :=
    nobelingTheorem_boundedZValuedFunctions_isFree X
  let incl : N →+ boundedIntFunctions X :=
    { toFun := fun x ↦ ⟨x.1, hN x.2⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  refine freeAbelian_of_injective_addMonoidHom incl ?_
  intro a b h
  exact Subtype.ext (congrArg (fun k : boundedIntFunctions X ↦ (k : X → ℤ)) h)

/-- Every additive subgroup of `LocallyConstant S ℤ` for `S : Profinite.{u}` is free abelian. -/
theorem profinite_locallyConstant_addSubgroup_isFree (S : Profinite.{u})
    (H : AddSubgroup (LocallyConstant S ℤ)) : Module.Free ℤ H :=
  freeAbelian_subgroup_isFreeAbelian_wellOrder H

/-- Every additive subgroup of `C(S, ℤ)` for `S : Profinite.{u}` is free abelian. -/
theorem profinite_continuousMap_addSubgroup_isFree (S : Profinite.{u})
    (H : AddSubgroup C(S, ℤ)) : Module.Free ℤ H := by
  have : Module.Free ℤ C(S, ℤ) :=
    nobelingTheorem_profinite_continuousMap_isFree S
  exact freeAbelian_subgroup_isFreeAbelian_wellOrder H

end FreeAbelianSubgroups

/-! ### Section 5: Counterexamples and concrete realizations -/

section Examples

/-- The identity embedding `n ↦ (n : ℤ)` is not bounded on `ℕ`. -/
theorem natCast_not_mem_boundedIntFunctions :
    (fun n : ℕ ↦ (n : ℤ)) ∉ boundedIntFunctions ℕ := by
  rintro ⟨M, hM⟩
  have h := hM (M + 1)
  have habs : |((M + 1 : ℕ) : ℤ)| = (M : ℤ) + 1 := by
    push_cast
    exact abs_of_nonneg (by positivity)
  rw [habs] at h
  omega

/-- On `ℕ`, `boundedIntFunctions ℕ` is a proper submodule of `ℕ → ℤ`. -/
theorem boundedIntFunctions_nat_ne_top : boundedIntFunctions ℕ ≠ ⊤ := by
  intro htop
  exact natCast_not_mem_boundedIntFunctions (htop ▸ Submodule.mem_top)

example : boundedIntFunctions (Fin 3) = ⊤ :=
  boundedIntFunctions_eq_top_of_finite (Fin 3)

example : Nontrivial (boundedIntFunctions (Fin 3)) ∧ Module.Free ℤ (boundedIntFunctions (Fin 3)) :=
  ⟨inferInstance, nobelingTheorem_boundedZValuedFunctions_isFree (Fin 3)⟩

example :
    ({n : ℕ | Even n}).indicator (fun _ ↦ (1 : ℤ)) ∈ boundedIntFunctions ℕ ∧
      indicatorBoundedInt {n : ℕ | Even n} ≠ 0 := by
  refine ⟨isBoundedInt_indicator_one {n : ℕ | Even n}, ?_⟩
  intro h
  have h0 := congrArg (fun f : boundedIntFunctions ℕ ↦ (f : ℕ → ℤ) 0) h
  have hev : Even (0 : ℕ) := ⟨0, rfl⟩
  simp [hev] at h0

example :
    Module.Free ℤ (boundedIntFunctions ℕ) ∧
      ∃ (ι : Type) (B : Module.Basis ι ℤ (boundedIntFunctions ℕ)),
        ∀ i : ι, ∃ S : Set ℕ, B i = indicatorBoundedInt S :=
  ⟨nobelingTheorem_boundedZValuedFunctions_isFree ℕ,
    characteristicFlag_binaryValued_nobelingBasis ℕ⟩

example :
    let H : AddSubgroup (FreeAbelianGroup (Fin 2)) :=
      (FreeAbelianGroup.lift (fun _ : Fin 2 ↦ (1 : ℤ))).ker
    H ≠ ⊥ ∧ H ≠ ⊤ ∧ Module.Free ℤ H := by
  intro H
  refine ⟨?_, ?_, freeAbelianGroup_subgroup_isFree (Fin 2) H⟩
  · intro hbot
    let v : FreeAbelianGroup (Fin 2) := FreeAbelianGroup.of 0 - FreeAbelianGroup.of 1
    have hv_mem : v ∈ H := by
      simp [H, v, map_sub]
    rw [hbot, AddSubgroup.mem_bot] at hv_mem
    have hcoeff := congrArg (FreeAbelianGroup.coeff (0 : Fin 2)) hv_mem
    simp [v, map_sub, FreeAbelianGroup.coeff_of_self,
      FreeAbelianGroup.coeff_of_of_ne (by decide : (0 : Fin 2) ≠ 1)] at hcoeff
  · intro htop
    have h0 : FreeAbelianGroup.of (0 : Fin 2) ∈ H := by
      rw [htop]
      exact AddSubgroup.mem_top _
    simp [H] at h0

end Examples

end PaperLib.GroupTheory.FreeAbelianGroup
