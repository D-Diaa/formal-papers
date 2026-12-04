/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Module.Projective
public import Mathlib.GroupTheory.Torsion
public import TauCeti.CategoryTheory.Exact.Stable.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Projective Homotopy Equivalences, Stable-Category Bridge, and Torsion Cancellation

Module-theoretic projective homotopy theory over an arbitrary associative unital ring $\Lambda$
under standard Lean axioms, bridging linear-map factorization through projectives with `TauCeti`'s
projective stable category and establishing diagonal splitting and binary $\mathbb{Z}$-torsion
cancellation:

1. **Projective factorization and homotopy equivalences**: maps factoring through projective
   $\Lambda$-modules (`PaperLib.LinearMap.FactorsThroughProjective`), projective homotopy
   (`PaperLib.LinearMap.ProjectiveHomotopic`), and projective homotopy equivalences
   (`PaperLib.LinearMap.IsProjectiveHomotopyEquiv`,
   `PaperLib.Module.IsProjectiveHomotopyEquiv`).
2. **Bridge to `TauCeti`'s projective stable category**: exact correspondence between vanishing /
   isomorphism under `ExactStructure.projectiveStableFunctor` on `ModuleCat Λ` and projective
   factorization / homotopy equivalence
   (`PaperLib.ModuleCat.projectiveStableFunctor_map_eq_zero_iff`,
   `PaperLib.ModuleCat.isIso_projectiveStableFunctor_map_iff_projective_homotopy`).
3. **Diagonal splitting and binary torsion cancellation**: binary and finite-product diagonal
   splitting (`PaperLib.LinearMap.isProjectiveHomotopyEquiv_prodMap_iff`,
   `PaperLib.LinearMap.isProjectiveHomotopyEquiv_pi_iff`), cancellation of additive torsion summands
   from binary linear equivalences (`PaperLib.Module.torsionQuotientStabilizedEquiv`,
   `PaperLib.Module.noZeroSMulDivisors_int_of_torsion_stabilized_equiv`,
   `PaperLib.LinearMap.isProjectiveHomotopyEquiv_of_torsion_stabilized_equiv`), and concrete
   separation examples over $\mathbb{Z}$.

## Main declarations

* `PaperLib.LinearMap.FactorsThroughProjective`, `PaperLib.LinearMap.ProjectiveHomotopic`,
  `PaperLib.LinearMap.IsProjectiveHomotopyEquiv`, `PaperLib.Module.IsProjectiveHomotopyEquiv`
* `PaperLib.ModuleCat.projectiveStableFunctor_map_eq_zero_iff`,
  `PaperLib.ModuleCat.isIso_projectiveStableFunctor_map_iff_projective_homotopy`
* `PaperLib.LinearMap.isProjectiveHomotopyEquiv_prodMap_iff`,
  `PaperLib.LinearMap.isProjectiveHomotopyEquiv_pi_iff`,
  `PaperLib.Module.noZeroSMulDivisors_int_of_torsion_stabilized_equiv`,
  `PaperLib.Module.torsionQuotientStabilizedEquiv`,
  `PaperLib.LinearMap.isProjectiveHomotopyEquiv_of_torsion_stabilized_equiv`,
  `PaperLib.Module.isProjectiveHomotopyEquiv_of_torsion_stabilized_equiv`

## References

* M. Auslander and M. Bridger, *Stable module theory*, Mem. Amer. Math. Soc. **94**, Amer. Math.
  Soc., Providence, RI (1969), DOI `10.1090/memo/0094`.
* A. Heller, *The loop-space functor in homological algebra*, Trans. Amer. Math. Soc. **96**
  (1960), 382–394, DOI `10.1090/s0002-9947-1960-0116045-4`.
* C. T. C. Wall, *Poincaré complexes: I*, Ann. of Math. **86** (1967), 213–245,
  DOI `10.2307/1970688`.
* V. G. Turaev, *Three-dimensional Poincaré complexes: homotopy classification and splitting*,
  Math. USSR-Sb. **67** (1990), 261–282, DOI `10.1070/sm1990v067n01abeh001364`.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti

namespace PaperLib

section ProjectiveHomotopy

universe u v w x z

namespace LinearMap

section Ideal

variable {Λ : Type u} [Ring Λ] {L : Type x} [AddCommGroup L] [Module Λ L]
  {M : Type v} [AddCommGroup M] [Module Λ M] {N : Type w} [AddCommGroup N] [Module Λ N]
  {K : Type z} [AddCommGroup K] [Module Λ K]

/-- A left `Λ`-linear map `f : M →ₗ[Λ] N` factors through a projective `Λ`-module if `f = h ∘ₗ g`
for some projective left `Λ`-module `P`. -/
def FactorsThroughProjective (f : M →ₗ[Λ] N) : Prop :=
  ∃ (P : Type (max u v w)) (_ : AddCommGroup P) (_ : Module Λ P) (_ : _root_.Module.Projective Λ P)
    (g : M →ₗ[Λ] P) (h : P →ₗ[Λ] N), h.comp g = f

/-- Definitional unfolding of `PaperLib.LinearMap.FactorsThroughProjective`. -/
theorem factorsThroughProjective_def (f : M →ₗ[Λ] N) :
    FactorsThroughProjective f ↔
      ∃ (P : Type (max u v w)) (_ : AddCommGroup P) (_ : Module Λ P)
        (_ : _root_.Module.Projective Λ P) (g : M →ₗ[Λ] P) (h : P →ₗ[Λ] N), h.comp g = f := by
  exact Iff.rfl

private theorem factorsThroughProjective_iff_finsupp (f : M →ₗ[Λ] N) :
    FactorsThroughProjective f ↔ ∃ g : M →ₗ[Λ] (N →₀ Λ),
      (Finsupp.linearCombination Λ (_root_.id : N → N)).comp g = f := by
  let π : (N →₀ Λ) →ₗ[Λ] N := Finsupp.linearCombination Λ (_root_.id : N → N)
  have hπ := Finsupp.linearCombination_surjective Λ (Function.surjective_id (α := N))
  constructor
  · rintro ⟨P, _, _, _, g, h, rfl⟩
    obtain ⟨ℓ, hℓ⟩ := _root_.Module.projective_lifting_property π h hπ
    exact ⟨ℓ.comp g, by rw [← _root_.LinearMap.comp_assoc, hℓ]⟩
  · rintro ⟨g, rfl⟩
    have : _root_.Module.Projective Λ (N →₀ Λ) :=
      _root_.Module.Projective.of_basis ⟨_root_.LinearEquiv.refl Λ (N →₀ Λ)⟩
    have : _root_.Module.Projective Λ (ULift.{v} (N →₀ Λ)) :=
      _root_.Module.Projective.of_equiv (ULift.moduleEquiv (R := Λ)).symm
    exact ⟨ULift.{v} (N →₀ Λ), inferInstance, inferInstance, inferInstance,
      (ULift.moduleEquiv (R := Λ)).symm.toLinearMap.comp g,
      π.comp (ULift.moduleEquiv (R := Λ)).toLinearMap, by ext; simp [π]⟩

/-- Any composite through a projective `Λ`-module (in any universe) factors through a projective.
-/
theorem FactorsThroughProjective.of_comp {Q : Type*} [AddCommGroup Q] [Module Λ Q]
    [_root_.Module.Projective Λ Q] (g : M →ₗ[Λ] Q) (h : Q →ₗ[Λ] N) :
    FactorsThroughProjective (h.comp g) := by
  let π : (N →₀ Λ) →ₗ[Λ] N := Finsupp.linearCombination Λ (_root_.id : N → N)
  obtain ⟨ℓ, hℓ⟩ := _root_.Module.projective_lifting_property π h
    (Finsupp.linearCombination_surjective Λ Function.surjective_id)
  exact (factorsThroughProjective_iff_finsupp _).mpr
    ⟨ℓ.comp g, by rw [← _root_.LinearMap.comp_assoc, hℓ]⟩

/-- The zero linear map factors through a projective module. -/
@[simp] theorem FactorsThroughProjective.zero :
    FactorsThroughProjective (0 : M →ₗ[Λ] N) :=
  (factorsThroughProjective_iff_finsupp 0).mpr ⟨0, by simp⟩

/-- Maps factoring through projectives are closed under addition. -/
theorem FactorsThroughProjective.add {f₁ f₂ : M →ₗ[Λ] N}
    (hf₁ : FactorsThroughProjective f₁) (hf₂ : FactorsThroughProjective f₂) :
    FactorsThroughProjective (f₁ + f₂) := by
  obtain ⟨g₁, rfl⟩ := (factorsThroughProjective_iff_finsupp f₁).mp hf₁
  obtain ⟨g₂, rfl⟩ := (factorsThroughProjective_iff_finsupp f₂).mp hf₂
  exact (factorsThroughProjective_iff_finsupp _).mpr
    ⟨g₁ + g₂, by rw [_root_.LinearMap.comp_add]⟩

/-- Maps factoring through projectives are closed under negation. -/
theorem FactorsThroughProjective.neg {f : M →ₗ[Λ] N} (hf : FactorsThroughProjective f) :
    FactorsThroughProjective (-f) := by
  obtain ⟨g, rfl⟩ := (factorsThroughProjective_iff_finsupp f).mp hf
  exact (factorsThroughProjective_iff_finsupp _).mpr ⟨-g, by rw [_root_.LinearMap.comp_neg]⟩

/-- Negating a linear map preserves and reflects `FactorsThroughProjective`. -/
@[simp, grind =] theorem factorsThroughProjective_neg_iff (f : M →ₗ[Λ] N) :
    FactorsThroughProjective (-f) ↔ FactorsThroughProjective f :=
  ⟨fun h ↦ neg_neg f ▸ h.neg, FactorsThroughProjective.neg⟩

/-- Maps factoring through projectives are closed under subtraction. -/
theorem FactorsThroughProjective.sub {f₁ f₂ : M →ₗ[Λ] N}
    (hf₁ : FactorsThroughProjective f₁) (hf₂ : FactorsThroughProjective f₂) :
    FactorsThroughProjective (f₁ - f₂) := sub_eq_add_neg f₁ f₂ ▸ hf₁.add hf₂.neg

/-- Postcomposing a projective-factoring map with any linear map preserves the property. -/
theorem FactorsThroughProjective.comp_left {f : M →ₗ[Λ] N}
    (hf : FactorsThroughProjective f) (k : N →ₗ[Λ] K) :
    FactorsThroughProjective (k.comp f) := by
  rcases hf with ⟨P, _, _, _, g, h, rfl⟩; exact .of_comp g (k.comp h)

/-- Precomposing a projective-factoring map with any linear map preserves the property. -/
theorem FactorsThroughProjective.comp_right {f : M →ₗ[Λ] N}
    (hf : FactorsThroughProjective f) (j : L →ₗ[Λ] M) :
    FactorsThroughProjective (f.comp j) := by
  rcases hf with ⟨P, _, _, _, g, h, rfl⟩; exact .of_comp (g.comp j) h

/-- The identity map on `M` factors through a projective module iff `M` is projective. -/
@[simp, grind =] theorem factorsThroughProjective_id_iff :
    FactorsThroughProjective (_root_.LinearMap.id : M →ₗ[Λ] M) ↔ _root_.Module.Projective Λ M := by
  exact ⟨fun ⟨_, _, _, _, g, h, hgh⟩ ↦ _root_.Module.Projective.of_split g h hgh,
    fun _ ↦ .of_comp (_root_.LinearMap.id : M →ₗ[Λ] M) _root_.LinearMap.id⟩

/-- Two left `Λ`-linear maps `f, g` are projectively homotopic if `f - g` factors through a
projective `Λ`-module. -/
def ProjectiveHomotopic (f g : M →ₗ[Λ] N) : Prop := FactorsThroughProjective (f - g)

/-- Definitional unfolding of `PaperLib.LinearMap.ProjectiveHomotopic`. -/
theorem projectiveHomotopic_def (f g : M →ₗ[Λ] N) :
    ProjectiveHomotopic f g ↔ FactorsThroughProjective (f - g) := by
  exact Iff.rfl

/-- Reflexivity of `PaperLib.LinearMap.ProjectiveHomotopic`. -/
@[refl] theorem ProjectiveHomotopic.refl (f : M →ₗ[Λ] N) : ProjectiveHomotopic f f := by
  simp [ProjectiveHomotopic]

/-- Symmetry of `PaperLib.LinearMap.ProjectiveHomotopic`. -/
@[symm] theorem ProjectiveHomotopic.symm {f g : M →ₗ[Λ] N} (h : ProjectiveHomotopic f g) :
    ProjectiveHomotopic g f := by rw [ProjectiveHomotopic, ← neg_sub]; exact h.neg

/-- Transitivity of `PaperLib.LinearMap.ProjectiveHomotopic`. -/
@[trans] theorem ProjectiveHomotopic.trans {f₁ f₂ f₃ : M →ₗ[Λ] N}
    (h₁₂ : ProjectiveHomotopic f₁ f₂) (h₂₃ : ProjectiveHomotopic f₂ f₃) :
    ProjectiveHomotopic f₁ f₃ := by
  rw [ProjectiveHomotopic, ← sub_add_sub_cancel f₁ f₂ f₃]; exact h₁₂.add h₂₃

/-- A left `Λ`-linear map `f : M →ₗ[Λ] N` is a projective homotopy equivalence if it admits a
two-sided inverse modulo maps factoring through projectives. -/
def IsProjectiveHomotopyEquiv (f : M →ₗ[Λ] N) : Prop :=
  ∃ g : N →ₗ[Λ] M, FactorsThroughProjective (_root_.LinearMap.id - g.comp f) ∧
    FactorsThroughProjective (_root_.LinearMap.id - f.comp g)

/-- Definitional unfolding of `PaperLib.LinearMap.IsProjectiveHomotopyEquiv`. -/
theorem isProjectiveHomotopyEquiv_def (f : M →ₗ[Λ] N) :
    IsProjectiveHomotopyEquiv f ↔ ∃ g : N →ₗ[Λ] M,
      FactorsThroughProjective (_root_.LinearMap.id - g.comp f) ∧
      FactorsThroughProjective (_root_.LinearMap.id - f.comp g) := by
  exact Iff.rfl

/-- The identity linear map is a projective homotopy equivalence. -/
@[simp] theorem IsProjectiveHomotopyEquiv.id :
    IsProjectiveHomotopyEquiv (_root_.LinearMap.id : M →ₗ[Λ] M) := by
  exact ⟨_root_.LinearMap.id, by simp, by simp⟩

end Ideal

end LinearMap

namespace LinearEquiv

variable {Λ : Type u} [Ring Λ] {M : Type v} [AddCommGroup M] [Module Λ M]
  {N : Type w} [AddCommGroup N] [Module Λ N]

/-- Every linear equivalence is a projective homotopy equivalence. -/
theorem isProjectiveHomotopyEquiv (e : M ≃ₗ[Λ] N) :
    LinearMap.IsProjectiveHomotopyEquiv e.toLinearMap := by
  exact ⟨e.symm.toLinearMap, by simp, by simp⟩

end LinearEquiv

namespace LinearMap

section Ideal

variable {Λ : Type u} [Ring Λ] {L : Type x} [AddCommGroup L] [Module Λ L]
  {M : Type v} [AddCommGroup M] [Module Λ M] {N : Type w} [AddCommGroup N] [Module Λ N]
  {K : Type z} [AddCommGroup K] [Module Λ K]

/-- Projective homotopy equivalences are closed under composition. -/
theorem IsProjectiveHomotopyEquiv.comp {g : N →ₗ[Λ] K} {f : M →ₗ[Λ] N}
    (hg : IsProjectiveHomotopyEquiv g) (hf : IsProjectiveHomotopyEquiv f) :
    IsProjectiveHomotopyEquiv (g.comp f) := by
  rcases hf with ⟨f', hf₁, hf₂⟩; rcases hg with ⟨g', hg₁, hg₂⟩
  refine ⟨f'.comp g', ?_, ?_⟩
  · have h₁ : _root_.LinearMap.id - (f'.comp g').comp (g.comp f) =
        (_root_.LinearMap.id - f'.comp f) + f'.comp ((_root_.LinearMap.id - g'.comp g).comp f) := by
      ext; simp [sub_eq_add_neg]
    exact h₁ ▸ hf₁.add ((hg₁.comp_right f).comp_left f')
  · have h₂ : _root_.LinearMap.id - (g.comp f).comp (f'.comp g') =
        (_root_.LinearMap.id - g.comp g') + g.comp ((_root_.LinearMap.id - f.comp f').comp g') := by
      ext; simp [sub_eq_add_neg]
    exact h₂ ▸ hg₂.add ((hf₂.comp_right g').comp_left g)

/-- Postcomposing with a projective homotopy equivalence preserves and reflects the property. -/
theorem isProjectiveHomotopyEquiv_comp_left_iff {g : N →ₗ[Λ] K}
    (hg : IsProjectiveHomotopyEquiv g) (f : M →ₗ[Λ] N) :
    IsProjectiveHomotopyEquiv (g.comp f) ↔ IsProjectiveHomotopyEquiv f := by
  refine ⟨fun ⟨v, hv₁, hv₂⟩ ↦ ?_, hg.comp⟩
  rcases hg with ⟨g', hg₁, _⟩
  refine ⟨v.comp g, by simpa [_root_.LinearMap.comp_assoc] using hv₁, ?_⟩
  have h : _root_.LinearMap.id - f.comp (v.comp g) =
      (_root_.LinearMap.id - g'.comp g).comp (_root_.LinearMap.id - f.comp (v.comp g)) +
        g'.comp ((_root_.LinearMap.id - (g.comp f).comp v).comp g) := by ext; simp
  exact h ▸ (hg₁.comp_right _).add ((hv₂.comp_right g).comp_left g')

/-- Precomposing with a projective homotopy equivalence preserves and reflects the property. -/
theorem isProjectiveHomotopyEquiv_comp_right_iff {f : L →ₗ[Λ] M}
    (hf : IsProjectiveHomotopyEquiv f) (g : M →ₗ[Λ] N) :
    IsProjectiveHomotopyEquiv (g.comp f) ↔ IsProjectiveHomotopyEquiv g := by
  refine ⟨fun ⟨v, hv₁, hv₂⟩ ↦ ?_, fun hg ↦ hg.comp hf⟩
  rcases hf with ⟨f', _, hf₂⟩
  refine ⟨f.comp v, ?_, by simpa [_root_.LinearMap.comp_assoc] using hv₂⟩
  have h : _root_.LinearMap.id - (f.comp v).comp g =
      (_root_.LinearMap.id - (f.comp v).comp g).comp (_root_.LinearMap.id - f.comp f') +
        f.comp ((_root_.LinearMap.id - v.comp (g.comp f)).comp f') := by ext; simp; abel
  exact h ▸ (hf₂.comp_left _).add ((hv₁.comp_right f').comp_left f)

/-- Adding a projective right summand via `inl` is a projective homotopy equivalence. -/
theorem isProjectiveHomotopyEquiv_inl {Q : Type*} [AddCommGroup Q] [Module Λ Q]
    [_root_.Module.Projective Λ Q] : IsProjectiveHomotopyEquiv (_root_.LinearMap.inl Λ M Q) := by
  refine ⟨_root_.LinearMap.fst Λ M Q, by simp, ?_⟩
  have h : _root_.LinearMap.id - (_root_.LinearMap.inl Λ M Q).comp (_root_.LinearMap.fst Λ M Q) =
      (_root_.LinearMap.inr Λ M Q).comp (_root_.LinearMap.snd Λ M Q) :=
    _root_.LinearMap.ext fun _ ↦ by ext <;> simp
  exact h ▸ .of_comp (_root_.LinearMap.snd Λ M Q) (_root_.LinearMap.inr Λ M Q)

/-- Projecting away a projective right summand via `fst` is a projective homotopy equivalence. -/
theorem isProjectiveHomotopyEquiv_fst {Q : Type*} [AddCommGroup Q] [Module Λ Q]
    [_root_.Module.Projective Λ Q] : IsProjectiveHomotopyEquiv (_root_.LinearMap.fst Λ M Q) := by
  refine ⟨_root_.LinearMap.inl Λ M Q, ?_, by simp⟩
  have h : _root_.LinearMap.id - (_root_.LinearMap.inl Λ M Q).comp (_root_.LinearMap.fst Λ M Q) =
      (_root_.LinearMap.inr Λ M Q).comp (_root_.LinearMap.snd Λ M Q) :=
    _root_.LinearMap.ext fun _ ↦ by ext <;> simp
  exact h ▸ .of_comp (_root_.LinearMap.snd Λ M Q) (_root_.LinearMap.inr Λ M Q)

/-- Conjugating `e : M × P ≃ₗ[Λ] N × Q` (`P, Q` projective) by `inl` and `fst` yields a projective
homotopy equivalence `M →ₗ[Λ] N`. -/
theorem isProjectiveHomotopyEquiv_fst_comp_linearEquiv_comp_inl
    {P Q : Type*} [AddCommGroup P] [Module Λ P] [AddCommGroup Q] [Module Λ Q]
    [_root_.Module.Projective Λ P] [_root_.Module.Projective Λ Q] (e : (M × P) ≃ₗ[Λ] (N × Q)) :
    IsProjectiveHomotopyEquiv
      ((_root_.LinearMap.fst Λ N Q).comp (e.toLinearMap.comp (_root_.LinearMap.inl Λ M P))) :=
  isProjectiveHomotopyEquiv_fst.comp
    ((PaperLib.LinearEquiv.isProjectiveHomotopyEquiv e).comp isProjectiveHomotopyEquiv_inl)

end Ideal

end LinearMap

namespace Module

/-- Two left `Λ`-modules `M` and `N` are projectively homotopy equivalent if there exists a
projective homotopy equivalence `f : M →ₗ[Λ] N`. -/
def IsProjectiveHomotopyEquiv (Λ : Type u) [Ring Λ] (M : Type v) (N : Type w)
    [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] : Prop :=
  ∃ f : M →ₗ[Λ] N, LinearMap.IsProjectiveHomotopyEquiv f

/-- Definitional unfolding of `PaperLib.Module.IsProjectiveHomotopyEquiv`. -/
theorem isProjectiveHomotopyEquiv_def (Λ : Type u) [Ring Λ] (M : Type v) (N : Type w)
    [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] :
    IsProjectiveHomotopyEquiv Λ M N ↔
      ∃ f : M →ₗ[Λ] N, LinearMap.IsProjectiveHomotopyEquiv f := by
  exact Iff.rfl

/-- Reflexivity of `PaperLib.Module.IsProjectiveHomotopyEquiv`. -/
theorem IsProjectiveHomotopyEquiv.refl (Λ : Type u) [Ring Λ] (M : Type v)
    [AddCommGroup M] [Module Λ M] : IsProjectiveHomotopyEquiv Λ M M := by
  exact ⟨_root_.LinearMap.id, .id⟩

/-- Symmetry of `PaperLib.Module.IsProjectiveHomotopyEquiv`. -/
theorem IsProjectiveHomotopyEquiv.symm {Λ : Type u} [Ring Λ] {M : Type v} {N : Type w}
    [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] :
    IsProjectiveHomotopyEquiv Λ M N → IsProjectiveHomotopyEquiv Λ N M := by
  rintro ⟨f, g, h₁, h₂⟩; exact ⟨g, f, h₂, h₁⟩

/-- Transitivity of `PaperLib.Module.IsProjectiveHomotopyEquiv`. -/
theorem IsProjectiveHomotopyEquiv.trans {Λ : Type u} [Ring Λ]
    {M : Type v} {N : Type w} {K : Type z}
    [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] [AddCommGroup K] [Module Λ K] :
    IsProjectiveHomotopyEquiv Λ M N → IsProjectiveHomotopyEquiv Λ N K →
      IsProjectiveHomotopyEquiv Λ M K := by
  rintro ⟨f, hf⟩ ⟨g, hg⟩; exact ⟨g.comp f, hg.comp hf⟩

/-- Every linear equivalence `M ≃ₗ[Λ] N` induces
`PaperLib.Module.IsProjectiveHomotopyEquiv Λ M N`. -/
theorem IsProjectiveHomotopyEquiv.of_linearEquiv {Λ : Type u} [Ring Λ] {M : Type v} {N : Type w}
    [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] (e : M ≃ₗ[Λ] N) :
    IsProjectiveHomotopyEquiv Λ M N := by
  exact ⟨e.toLinearMap, PaperLib.LinearEquiv.isProjectiveHomotopyEquiv e⟩

end Module

namespace ModuleCat

variable {Λ : Type u} [Ring Λ] [Small.{v} Λ]

/-- A morphism `f : M ⟶ N` in `ModuleCat.{v} Λ` vanishes in `TauCeti`'s projective stable category
if and only if `f.hom` factors through a projective `Λ`-module. -/
@[grind =]
theorem projectiveStableFunctor_map_eq_zero_iff
    {M N : _root_.ModuleCat.{v} Λ} (f : M ⟶ N) :
    (ExactStructure.abelian (_root_.ModuleCat.{v} Λ)).projectiveStableFunctor.map f = 0 ↔
      LinearMap.FactorsThroughProjective f.hom := by
  rw [ExactStructure.projectiveStableFunctor_map_eq_zero_iff, ObjectProperty.factorsThrough_iff]
  refine ⟨fun ⟨Q, hQ, i, p, h⟩ ↦ ?_, fun ⟨P, _, _, _, g, h, hgh⟩ ↦ ?_⟩
  · subst h
    have : Projective Q := (ExactStructure.abelian_isProjective_iff Q).mp hQ
    have : _root_.Module.Projective Λ Q := inferInstance
    simpa [_root_.ModuleCat.hom_comp] using LinearMap.FactorsThroughProjective.of_comp i.hom p.hom
  · obtain ⟨ℓ, hℓ⟩ := _root_.Module.projective_lifting_property (Projective.π N).hom h
      ((_root_.ModuleCat.epi_iff_surjective (Projective.π N)).mp inferInstance)
    let i : M ⟶ Projective.over N := _root_.ModuleCat.ofHom (ℓ.comp g)
    refine ⟨Projective.over N,
      (ExactStructure.abelian_isProjective_iff (Projective.over N)).mpr inferInstance,
      i, Projective.π N, ?_⟩
    ext m; change f.hom m = (Projective.π N).hom (ℓ (g m))
    rw [← _root_.LinearMap.comp_apply, hℓ, ← _root_.LinearMap.comp_apply, hgh]

/-- A morphism `f : M ⟶ N` in `ModuleCat.{v} Λ` becomes an isomorphism in `TauCeti`'s projective
stable category if and only if `f.hom` is a projective homotopy equivalence. -/
@[grind =]
theorem isIso_projectiveStableFunctor_map_iff_projective_homotopy
    {M N : _root_.ModuleCat.{v} Λ} (f : M ⟶ N) :
    IsIso ((ExactStructure.abelian (_root_.ModuleCat.{v} Λ)).projectiveStableFunctor.map f) ↔
      LinearMap.IsProjectiveHomotopyEquiv f.hom := by
  rw [MorphismIdeal.isIso_quotientFunctor_map_iff]
  constructor
  · rintro ⟨g, hfg, hgf⟩
    have h₁ := (projectiveStableFunctor_map_eq_zero_iff (f ≫ g - 𝟙 M)).mp
      ((MorphismIdeal.quotientFunctor_map_eq_zero_iff _).mpr hfg)
    have h₂ := (projectiveStableFunctor_map_eq_zero_iff (g ≫ f - 𝟙 N)).mp
      ((MorphismIdeal.quotientFunctor_map_eq_zero_iff _).mpr hgf)
    refine ⟨g.hom, ?_, ?_⟩
    · rw [← neg_sub (g.hom.comp f.hom), LinearMap.factorsThroughProjective_neg_iff]; exact h₁
    · rw [← neg_sub (f.hom.comp g.hom), LinearMap.factorsThroughProjective_neg_iff]; exact h₂
  · rintro ⟨g, h₁, h₂⟩
    refine ⟨_root_.ModuleCat.ofHom g, ?_, ?_⟩ <;>
    · rw [← MorphismIdeal.quotientFunctor_map_eq_zero_iff]
      change (ExactStructure.abelian (_root_.ModuleCat.{v} Λ)).projectiveStableFunctor.map _ = 0
      rwa [projectiveStableFunctor_map_eq_zero_iff, _root_.ModuleCat.hom_sub,
        _root_.ModuleCat.hom_comp, _root_.ModuleCat.hom_ofHom, _root_.ModuleCat.hom_id,
        ← neg_sub _root_.LinearMap.id, LinearMap.factorsThroughProjective_neg_iff]

end ModuleCat

namespace LinearMap

section DiagonalSplitting

variable {Λ A₁ A₂ B₁ B₂ D : Type*} [Ring Λ]
  [AddCommGroup A₁] [Module Λ A₁] [AddCommGroup A₂] [Module Λ A₂]
  [AddCommGroup B₁] [Module Λ B₁] [AddCommGroup B₂] [Module Λ B₂]
  [AddCommGroup D] [Module Λ D]

/-- Left component projection of diagonal splitting for `f₁.prodMap f₂`. -/
theorem IsProjectiveHomotopyEquiv.of_prodMap_left {f₁ : A₁ →ₗ[Λ] B₁} {f₂ : A₂ →ₗ[Λ] B₂}
    (hf : IsProjectiveHomotopyEquiv (f₁.prodMap f₂)) : IsProjectiveHomotopyEquiv f₁ := by
  rcases hf with ⟨g, hgf, hfg⟩
  refine ⟨(_root_.LinearMap.fst Λ A₁ A₂).comp (g.comp (_root_.LinearMap.inl Λ B₁ B₂)), ?_, ?_⟩
  · have h : (_root_.LinearMap.id : A₁ →ₗ[Λ] A₁) -
        ((_root_.LinearMap.fst Λ A₁ A₂).comp (g.comp (_root_.LinearMap.inl Λ B₁ B₂))).comp f₁ =
        (_root_.LinearMap.fst Λ A₁ A₂).comp
          ((_root_.LinearMap.id - g.comp (f₁.prodMap f₂)).comp
            (_root_.LinearMap.inl Λ A₁ A₂)) := by ext; simp
    exact h ▸ (hgf.comp_right (_root_.LinearMap.inl Λ A₁ A₂)).comp_left
      (_root_.LinearMap.fst Λ A₁ A₂)
  · have h : (_root_.LinearMap.id : B₁ →ₗ[Λ] B₁) -
        f₁.comp ((_root_.LinearMap.fst Λ A₁ A₂).comp (g.comp (_root_.LinearMap.inl Λ B₁ B₂))) =
        (_root_.LinearMap.fst Λ B₁ B₂).comp
          ((_root_.LinearMap.id - (f₁.prodMap f₂).comp g).comp
            (_root_.LinearMap.inl Λ B₁ B₂)) := by ext; simp
    exact h ▸ (hfg.comp_right (_root_.LinearMap.inl Λ B₁ B₂)).comp_left
      (_root_.LinearMap.fst Λ B₁ B₂)

/-- Right component projection of diagonal splitting for `f₁.prodMap f₂`. -/
theorem IsProjectiveHomotopyEquiv.of_prodMap_right {f₁ : A₁ →ₗ[Λ] B₁} {f₂ : A₂ →ₗ[Λ] B₂}
    (hf : IsProjectiveHomotopyEquiv (f₁.prodMap f₂)) : IsProjectiveHomotopyEquiv f₂ := by
  have h : f₂.prodMap f₁ = (_root_.LinearEquiv.prodComm Λ B₁ B₂).toLinearMap.comp
      ((f₁.prodMap f₂).comp (_root_.LinearEquiv.prodComm Λ A₂ A₁).toLinearMap) :=
    _root_.LinearMap.ext fun _ ↦ rfl
  exact (h ▸ (PaperLib.LinearEquiv.isProjectiveHomotopyEquiv
      (_root_.LinearEquiv.prodComm Λ B₁ B₂)).comp
    (hf.comp (PaperLib.LinearEquiv.isProjectiveHomotopyEquiv
      (_root_.LinearEquiv.prodComm Λ A₂ A₁)))).of_prodMap_left

/-- **Diagonal Splitting**: `f₁.prodMap f₂` is a projective homotopy equivalence if and only if
both `f₁` and `f₂` are projective homotopy equivalences. -/
@[grind =]
theorem isProjectiveHomotopyEquiv_prodMap_iff (f₁ : A₁ →ₗ[Λ] B₁) (f₂ : A₂ →ₗ[Λ] B₂) :
    IsProjectiveHomotopyEquiv (f₁.prodMap f₂) ↔
      IsProjectiveHomotopyEquiv f₁ ∧ IsProjectiveHomotopyEquiv f₂ := by
  refine ⟨fun h ↦ ⟨h.of_prodMap_left, h.of_prodMap_right⟩, ?_⟩
  rintro ⟨⟨g₁, ⟨P₁, _, _, _, u₁, v₁, huv₁⟩, ⟨Q₁, _, _, _, r₁, s₁, hrs₁⟩⟩,
    ⟨g₂, ⟨P₂, _, _, _, u₂, v₂, huv₂⟩, ⟨Q₂, _, _, _, r₂, s₂, hrs₂⟩⟩⟩
  refine ⟨g₁.prodMap g₂, ?_, ?_⟩
  · have h : _root_.LinearMap.id - (g₁.prodMap g₂).comp (f₁.prodMap f₂) =
        (v₁.prodMap v₂).comp (u₁.prodMap u₂) := by
      rw [show _root_.LinearMap.id - (g₁.prodMap g₂).comp (f₁.prodMap f₂) =
          (_root_.LinearMap.id - g₁.comp f₁).prodMap (_root_.LinearMap.id - g₂.comp f₂) from
        _root_.LinearMap.ext fun _ ↦ by ext <;> simp, ← huv₁, ← huv₂]
      exact _root_.LinearMap.ext fun _ ↦ rfl
    exact h ▸ .of_comp (u₁.prodMap u₂) (v₁.prodMap v₂)
  · have h : _root_.LinearMap.id - (f₁.prodMap f₂).comp (g₁.prodMap g₂) =
        (s₁.prodMap s₂).comp (r₁.prodMap r₂) := by
      rw [show _root_.LinearMap.id - (f₁.prodMap f₂).comp (g₁.prodMap g₂) =
          (_root_.LinearMap.id - f₁.comp g₁).prodMap (_root_.LinearMap.id - f₂.comp g₂) from
        _root_.LinearMap.ext fun _ ↦ by ext <;> simp, ← hrs₁, ← hrs₂]
      exact _root_.LinearMap.ext fun _ ↦ rfl
    exact h ▸ .of_comp (r₁.prodMap r₂) (s₁.prodMap s₂)

/-- Coproduct diagonal splitting across a linear equivalence `e : B₁ × B₂ ≃ₗ[Λ] D`. -/
theorem isProjectiveHomotopyEquiv_coprod_of_linearEquiv_iff
    (e : (B₁ × B₂) ≃ₗ[Λ] D) (f₁ : A₁ →ₗ[Λ] B₁) (f₂ : A₂ →ₗ[Λ] B₂) :
    IsProjectiveHomotopyEquiv
      (((e.toLinearMap.comp (_root_.LinearMap.inl Λ B₁ B₂)).comp f₁).coprod
        ((e.toLinearMap.comp (_root_.LinearMap.inr Λ B₁ B₂)).comp f₂)) ↔
      IsProjectiveHomotopyEquiv f₁ ∧ IsProjectiveHomotopyEquiv f₂ := by
  have h : (((e.toLinearMap.comp (_root_.LinearMap.inl Λ B₁ B₂)).comp f₁).coprod
      ((e.toLinearMap.comp (_root_.LinearMap.inr Λ B₁ B₂)).comp f₂)) =
        e.toLinearMap.comp (f₁.prodMap f₂) :=
    by ext x <;> simp
  rw [h, isProjectiveHomotopyEquiv_comp_left_iff
      (PaperLib.LinearEquiv.isProjectiveHomotopyEquiv e),
    isProjectiveHomotopyEquiv_prodMap_iff]

/-- Coordinatewise projection of diagonal splitting for an indexed product map. -/
theorem IsProjectiveHomotopyEquiv.of_pi {ι : Type*} {M N : ι → Type*}
    [∀ j, AddCommGroup (M j)] [∀ j, Module Λ (M j)]
    [∀ j, AddCommGroup (N j)] [∀ j, Module Λ (N j)] {f : ∀ j, M j →ₗ[Λ] N j}
    (hf : IsProjectiveHomotopyEquiv
      (_root_.LinearMap.pi fun j ↦ (f j).comp (_root_.LinearMap.proj j)))
    (i : ι) : IsProjectiveHomotopyEquiv (f i) := by
  classical
  rcases hf with ⟨g, hgf, hfg⟩
  let Φ : (∀ j, M j) →ₗ[Λ] ∀ j, N j :=
    _root_.LinearMap.pi fun j ↦ (f j).comp (_root_.LinearMap.proj j)
  refine ⟨(_root_.LinearMap.proj i).comp (g.comp (_root_.LinearMap.single Λ N i)), ?_, ?_⟩
  · have hΦ (m : M i) : Φ (Pi.single i m) = Pi.single i (f i m) := by
      ext j; by_cases hji : j = i
      · subst hji; simp [Φ]
      · simp [Φ, Pi.single_eq_of_ne hji]
    have h : (_root_.LinearMap.id : M i →ₗ[Λ] M i) -
        ((_root_.LinearMap.proj i).comp (g.comp (_root_.LinearMap.single Λ N i))).comp (f i) =
        (_root_.LinearMap.proj i).comp
          ((_root_.LinearMap.id - g.comp Φ).comp (_root_.LinearMap.single Λ M i)) := by
      ext m; simp [hΦ m]
    exact h ▸ (hgf.comp_right (_root_.LinearMap.single Λ M i)).comp_left
      (_root_.LinearMap.proj i)
  · have h : (_root_.LinearMap.id : N i →ₗ[Λ] N i) -
        (f i).comp ((_root_.LinearMap.proj i).comp (g.comp (_root_.LinearMap.single Λ N i))) =
        (_root_.LinearMap.proj i).comp
          ((_root_.LinearMap.id - Φ.comp g).comp (_root_.LinearMap.single Λ N i)) := by
      ext n; simp [Φ]
    exact h ▸ (hfg.comp_right (_root_.LinearMap.single Λ N i)).comp_left
      (_root_.LinearMap.proj i)

/-- Over a finite index type `ι`, an indexed diagonal map is a projective homotopy equivalence iff
each coordinate map `f i` is a projective homotopy equivalence. -/
theorem isProjectiveHomotopyEquiv_pi_iff {ι : Type*} [Finite ι] {M N : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module Λ (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module Λ (N i)] (f : ∀ i, M i →ₗ[Λ] N i) :
    IsProjectiveHomotopyEquiv (_root_.LinearMap.pi fun i ↦ (f i).comp (_root_.LinearMap.proj i)) ↔
      ∀ i, IsProjectiveHomotopyEquiv (f i) := by
  classical
  let _ := Fintype.ofFinite ι
  refine ⟨fun h i ↦ h.of_pi i, fun h ↦ ?_⟩
  choose g h₁ h₂ using h
  refine ⟨_root_.LinearMap.pi fun i ↦ (g i).comp (_root_.LinearMap.proj i), ?_, ?_⟩
  · have hsum (S : Finset ι) : FactorsThroughProjective
        (∑ i ∈ S, (_root_.LinearMap.single Λ M i).comp
          ((_root_.LinearMap.id - (g i).comp (f i)).comp (_root_.LinearMap.proj i))) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]; exact (((h₁ a).comp_right _).comp_left _).add ih
    have heq : _root_.LinearMap.id -
        (_root_.LinearMap.pi fun i ↦ (g i).comp (_root_.LinearMap.proj i)).comp
          (_root_.LinearMap.pi fun i ↦ (f i).comp (_root_.LinearMap.proj i)) =
        ∑ i, (_root_.LinearMap.single Λ M i).comp ((_root_.LinearMap.id - (g i).comp (f i)).comp
          (_root_.LinearMap.proj i)) := by
      ext x j; simp
    exact heq ▸ hsum Finset.univ
  · have hsum (S : Finset ι) : FactorsThroughProjective
        (∑ i ∈ S, (_root_.LinearMap.single Λ N i).comp
          ((_root_.LinearMap.id - (f i).comp (g i)).comp (_root_.LinearMap.proj i))) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]; exact (((h₂ a).comp_right _).comp_left _).add ih
    have heq : _root_.LinearMap.id -
        (_root_.LinearMap.pi fun i ↦ (f i).comp (_root_.LinearMap.proj i)).comp
          (_root_.LinearMap.pi fun i ↦ (g i).comp (_root_.LinearMap.proj i)) =
        ∑ i, (_root_.LinearMap.single Λ N i).comp ((_root_.LinearMap.id - (f i).comp (g i)).comp
          (_root_.LinearMap.proj i)) := by
      ext y j; simp
    exact heq ▸ hsum Finset.univ

end DiagonalSplitting

end LinearMap

section TorsionCancellation

namespace Module

section BinaryTorsionCancellation

variable {Λ : Type u} [Ring Λ]
  {X : Type v} [AddCommGroup X] [Module Λ X]
  {Y : Type w} [AddCommGroup Y] [Module Λ Y]
  {T : Type x} [AddCommGroup T] [Module Λ T]
  {T' : Type z} [AddCommGroup T'] [Module Λ T']

/-- If `Y` is `ℤ`-torsion-free and `e : (X × T) ≃ₗ[Λ] (Y × T')` maps `X × {0}` into `Y × {0}`
(i.e. `snd ∘ e ∘ inl = 0`), then `X` is `ℤ`-torsion-free. -/
theorem noZeroSMulDivisors_int_of_torsion_stabilized_equiv
    [NoZeroSMulDivisors ℤ Y] (e : (X × T) ≃ₗ[Λ] (Y × T'))
    (hsnd : (_root_.LinearMap.snd Λ Y T').comp
      (e.toLinearMap.comp (_root_.LinearMap.inl Λ X T)) = 0) :
    NoZeroSMulDivisors ℤ X := by
  let ι : X →ₗ[Λ] Y :=
    (_root_.LinearMap.fst Λ Y T').comp (e.toLinearMap.comp (_root_.LinearMap.inl Λ X T))
  have hinj : Function.Injective ι := by
    intro x₁ x₂ h
    have hsnd_eq : (e (x₁, 0)).2 = (e (x₂, 0)).2 := by
      have h1 : (e (x₁, 0)).2 = 0 := _root_.LinearMap.congr_fun hsnd x₁
      have h2 : (e (x₂, 0)).2 = 0 := _root_.LinearMap.congr_fun hsnd x₂
      rw [h1, h2]
    exact congrArg Prod.fst (e.injective (Prod.ext h hsnd_eq))
  exact hinj.noZeroSMulDivisors ι (map_zero ι) (fun c x ↦ map_zsmul ι c x)

private lemma torsionProj_comp_cancel [NoZeroSMulDivisors ℤ Y]
    (hT : IsAddTorsion T) (e : (X × T) ≃ₗ[Λ] (Y × T')) (y : Y) :
    (e ((e.symm (y, 0)).1, 0)).1 = y := by
  let z : X × T := e.symm (y, 0)
  obtain ⟨n, hn, hnt⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hT z.2)
  have hdiff : ((z.1, 0) : X × T) - z = (0, -z.2) := by
    ext <;> simp [z]
  have hnsmul : (n : ℤ) • ((e (z.1, 0)).1 - y) = 0 := by
    have hez : (e z).1 = y := by simp [z]
    have he0 : (n : ℤ) • (e (z.1, 0) - e z) = 0 := by
      rw [← map_sub e, ← map_zsmul e, hdiff,
        show (n : ℤ) • ((0 : X), -z.2) = 0 by ext <;> simp [natCast_zsmul, hnt],
        map_zero]
    rw [← hez]
    exact congrArg Prod.fst he0
  exact sub_eq_zero.mp ((smul_eq_zero.mp hnsmul).resolve_left (Int.natCast_ne_zero.mpr hn.ne'))

/-- **Binary Torsion Cancellation**: when `X` and `Y` are `ℤ`-torsion-free and `T, T'` are
additive torsion groups, any `Λ`-linear equivalence `e : (X × T) ≃ₗ[Λ] (Y × T')` induces a
`Λ`-linear equivalence `X ≃ₗ[Λ] Y` via `fst ∘ e ∘ inl`. -/
def torsionQuotientStabilizedEquiv
    [NoZeroSMulDivisors ℤ X] [NoZeroSMulDivisors ℤ Y]
    (hT : IsAddTorsion T) (hT' : IsAddTorsion T') (e : (X × T) ≃ₗ[Λ] (Y × T')) :
    X ≃ₗ[Λ] Y :=
  _root_.LinearEquiv.ofLinearMap
    ((_root_.LinearMap.fst Λ Y T').comp (e.toLinearMap.comp (_root_.LinearMap.inl Λ X T)))
    ((_root_.LinearMap.fst Λ X T).comp (e.symm.toLinearMap.comp (_root_.LinearMap.inl Λ Y T')))
    (by exact _root_.LinearMap.ext (torsionProj_comp_cancel hT e))
    (by exact _root_.LinearMap.ext (torsionProj_comp_cancel hT' e.symm))

/-- Forward evaluation of `PaperLib.Module.torsionQuotientStabilizedEquiv`. -/
@[simp, grind =]
theorem torsionQuotientStabilizedEquiv_apply
    [NoZeroSMulDivisors ℤ X] [NoZeroSMulDivisors ℤ Y]
    (hT : IsAddTorsion T) (hT' : IsAddTorsion T') (e : (X × T) ≃ₗ[Λ] (Y × T')) (x : X) :
    torsionQuotientStabilizedEquiv hT hT' e x = (e (x, 0)).1 := by rfl

/-- Inverse evaluation of `PaperLib.Module.torsionQuotientStabilizedEquiv`. -/
@[simp, grind =]
theorem torsionQuotientStabilizedEquiv_symm_apply
    [NoZeroSMulDivisors ℤ X] [NoZeroSMulDivisors ℤ Y]
    (hT : IsAddTorsion T) (hT' : IsAddTorsion T') (e : (X × T) ≃ₗ[Λ] (Y × T')) (y : Y) :
    (torsionQuotientStabilizedEquiv hT hT' e).symm y = (e.symm (y, 0)).1 := by rfl

/-- Underlying linear map of `PaperLib.Module.torsionQuotientStabilizedEquiv`. -/
@[grind =]
theorem toLinearMap_torsionQuotientStabilizedEquiv
    [NoZeroSMulDivisors ℤ X] [NoZeroSMulDivisors ℤ Y]
    (hT : IsAddTorsion T) (hT' : IsAddTorsion T') (e : (X × T) ≃ₗ[Λ] (Y × T')) :
    (torsionQuotientStabilizedEquiv hT hT' e).toLinearMap =
      (_root_.LinearMap.fst Λ Y T').comp (e.toLinearMap.comp (_root_.LinearMap.inl Λ X T)) := by
  rfl

/-- Underlying inverse linear map of `PaperLib.Module.torsionQuotientStabilizedEquiv`. -/
@[grind =]
theorem symm_toLinearMap_torsionQuotientStabilizedEquiv
    [NoZeroSMulDivisors ℤ X] [NoZeroSMulDivisors ℤ Y]
    (hT : IsAddTorsion T) (hT' : IsAddTorsion T') (e : (X × T) ≃ₗ[Λ] (Y × T')) :
    (torsionQuotientStabilizedEquiv hT hT' e).symm.toLinearMap =
      (_root_.LinearMap.fst Λ X T).comp
        (e.symm.toLinearMap.comp (_root_.LinearMap.inl Λ Y T')) := by
  rfl

end BinaryTorsionCancellation

end Module

private lemma torsion_stabilized_left_defect
    {Λ : Type u} [Ring Λ] {A B P Q T T' : Type*}
    [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B]
    [AddCommGroup P] [Module Λ P] [AddCommGroup Q] [Module Λ Q]
    [AddCommGroup T] [Module Λ T] [AddCommGroup T'] [Module Λ T']
    [_root_.Module.Projective Λ Q] [NoZeroSMulDivisors ℤ A] (hT' : IsAddTorsion T')
    (e : ((A × P) × T) ≃ₗ[Λ] ((B × Q) × T')) :
    LinearMap.FactorsThroughProjective
      ((_root_.LinearMap.id : A →ₗ[Λ] A) -
        ((_root_.LinearMap.fst Λ A P).comp
          ((_root_.LinearMap.fst Λ (A × P) T).comp
            (e.symm.toLinearMap.comp
              ((_root_.LinearMap.inl Λ (B × Q) T').comp (_root_.LinearMap.inl Λ B Q))))).comp
          ((_root_.LinearMap.fst Λ B Q).comp
            ((_root_.LinearMap.fst Λ (B × Q) T').comp
              (e.toLinearMap.comp
                ((_root_.LinearMap.inl Λ (A × P) T).comp (_root_.LinearMap.inl Λ A P)))))) := by
  let k : A →ₗ[Λ] Q :=
    (_root_.LinearMap.snd Λ B Q).comp
      ((_root_.LinearMap.fst Λ (B × Q) T').comp
        (e.toLinearMap.comp
          ((_root_.LinearMap.inl Λ (A × P) T).comp (_root_.LinearMap.inl Λ A P))))
  let ℓ : Q →ₗ[Λ] A :=
    (_root_.LinearMap.fst Λ A P).comp
      ((_root_.LinearMap.fst Λ (A × P) T).comp
        (e.symm.toLinearMap.comp
          ((_root_.LinearMap.inl Λ (B × Q) T').comp (_root_.LinearMap.inr Λ B Q))))
  have hfac : (_root_.LinearMap.id : A →ₗ[Λ] A) -
      ((_root_.LinearMap.fst Λ A P).comp
        ((_root_.LinearMap.fst Λ (A × P) T).comp
          (e.symm.toLinearMap.comp
            ((_root_.LinearMap.inl Λ (B × Q) T').comp (_root_.LinearMap.inl Λ B Q))))).comp
        ((_root_.LinearMap.fst Λ B Q).comp
          ((_root_.LinearMap.fst Λ (B × Q) T').comp
            (e.toLinearMap.comp
              ((_root_.LinearMap.inl Λ (A × P) T).comp (_root_.LinearMap.inl Λ A P))))) =
      ℓ.comp k := by
    ext a
    let w : (B × Q) × T' := e ((a, 0), 0)
    obtain ⟨n, hn, hnt'⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hT' w.2)
    have hsplit : w - ((w.1.1, 0), 0) - ((0, w.1.2), 0) = ((0, 0), w.2) := by
      ext <;> simp [w]
    have htor : (e.symm ((0, 0), w.2)).1.1 = 0 := by
      have hnsmul : (n : ℤ) • (e.symm ((0, 0), w.2)).1.1 = 0 := by
        have hntZ : (n : ℤ) • w.2 = 0 := by rw [natCast_zsmul]; exact hnt'
        have hsmul : (n : ℤ) • ((0 : B × Q), w.2) = ((0 : B × Q), (n : ℤ) • w.2) := by
          ext <;> simp
        have hzero : e.symm ((0 : B × Q), (n : ℤ) • w.2) = 0 := by
          rw [hntZ]; exact map_zero e.symm
        calc
          (n : ℤ) • (e.symm ((0, 0), w.2)).1.1
              = (e.symm ((n : ℤ) • ((0 : B × Q), w.2))).1.1 := by
                rw [map_zsmul]; rfl
          _ = (e.symm ((0 : B × Q), (n : ℤ) • w.2)).1.1 := by rw [hsmul]
          _ = 0 := by rw [hzero]; rfl
      exact (smul_eq_zero.mp hnsmul).resolve_left (Int.natCast_ne_zero.mpr hn.ne')
    have hlin : (e.symm w).1.1 - (e.symm ((w.1.1, 0), 0)).1.1 -
        (e.symm ((0, w.1.2), 0)).1.1 = 0 := by
      calc
        (e.symm w).1.1 - (e.symm ((w.1.1, 0), 0)).1.1 - (e.symm ((0, w.1.2), 0)).1.1
            = (e.symm (w - ((w.1.1, 0), 0) - ((0, w.1.2), 0))).1.1 := by
              rw [map_sub, map_sub]; rfl
        _ = (e.symm ((0, 0), w.2)).1.1 := by rw [hsplit]
        _ = 0 := htor
    have hew : (e.symm w).1.1 = a := by simp [w]
    rw [hew] at hlin
    exact sub_eq_zero.mp hlin
  rw [hfac]
  exact .of_comp k ℓ

namespace LinearMap

variable {Λ : Type u} [Ring Λ]
  {A B P Q T T' : Type*}
  [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B]
  [AddCommGroup P] [Module Λ P] [AddCommGroup Q] [Module Λ Q]
  [AddCommGroup T] [Module Λ T] [AddCommGroup T'] [Module Λ T']

/-- **Projective and Torsion Stabilization (Map Level)**: if `A, B` are `ℤ`-torsion-free,
`P, Q` are projective `Λ`-modules, `T, T'` are `IsAddTorsion`, and
`e : ((A × P) × T) ≃ₗ[Λ] ((B × Q) × T')`, then the `(A, B)`-block
`fst ∘ fst ∘ e ∘ inl ∘ inl : A →ₗ[Λ] B` is a projective homotopy equivalence. -/
theorem isProjectiveHomotopyEquiv_of_torsion_stabilized_equiv
    [_root_.Module.Projective Λ P] [_root_.Module.Projective Λ Q]
    [NoZeroSMulDivisors ℤ A] [NoZeroSMulDivisors ℤ B]
    (hT : IsAddTorsion T) (hT' : IsAddTorsion T')
    (e : ((A × P) × T) ≃ₗ[Λ] ((B × Q) × T')) :
    IsProjectiveHomotopyEquiv
      ((_root_.LinearMap.fst Λ B Q).comp
        ((_root_.LinearMap.fst Λ (B × Q) T').comp
          (e.toLinearMap.comp
            ((_root_.LinearMap.inl Λ (A × P) T).comp (_root_.LinearMap.inl Λ A P))))) := by
  exact ⟨(_root_.LinearMap.fst Λ A P).comp
      ((_root_.LinearMap.fst Λ (A × P) T).comp
        (e.symm.toLinearMap.comp
          ((_root_.LinearMap.inl Λ (B × Q) T').comp (_root_.LinearMap.inl Λ B Q)))),
    torsion_stabilized_left_defect hT' e, torsion_stabilized_left_defect hT e.symm⟩

end LinearMap

namespace Module

variable {Λ : Type u} [Ring Λ]
  {A B P Q T T' : Type*}
  [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B]
  [AddCommGroup P] [Module Λ P] [AddCommGroup Q] [Module Λ Q]
  [AddCommGroup T] [Module Λ T] [AddCommGroup T'] [Module Λ T']

/-- **Projective and Torsion Stabilization (Module Level)**: if `A, B` are `ℤ`-torsion-free,
`P, Q` are projective `Λ`-modules, `T, T'` are `IsAddTorsion`, and
`((A × P) × T) ≃ₗ[Λ] ((B × Q) × T')`, then `A` and `B` are projectively homotopy equivalent. -/
theorem isProjectiveHomotopyEquiv_of_torsion_stabilized_equiv
    [_root_.Module.Projective Λ P] [_root_.Module.Projective Λ Q]
    [NoZeroSMulDivisors ℤ A] [NoZeroSMulDivisors ℤ B]
    (hT : IsAddTorsion T) (hT' : IsAddTorsion T')
    (e : ((A × P) × T) ≃ₗ[Λ] ((B × Q) × T')) :
    IsProjectiveHomotopyEquiv Λ A B := by
  exact ⟨_, LinearMap.isProjectiveHomotopyEquiv_of_torsion_stabilized_equiv hT hT' e⟩

end Module

end TorsionCancellation

end ProjectiveHomotopy

namespace LinearMap

/-- Positive and negative separation examples over `ℤ` for
`PaperLib.LinearMap.FactorsThroughProjective` on `ℤ × ZMod 2`. -/
theorem exists_nontrivial_factorsThroughProjective_and_not_int :
    (∃ f : (ℤ × ZMod 2) →ₗ[ℤ] (ℤ × ZMod 2), f ≠ 0 ∧ FactorsThroughProjective f) ∧
      ∃ g : (ℤ × ZMod 2) →ₗ[ℤ] (ℤ × ZMod 2), ¬ FactorsThroughProjective g := by
  refine ⟨⟨(_root_.LinearMap.inl ℤ ℤ (ZMod 2)).comp (_root_.LinearMap.fst ℤ ℤ (ZMod 2)),
      fun h0 ↦ one_ne_zero (congrArg Prod.fst (_root_.LinearMap.congr_fun h0 (1, 0))),
      .of_comp (_root_.LinearMap.fst ℤ ℤ (ZMod 2)) (_root_.LinearMap.inl ℤ ℤ (ZMod 2))⟩,
    ⟨_root_.LinearMap.id, ?_⟩⟩
  rw [factorsThroughProjective_id_iff]
  rintro ⟨s, hs⟩
  have h2 : (2 : ℤ) • s (0, 1) = 0 := by
    rw [← map_zsmul, show (2 : ℤ) • ((0 : ℤ), (1 : ZMod 2)) = 0 from Prod.ext rfl (by decide),
      map_zero]
  have hs0 : s (0, 1) = 0 := by
    ext x
    have hx := congrArg (fun f : (ℤ × ZMod 2) →₀ ℤ ↦ f.toFun x) h2
    change 2 * (s (0, 1)).toFun x = 0 at hx
    change (s (0, 1)).toFun x = 0; omega
  have h01 : ((0 : ℤ), (1 : ZMod 2)) = 0 := by rw [← hs (0, 1), hs0, map_zero]
  exact one_ne_zero (congrArg Prod.snd h01)

/-- Negative separation example over `ℤ` for `PaperLib.LinearMap.ProjectiveHomotopic`: on
`ℤ × ZMod 2`, `LinearMap.id` and `0` are not projectively homotopic. -/
theorem not_projectiveHomotopic_id_zero_int :
    ¬ ProjectiveHomotopic (_root_.LinearMap.id : (ℤ × ZMod 2) →ₗ[ℤ] (ℤ × ZMod 2)) 0 := by
  rw [projectiveHomotopic_def, sub_zero, factorsThroughProjective_id_iff]
  obtain ⟨-, g, hg⟩ := exists_nontrivial_factorsThroughProjective_and_not_int
  intro hproj
  exact hg (.of_comp g _root_.LinearMap.id)

/-- Negative separation example over `ℤ` for `PaperLib.LinearMap.IsProjectiveHomotopyEquiv`: on
`ℤ × ZMod 2`, the zero endomorphism is not a projective homotopy equivalence. -/
theorem not_isProjectiveHomotopyEquiv_zero_int :
    ¬ IsProjectiveHomotopyEquiv (0 : (ℤ × ZMod 2) →ₗ[ℤ] (ℤ × ZMod 2)) := by
  rintro ⟨g, hg, -⟩
  rw [_root_.LinearMap.comp_zero, sub_zero] at hg
  exact not_projectiveHomotopic_id_zero_int (by simpa [projectiveHomotopic_def] using hg)

end LinearMap

namespace Module

/-- Negative separation example over `ℤ` for `PaperLib.Module.IsProjectiveHomotopyEquiv`: the
non-projective module `ℤ × ZMod 2` is not projectively homotopy equivalent to the projective
module `ℤ`. -/
theorem not_isProjectiveHomotopyEquiv_int_prod_zmod_two :
    ¬ IsProjectiveHomotopyEquiv ℤ (ℤ × ZMod 2) ℤ := by
  rintro ⟨f, g, hgf, -⟩
  have hid : LinearMap.FactorsThroughProjective
      (_root_.LinearMap.id : (ℤ × ZMod 2) →ₗ[ℤ] (ℤ × ZMod 2)) := by
    have hcomp : LinearMap.FactorsThroughProjective (g.comp f) := .of_comp f g
    simpa [sub_add_cancel] using hgf.add hcomp
  exact LinearMap.not_projectiveHomotopic_id_zero_int
    (by simpa [LinearMap.projectiveHomotopic_def] using hid)

end Module

section Examples

private def shearedTorsionEquiv : (ℤ × ZMod 2) ≃ₗ[ℤ] (ℤ × ZMod 2) where
  toFun x := (x.1, x.2 + (x.1 : ZMod 2))
  invFun y := (y.1, y.2 - (y.1 : ZMod 2))
  left_inv x := by ext <;> simp
  right_inv y := by ext <;> simp
  map_add' x y := by ext <;> simp [add_assoc, add_left_comm]
  map_smul' c x := by ext <;> simp

private lemma isAddTorsion_zmod_two : IsAddTorsion (ZMod 2) :=
  fun x ↦ isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by decide, by revert x; decide⟩

example : Module.torsionQuotientStabilizedEquiv isAddTorsion_zmod_two isAddTorsion_zmod_two
    shearedTorsionEquiv = _root_.LinearEquiv.refl ℤ ℤ := by
  ext x; rfl

example : NoZeroSMulDivisors ℤ ℤ :=
  Module.noZeroSMulDivisors_int_of_torsion_stabilized_equiv
    (_root_.LinearEquiv.refl ℤ (ℤ × ZMod 2)) (_root_.LinearMap.ext fun _ ↦ rfl)

example : Nonempty ((ZMod 2 × Unit) ≃ₗ[ℤ] (Unit × ZMod 2)) ∧ ¬ NoZeroSMulDivisors ℤ (ZMod 2) :=
  ⟨⟨_root_.LinearEquiv.prodComm ℤ (ZMod 2) Unit⟩, fun h ↦ by
    have h2 : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
    rcases smul_eq_zero.mp h2 with h0 | h1
    · exact (by decide : (2 : ℤ) ≠ 0) h0
    · exact one_ne_zero h1⟩

example : Module.IsProjectiveHomotopyEquiv ℤ ℤ ℤ :=
  Module.isProjectiveHomotopyEquiv_of_torsion_stabilized_equiv isAddTorsion_zmod_two
    isAddTorsion_zmod_two (_root_.LinearEquiv.refl ℤ ((ℤ × ℤ) × ZMod 2))

example :
    let Λ := ℤ × ZMod 2
    let _ : Module Λ ℤ := _root_.Module.compHom ℤ (RingHom.fst ℤ (ZMod 2))
    let _ : Module Λ (ZMod 2) := _root_.Module.compHom (ZMod 2) (RingHom.snd ℤ (ZMod 2))
    _root_.Module.Projective Λ (ZMod 2) ∧ ¬ NoZeroSMulDivisors ℤ (ZMod 2) ∧
      Module.IsProjectiveHomotopyEquiv Λ ℤ ℤ := by
  intro Λ _ _
  let s : ZMod 2 →ₗ[Λ] Λ :=
    { toFun := fun b ↦ (0, b)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r _ ↦ Prod.ext (mul_zero r.1).symm rfl }
  let p : Λ →ₗ[Λ] ZMod 2 :=
    { toFun := Prod.snd
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hp : _root_.Module.Projective Λ (ZMod 2) :=
    _root_.Module.Projective.of_split s p (_root_.LinearMap.ext fun _ ↦ rfl)
  have hnt : ¬ NoZeroSMulDivisors ℤ (ZMod 2) := fun h ↦ by
    have h2 : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
    rcases smul_eq_zero.mp h2 with h0 | h1
    · exact (by decide : (2 : ℤ) ≠ 0) h0
    · exact one_ne_zero h1
  let _ : _root_.Module.Projective Λ (ZMod 2) := hp
  let _ : Module Λ PUnit.{1} := _root_.Module.compHom PUnit (RingHom.fst ℤ (ZMod 2))
  have hT : IsAddTorsion PUnit.{1} := fun _ ↦
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, by decide, rfl⟩
  exact ⟨hp, hnt, Module.isProjectiveHomotopyEquiv_of_torsion_stabilized_equiv hT hT
    (_root_.LinearEquiv.refl Λ ((ℤ × ZMod 2) × PUnit.{1}))⟩

end Examples

end PaperLib
