/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Corteges of Affine Functions, Step-Affine Functions, and Rank Structure

Algebraic theory of corteges of affine and linear functionals, step-affine and step-linear
functions, regularity, and finite-rank / rank-one reductions over arbitrary real vector spaces:

1. **Corteges (`PaperLib.StepAffine.AffineCortege`)**: linearly ordered sets of affine functionals
   `f : X →ᵃ[ℝ] ℝ` surjecting onto `ℝ` on each prefix common-zero set `prefixZero`, with
   well-ordered supports `{f | f x ≠ 0}`, evaluating to `stepEval`.
2. **Structural properties**: linear independence of the linear parts `{f.linear | f ∈ ℱ}`
   (forcing finiteness in finite dimension), zero-set intersection, shift characterization of
   regularity (`u x = w (x - a)` with `w` step-linear), finite-rank regularity, and equivalence
   between rank-`1` step-affine functions and non-constant affine functions.

## Main definitions

* `PaperLib.StepAffine.AffineCortege`: linearly ordered cortege of affine functionals on `X`.
* `PaperLib.StepAffine.AffineCortege.prefixZero`: common zero set of strictly earlier functionals.
* `PaperLib.StepAffine.AffineCortege.ofFamily`, `PaperLib.StepAffine.AffineCortege.ofFinite`:
  constructors from linearly ordered and finite families of affine functionals.
* `PaperLib.StepAffine.AffineCortege.IsLinear`: predicate that every functional vanishes at `0`.
* `PaperLib.StepAffine.AffineCortege.stepEval`: lexicographic step-affine evaluation `u_ℱ`.
* `PaperLib.StepAffine.IsStepAffine`, `PaperLib.StepAffine.IsStepLinear`,
  `PaperLib.StepAffine.IsRegularStepAffine`, `PaperLib.StepAffine.IsFiniteRankStepAffine`,
  `PaperLib.StepAffine.HasStepAffineRank`: classes of step-affine functions and rank predicates.

## Main results

* `PaperLib.StepAffine.AffineCortege.stepEval_eq_zero_iff`,
  `PaperLib.StepAffine.AffineCortege.stepEval_pos_iff`,
  `PaperLib.StepAffine.AffineCortege.stepEval_neg_iff`,
  `PaperLib.StepAffine.AffineCortege.stepEval_reflect_eq_neg`,
  `PaperLib.StepAffine.AffineCortege.convex_setOf_stepEval_pos`,
  `PaperLib.StepAffine.AffineCortege.convex_setOf_stepEval_nonneg`.
* `PaperLib.StepAffine.AffineCortege.linear_ne_zero`,
  `PaperLib.StepAffine.AffineCortege.linear_injective`,
  `PaperLib.StepAffine.AffineCortege.linearIndependent`,
  `PaperLib.StepAffine.AffineCortege.finite_of_finiteDimensional`,
  `PaperLib.StepAffine.AffineCortege.setOf_stepEval_eq_zero`.
* `PaperLib.StepAffine.surjective_pi_of_linearIndependent`,
  `PaperLib.StepAffine.IsStepLinear.isRegularStepAffine`,
  `PaperLib.StepAffine.isRegularStepAffine_iff_exists_stepLinear_sub`,
  `PaperLib.StepAffine.IsFiniteRankStepAffine.isRegularStepAffine`,
  `PaperLib.StepAffine.hasStepAffineRank_one_iff`,
  `PaperLib.StepAffine.IsStepAffine.isFiniteRankStepAffine_of_finiteDimensional`.

## References

* V. L. Klee, Jr., *The structure of semispaces*, Mathematica Scandinavica 4 (1956), 54–64.
  DOI: 10.7146/math.scand.a-10455.
* C. Moore, *Concrete semispaces and lexicographic separation of convex sets*, Pacific Journal of
  Mathematics 44 (1973), no. 2, 659–670. DOI: 10.2140/pjm.1973.44.659.
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970.
  DOI: 10.1515/9781400873173.
* G. Beer, *Topologies on Closed and Closed Convex Sets*, Springer Netherlands, 1993.
  DOI: 10.1007/978-94-015-8149-3.
-/

public section

namespace PaperLib.StepAffine

/-! ### Section 1: Corteges and Step-Affine Evaluation -/

section CortegeDefs

/-- A *cortege of affine functions* on a real vector space `X` is a linearly ordered subset of
affine functionals `X →ᵃ[ℝ] ℝ` such that each functional surjects onto `ℝ` on the common zero set
of its strict predecessors and every point has either no nonvanishing functional or a least one. -/
structure AffineCortege (X : Type*) [AddCommGroup X] [Module ℝ X] where
  /-- The underlying set of affine functionals forming the cortege. -/
  carrier : Set (X →ᵃ[ℝ] ℝ)
  /-- The linear order on `carrier`. -/
  order : LinearOrder carrier
  /-- Each functional `f ∈ carrier` maps the common zero set of strictly earlier functionals onto
  all of `ℝ`. -/
  surjOn_prefixZero :
    ∀ f : carrier,
      Set.SurjOn (f : X →ᵃ[ℝ] ℝ)
        {x : X | ∀ g : carrier, order.lt g f → (g : X →ᵃ[ℝ] ℝ) x = 0} Set.univ
  /-- Every `x : X` with at least one nonvanishing functional has a least nonvanishing functional
  under `order`. -/
  exists_min_ne_zero :
    ∀ x : X, ∀ f : carrier, (f : X →ᵃ[ℝ] ℝ) x ≠ 0 →
      ∃ f₀ : carrier, (f₀ : X →ᵃ[ℝ] ℝ) x ≠ 0 ∧
        ∀ g : carrier, (g : X →ᵃ[ℝ] ℝ) x ≠ 0 → order.le f₀ g

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

instance : Membership (X →ᵃ[ℝ] ℝ) (AffineCortege X) :=
  ⟨fun ℱ f ↦ f ∈ ℱ.carrier⟩

@[simp]
theorem mem_affineCortege_iff {ℱ : AffineCortege X} {f : X →ᵃ[ℝ] ℝ} :
    f ∈ ℱ ↔ f ∈ ℱ.carrier :=
  Iff.rfl

/-- The prefix zero set `E_f` of a functional `f` in a cortege `ℱ`: points on which all strictly
preceding functionals in `ℱ` vanish. -/
@[expose]
def AffineCortege.prefixZero (ℱ : AffineCortege X) (f : ℱ.carrier) : Set X :=
  {x : X | ∀ g : ℱ.carrier, ℱ.order.lt g f → (g : X →ᵃ[ℝ] ℝ) x = 0}

theorem AffineCortege.prefixZero_def (ℱ : AffineCortege X) (f : ℱ.carrier) :
    ℱ.prefixZero f = {x : X | ∀ g : ℱ.carrier, ℱ.order.lt g f → (g : X →ᵃ[ℝ] ℝ) x = 0} :=
  rfl

@[simp, grind =]
theorem AffineCortege.mem_prefixZero {ℱ : AffineCortege X} {f : ℱ.carrier} {x : X} :
    x ∈ ℱ.prefixZero f ↔ ∀ g : ℱ.carrier, ℱ.order.lt g f → (g : X →ᵃ[ℝ] ℝ) x = 0 :=
  Iff.rfl

/-- Every functional `f` in a cortege takes any prescribed real value `r` at some point of
`ℱ.prefixZero f`. -/
theorem AffineCortege.exists_mem_prefixZero_eq (ℱ : AffineCortege X) (f : ℱ.carrier) (r : ℝ) :
    ∃ x ∈ ℱ.prefixZero f, (f : X →ᵃ[ℝ] ℝ) x = r :=
  ℱ.surjOn_prefixZero f (Set.mem_univ r)

/-- Every prefix zero set of a cortege is nonempty. -/
theorem AffineCortege.prefixZero_nonempty (ℱ : AffineCortege X) (f : ℱ.carrier) :
    (ℱ.prefixZero f).Nonempty := by
  obtain ⟨x, hx, -⟩ := ℱ.exists_mem_prefixZero_eq f 0
  exact ⟨x, hx⟩

/-- Constructs an `AffineCortege X` from any linearly ordered family `f : ι → (X →ᵃ[ℝ] ℝ)`
satisfying the prefix-zero surjectivity and least-nonvanishing-element conditions. -/
@[expose]
noncomputable def AffineCortege.ofFamily {ι : Type*} [LinearOrder ι] (f : ι → (X →ᵃ[ℝ] ℝ))
    (hsurj : ∀ i : ι, Set.SurjOn (f i) {x : X | ∀ j : ι, j < i → f j x = 0} Set.univ)
    (hmin : ∀ x : X, ∀ i : ι, f i x ≠ 0 →
      ∃ i₀ : ι, f i₀ x ≠ 0 ∧ ∀ j : ι, f j x ≠ 0 → i₀ ≤ j) :
    AffineCortege X :=
  let hinj : Function.Injective f := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · obtain ⟨x₀, hx₀, hf₀⟩ := hsurj j (Set.mem_univ (0 : ℝ))
      obtain ⟨x₁, hx₁, hf₁⟩ := hsurj j (Set.mem_univ (1 : ℝ))
      have h0 : f j x₀ = 0 := hf₀
      have h1 : f j x₁ = 1 := hf₁
      rw [← hij] at h0 h1
      linarith [hx₀ i hlt, hx₁ i hlt]
    · rfl
    · obtain ⟨x₀, hx₀, hf₀⟩ := hsurj i (Set.mem_univ (0 : ℝ))
      obtain ⟨x₁, hx₁, hf₁⟩ := hsurj i (Set.mem_univ (1 : ℝ))
      have h0 : f i x₀ = 0 := hf₀
      have h1 : f i x₁ = 1 := hf₁
      rw [hij] at h0 h1
      linarith [hx₀ j hgt, hx₁ j hgt]
  let e : Set.range f ≃ ι := (Equiv.ofInjective f hinj).symm
  let ord : LinearOrder (Set.range f) := LinearOrder.lift' e e.injective
  { carrier := Set.range f
    order := ord
    surjOn_prefixZero := by
      intro g r _
      obtain ⟨x, hx, hgx⟩ := hsurj (e g) (Set.mem_univ r)
      refine ⟨x, fun k hlt ↦ ?_, ?_⟩
      · have hlt' : e k < e g := hlt
        have hkx := hx (e k) hlt'
        have hfe : f (e k) = k.1 :=
          congrArg Subtype.val ((Equiv.ofInjective f hinj).apply_symm_apply k)
        simpa [hfe] using hkx
      · have hfe : f (e g) = g.1 :=
          congrArg Subtype.val ((Equiv.ofInjective f hinj).apply_symm_apply g)
        simpa [hfe] using hgx
    exists_min_ne_zero := by
      intro x g hg
      have he : f (e g) = g.1 :=
        congrArg Subtype.val ((Equiv.ofInjective f hinj).apply_symm_apply g)
      obtain ⟨i₀, hi₀, hle⟩ := hmin x (e g) (by simpa [he] using hg)
      let g₀ : Set.range f := ⟨f i₀, i₀, rfl⟩
      have he₀ : e g₀ = i₀ := (Equiv.ofInjective f hinj).symm_apply_apply i₀
      refine ⟨g₀, hi₀, fun k hk ↦ ?_⟩
      change e g₀ ≤ e k
      rw [he₀]
      have hfk : f (e k) = k.1 :=
        congrArg Subtype.val ((Equiv.ofInjective f hinj).apply_symm_apply k)
      exact hle (e k) (by simpa [hfk] using hk) }

@[simp]
theorem AffineCortege.carrier_ofFamily {ι : Type*} [LinearOrder ι] (f : ι → (X →ᵃ[ℝ] ℝ))
    (hsurj : ∀ i : ι, Set.SurjOn (f i) {x : X | ∀ j : ι, j < i → f j x = 0} Set.univ)
    (hmin : ∀ x : X, ∀ i : ι, f i x ≠ 0 →
      ∃ i₀ : ι, f i₀ x ≠ 0 ∧ ∀ j : ι, f j x ≠ 0 → i₀ ≤ j) :
    (AffineCortege.ofFamily f hsurj hmin).carrier = Set.range f :=
  rfl

/-- The order on `AffineCortege.ofFamily f` agrees with the index order on `ι`. -/
theorem AffineCortege.ofFamily_lt_iff {ι : Type*} [LinearOrder ι] (f : ι → (X →ᵃ[ℝ] ℝ))
    (hsurj : ∀ i : ι, Set.SurjOn (f i) {x : X | ∀ j : ι, j < i → f j x = 0} Set.univ)
    (hmin : ∀ x : X, ∀ i : ι, f i x ≠ 0 →
      ∃ i₀ : ι, f i₀ x ≠ 0 ∧ ∀ j : ι, f j x ≠ 0 → i₀ ≤ j)
    {i j : ι} :
    (AffineCortege.ofFamily f hsurj hmin).order.lt ⟨f i, i, rfl⟩ ⟨f j, j, rfl⟩ ↔ i < j := by
  classical
  have hinj : Function.Injective f := by
    intro a b hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · obtain ⟨x₀, hx₀, hf₀⟩ := hsurj b (Set.mem_univ (0 : ℝ))
      obtain ⟨x₁, hx₁, hf₁⟩ := hsurj b (Set.mem_univ (1 : ℝ))
      have h0 : f b x₀ = 0 := hf₀
      have h1 : f b x₁ = 1 := hf₁
      rw [← hab] at h0 h1
      linarith [hx₀ a hlt, hx₁ a hlt]
    · rfl
    · obtain ⟨x₀, hx₀, hf₀⟩ := hsurj a (Set.mem_univ (0 : ℝ))
      obtain ⟨x₁, hx₁, hf₁⟩ := hsurj a (Set.mem_univ (1 : ℝ))
      have h0 : f a x₀ = 0 := hf₀
      have h1 : f a x₁ = 1 := hf₁
      rw [hab] at h0 h1
      linarith [hx₀ b hgt, hx₁ b hgt]
  change (Equiv.ofInjective f hinj).symm ⟨f i, i, rfl⟩ <
    (Equiv.ofInjective f hinj).symm ⟨f j, j, rfl⟩ ↔ i < j
  simp only [Equiv.ofInjective_symm_apply]

/-- Constructs a finite `AffineCortege X` from `f : Fin m → (X →ᵃ[ℝ] ℝ)` satisfying prefix-zero
surjectivity (well-ordering of nonvanishing indices is automatic on `Fin m`). -/
@[expose]
noncomputable def AffineCortege.ofFinite {m : ℕ} (f : Fin m → (X →ᵃ[ℝ] ℝ))
    (hsurj : ∀ i : Fin m, Set.SurjOn (f i) {x : X | ∀ j : Fin m, j < i → f j x = 0} Set.univ) :
    AffineCortege X :=
  AffineCortege.ofFamily f hsurj fun x i hi ↦ by
    classical
    let S : Finset (Fin m) := Finset.univ.filter fun j ↦ f j x ≠ 0
    have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    exact ⟨S.min' hSne, (Finset.mem_filter.mp (S.min'_mem hSne)).2, fun j hj ↦
      S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩

@[simp]
theorem AffineCortege.carrier_ofFinite {m : ℕ} (f : Fin m → (X →ᵃ[ℝ] ℝ))
    (hsurj : ∀ i : Fin m, Set.SurjOn (f i) {x : X | ∀ j : Fin m, j < i → f j x = 0} Set.univ) :
    (AffineCortege.ofFinite f hsurj).carrier = Set.range f :=
  rfl

/-- An affine cortege `ℱ` is *linear* if every functional in `ℱ` vanishes at `0`. -/
@[expose]
def AffineCortege.IsLinear (ℱ : AffineCortege X) : Prop :=
  ∀ f ∈ ℱ.carrier, f 0 = 0

theorem AffineCortege.isLinear_def (ℱ : AffineCortege X) :
    ℱ.IsLinear ↔ ∀ f ∈ ℱ.carrier, f 0 = 0 :=
  Iff.rfl

@[grind =]
theorem AffineCortege.isLinear_iff {ℱ : AffineCortege X} :
    ℱ.IsLinear ↔ ∀ f ∈ ℱ.carrier, f 0 = 0 :=
  Iff.rfl

/-- A cortege is linear if and only if each member equals `l.toAffineMap` for a linear functional
`l : X →ₗ[ℝ] ℝ`. -/
theorem AffineCortege.isLinear_iff_exists_linearMap {ℱ : AffineCortege X} :
    ℱ.IsLinear ↔ ∀ f ∈ ℱ.carrier, ∃ l : X →ₗ[ℝ] ℝ, f = l.toAffineMap := by
  refine ⟨fun hlin f hf ↦ ⟨f.linear, ?_⟩, fun hex f hf ↦ ?_⟩
  · ext x
    have hv := f.map_vadd 0 x
    simp only [vadd_eq_add, add_zero, hlin f hf] at hv
    exact hv
  · obtain ⟨l, rfl⟩ := hex f hf
    simp

/-- The step-affine evaluation `u_ℱ` associated to an affine cortege `ℱ`: `0` if every `f ∈ ℱ`
vanishes at `x`, and `f₀ x` at the least `f₀ ∈ ℱ` with `f₀ x ≠ 0` otherwise. -/
@[expose]
noncomputable def AffineCortege.stepEval (ℱ : AffineCortege X) (x : X) : ℝ :=
  @dite ℝ (∃ f : ℱ.carrier, (f : X →ᵃ[ℝ] ℝ) x ≠ 0) (Classical.propDecidable _)
    (fun h ↦
      ((ℱ.exists_min_ne_zero x (Exists.choose h) (Exists.choose_spec h)).choose : X →ᵃ[ℝ] ℝ) x)
    (fun _ ↦ 0)

theorem AffineCortege.stepEval_def (ℱ : AffineCortege X) (x : X) :
    ℱ.stepEval x =
      @dite ℝ (∃ f : ℱ.carrier, (f : X →ᵃ[ℝ] ℝ) x ≠ 0) (Classical.propDecidable _)
        (fun h ↦ ((ℱ.exists_min_ne_zero x (Exists.choose h)
          (Exists.choose_spec h)).choose : X →ᵃ[ℝ] ℝ) x)
        (fun _ ↦ 0) :=
  rfl

/-- If every functional in `ℱ` vanishes at `x`, then `ℱ.stepEval x = 0`. -/
theorem AffineCortege.stepEval_eq_zero_of_forall_eq_zero {ℱ : AffineCortege X} {x : X}
    (hx : ∀ f : ℱ.carrier, (f : X →ᵃ[ℝ] ℝ) x = 0) : ℱ.stepEval x = 0 := by
  have hnot : ¬ ∃ f : ℱ.carrier, (f : X →ᵃ[ℝ] ℝ) x ≠ 0 := by
    rintro ⟨f, hf⟩
    exact hf (hx f)
  simp only [AffineCortege.stepEval_def, hnot, ↓reduceDIte]

/-- If `f₀ ∈ ℱ.carrier` is the least nonvanishing functional at `x`, then `ℱ.stepEval x = f₀ x`.
-/
theorem AffineCortege.stepEval_eq_of_isMin {ℱ : AffineCortege X} {x : X} {f₀ : ℱ.carrier}
    (hf₀ : (f₀ : X →ᵃ[ℝ] ℝ) x ≠ 0)
    (hmin : ∀ g : ℱ.carrier, (g : X →ᵃ[ℝ] ℝ) x ≠ 0 → ℱ.order.le f₀ g) :
    ℱ.stepEval x = (f₀ : X →ᵃ[ℝ] ℝ) x := by
  have hex : ∃ f : ℱ.carrier, (f : X →ᵃ[ℝ] ℝ) x ≠ 0 := ⟨f₀, hf₀⟩
  simp only [AffineCortege.stepEval_def, hex, ↓reduceDIte]
  have hspec := (ℱ.exists_min_ne_zero x (Exists.choose hex) (Exists.choose_spec hex)).choose_spec
  have heq : (ℱ.exists_min_ne_zero x (Exists.choose hex) (Exists.choose_spec hex)).choose = f₀ :=
    ℱ.order.le_antisymm _ _ (hspec.2 f₀ hf₀) (hmin _ hspec.1)
  rw [heq]

/-- If `x ∈ ℱ.prefixZero f₀` and `f₀ x ≠ 0`, then `f₀` is the least nonvanishing functional at `x`
and `ℱ.stepEval x = f₀ x`. -/
theorem AffineCortege.stepEval_eq_of_mem_prefixZero_ne_zero {ℱ : AffineCortege X} {x : X}
    {f₀ : ℱ.carrier} (hpre : x ∈ ℱ.prefixZero f₀) (hf₀ : (f₀ : X →ᵃ[ℝ] ℝ) x ≠ 0) :
    ℱ.stepEval x = (f₀ : X →ᵃ[ℝ] ℝ) x := by
  refine ℱ.stepEval_eq_of_isMin hf₀ fun g hg ↦ ?_
  by_contra hnot
  have hlt : ℱ.order.lt g f₀ := (ℱ.order.lt_iff_le_not_ge g f₀).mpr
    ⟨(ℱ.order.le_total f₀ g).resolve_left hnot, hnot⟩
  exact hg (hpre g hlt)

/-- `ℱ.stepEval x = 0` if and only if every functional in `ℱ` vanishes at `x`. -/
@[grind =]
theorem AffineCortege.stepEval_eq_zero_iff {ℱ : AffineCortege X} {x : X} :
    ℱ.stepEval x = 0 ↔ ∀ f : ℱ.carrier, (f : X →ᵃ[ℝ] ℝ) x = 0 := by
  constructor
  · intro hx f
    by_contra hne
    obtain ⟨f₀, hf₀, hmin⟩ := ℱ.exists_min_ne_zero x f hne
    rw [ℱ.stepEval_eq_of_isMin hf₀ hmin] at hx
    exact hf₀ hx
  · exact ℱ.stepEval_eq_zero_of_forall_eq_zero

/-- `0 < ℱ.stepEval x` if and only if some functional `f₀ ∈ ℱ` is strictly positive at `x`
while all strictly earlier functionals vanish at `x`. -/
theorem AffineCortege.stepEval_pos_iff {ℱ : AffineCortege X} {x : X} :
    0 < ℱ.stepEval x ↔
      ∃ f₀ : ℱ.carrier, x ∈ ℱ.prefixZero f₀ ∧ 0 < (f₀ : X →ᵃ[ℝ] ℝ) x := by
  constructor
  · intro hpos
    have hex : ∃ f : ℱ.carrier, (f : X →ᵃ[ℝ] ℝ) x ≠ 0 := by
      by_contra hnone
      push Not at hnone
      linarith [ℱ.stepEval_eq_zero_of_forall_eq_zero hnone]
    obtain ⟨f, hf⟩ := hex
    obtain ⟨f₀, hf₀, hmin⟩ := ℱ.exists_min_ne_zero x f hf
    rw [ℱ.stepEval_eq_of_isMin hf₀ hmin] at hpos
    refine ⟨f₀, fun g hlt ↦ ?_, hpos⟩
    by_contra hg
    exact ((ℱ.order.lt_iff_le_not_ge g f₀).mp hlt).2 (hmin g hg)
  · rintro ⟨f₀, hpre, hpos⟩
    rwa [ℱ.stepEval_eq_of_mem_prefixZero_ne_zero hpre hpos.ne']

/-- `ℱ.stepEval x < 0` if and only if some functional `f₀ ∈ ℱ` is strictly negative at `x`
while all strictly earlier functionals vanish at `x`. -/
theorem AffineCortege.stepEval_neg_iff {ℱ : AffineCortege X} {x : X} :
    ℱ.stepEval x < 0 ↔
      ∃ f₀ : ℱ.carrier, x ∈ ℱ.prefixZero f₀ ∧ (f₀ : X →ᵃ[ℝ] ℝ) x < 0 := by
  constructor
  · intro hneg
    have hex : ∃ f : ℱ.carrier, (f : X →ᵃ[ℝ] ℝ) x ≠ 0 := by
      by_contra hnone
      push Not at hnone
      linarith [ℱ.stepEval_eq_zero_of_forall_eq_zero hnone]
    obtain ⟨f, hf⟩ := hex
    obtain ⟨f₀, hf₀, hmin⟩ := ℱ.exists_min_ne_zero x f hf
    rw [ℱ.stepEval_eq_of_isMin hf₀ hmin] at hneg
    refine ⟨f₀, fun g hlt ↦ ?_, hneg⟩
    by_contra hg
    exact ((ℱ.order.lt_iff_le_not_ge g f₀).mp hlt).2 (hmin g hg)
  · rintro ⟨f₀, hpre, hneg⟩
    rwa [ℱ.stepEval_eq_of_mem_prefixZero_ne_zero hpre hneg.ne]

/-- Reflecting across any common zero `a` of `ℱ` negates `ℱ.stepEval`. -/
theorem AffineCortege.stepEval_reflect_eq_neg {ℱ : AffineCortege X} {a : X}
    (ha : ∀ f : ℱ.carrier, (f : X →ᵃ[ℝ] ℝ) a = 0) (x : X) :
    ℱ.stepEval ((2 : ℝ) • a - x) = -ℱ.stepEval x := by
  have href : ∀ f : ℱ.carrier, (f : X →ᵃ[ℝ] ℝ) ((2 : ℝ) • a - x) = -(f : X →ᵃ[ℝ] ℝ) x := by
    intro f
    have hv := (f : X →ᵃ[ℝ] ℝ).linear_apply_vsub x a
    have hv' := (f : X →ᵃ[ℝ] ℝ).linear_apply_vsub ((2 : ℝ) • a - x) a
    have hvec : ((2 : ℝ) • a - x) -ᵥ a = -(x -ᵥ a) := by
      simp only [vsub_eq_sub]; module
    rw [hvec, map_neg] at hv'
    simp only [vsub_eq_sub, ha f, sub_zero] at hv hv'
    linarith
  by_cases hx0 : ∀ f : ℱ.carrier, (f : X →ᵃ[ℝ] ℝ) x = 0
  · have hrx0 : ∀ f : ℱ.carrier, (f : X →ᵃ[ℝ] ℝ) ((2 : ℝ) • a - x) = 0 := fun f ↦ by
      rw [href f, hx0 f, neg_zero]
    rw [ℱ.stepEval_eq_zero_of_forall_eq_zero hrx0, ℱ.stepEval_eq_zero_of_forall_eq_zero hx0,
      neg_zero]
  · push Not at hx0
    obtain ⟨f, hf⟩ := hx0
    obtain ⟨f₀, hf₀, hmin⟩ := ℱ.exists_min_ne_zero x f hf
    have hrf₀ : (f₀ : X →ᵃ[ℝ] ℝ) ((2 : ℝ) • a - x) ≠ 0 := by
      rw [href f₀]; exact neg_ne_zero.mpr hf₀
    have hrmin : ∀ g : ℱ.carrier,
        (g : X →ᵃ[ℝ] ℝ) ((2 : ℝ) • a - x) ≠ 0 → ℱ.order.le f₀ g := by
      intro g hg
      rw [href g, neg_ne_zero] at hg
      exact hmin g hg
    rw [ℱ.stepEval_eq_of_isMin hrf₀ hrmin, ℱ.stepEval_eq_of_isMin hf₀ hmin, href f₀]

private lemma affineMap_apply_convexComb (f : X →ᵃ[ℝ] ℝ) {x y : X} {α β : ℝ}
    (hαβ : α + β = 1) : f (α • x + β • y) = α * f x + β * f y := by
  have hpt : α • x + β • y = (α • (x -ᵥ y)) +ᵥ y := by
    have hα : α = 1 - β := eq_sub_of_add_eq hαβ
    simp only [vsub_eq_sub, vadd_eq_add]
    rw [hα]
    module
  rw [hpt, f.map_vadd, map_smul, f.linear_apply_vsub]
  simp only [vsub_eq_sub, vadd_eq_add, smul_eq_mul]
  have hβ : β = 1 - α := eq_sub_of_add_eq' hαβ
  rw [hβ]
  ring

/-- The strict positivity locus `{x | 0 < ℱ.stepEval x}` of an affine cortege is convex. -/
theorem AffineCortege.convex_setOf_stepEval_pos (ℱ : AffineCortege X) :
    Convex ℝ {x : X | 0 < ℱ.stepEval x} := by
  intro x hx y hy α β hα hβ hαβ
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [zero_add] at hαβ
    rw [hαβ, zero_smul, zero_add, one_smul]
    exact hy
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · rw [add_zero] at hαβ
    rw [hαβ, zero_smul, add_zero, one_smul]
    exact hx
  obtain ⟨fx, hpx, hfx⟩ := ℱ.stepEval_pos_iff.mp hx
  obtain ⟨fy, hpy, hfy⟩ := ℱ.stepEval_pos_iff.mp hy
  refine ℱ.stepEval_pos_iff.mpr ?_
  by_cases heq : fx = fy
  · subst heq
    refine ⟨fx, fun g hlt ↦ ?_, ?_⟩
    · rw [affineMap_apply_convexComb _ hαβ, hpx g hlt, hpy g hlt, mul_zero, mul_zero, add_zero]
    · rw [affineMap_apply_convexComb _ hαβ]
      exact add_pos (mul_pos hα_pos hfx) (mul_pos hβ_pos hfy)
  · rcases ℱ.order.le_total fx fy with hle | hle
    · have hxy : ℱ.order.lt fx fy := (ℱ.order.lt_iff_le_not_ge fx fy).mpr
        ⟨hle, fun hge ↦ heq (ℱ.order.le_antisymm fx fy hle hge)⟩
      refine ⟨fx, fun g hlt ↦ ?_, ?_⟩
      · have hlt' : ℱ.order.lt g fy := @lt_trans _ ℱ.order.toPreorder _ _ _ hlt hxy
        rw [affineMap_apply_convexComb _ hαβ, hpx g hlt, hpy g hlt', mul_zero, mul_zero, add_zero]
      · rw [affineMap_apply_convexComb _ hαβ, hpy fx hxy, mul_zero, add_zero]
        exact mul_pos hα_pos hfx
    · have hyx : ℱ.order.lt fy fx := (ℱ.order.lt_iff_le_not_ge fy fx).mpr
        ⟨hle, fun hge ↦ heq (ℱ.order.le_antisymm fx fy hge hle)⟩
      refine ⟨fy, fun g hlt ↦ ?_, ?_⟩
      · have hlt' : ℱ.order.lt g fx := @lt_trans _ ℱ.order.toPreorder _ _ _ hlt hyx
        rw [affineMap_apply_convexComb _ hαβ, hpx g hlt', hpy g hlt, mul_zero, mul_zero, add_zero]
      · rw [affineMap_apply_convexComb _ hαβ, hpx fy hyx, mul_zero, zero_add]
        exact mul_pos hβ_pos hfy

/-- The nonnegativity locus `{x | 0 ≤ ℱ.stepEval x}` of an affine cortege is convex. -/
theorem AffineCortege.convex_setOf_stepEval_nonneg (ℱ : AffineCortege X) :
    Convex ℝ {x : X | 0 ≤ ℱ.stepEval x} := by
  intro x hx y hy α β hα hβ hαβ
  change 0 ≤ ℱ.stepEval x at hx
  change 0 ≤ ℱ.stepEval y at hy
  rcases eq_or_lt_of_le hx with hx0 | hx_pos <;> rcases eq_or_lt_of_le hy with hy0 | hy_pos
  · have hx' : ∀ f : ℱ.carrier, (f : X →ᵃ[ℝ] ℝ) x = 0 := ℱ.stepEval_eq_zero_iff.mp hx0.symm
    have hy' : ∀ f : ℱ.carrier, (f : X →ᵃ[ℝ] ℝ) y = 0 := ℱ.stepEval_eq_zero_iff.mp hy0.symm
    have hcomb : ∀ f : ℱ.carrier, (f : X →ᵃ[ℝ] ℝ) (α • x + β • y) = 0 := fun f ↦ by
      rw [affineMap_apply_convexComb _ hαβ, hx' f, hy' f, mul_zero, mul_zero, add_zero]
    exact le_of_eq (ℱ.stepEval_eq_zero_of_forall_eq_zero hcomb).symm
  · rcases eq_or_lt_of_le hβ with rfl | hβ_pos
    · rw [add_zero] at hαβ
      rw [hαβ, zero_smul, add_zero, one_smul]
      exact hx
    · have hx' : ∀ f : ℱ.carrier, (f : X →ᵃ[ℝ] ℝ) x = 0 := ℱ.stepEval_eq_zero_iff.mp hx0.symm
      obtain ⟨fy, hpy, hfy⟩ := ℱ.stepEval_pos_iff.mp hy_pos
      refine le_of_lt (ℱ.stepEval_pos_iff.mpr ⟨fy, fun g hlt ↦ ?_, ?_⟩)
      · rw [affineMap_apply_convexComb _ hαβ, hx' g, hpy g hlt, mul_zero, mul_zero, add_zero]
      · rw [affineMap_apply_convexComb _ hαβ, hx' fy, mul_zero, zero_add]
        exact mul_pos hβ_pos hfy
  · rcases eq_or_lt_of_le hα with rfl | hα_pos
    · rw [zero_add] at hαβ
      rw [hαβ, zero_smul, zero_add, one_smul]
      exact hy
    · have hy' : ∀ f : ℱ.carrier, (f : X →ᵃ[ℝ] ℝ) y = 0 := ℱ.stepEval_eq_zero_iff.mp hy0.symm
      obtain ⟨fx, hpx, hfx⟩ := ℱ.stepEval_pos_iff.mp hx_pos
      refine le_of_lt (ℱ.stepEval_pos_iff.mpr ⟨fx, fun g hlt ↦ ?_, ?_⟩)
      · rw [affineMap_apply_convexComb _ hαβ, hpx g hlt, hy' g, mul_zero, mul_zero, add_zero]
      · rw [affineMap_apply_convexComb _ hαβ, hy' fx, mul_zero, add_zero]
        exact mul_pos hα_pos hfx
  · exact le_of_lt (Set.mem_ofPred_eq.mp (ℱ.convex_setOf_stepEval_pos hx_pos hy_pos hα hβ hαβ))

end CortegeDefs

/-! ### Section 2: Linear Independence, Regularity, Shifts, and Finite Rank -/

section StructureAndRank

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Every functional `f` in an affine cortege has nonzero linear part. -/
theorem AffineCortege.linear_ne_zero (ℱ : AffineCortege X) (f : ℱ.carrier) :
    (f : X →ᵃ[ℝ] ℝ).linear ≠ 0 := by
  obtain ⟨x₀, -, hx₀⟩ := ℱ.exists_mem_prefixZero_eq f 0
  obtain ⟨x₁, -, hx₁⟩ := ℱ.exists_mem_prefixZero_eq f 1
  intro h0
  have hsub := (f : X →ᵃ[ℝ] ℝ).linear_apply_vsub x₁ x₀
  rw [h0, LinearMap.zero_apply, hx₁, hx₀, vsub_eq_sub, sub_zero] at hsub
  norm_num at hsub

/-- Distinct functionals in an affine cortege have distinct linear parts. -/
theorem AffineCortege.linear_injective (ℱ : AffineCortege X) :
    Function.Injective (fun f : ℱ.carrier ↦ (f : X →ᵃ[ℝ] ℝ).linear) := by
  intro f₁ f₂ hlin
  dsimp only at hlin
  by_contra hne
  rcases ℱ.order.le_total f₁ f₂ with hle | hge
  · have hlt : ℱ.order.lt f₁ f₂ := (ℱ.order.lt_iff_le_not_ge f₁ f₂).mpr
      ⟨hle, fun hge ↦ hne (ℱ.order.le_antisymm f₁ f₂ hle hge)⟩
    obtain ⟨x₀, hx₀, hf₀⟩ := ℱ.exists_mem_prefixZero_eq f₂ 0
    obtain ⟨x₁, hx₁, hf₁⟩ := ℱ.exists_mem_prefixZero_eq f₂ 1
    have h1 := (f₁ : X →ᵃ[ℝ] ℝ).linear_apply_vsub x₁ x₀
    have h2 := (f₂ : X →ᵃ[ℝ] ℝ).linear_apply_vsub x₁ x₀
    rw [hlin] at h1
    rw [h1, hx₁ f₁ hlt, hx₀ f₁ hlt, vsub_eq_sub, sub_zero, hf₁, hf₀, vsub_eq_sub, sub_zero] at h2
    norm_num at h2
  · have hgt : ℱ.order.lt f₂ f₁ := (ℱ.order.lt_iff_le_not_ge f₂ f₁).mpr
      ⟨hge, fun hle ↦ hne (ℱ.order.le_antisymm f₁ f₂ hle hge)⟩
    obtain ⟨x₀, hx₀, hf₀⟩ := ℱ.exists_mem_prefixZero_eq f₁ 0
    obtain ⟨x₁, hx₁, hf₁⟩ := ℱ.exists_mem_prefixZero_eq f₁ 1
    have h1 := (f₁ : X →ᵃ[ℝ] ℝ).linear_apply_vsub x₁ x₀
    have h2 := (f₂ : X →ᵃ[ℝ] ℝ).linear_apply_vsub x₁ x₀
    rw [hlin] at h1
    rw [h1, hx₁ f₂ hgt, hx₀ f₂ hgt, hf₁, hf₀, vsub_eq_sub, sub_zero, vsub_eq_sub, sub_zero] at h2
    norm_num at h2

/-- The family of linear parts `{f.linear | f ∈ ℱ}` of any affine cortege is linearly independent
in `X →ₗ[ℝ] ℝ`. -/
theorem AffineCortege.linearIndependent (ℱ : AffineCortege X) :
    LinearIndependent ℝ (fun f : ℱ.carrier ↦ (f : X →ᵃ[ℝ] ℝ).linear) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum f₀ hf₀
  by_contra hgf₀
  let s' : Finset ℱ.carrier := s.filter fun f ↦ g f ≠ 0
  have hs'ne : s'.Nonempty := ⟨f₀, Finset.mem_filter.mpr ⟨hf₀, hgf₀⟩⟩
  let fmax : ℱ.carrier := @Finset.max' ℱ.carrier ℱ.order s' hs'ne
  have hfmax_mem : fmax ∈ s' := @Finset.max'_mem ℱ.carrier ℱ.order s' hs'ne
  have hgmax : g fmax ≠ 0 := (Finset.mem_filter.mp hfmax_mem).2
  have hs'max : fmax ∈ s := (Finset.mem_filter.mp hfmax_mem).1
  obtain ⟨x₀, hx₀, hfx₀⟩ := ℱ.exists_mem_prefixZero_eq fmax 0
  obtain ⟨x₁, hx₁, hfx₁⟩ := ℱ.exists_mem_prefixZero_eq fmax 1
  have hev : (∑ f ∈ s, g f • (f : X →ᵃ[ℝ] ℝ).linear) (x₁ - x₀) = 0 := by
    rw [hsum, LinearMap.zero_apply]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hev
  have hterm : ∀ f ∈ s, g f * (f : X →ᵃ[ℝ] ℝ).linear (x₁ - x₀) =
      if f = fmax then g fmax else 0 := by
    intro f hf
    split_ifs with heq
    · subst heq
      have hv := (fmax : X →ᵃ[ℝ] ℝ).linear_apply_vsub x₁ x₀
      rw [vsub_eq_sub, vsub_eq_sub] at hv
      rw [hv, hfx₁, hfx₀, sub_zero, mul_one]
    · by_cases hgf : g f = 0
      · rw [hgf, zero_mul]
      · have hle : ℱ.order.le f fmax :=
          @Finset.le_max' ℱ.carrier ℱ.order s' f (Finset.mem_filter.mpr ⟨hf, hgf⟩)
        have hlt : ℱ.order.lt f fmax := (ℱ.order.lt_iff_le_not_ge f fmax).mpr
          ⟨hle, fun hge ↦ heq (ℱ.order.le_antisymm f fmax hle hge)⟩
        have hv := (f : X →ᵃ[ℝ] ℝ).linear_apply_vsub x₁ x₀
        rw [vsub_eq_sub, vsub_eq_sub] at hv
        rw [hv, hx₁ f hlt, hx₀ f hlt, sub_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hev
  simp only [hs'max, ↓reduceIte] at hev
  exact hgmax hev

/-- Over a finite-dimensional real vector space, every affine cortege has finite carrier. -/
theorem AffineCortege.finite_of_finiteDimensional [FiniteDimensional ℝ X]
    (ℱ : AffineCortege X) : ℱ.carrier.Finite :=
  Set.finite_coe_iff.mpr ℱ.linearIndependent.finite

/-- The zero locus `{x | ℱ.stepEval x = 0}` equals the common zero intersection
`⋂ f ∈ ℱ.carrier, {x | f x = 0}`. -/
theorem AffineCortege.setOf_stepEval_eq_zero (ℱ : AffineCortege X) :
    {x : X | ℱ.stepEval x = 0} = ⋂ f ∈ ℱ.carrier, {x : X | f x = 0} := by
  ext x
  simp only [Set.mem_ofPred_eq, ℱ.stepEval_eq_zero_iff, Set.mem_iInter, Subtype.forall]

/-- A function `u : X → ℝ` is *step-affine* if it equals `ℱ.stepEval` for some affine cortege
`ℱ`. -/
@[expose]
def IsStepAffine (u : X → ℝ) : Prop :=
  ∃ ℱ : AffineCortege X, u = ℱ.stepEval

theorem isStepAffine_def (u : X → ℝ) :
    IsStepAffine u ↔ ∃ ℱ : AffineCortege X, u = ℱ.stepEval :=
  Iff.rfl

@[grind =]
theorem isStepAffine_iff {u : X → ℝ} :
    IsStepAffine u ↔ ∃ ℱ : AffineCortege X, u = ℱ.stepEval :=
  Iff.rfl

/-- A function `u : X → ℝ` is *step-linear* if it equals `ℱ.stepEval` for some linear cortege
`ℱ`. -/
@[expose]
def IsStepLinear (u : X → ℝ) : Prop :=
  ∃ ℱ : AffineCortege X, ℱ.IsLinear ∧ u = ℱ.stepEval

theorem isStepLinear_def (u : X → ℝ) :
    IsStepLinear u ↔ ∃ ℱ : AffineCortege X, ℱ.IsLinear ∧ u = ℱ.stepEval :=
  Iff.rfl

@[grind =]
theorem isStepLinear_iff {u : X → ℝ} :
    IsStepLinear u ↔ ∃ ℱ : AffineCortege X, ℱ.IsLinear ∧ u = ℱ.stepEval :=
  Iff.rfl

/-- Every step-linear function is step-affine. -/
theorem IsStepLinear.isStepAffine {u : X → ℝ} (hu : IsStepLinear u) : IsStepAffine u :=
  ⟨hu.choose, hu.choose_spec.2⟩

/-- Every step-linear function vanishes at `0`. -/
theorem IsStepLinear.apply_zero {u : X → ℝ} (hu : IsStepLinear u) : u 0 = 0 := by
  obtain ⟨ℱ, hlin, rfl⟩ := hu
  exact ℱ.stepEval_eq_zero_iff.mpr fun f ↦ hlin f.1 f.2

/-- A step-affine function `u : X → ℝ` is *regular* if `{x | u x = 0}` is nonempty. -/
@[expose]
def IsRegularStepAffine (u : X → ℝ) : Prop :=
  IsStepAffine u ∧ {x : X | u x = 0}.Nonempty

theorem isRegularStepAffine_def (u : X → ℝ) :
    IsRegularStepAffine u ↔ IsStepAffine u ∧ {x : X | u x = 0}.Nonempty :=
  Iff.rfl

@[simp, grind =]
theorem isRegularStepAffine_iff {u : X → ℝ} :
    IsRegularStepAffine u ↔ IsStepAffine u ∧ {x : X | u x = 0}.Nonempty :=
  Iff.rfl

theorem IsRegularStepAffine.isStepAffine {u : X → ℝ} (hu : IsRegularStepAffine u) :
    IsStepAffine u :=
  hu.1

theorem IsRegularStepAffine.nonempty_zero {u : X → ℝ} (hu : IsRegularStepAffine u) :
    {x : X | u x = 0}.Nonempty :=
  hu.2

/-- Every step-linear function is regular. -/
theorem IsStepLinear.isRegularStepAffine {u : X → ℝ} (hu : IsStepLinear u) :
    IsRegularStepAffine u :=
  ⟨hu.isStepAffine, 0, hu.apply_zero⟩

/-- A step-affine function `u` has *finite rank* if it is represented by an affine cortege with
finite carrier. -/
@[expose]
def IsFiniteRankStepAffine (u : X → ℝ) : Prop :=
  ∃ ℱ : AffineCortege X, ℱ.carrier.Finite ∧ u = ℱ.stepEval

theorem isFiniteRankStepAffine_def (u : X → ℝ) :
    IsFiniteRankStepAffine u ↔ ∃ ℱ : AffineCortege X, ℱ.carrier.Finite ∧ u = ℱ.stepEval :=
  Iff.rfl

@[grind =]
theorem isFiniteRankStepAffine_iff {u : X → ℝ} :
    IsFiniteRankStepAffine u ↔ ∃ ℱ : AffineCortege X, ℱ.carrier.Finite ∧ u = ℱ.stepEval :=
  Iff.rfl

theorem IsFiniteRankStepAffine.isStepAffine {u : X → ℝ} (hu : IsFiniteRankStepAffine u) :
    IsStepAffine u :=
  ⟨hu.choose, hu.choose_spec.2⟩

/-- A step-affine function `u` has *rank `n`* if it is represented by a finite affine cortege whose
carrier has cardinality `n`. -/
@[expose]
def HasStepAffineRank (u : X → ℝ) (n : ℕ) : Prop :=
  ∃ ℱ : AffineCortege X, ℱ.carrier.Finite ∧ ℱ.carrier.ncard = n ∧ u = ℱ.stepEval

theorem hasStepAffineRank_def (u : X → ℝ) (n : ℕ) :
    HasStepAffineRank u n ↔
      ∃ ℱ : AffineCortege X, ℱ.carrier.Finite ∧ ℱ.carrier.ncard = n ∧ u = ℱ.stepEval :=
  Iff.rfl

@[grind =]
theorem hasStepAffineRank_iff {u : X → ℝ} {n : ℕ} :
    HasStepAffineRank u n ↔
      ∃ ℱ : AffineCortege X, ℱ.carrier.Finite ∧ ℱ.carrier.ncard = n ∧ u = ℱ.stepEval :=
  Iff.rfl

theorem HasStepAffineRank.isFiniteRankStepAffine {u : X → ℝ} {n : ℕ}
    (hu : HasStepAffineRank u n) : IsFiniteRankStepAffine u :=
  ⟨hu.choose, hu.choose_spec.1, hu.choose_spec.2.2⟩

private noncomputable def shiftMap (v : X) (f : X →ᵃ[ℝ] ℝ) : X →ᵃ[ℝ] ℝ where
  toFun x := f (x + v)
  linear := f.linear
  map_vadd' p w := by
    have hv := f.map_vadd (p + v) w
    simpa only [vadd_eq_add, add_assoc, add_left_comm] using hv

private noncomputable def shiftCortege (ℱ : AffineCortege X) (v : X) : AffineCortege X :=
  @AffineCortege.ofFamily X _ _ ℱ.carrier ℱ.order (fun g ↦ shiftMap v g.1)
    (fun g r _ ↦ by
      obtain ⟨x, hx, hgx⟩ := ℱ.exists_mem_prefixZero_eq g r
      refine ⟨x - v, fun k hlt ↦ ?_, ?_⟩
      · simpa [shiftMap] using hx k hlt
      · simpa [shiftMap] using hgx)
    (fun x g hg ↦ ℱ.exists_min_ne_zero (x + v) g hg)

private lemma stepEval_shiftCortege (ℱ : AffineCortege X) (v x : X) :
    (shiftCortege ℱ v).stepEval x = ℱ.stepEval (x + v) := by
  let f := fun g : ℱ.carrier ↦ shiftMap v g.1
  let hsurj : ∀ i : ℱ.carrier,
      Set.SurjOn (f i) {z : X | ∀ j : ℱ.carrier, ℱ.order.lt j i → f j z = 0} Set.univ :=
    fun g r _ ↦ by
      obtain ⟨y, hy, hgy⟩ := ℱ.exists_mem_prefixZero_eq g r
      refine ⟨y - v, fun k hlt ↦ ?_, ?_⟩
      · simpa [f, shiftMap] using hy k hlt
      · simpa [f, shiftMap] using hgy
  let hmin : ∀ z : X, ∀ i : ℱ.carrier, f i z ≠ 0 →
      ∃ i₀ : ℱ.carrier, f i₀ z ≠ 0 ∧ ∀ j : ℱ.carrier, f j z ≠ 0 → ℱ.order.le i₀ j :=
    fun z g hg ↦ ℱ.exists_min_ne_zero (z + v) g hg
  by_cases h0 : ∀ g : ℱ.carrier, (g : X →ᵃ[ℝ] ℝ) (x + v) = 0
  · have h0' : ∀ f' : (shiftCortege ℱ v).carrier, (f' : X →ᵃ[ℝ] ℝ) x = 0 := by
      rintro ⟨_, g, rfl⟩
      exact h0 g
    rw [AffineCortege.stepEval_eq_zero_of_forall_eq_zero h0',
      AffineCortege.stepEval_eq_zero_of_forall_eq_zero h0]
  · push Not at h0
    obtain ⟨g, hg⟩ := h0
    obtain ⟨g₀, hg₀, hmin₀⟩ := ℱ.exists_min_ne_zero (x + v) g hg
    have hg₀' : (shiftMap v g₀.1) x ≠ 0 := hg₀
    have hpre : x ∈ (shiftCortege ℱ v).prefixZero ⟨shiftMap v g₀.1, g₀, rfl⟩ := by
      rintro ⟨_, k, rfl⟩ hlt
      have hlt' : ℱ.order.lt k g₀ :=
        (@AffineCortege.ofFamily_lt_iff X _ _ ℱ.carrier ℱ.order f hsurj hmin k g₀).mp hlt
      by_contra hkne
      exact ((ℱ.order.lt_iff_le_not_ge k g₀).mp hlt').2 (hmin₀ k hkne)
    rw [AffineCortege.stepEval_eq_of_mem_prefixZero_ne_zero hpre hg₀',
      ℱ.stepEval_eq_of_isMin hg₀ hmin₀]
    rfl

/-- A step-affine function `u : X → ℝ` is regular if and only if there exist a step-linear
function `w : X → ℝ` and a point `a : X` such that `u x = w (x - a)` for all `x : X`. -/
theorem isRegularStepAffine_iff_exists_stepLinear_sub {u : X → ℝ} :
    IsRegularStepAffine u ↔ ∃ w : X → ℝ, IsStepLinear w ∧ ∃ a : X, ∀ x : X, u x = w (x - a) := by
  constructor
  · rintro ⟨⟨ℱ, rfl⟩, a, ha⟩
    have ha' : ∀ f : ℱ.carrier, (f : X →ᵃ[ℝ] ℝ) a = 0 := ℱ.stepEval_eq_zero_iff.mp ha
    let 𝒢 := shiftCortege ℱ a
    have hlin : 𝒢.IsLinear := by
      rintro _ ⟨g, rfl⟩
      simpa [shiftMap] using ha' g
    refine ⟨𝒢.stepEval, ⟨𝒢, hlin, rfl⟩, a, fun x ↦ ?_⟩
    rw [stepEval_shiftCortege, sub_add_cancel]
  · rintro ⟨w, ⟨𝒢, hlin, rfl⟩, a, hu⟩
    let ℱ := shiftCortege 𝒢 (-a)
    refine ⟨⟨ℱ, ?_⟩, a, ?_⟩
    · ext x
      rw [hu x, stepEval_shiftCortege, ← sub_eq_add_neg]
    · rw [Set.mem_ofPred_eq, hu a, sub_self]
      exact 𝒢.stepEval_eq_zero_iff.mpr fun g ↦ hlin g.1 g.2

/-- Any finite linearly independent family of linear functionals `l : ι → (X →ₗ[ℝ] ℝ)` induces
a surjective evaluation map `LinearMap.pi l : X →ₗ[ℝ] (ι → ℝ)`. -/
theorem surjective_pi_of_linearIndependent {ι : Type*} [Finite ι]
    {l : ι → (X →ₗ[ℝ] ℝ)} (hli : LinearIndependent ℝ l) :
    Function.Surjective (LinearMap.pi l) := by
  classical
  cases nonempty_fintype ι
  intro c
  by_contra hnot
  obtain ⟨φ, hφc, hφbot⟩ :=
    (LinearMap.range (LinearMap.pi l)).exists_dual_map_eq_bot_of_notMem hnot inferInstance
  let a : ι → ℝ := fun i ↦ φ (Pi.single i 1)
  have hφ_eq : ∀ y : ι → ℝ, φ y = ∑ i : ι, y i * a i := by
    intro y
    conv_lhs => rw [← Finset.univ_sum_single y]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : Pi.single i (y i) = y i • Pi.single i (1 : ℝ) := by
      ext j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs with h
      · subst h; rw [mul_one]
      · rw [mul_zero]
    rw [heq, map_smul, smul_eq_mul]
  have hsum0 : ∑ i : ι, a i • l i = 0 := by
    ext x
    have hxT : φ (LinearMap.pi l x) = 0 := by
      have hm : φ (LinearMap.pi l x) ∈ (LinearMap.range (LinearMap.pi l)).map φ :=
        Submodule.mem_map.mpr ⟨LinearMap.pi l x, LinearMap.mem_range_self _ x, rfl⟩
      rwa [hφbot, Submodule.mem_bot] at hm
    rw [hφ_eq (LinearMap.pi l x)] at hxT
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
    simpa [mul_comm] using hxT
  have ha0 : ∀ i : ι, a i = 0 := fun i ↦ Fintype.linearIndependent_iff.mp hli a hsum0 i
  have hφc0 : φ c = 0 := by
    rw [hφ_eq c]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [ha0 i, mul_zero]
  exact hφc hφc0

/-- Every finite-rank step-affine function on `X` is regular. -/
theorem IsFiniteRankStepAffine.isRegularStepAffine {u : X → ℝ}
    (hu : IsFiniteRankStepAffine u) : IsRegularStepAffine u := by
  obtain ⟨ℱ, hfin, rfl⟩ := hu
  refine ⟨⟨ℱ, rfl⟩, ?_⟩
  have hfin_coe : Finite ℱ.carrier := Set.finite_coe_iff.mpr hfin
  obtain ⟨x, hx⟩ := surjective_pi_of_linearIndependent ℱ.linearIndependent
    (fun f : ℱ.carrier ↦ -(f : X →ᵃ[ℝ] ℝ) 0)
  refine ⟨x, ℱ.stepEval_eq_zero_iff.mpr fun f ↦ ?_⟩
  have hfx : (f : X →ᵃ[ℝ] ℝ).linear x = -(f : X →ᵃ[ℝ] ℝ) 0 := congrFun hx f
  have hv := (f : X →ᵃ[ℝ] ℝ).map_vadd 0 x
  simp only [vadd_eq_add, add_zero, hfx, neg_add_cancel] at hv
  exact hv

/-- A function `u : X → ℝ` is step-affine of rank `1` if and only if `u` is a non-constant
affine function (`u = f` for `f : X →ᵃ[ℝ] ℝ` with `f.linear ≠ 0`). -/
theorem hasStepAffineRank_one_iff {u : X → ℝ} :
    HasStepAffineRank u 1 ↔ ∃ f : X →ᵃ[ℝ] ℝ, f.linear ≠ 0 ∧ u = f := by
  constructor
  · rintro ⟨ℱ, -, hcard, rfl⟩
    obtain ⟨f, hcar⟩ := Set.ncard_eq_one.mp hcard
    have hfmem : f ∈ ℱ.carrier := hcar ▸ Set.mem_singleton f
    refine ⟨f, ℱ.linear_ne_zero ⟨f, hfmem⟩, ?_⟩
    ext x
    by_cases hfx : f x = 0
    · rw [hfx, ℱ.stepEval_eq_zero_iff]
      rintro ⟨g, hg⟩
      have hge : g = f := Set.mem_singleton_iff.mp (hcar ▸ hg)
      change g x = 0
      rw [hge, hfx]
    · exact ℱ.stepEval_eq_of_isMin (f₀ := ⟨f, hfmem⟩) hfx fun ⟨g, hg⟩ _ ↦ by
        have hge : (⟨g, hg⟩ : ℱ.carrier) = ⟨f, hfmem⟩ :=
          Subtype.ext (Set.mem_singleton_iff.mp (hcar ▸ hg))
        rw [hge]
        exact ℱ.order.le_refl ⟨f, hfmem⟩
  · rintro ⟨f, hfne, rfl⟩
    have hsurj : ∀ i : Fin 1,
        Set.SurjOn ((fun _ : Fin 1 ↦ f) i)
          {x : X | ∀ j : Fin 1, j < i → (fun _ : Fin 1 ↦ f) j x = 0} Set.univ := by
      intro i r _
      obtain ⟨v, hv⟩ : ∃ v : X, f.linear v ≠ 0 := by
        by_contra h
        push Not at h
        exact hfne (LinearMap.ext h)
      refine ⟨((r - f 0) / f.linear v) • v, fun j hj ↦ absurd hj (by omega), ?_⟩
      have hmap := f.map_vadd 0 (((r - f 0) / f.linear v) • v)
      simp only [vadd_eq_add, add_zero, map_smul, smul_eq_mul] at hmap
      rw [hmap, div_mul_cancel₀ _ hv, sub_add_cancel]
    let ℱ := AffineCortege.ofFinite (fun _ : Fin 1 ↦ f) hsurj
    refine ⟨ℱ, Set.finite_range _, ?_, ?_⟩
    · have hr : Set.range (fun _ : Fin 1 ↦ f) = {f} := by
        ext g; simp [eq_comm]
      rw [AffineCortege.carrier_ofFinite, hr, Set.ncard_singleton]
    · ext x
      by_cases hfx : f x = 0
      · symm
        rw [hfx, ℱ.stepEval_eq_zero_iff]
        rintro ⟨_, _, rfl⟩
        exact hfx
      · have hfmem : f ∈ ℱ.carrier := ⟨0, rfl⟩
        exact (ℱ.stepEval_eq_of_isMin (f₀ := ⟨f, hfmem⟩) hfx fun ⟨_, i, rfl⟩ _ ↦ by
          obtain rfl : i = 0 := Fin.eq_zero i
          exact ℱ.order.le_refl ⟨f, hfmem⟩).symm

/-- Over a finite-dimensional real vector space, every step-affine function has finite rank. -/
theorem IsStepAffine.isFiniteRankStepAffine_of_finiteDimensional [FiniteDimensional ℝ X]
    {u : X → ℝ} (hu : IsStepAffine u) : IsFiniteRankStepAffine u := by
  obtain ⟨ℱ, rfl⟩ := hu
  exact ⟨ℱ, ℱ.finite_of_finiteDimensional, rfl⟩

end StructureAndRank

end PaperLib.StepAffine
