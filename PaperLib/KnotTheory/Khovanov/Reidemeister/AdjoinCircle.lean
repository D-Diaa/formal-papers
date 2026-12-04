/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Khovanov.Reidemeister.GaussianElimination
public import TauCeti.KnotTheory.Khovanov.Resolution.Reindex
public import TauCeti.KnotTheory.Khovanov.Resolution.Skein
import TauCeti.KnotTheory.Khovanov.DisjointUnion

/-!
# Adjoining a Circle and Saddle Golden Identities for Khovanov Homology

This module establishes the direct-sum decomposition of the Khovanov cube and unnormalized
bracket under adjoining a crossing-free circle `D.adjoinCircle`, and proves the two fundamental
section/retraction ("golden") identities for merging and splitting an extra circle over an
arbitrary commutative ring `R`.

## Main definitions

* `PaperLib.KhovanovReidemeister.adjoinCircleResolvedCircleEquiv`: canonical bijection
  `D.adjoinCircle.ResolvedCircle s ≃ D.ResolvedCircle s ⊕ Unit`.
* `PaperLib.KhovanovReidemeister.adjoinCircleProjEpsNat`,
  `PaperLib.KhovanovReidemeister.adjoinCircleProjOneNat`,
  `PaperLib.KhovanovReidemeister.adjoinCircleInclEpsNat`,
  `PaperLib.KhovanovReidemeister.adjoinCircleInclOneNat`: natural transformations decomposing
  `D.adjoinCircle.resolutionCube` into `D.resolutionCube (j + 1)` (the `X`-summand) and
  `D.resolutionCube (j - 1)` (the `1`-summand).
* `PaperLib.KhovanovReidemeister.adjoinCircleKhovanovBracketIso`: direct-sum isomorphism
  `⟦D.adjoinCircle⟧ʲ ≅ ⟦D⟧ʲ⁺¹ ⊞ ⟦D⟧ʲ⁻¹`.

## Main results

* `PaperLib.KhovanovReidemeister.fiberwiseMul_comp_inclOneLinear`: merging an extra circle
  carrying `1` along any map `f : ι ⊕ Unit → ι` with `f ∘ Sum.inl = id` is the identity.
* `PaperLib.KhovanovReidemeister.projEpsLinear_comp_fiberwiseSplit`: splitting along any map
  `f : ι ⊕ Unit → ι` with `f ∘ Sum.inl = id` and projecting onto the `X`-coefficient of the
  extra circle is the identity.
* `PaperLib.KhovanovReidemeister.isPlanar_adjoinCircle` and
  `PaperLib.KhovanovReidemeister.crossing_adjoinCircle`: planarity and crossing-data preservation
  for `PDCode.adjoinCircle`.

## References

* M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. **101** (2000),
  no. 3, 359–426, §5.2.
* D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom. Topol.
  **2** (2002), 337–370, §3.5.1.
* D. Bar-Natan, *Fast Khovanov homology computations*, J. Knot Theory Ramifications **16** (2007),
  no. 3, 243–255, Lemma 4.2.
-/

public section

noncomputable section

open CategoryTheory Limits Finset PiTensorProduct DualNumber
open TauCeti TauCeti.Khovanov TauCeti.PDCode

namespace PaperLib.KhovanovReidemeister

universe u

/-! ### 1. Splitting `CircleTensor R (ι ⊕ Unit)` and the two golden identities -/

section CircleSumUnit

variable (R : Type u) [CommRing R]

/-- Projection from `CircleTensor R (ι ⊕ Unit)` to `CircleTensor R ι` extracting the coefficient
where the extra `Unit` circle carries `X` (`true`, quantum degree `-1`). -/
def projEpsLinear (ι : Type*) [Fintype ι] :
    CircleTensor R (ι ⊕ Unit) →ₗ[R] CircleTensor R ι :=
  (circleBasis R (ι ⊕ Unit)).constr R fun l ↦
    if l (.inr ()) = true then circleBasis R ι (l ∘ Sum.inl) else 0

/-- Projection from `CircleTensor R (ι ⊕ Unit)` to `CircleTensor R ι` extracting the coefficient
where the extra `Unit` circle carries `1` (`false`, quantum degree `+1`). -/
def projOneLinear (ι : Type*) [Fintype ι] :
    CircleTensor R (ι ⊕ Unit) →ₗ[R] CircleTensor R ι :=
  (circleBasis R (ι ⊕ Unit)).constr R fun l ↦
    if l (.inr ()) = false then circleBasis R ι (l ∘ Sum.inl) else 0

/-- Inclusion of `CircleTensor R ι` into `CircleTensor R (ι ⊕ Unit)` placing `X` (`true`,
quantum degree `-1`) on the extra `Unit` circle. -/
def inclEpsLinear (ι : Type*) [Fintype ι] :
    CircleTensor R ι →ₗ[R] CircleTensor R (ι ⊕ Unit) :=
  (circleBasis R ι).constr R fun l ↦ circleBasis R (ι ⊕ Unit) (Sum.elim l fun _ ↦ true)

/-- Inclusion of `CircleTensor R ι` into `CircleTensor R (ι ⊕ Unit)` placing `1` (`false`,
quantum degree `+1`) on the extra `Unit` circle. -/
def inclOneLinear (ι : Type*) [Fintype ι] :
    CircleTensor R ι →ₗ[R] CircleTensor R (ι ⊕ Unit) :=
  (circleBasis R ι).constr R fun l ↦ circleBasis R (ι ⊕ Unit) (Sum.elim l fun _ ↦ false)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

@[simp↓]
theorem projEpsLinear_circleBasis (l : ι ⊕ Unit → Bool) :
    projEpsLinear R ι (circleBasis R (ι ⊕ Unit) l) =
      if l (.inr ()) = true then circleBasis R ι (l ∘ Sum.inl) else 0 := by
  rw [projEpsLinear, Module.Basis.constr_basis]

@[simp↓]
theorem projOneLinear_circleBasis (l : ι ⊕ Unit → Bool) :
    projOneLinear R ι (circleBasis R (ι ⊕ Unit) l) =
      if l (.inr ()) = false then circleBasis R ι (l ∘ Sum.inl) else 0 := by
  rw [projOneLinear, Module.Basis.constr_basis]

@[simp↓]
theorem inclEpsLinear_circleBasis (l : ι → Bool) :
    inclEpsLinear R ι (circleBasis R ι l) =
      circleBasis R (ι ⊕ Unit) (Sum.elim l fun _ ↦ true) := by
  rw [inclEpsLinear, Module.Basis.constr_basis]

@[simp↓]
theorem inclOneLinear_circleBasis (l : ι → Bool) :
    inclOneLinear R ι (circleBasis R ι l) =
      circleBasis R (ι ⊕ Unit) (Sum.elim l fun _ ↦ false) := by
  rw [inclOneLinear, Module.Basis.constr_basis]

theorem projEpsLinear_comp_inclEpsLinear :
    (projEpsLinear R ι).comp (inclEpsLinear R ι) = LinearMap.id := by
  refine (circleBasis R ι).ext fun l ↦ ?_
  have hcomp : (Sum.elim l fun _ : Unit ↦ true) ∘ Sum.inl = l := by funext i; rfl
  rw [LinearMap.comp_apply, LinearMap.id_apply, inclEpsLinear_circleBasis,
    projEpsLinear_circleBasis]
  simp [hcomp]

theorem projOneLinear_comp_inclOneLinear :
    (projOneLinear R ι).comp (inclOneLinear R ι) = LinearMap.id := by
  refine (circleBasis R ι).ext fun l ↦ ?_
  have hcomp : (Sum.elim l fun _ : Unit ↦ false) ∘ Sum.inl = l := by funext i; rfl
  rw [LinearMap.comp_apply, LinearMap.id_apply, inclOneLinear_circleBasis,
    projOneLinear_circleBasis]
  simp [hcomp]

theorem projEpsLinear_comp_inclOneLinear :
    (projEpsLinear R ι).comp (inclOneLinear R ι) = 0 := by
  refine (circleBasis R ι).ext fun l ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply, inclOneLinear_circleBasis,
    projEpsLinear_circleBasis]
  simp

theorem projOneLinear_comp_inclEpsLinear :
    (projOneLinear R ι).comp (inclEpsLinear R ι) = 0 := by
  refine (circleBasis R ι).ext fun l ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply, inclEpsLinear_circleBasis,
    projOneLinear_circleBasis]
  simp

theorem inclEpsLinear_comp_projEpsLinear_add_inclOneLinear_comp_projOneLinear :
    (inclEpsLinear R ι).comp (projEpsLinear R ι) +
      (inclOneLinear R ι).comp (projOneLinear R ι) = LinearMap.id := by
  refine (circleBasis R (ι ⊕ Unit)).ext fun l ↦ ?_
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
    projEpsLinear_circleBasis, projOneLinear_circleBasis]
  cases h : l (.inr ())
  · have hl : Sum.elim (l ∘ Sum.inl) (fun _ : Unit ↦ false) = l := by
      funext x; cases x with | inl i => rfl | inr u => cases u; exact h.symm
    simp only [Bool.false_eq_true, ↓reduceIte, map_zero, zero_add, inclOneLinear_circleBasis, hl]
  · have hl : Sum.elim (l ∘ Sum.inl) (fun _ : Unit ↦ true) = l := by
      funext x; cases x with | inl i => rfl | inr u => cases u; exact h.symm
    simp only [Bool.true_eq_false, ↓reduceIte, map_zero, add_zero, inclEpsLinear_circleBasis, hl]

theorem circleBasis_repr_projEpsLinear (y : CircleTensor R (ι ⊕ Unit)) (l : ι → Bool) :
    (circleBasis R ι).repr (projEpsLinear R ι y) l =
      (circleBasis R (ι ⊕ Unit)).repr y (Sum.elim l fun _ ↦ true) := by
  let L₁ : CircleTensor R (ι ⊕ Unit) →ₗ[R] R :=
    (Finsupp.lapply l).comp ((circleBasis R ι).repr.toLinearMap.comp (projEpsLinear R ι))
  let L₂ : CircleTensor R (ι ⊕ Unit) →ₗ[R] R :=
    (Finsupp.lapply (Sum.elim l fun _ ↦ true)).comp (circleBasis R (ι ⊕ Unit)).repr.toLinearMap
  change L₁ y = L₂ y
  refine LinearMap.congr_fun ((circleBasis R (ι ⊕ Unit)).ext fun k ↦ ?_) y
  dsimp only [L₁, L₂, LinearMap.comp_apply, Finsupp.lapply_apply, LinearEquiv.coe_coe]
  rw [projEpsLinear_circleBasis]
  cases hk : k (.inr ())
  · simp only [Bool.false_eq_true, ↓reduceIte, map_zero, Finsupp.zero_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    have hne : k ≠ Sum.elim l (fun _ ↦ true) := fun h ↦ by
      have := congrFun h (.inr ()); simp [hk] at this
    simp [hne]
  · simp only [↓reduceIte, Module.Basis.repr_self, Finsupp.single_apply]
    have hiff : k ∘ Sum.inl = l ↔ k = Sum.elim l (fun _ ↦ true) := by
      constructor
      · intro h; funext x; cases x with
        | inl i => exact congrFun h i
        | inr u => cases u; exact hk
      · intro h; subst h; rfl
    simp [hiff]

theorem labelingQuantumDegree_sumElim (l : ι → Bool) (b : Bool) :
    labelingQuantumDegree (ι ⊕ Unit) (Sum.elim l fun _ ↦ b) =
      labelingQuantumDegree ι l + (if b then -1 else 1) := by
  simp only [labelingQuantumDegree_def, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_unique]
  cases b <;> simp

theorem projEpsLinear_mem_piece {j : ℤ} {x : CircleTensor R (ι ⊕ Unit)}
    (hx : x ∈ (circleQuantumGrading R (ι ⊕ Unit)).piece j) :
    projEpsLinear R ι x ∈ (circleQuantumGrading R ι).piece (j + 1) := by
  rw [mem_circleQuantumGrading_piece_iff] at hx ⊢
  intro l hl
  rw [circleBasis_repr_projEpsLinear] at hl
  have hdeg := hx _ hl
  rw [labelingQuantumDegree_sumElim] at hdeg
  simp only [↓reduceIte] at hdeg
  omega

theorem circleBasis_repr_projOneLinear (y : CircleTensor R (ι ⊕ Unit)) (l : ι → Bool) :
    (circleBasis R ι).repr (projOneLinear R ι y) l =
      (circleBasis R (ι ⊕ Unit)).repr y (Sum.elim l fun _ ↦ false) := by
  let L₁ : CircleTensor R (ι ⊕ Unit) →ₗ[R] R :=
    (Finsupp.lapply l).comp ((circleBasis R ι).repr.toLinearMap.comp (projOneLinear R ι))
  let L₂ : CircleTensor R (ι ⊕ Unit) →ₗ[R] R :=
    (Finsupp.lapply (Sum.elim l fun _ ↦ false)).comp
      (circleBasis R (ι ⊕ Unit)).repr.toLinearMap
  change L₁ y = L₂ y
  refine LinearMap.congr_fun ((circleBasis R (ι ⊕ Unit)).ext fun k ↦ ?_) y
  dsimp only [L₁, L₂, LinearMap.comp_apply, Finsupp.lapply_apply, LinearEquiv.coe_coe]
  rw [projOneLinear_circleBasis]
  cases hk : k (.inr ())
  · simp only [↓reduceIte, Module.Basis.repr_self, Finsupp.single_apply]
    have hiff : k ∘ Sum.inl = l ↔ k = Sum.elim l (fun _ ↦ false) := by
      constructor
      · intro h; funext x; cases x with
        | inl i => exact congrFun h i
        | inr u => cases u; exact hk
      · intro h; subst h; rfl
    simp [hiff]
  · simp only [Bool.true_eq_false, ↓reduceIte, map_zero, Finsupp.zero_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    have hne : k ≠ Sum.elim l (fun _ ↦ false) := fun h ↦ by
      have := congrFun h (.inr ()); simp [hk] at this
    simp [hne]

theorem projOneLinear_mem_piece {j : ℤ} {x : CircleTensor R (ι ⊕ Unit)}
    (hx : x ∈ (circleQuantumGrading R (ι ⊕ Unit)).piece j) :
    projOneLinear R ι x ∈ (circleQuantumGrading R ι).piece (j - 1) := by
  rw [mem_circleQuantumGrading_piece_iff] at hx ⊢
  intro l hl
  rw [circleBasis_repr_projOneLinear] at hl
  have hdeg := hx _ hl
  rw [labelingQuantumDegree_sumElim] at hdeg
  simp only [Bool.false_eq_true, ↓reduceIte] at hdeg
  omega

theorem inclEpsLinear_mem_piece {j : ℤ} {x : CircleTensor R ι}
    (hx : x ∈ (circleQuantumGrading R ι).piece (j + 1)) :
    inclEpsLinear R ι x ∈ (circleQuantumGrading R (ι ⊕ Unit)).piece j := by
  classical
  rw [← (circleBasis R ι).sum_repr x, map_sum]
  refine Submodule.sum_mem _ fun l _ ↦ ?_
  by_cases h0 : (circleBasis R ι).repr x l = 0
  · simp [h0]
  rw [map_smul, inclEpsLinear_circleBasis]
  refine Submodule.smul_mem _ _ ?_
  have hdeg := (mem_circleQuantumGrading_piece_iff.mp hx) l h0
  have hmem :=
    circleBasis_mem_circleQuantumGrading_piece (R := R) (Sum.elim l fun _ : Unit ↦ true)
  rw [labelingQuantumDegree_sumElim] at hmem
  simp only [↓reduceIte] at hmem
  convert hmem using 2
  omega

theorem inclOneLinear_mem_piece {j : ℤ} {x : CircleTensor R ι}
    (hx : x ∈ (circleQuantumGrading R ι).piece (j - 1)) :
    inclOneLinear R ι x ∈ (circleQuantumGrading R (ι ⊕ Unit)).piece j := by
  classical
  rw [← (circleBasis R ι).sum_repr x, map_sum]
  refine Submodule.sum_mem _ fun l _ ↦ ?_
  by_cases h0 : (circleBasis R ι).repr x l = 0
  · simp [h0]
  rw [map_smul, inclOneLinear_circleBasis]
  refine Submodule.smul_mem _ _ ?_
  have hdeg := (mem_circleQuantumGrading_piece_iff.mp hx) l h0
  have hmem :=
    circleBasis_mem_circleQuantumGrading_piece (R := R) (Sum.elim l fun _ : Unit ↦ false)
  rw [labelingQuantumDegree_sumElim] at hmem
  simp only [Bool.false_eq_true, ↓reduceIte] at hmem
  convert hmem using 2
  omega

/-- **Golden Identity 1 (Merge with `1` on the extra circle)**: for any map `f : ι ⊕ Unit → ι`
fixing `Sum.inl`, placing `1` on the extra `Unit` circle and multiplying along `f` is the
identity. -/
theorem fiberwiseMul_comp_inclOneLinear [DecidableEq ι] (f : ι ⊕ Unit → ι)
    (hf : ∀ i, f (.inl i) = i) :
    (fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) f).toLinearMap.comp (inclOneLinear R ι) =
      LinearMap.id := by
  refine (circleBasis R ι).ext fun l ↦ ?_
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, inclOneLinear_circleBasis,
    LinearMap.id_apply, fiberwiseMul_circleBasis]
  have hcard : ∀ k : ι,
      #{u : ι ⊕ Unit | f u = k ∧ Sum.elim l (fun _ ↦ false) u = true} ≤ 1 := by
    intro k
    refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    rcases u with u | ⟨⟩ <;> rcases v with v | ⟨⟩
    · simp only [hf] at hu hv; rw [hu.1, hv.1]
    · simp at hv
    · simp at hu
    · simp at hu
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hcard h]
  congr 1
  funext k
  by_cases hlk : l k = true
  · have hex : ∃ u : ι ⊕ Unit, f u = k ∧ Sum.elim l (fun _ ↦ false) u = true :=
      ⟨.inl k, hf k, hlk⟩
    rw [decide_eq_true hex, hlk]
  · have hnex : ¬ ∃ u : ι ⊕ Unit, f u = k ∧ Sum.elim l (fun _ ↦ false) u = true := by
      rintro ⟨u | ⟨⟩, h1, h2⟩
      · rw [hf] at h1; subst h1; exact hlk h2
      · simp at h2
    have hlf : l k = false := Bool.eq_false_iff.mpr hlk
    rw [decide_eq_false hnex, hlf]

/-- **Golden Identity 2 (Split onto `X` on the extra circle)**: for any map `f : ι ⊕ Unit → ι`
fixing `Sum.inl`, splitting along `f` and projecting onto the `X`-coefficient of the extra `Unit`
circle is the identity. -/
theorem projEpsLinear_comp_fiberwiseSplit [DecidableEq ι] (f : ι ⊕ Unit → ι)
    (hf : ∀ i, f (.inl i) = i) :
    (projEpsLinear R ι).comp (fiberwiseSplit (R := R) f) = LinearMap.id := by
  refine LinearMap.ext fun x ↦ (circleBasis R ι).ext_elem fun l ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.id_apply, circleBasis_repr_projEpsLinear,
    circleBasis_repr_fiberwiseSplit]
  have hcard : ∀ k : ι,
      #{u : ι ⊕ Unit | f u = k ∧ (!Sum.elim l (fun _ ↦ true) u) = true} ≤ 1 := by
    intro k
    refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    rcases u with u | ⟨⟩ <;> rcases v with v | ⟨⟩
    · simp only [hf] at hu hv; rw [hu.1, hv.1]
    · simp at hv
    · simp at hu
    · simp at hu
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hcard h]
  congr 1
  funext k
  by_cases hlk : l k = true
  · have hnex : ¬ ∃ u : ι ⊕ Unit, f u = k ∧ (!Sum.elim l (fun _ ↦ true) u) = true := by
      rintro ⟨u | ⟨⟩, h1, h2⟩
      · rw [hf] at h1; subst h1; simp [hlk] at h2
      · simp at h2
    rw [decide_eq_false hnex, Bool.not_false, hlk]
  · have hlf : l k = false := Bool.eq_false_iff.mpr hlk
    have hex : ∃ u : ι ⊕ Unit, f u = k ∧ (!Sum.elim l (fun _ ↦ true) u) = true :=
      ⟨.inl k, hf k, by simp [hlf]⟩
    rw [decide_eq_true hex, Bool.not_true, hlf]

/-- Naturality of `projEpsLinear` under `fiberwiseMul (Sum.map g id)`. -/
theorem projEpsLinear_comp_fiberwiseMul_sumMap [DecidableEq κ] (g : ι → κ) :
    (projEpsLinear R κ).comp
        (fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) (Sum.map g id)).toLinearMap =
      (fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) g).toLinearMap.comp (projEpsLinear R ι) := by
  refine (circleBasis R (ι ⊕ Unit)).ext fun l ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, projEpsLinear_circleBasis]
  have htmul : circleBasis R (ι ⊕ Unit) l =
      tmulEquiv R R[ε]
        (circleBasis R ι (l ∘ Sum.inl) ⊗ₜ circleBasis R Unit (l ∘ Sum.inr)) := by
    rw [tmulEquiv_circleBasis]
    congr 1; funext x; cases x <;> rfl
  rw [htmul, fiberwiseMul_sum_map]
  have h1 : fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) (id : Unit → Unit)
      (circleBasis R Unit (l ∘ Sum.inr)) = circleBasis R Unit (l ∘ Sum.inr) := by
    simp
  rw [h1]
  have hproj (y : CircleTensor R κ) :
      projEpsLinear R κ (tmulEquiv R R[ε] (y ⊗ₜ circleBasis R Unit (l ∘ Sum.inr))) =
        if l (.inr ()) = true then y else 0 := by
    refine (circleBasis R κ).ext_elem fun k ↦ ?_
    rw [circleBasis_repr_projEpsLinear, circleBasis_repr_tmulEquiv]
    have hcomp1 : (Sum.elim k fun _ : Unit ↦ true) ∘ Sum.inl = k := rfl
    have hcomp2 : (Sum.elim k fun _ : Unit ↦ true) ∘ Sum.inr = fun _ ↦ true := rfl
    rw [hcomp1, hcomp2, Module.Basis.repr_self, Finsupp.single_apply]
    cases hl : l (.inr ())
    · have hne : (l ∘ Sum.inr) ≠ (fun _ : Unit ↦ true) := fun h ↦ by
        have := congrFun h (); simp [hl] at this
      simp [hne]
    · have heq : (l ∘ Sum.inr) = (fun _ : Unit ↦ true) := by
        funext u; cases u; exact hl
      simp [heq]
  rw [hproj]
  split_ifs <;> simp

/-- Naturality of `projOneLinear` under `fiberwiseMul (Sum.map g id)`. -/
theorem projOneLinear_comp_fiberwiseMul_sumMap [DecidableEq κ] (g : ι → κ) :
    (projOneLinear R κ).comp
        (fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) (Sum.map g id)).toLinearMap =
      (fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) g).toLinearMap.comp (projOneLinear R ι) := by
  refine (circleBasis R (ι ⊕ Unit)).ext fun l ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, projOneLinear_circleBasis]
  have htmul : circleBasis R (ι ⊕ Unit) l =
      tmulEquiv R R[ε]
        (circleBasis R ι (l ∘ Sum.inl) ⊗ₜ circleBasis R Unit (l ∘ Sum.inr)) := by
    rw [tmulEquiv_circleBasis]
    congr 1; funext x; cases x <;> rfl
  rw [htmul, fiberwiseMul_sum_map]
  have h1 : fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) (id : Unit → Unit)
      (circleBasis R Unit (l ∘ Sum.inr)) = circleBasis R Unit (l ∘ Sum.inr) := by
    simp
  rw [h1]
  have hproj (y : CircleTensor R κ) :
      projOneLinear R κ (tmulEquiv R R[ε] (y ⊗ₜ circleBasis R Unit (l ∘ Sum.inr))) =
        if l (.inr ()) = false then y else 0 := by
    refine (circleBasis R κ).ext_elem fun k ↦ ?_
    rw [circleBasis_repr_projOneLinear, circleBasis_repr_tmulEquiv]
    have hcomp1 : (Sum.elim k fun _ : Unit ↦ false) ∘ Sum.inl = k := rfl
    have hcomp2 : (Sum.elim k fun _ : Unit ↦ false) ∘ Sum.inr = fun _ ↦ false := rfl
    rw [hcomp1, hcomp2, Module.Basis.repr_self, Finsupp.single_apply]
    cases hl : l (.inr ())
    · have heq : (l ∘ Sum.inr) = (fun _ : Unit ↦ false) := by
        funext u; cases u; exact hl
      simp [heq]
    · have hne : (l ∘ Sum.inr) ≠ (fun _ : Unit ↦ false) := fun h ↦ by
        have := congrFun h (); simp [hl] at this
      simp [hne]
  rw [hproj]
  split_ifs <;> simp

/-- Naturality of `inclEpsLinear` under `fiberwiseMul (Sum.map g id)`. -/
theorem fiberwiseMul_sumMap_comp_inclEpsLinear [DecidableEq κ] (g : ι → κ) :
    (fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) (Sum.map g id)).toLinearMap.comp
        (inclEpsLinear R ι) =
      (inclEpsLinear R κ).comp (fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) g).toLinearMap := by
  have h1 := projEpsLinear_comp_fiberwiseMul_sumMap R g
  have h2 := projOneLinear_comp_fiberwiseMul_sumMap R g
  have htot :=
    inclEpsLinear_comp_projEpsLinear_add_inclOneLinear_comp_projOneLinear (R := R) (ι := κ)
  calc (fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) (Sum.map g id)).toLinearMap.comp
        (inclEpsLinear R ι)
      = LinearMap.id.comp ((fiberwiseMul (R := R) (A := fun _ ↦ R[ε])
          (Sum.map g id)).toLinearMap.comp (inclEpsLinear R ι)) := rfl
    _ = ((inclEpsLinear R κ).comp (projEpsLinear R κ) +
          (inclOneLinear R κ).comp (projOneLinear R κ)).comp
          ((fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) (Sum.map g id)).toLinearMap.comp
            (inclEpsLinear R ι)) := by rw [htot]
    _ = (inclEpsLinear R κ).comp (((projEpsLinear R κ).comp
          (fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) (Sum.map g id)).toLinearMap).comp
          (inclEpsLinear R ι)) +
        (inclOneLinear R κ).comp (((projOneLinear R κ).comp
          (fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) (Sum.map g id)).toLinearMap).comp
          (inclEpsLinear R ι)) := by simp [LinearMap.add_comp, LinearMap.comp_assoc]
    _ = (inclEpsLinear R κ).comp (fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) g).toLinearMap := by
        rw [h1, h2, LinearMap.comp_assoc, LinearMap.comp_assoc,
          projEpsLinear_comp_inclEpsLinear, projOneLinear_comp_inclEpsLinear]
        simp

/-- Naturality of `inclOneLinear` under `fiberwiseMul (Sum.map g id)`. -/
theorem fiberwiseMul_sumMap_comp_inclOneLinear [DecidableEq κ] (g : ι → κ) :
    (fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) (Sum.map g id)).toLinearMap.comp
        (inclOneLinear R ι) =
      (inclOneLinear R κ).comp (fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) g).toLinearMap := by
  have h1 := projEpsLinear_comp_fiberwiseMul_sumMap R g
  have h2 := projOneLinear_comp_fiberwiseMul_sumMap R g
  have htot :=
    inclEpsLinear_comp_projEpsLinear_add_inclOneLinear_comp_projOneLinear (R := R) (ι := κ)
  calc (fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) (Sum.map g id)).toLinearMap.comp
        (inclOneLinear R ι)
      = LinearMap.id.comp ((fiberwiseMul (R := R) (A := fun _ ↦ R[ε])
          (Sum.map g id)).toLinearMap.comp (inclOneLinear R ι)) := rfl
    _ = ((inclEpsLinear R κ).comp (projEpsLinear R κ) +
          (inclOneLinear R κ).comp (projOneLinear R κ)).comp
          ((fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) (Sum.map g id)).toLinearMap.comp
            (inclOneLinear R ι)) := by rw [htot]
    _ = (inclEpsLinear R κ).comp (((projEpsLinear R κ).comp
          (fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) (Sum.map g id)).toLinearMap).comp
          (inclOneLinear R ι)) +
        (inclOneLinear R κ).comp (((projOneLinear R κ).comp
          (fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) (Sum.map g id)).toLinearMap).comp
          (inclOneLinear R ι)) := by simp [LinearMap.add_comp, LinearMap.comp_assoc]
    _ = (inclOneLinear R κ).comp (fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) g).toLinearMap := by
        rw [h1, h2, LinearMap.comp_assoc, LinearMap.comp_assoc,
          projEpsLinear_comp_inclOneLinear, projOneLinear_comp_inclOneLinear]
        simp

/-- Naturality of `projEpsLinear` under `fiberwiseSplit (Sum.map g id)`. -/
theorem projEpsLinear_comp_fiberwiseSplit_sumMap [DecidableEq κ] (g : ι → κ) :
    (projEpsLinear R ι).comp (fiberwiseSplit (R := R) (Sum.map g id)) =
      (fiberwiseSplit (R := R) g).comp (projEpsLinear R κ) := by
  refine LinearMap.ext fun x ↦ (circleBasis R ι).ext_elem fun l ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, circleBasis_repr_projEpsLinear,
    circleBasis_repr_fiberwiseSplit_eq_circleDuality,
    circleBasis_repr_fiberwiseSplit_eq_circleDuality]
  have hnot : (fun u : ι ⊕ Unit ↦ !(Sum.elim l (fun _ ↦ true) u)) =
      Sum.elim (fun i ↦ !l i) (fun _ ↦ false) := by
    funext u; cases u <;> rfl
  have hm := LinearMap.congr_fun (fiberwiseMul_sumMap_comp_inclOneLinear R g)
    (circleBasis R ι (fun i ↦ !l i))
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hm
  rw [hnot, ← inclOneLinear_circleBasis, hm]
  have hdual (a : CircleTensor R (κ ⊕ Unit)) (b : CircleTensor R κ) :
      circleDuality R (κ ⊕ Unit) a (inclOneLinear R κ b) =
        circleDuality R κ (projEpsLinear R κ a) b := by
    let L₁ : CircleTensor R κ →ₗ[R] R :=
      (circleDuality R (κ ⊕ Unit) a).comp (inclOneLinear R κ)
    let L₂ : CircleTensor R κ →ₗ[R] R :=
      circleDuality R κ (projEpsLinear R κ a)
    change L₁ b = L₂ b
    refine LinearMap.congr_fun ((circleBasis R κ).ext fun k ↦ ?_) b
    dsimp only [L₁, L₂, LinearMap.comp_apply]
    rw [inclOneLinear_circleBasis, circleDuality_apply_circleBasis,
      circleDuality_apply_circleBasis, circleBasis_repr_projEpsLinear]
    congr 1; funext u; cases u <;> rfl
  exact hdual x _

/-- Naturality of `projOneLinear` under `fiberwiseSplit (Sum.map g id)`. -/
theorem projOneLinear_comp_fiberwiseSplit_sumMap [DecidableEq κ] (g : ι → κ) :
    (projOneLinear R ι).comp (fiberwiseSplit (R := R) (Sum.map g id)) =
      (fiberwiseSplit (R := R) g).comp (projOneLinear R κ) := by
  refine LinearMap.ext fun x ↦ (circleBasis R ι).ext_elem fun l ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, circleBasis_repr_projOneLinear,
    circleBasis_repr_fiberwiseSplit_eq_circleDuality,
    circleBasis_repr_fiberwiseSplit_eq_circleDuality]
  have hnot : (fun u : ι ⊕ Unit ↦ !(Sum.elim l (fun _ ↦ false) u)) =
      Sum.elim (fun i ↦ !l i) (fun _ ↦ true) := by
    funext u; cases u <;> rfl
  have hm := LinearMap.congr_fun (fiberwiseMul_sumMap_comp_inclEpsLinear R g)
    (circleBasis R ι (fun i ↦ !l i))
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hm
  rw [hnot, ← inclEpsLinear_circleBasis, hm]
  have hdual (a : CircleTensor R (κ ⊕ Unit)) (b : CircleTensor R κ) :
      circleDuality R (κ ⊕ Unit) a (inclEpsLinear R κ b) =
        circleDuality R κ (projOneLinear R κ a) b := by
    let L₁ : CircleTensor R κ →ₗ[R] R :=
      (circleDuality R (κ ⊕ Unit) a).comp (inclEpsLinear R κ)
    let L₂ : CircleTensor R κ →ₗ[R] R :=
      circleDuality R κ (projOneLinear R κ a)
    change L₁ b = L₂ b
    refine LinearMap.congr_fun ((circleBasis R κ).ext fun k ↦ ?_) b
    dsimp only [L₁, L₂, LinearMap.comp_apply]
    rw [inclEpsLinear_circleBasis, circleDuality_apply_circleBasis,
      circleDuality_apply_circleBasis, circleBasis_repr_projOneLinear]
    congr 1; funext u; cases u <;> rfl
  exact hdual x _

/-- Naturality of `inclEpsLinear` under `fiberwiseSplit (Sum.map g id)`. -/
theorem fiberwiseSplit_sumMap_comp_inclEpsLinear [DecidableEq κ] (g : ι → κ) :
    (fiberwiseSplit (R := R) (Sum.map g id)).comp (inclEpsLinear R κ) =
      (inclEpsLinear R ι).comp (fiberwiseSplit (R := R) g) := by
  have h1 := projEpsLinear_comp_fiberwiseSplit_sumMap R g
  have h2 := projOneLinear_comp_fiberwiseSplit_sumMap R g
  have htot :=
    inclEpsLinear_comp_projEpsLinear_add_inclOneLinear_comp_projOneLinear (R := R) (ι := ι)
  calc (fiberwiseSplit (R := R) (Sum.map g id)).comp (inclEpsLinear R κ)
      = LinearMap.id.comp ((fiberwiseSplit (R := R) (Sum.map g id)).comp (inclEpsLinear R κ)) :=
          rfl
    _ = ((inclEpsLinear R ι).comp (projEpsLinear R ι) +
          (inclOneLinear R ι).comp (projOneLinear R ι)).comp
          ((fiberwiseSplit (R := R) (Sum.map g id)).comp (inclEpsLinear R κ)) := by rw [htot]
    _ = (inclEpsLinear R ι).comp (((projEpsLinear R ι).comp
          (fiberwiseSplit (R := R) (Sum.map g id))).comp (inclEpsLinear R κ)) +
        (inclOneLinear R ι).comp (((projOneLinear R ι).comp
          (fiberwiseSplit (R := R) (Sum.map g id))).comp (inclEpsLinear R κ)) := by
        simp [LinearMap.add_comp, LinearMap.comp_assoc]
    _ = (inclEpsLinear R ι).comp (fiberwiseSplit (R := R) g) := by
        rw [h1, h2, LinearMap.comp_assoc, LinearMap.comp_assoc,
          projEpsLinear_comp_inclEpsLinear, projOneLinear_comp_inclEpsLinear]
        simp

/-- Naturality of `inclOneLinear` under `fiberwiseSplit (Sum.map g id)`. -/
theorem fiberwiseSplit_sumMap_comp_inclOneLinear [DecidableEq κ] (g : ι → κ) :
    (fiberwiseSplit (R := R) (Sum.map g id)).comp (inclOneLinear R κ) =
      (inclOneLinear R ι).comp (fiberwiseSplit (R := R) g) := by
  have h1 := projEpsLinear_comp_fiberwiseSplit_sumMap R g
  have h2 := projOneLinear_comp_fiberwiseSplit_sumMap R g
  have htot :=
    inclEpsLinear_comp_projEpsLinear_add_inclOneLinear_comp_projOneLinear (R := R) (ι := ι)
  calc (fiberwiseSplit (R := R) (Sum.map g id)).comp (inclOneLinear R κ)
      = LinearMap.id.comp ((fiberwiseSplit (R := R) (Sum.map g id)).comp (inclOneLinear R κ)) :=
          rfl
    _ = ((inclEpsLinear R ι).comp (projEpsLinear R ι) +
          (inclOneLinear R ι).comp (projOneLinear R ι)).comp
          ((fiberwiseSplit (R := R) (Sum.map g id)).comp (inclOneLinear R κ)) := by rw [htot]
    _ = (inclEpsLinear R ι).comp (((projEpsLinear R ι).comp
          (fiberwiseSplit (R := R) (Sum.map g id))).comp (inclOneLinear R κ)) +
        (inclOneLinear R ι).comp (((projOneLinear R ι).comp
          (fiberwiseSplit (R := R) (Sum.map g id))).comp (inclOneLinear R κ)) := by
        simp [LinearMap.add_comp, LinearMap.comp_assoc]
    _ = (inclOneLinear R ι).comp (fiberwiseSplit (R := R) g) := by
        rw [h1, h2, LinearMap.comp_assoc, LinearMap.comp_assoc,
          projEpsLinear_comp_inclOneLinear, projOneLinear_comp_inclOneLinear]
        simp

end CircleSumUnit

/-! ### 2. Splitting `D.adjoinCircle` on cubes and Khovanov brackets -/

section AdjoinCircleSplit

/-- Canonical bijection `Fin (k + 1) ≃ Fin k ⊕ Unit` sending `castSucc` to `inl` and `last` to
`inr ()`. -/
def finSuccSumUnitEquiv (k : ℕ) : Fin (k + 1) ≃ Fin k ⊕ Unit where
  toFun := Fin.lastCases (.inr ()) .inl
  invFun := Sum.elim Fin.castSucc fun _ ↦ Fin.last k
  left_inv i := by induction i using Fin.lastCases <;> simp
  right_inv x := by rcases x with i | ⟨⟩ <;> simp

@[simp]
theorem finSuccSumUnitEquiv_castSucc (k : ℕ) (i : Fin k) :
    finSuccSumUnitEquiv k i.castSucc = .inl i := by
  simp [finSuccSumUnitEquiv]

@[simp]
theorem finSuccSumUnitEquiv_last (k : ℕ) :
    finSuccSumUnitEquiv k (Fin.last k) = .inr () := by
  simp [finSuccSumUnitEquiv]

@[simp]
theorem finSuccSumUnitEquiv_symm_inl (k : ℕ) (i : Fin k) :
    (finSuccSumUnitEquiv k).symm (.inl i) = i.castSucc := by
  simp [finSuccSumUnitEquiv]

@[simp]
theorem finSuccSumUnitEquiv_symm_inr (k : ℕ) :
    (finSuccSumUnitEquiv k).symm (.inr ()) = Fin.last k := by
  simp [finSuccSumUnitEquiv]

/-- Adjoining a crossing-free circle keeps the crossing rotation. -/
@[simp]
theorem crossingRotation_adjoinCircle {n : ℕ} (D : PDCode n) :
    D.adjoinCircle.crossingRotation = D.crossingRotation := by
  simp [crossingRotation_def]

/-- Adjoining a crossing-free circle keeps the underlying permutation triple. -/
@[simp]
theorem toPermutationTriple_adjoinCircle {n : ℕ} (D : PDCode n) :
    D.adjoinCircle.toPermutationTriple = D.toPermutationTriple :=
  PermutationTriple.ext_of_two (by simp) (by simp)

/-- Adjoining a crossing-free circle preserves planarity. -/
theorem isPlanar_adjoinCircle {n : ℕ} (D : PDCode n) :
    D.adjoinCircle.IsPlanar ↔ D.IsPlanar := by
  simp [isPlanar_def]

/-- Adjoining a crossing-free circle keeps crossing half-edges identical. -/
theorem crossing_adjoinCircle {n : ℕ} (D : PDCode n) (c : Fin n) (k : Fin 4) :
    D.adjoinCircle.crossing c k = D.crossing c k := by
  simp [crossing_apply]

/-- Adjoining a crossing-free circle leaves the `CircleStep` relation identical. -/
theorem circleStep_adjoinCircle {n : ℕ} (D : PDCode n) (s : Fin n → Bool) :
    D.adjoinCircle.CircleStep s = D.CircleStep s := by
  funext x y
  simp [CircleStep]

/-- Canonical bijection `D.adjoinCircle.CrossingCircle s ≃ D.CrossingCircle s`. -/
def adjoinCircleCrossingCircleEquiv {n : ℕ} (D : PDCode n) (s : Fin n → Bool) :
    D.adjoinCircle.CrossingCircle s ≃ D.CrossingCircle s where
  toFun := Quotient.map' id fun _ _ h ↦ by rwa [circleStep_adjoinCircle] at h
  invFun := Quotient.map' id fun _ _ h ↦ by rwa [circleStep_adjoinCircle]
  left_inv C := by induction C using Quotient.ind; rfl
  right_inv C := by induction C using Quotient.ind; rfl

@[simp]
theorem adjoinCircleCrossingCircleEquiv_mk {n : ℕ} (D : PDCode n) (s : Fin n → Bool)
    (x : Fin (4 * n)) :
    adjoinCircleCrossingCircleEquiv D s ⟦x⟧ = ⟦x⟧ := by
  rfl

@[simp]
theorem adjoinCircleCrossingCircleEquiv_symm_mk {n : ℕ} (D : PDCode n) (s : Fin n → Bool)
    (x : Fin (4 * n)) :
    (adjoinCircleCrossingCircleEquiv D s).symm ⟦x⟧ = ⟦x⟧ := by
  rfl

/-- Adjoining a crossing-free circle preserves the number of circles passing through `c`. -/
@[simp]
theorem card_circlesAt_adjoinCircle {n : ℕ} (D : PDCode n) (s : Fin n → Bool) (c : Fin n) :
    #(D.adjoinCircle.circlesAt s c) = #(D.circlesAt s c) := by
  have h1 := D.adjoinCircle.card_circlesAt_le_two s c
  have h2 := D.adjoinCircle.circlesAt_nonempty s c
  have h3 := D.card_circlesAt_le_two s c
  have h4 := D.circlesAt_nonempty s c
  have hiff : #(D.adjoinCircle.circlesAt s c) = 2 ↔ #(D.circlesAt s c) = 2 := by
    rw [card_circlesAt_eq_two_iff, card_circlesAt_eq_two_iff, crossing_adjoinCircle,
      crossing_adjoinCircle]
    constructor
    · intro hne heq
      apply hne
      have := congrArg (adjoinCircleCrossingCircleEquiv D s).symm heq
      simpa using this
    · intro hne heq
      apply hne
      have := congrArg (adjoinCircleCrossingCircleEquiv D s) heq
      simpa using this
  have hpos1 := h2.card_pos
  have hpos2 := h4.card_pos
  omega

/-- Canonical bijection identifying the resolved circles of `D.adjoinCircle` at state `s` with
`D.ResolvedCircle s ⊕ Unit`, with the adjoined crossing-free circle placed at `Sum.inr ()`. -/
def adjoinCircleResolvedCircleEquiv {n : ℕ} (D : PDCode n) (s : Fin n → Bool) :
    D.adjoinCircle.ResolvedCircle s ≃ D.ResolvedCircle s ⊕ Unit :=
  (Equiv.sumCongr (adjoinCircleCrossingCircleEquiv D s)
    ((finCongr D.adjoinCircle_crossinglessComponentCount).trans
      (finSuccSumUnitEquiv D.crossinglessComponentCount))).trans
    (Equiv.sumAssoc _ _ _).symm

@[simp]
theorem adjoinCircleResolvedCircleEquiv_inl_mk {n : ℕ} (D : PDCode n) (s : Fin n → Bool)
    (x : Fin (4 * n)) :
    adjoinCircleResolvedCircleEquiv D s (.inl ⟦x⟧) = .inl (.inl ⟦x⟧) := by
  simp [adjoinCircleResolvedCircleEquiv]

@[simp]
theorem adjoinCircleResolvedCircleEquiv_symm_inl_inl_mk {n : ℕ} (D : PDCode n)
    (s : Fin n → Bool) (x : Fin (4 * n)) :
    (adjoinCircleResolvedCircleEquiv D s).symm (.inl (.inl ⟦x⟧)) = .inl ⟦x⟧ := by
  simp [adjoinCircleResolvedCircleEquiv]

@[simp]
theorem adjoinCircleResolvedCircleEquiv_symm_inl_inr {n : ℕ} (D : PDCode n) (s : Fin n → Bool)
    (i : Fin D.crossinglessComponentCount) :
    (adjoinCircleResolvedCircleEquiv D s).symm (.inl (.inr i)) =
      .inr ((finCongr D.adjoinCircle_crossinglessComponentCount).symm i.castSucc) := by
  simp [adjoinCircleResolvedCircleEquiv]

@[simp]
theorem adjoinCircleResolvedCircleEquiv_symm_inr {n : ℕ} (D : PDCode n) (s : Fin n → Bool) :
    (adjoinCircleResolvedCircleEquiv D s).symm (.inr ()) =
      .inr ((finCongr D.adjoinCircle_crossinglessComponentCount).symm
        (Fin.last D.crossinglessComponentCount)) := by
  simp [adjoinCircleResolvedCircleEquiv]

theorem adjoinCircleResolvedCircleEquiv_saddleResolvedCircleMap {n : ℕ} (D : PDCode n)
    {s t : Fin n → Bool} {c : Fin n} (hst : ∀ j, j ≠ c → s j = t j)
    (ht : #(D.circlesAt t c) = 1) (ht' : #(D.adjoinCircle.circlesAt t c) = 1)
    (C : D.adjoinCircle.ResolvedCircle s) :
    adjoinCircleResolvedCircleEquiv D t (D.adjoinCircle.saddleResolvedCircleMap hst ht' C) =
      Sum.map (D.saddleResolvedCircleMap hst ht) id (adjoinCircleResolvedCircleEquiv D s C) := by
  rcases C with C | i
  · induction C using Quotient.ind with
    | _ x =>
      simp [saddleResolvedCircleMap_inl, saddleCircleMap_mk]
  · obtain ⟨j, rfl⟩ := (finCongr D.adjoinCircle_crossinglessComponentCount).symm.surjective i
    induction j using Fin.lastCases <;>
      simp [adjoinCircleResolvedCircleEquiv, saddleResolvedCircleMap_inr]

theorem adjoinCircle_resolutionEdgeMap_reindex {n : ℕ} (D : PDCode n)
    {s t : Fin n → Bool} {c : Fin n} (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c)
    (h : #(D.circlesAt s c) = 2 ∨ #(D.circlesAt t c) = 2)
    (h' : #(D.adjoinCircle.circlesAt s c) = 2 ∨ #(D.adjoinCircle.circlesAt t c) = 2)
    (R : Type u) [CommRing R] :
    (reindex R (fun _ ↦ R[ε]) (adjoinCircleResolvedCircleEquiv D t)).toLinearMap.comp
        ((D.adjoinCircle.resolutionEdgeMap hst hc h' R).comp
          (reindex R (fun _ ↦ R[ε]) (adjoinCircleResolvedCircleEquiv D s).symm).toLinearMap) =
      if hs : #(D.circlesAt s c) = 2 then
        (fiberwiseMul (R := R) (A := fun _ ↦ R[ε])
          (Sum.map (D.saddleResolvedCircleMap hst
            (D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs)) id)).toLinearMap
      else
        fiberwiseSplit (R := R)
          (Sum.map (D.saddleResolvedCircleMap (fun j hj ↦ (hst j hj).symm)
            (D.card_circlesAt_eq_one_of_card_circlesAt_eq_two (fun j hj ↦ (hst j hj).symm)
              hc.symm (h.resolve_left hs))) id) := by
  by_cases hs : #(D.circlesAt s c) = 2
  · have hs' : #(D.adjoinCircle.circlesAt s c) = 2 := by simpa using hs
    simp only [hs, ↓reduceDIte]
    rw [D.adjoinCircle.resolutionEdgeMap_eq_resolutionMergeMap hst hc h' R hs',
      resolutionMergeMap_def]
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply]
    have hcomm :
        (adjoinCircleResolvedCircleEquiv D t) ∘
          (D.adjoinCircle.saddleResolvedCircleMap hst
            (D.adjoinCircle.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs')) =
        (Sum.map (D.saddleResolvedCircleMap hst
            (D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs)) id) ∘
          (adjoinCircleResolvedCircleEquiv D s) := by
      funext C; exact adjoinCircleResolvedCircleEquiv_saddleResolvedCircleMap D hst _ _ C
    have hre := reindex_fiberwiseMul
      (adjoinCircleResolvedCircleEquiv D s) (adjoinCircleResolvedCircleEquiv D t) hcomm
      ((reindex R (fun _ ↦ R[ε]) (adjoinCircleResolvedCircleEquiv D s).symm) x)
    rw [← reindex_symm, LinearEquiv.apply_symm_apply] at hre
    simpa [reindex_symm] using hre
  · have ht := h.resolve_left hs
    have ht' : #(D.adjoinCircle.circlesAt t c) = 2 := by simpa using ht
    simp only [hs, ↓reduceDIte]
    rw [D.adjoinCircle.resolutionEdgeMap_eq_resolutionSplitMap hst hc h' R ht',
      resolutionSplitMap_def]
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hcomm :
        (adjoinCircleResolvedCircleEquiv D s) ∘
          (D.adjoinCircle.saddleResolvedCircleMap (fun j hj ↦ (hst j hj).symm)
            (D.adjoinCircle.card_circlesAt_eq_one_of_card_circlesAt_eq_two
              (fun j hj ↦ (hst j hj).symm) hc.symm ht')) =
        (Sum.map (D.saddleResolvedCircleMap (fun j hj ↦ (hst j hj).symm)
            (D.card_circlesAt_eq_one_of_card_circlesAt_eq_two (fun j hj ↦ (hst j hj).symm)
              hc.symm ht)) id) ∘
          (adjoinCircleResolvedCircleEquiv D t) := by
      funext C
      exact adjoinCircleResolvedCircleEquiv_saddleResolvedCircleMap D
        (fun j hj ↦ (hst j hj).symm) _ _ C
    have hre := reindex_fiberwiseSplit (R := R)
      (adjoinCircleResolvedCircleEquiv D t) (adjoinCircleResolvedCircleEquiv D s) hcomm
      ((reindex R (fun _ ↦ R[ε]) (adjoinCircleResolvedCircleEquiv D s).symm) x)
    rw [← reindex_symm, LinearEquiv.apply_symm_apply] at hre
    simpa [reindex_symm] using hre

variable {n : ℕ} (D : PDCode n) (hD : D.IsPlanar) (R : Type u) [CommRing R] (j : ℤ)

private def adjoinCircleProjEpsApp (S : Finset (Fin n)) :
    (D.adjoinCircle.resolutionCube ((isPlanar_adjoinCircle D).mpr hD) R j).obj S ⟶
      (D.resolutionCube hD R (j + 1)).obj S :=
  ModuleCat.ofHom <|
    (D.resolutionCubeVertexEquiv hD R (j + 1) S).symm.toLinearMap.comp <|
      (((projEpsLinear R (D.ResolvedCircle (cubeState S))).comp
        (reindex R (fun _ ↦ R[ε])
          (adjoinCircleResolvedCircleEquiv D (cubeState S))).toLinearMap).restrict fun x hx ↦ by
        have hx' :
            reindex R (fun _ ↦ R[ε]) (adjoinCircleResolvedCircleEquiv D (cubeState S)) x ∈
              (circleQuantumGrading R (D.ResolvedCircle (cubeState S) ⊕ Unit)).piece
                (j - #S) := by
          simpa using (isHomogeneous_reindex (R := R)
            (adjoinCircleResolvedCircleEquiv D (cubeState S))).map_mem hx
        have hmem := projEpsLinear_mem_piece R hx'
        convert hmem using 2
        omega).comp (D.adjoinCircle.resolutionCubeVertexEquiv
          ((isPlanar_adjoinCircle D).mpr hD) R j S).toLinearMap

private theorem adjoinCircleProjEpsApp_comp_resolutionCubeι (S : Finset (Fin n)) (x) :
    D.resolutionCubeι hD R (j + 1) S (adjoinCircleProjEpsApp D hD R j S x) =
      projEpsLinear R (D.ResolvedCircle (cubeState S))
        (reindex R (fun _ ↦ R[ε]) (adjoinCircleResolvedCircleEquiv D (cubeState S))
          (D.adjoinCircle.resolutionCubeι ((isPlanar_adjoinCircle D).mpr hD) R j S x)) := by
  rw [← coe_resolutionCubeVertexEquiv, ← coe_resolutionCubeVertexEquiv]
  simp [adjoinCircleProjEpsApp]

private def adjoinCircleProjOneApp (S : Finset (Fin n)) :
    (D.adjoinCircle.resolutionCube ((isPlanar_adjoinCircle D).mpr hD) R j).obj S ⟶
      (D.resolutionCube hD R (j - 1)).obj S :=
  ModuleCat.ofHom <|
    (D.resolutionCubeVertexEquiv hD R (j - 1) S).symm.toLinearMap.comp <|
      (((projOneLinear R (D.ResolvedCircle (cubeState S))).comp
        (reindex R (fun _ ↦ R[ε])
          (adjoinCircleResolvedCircleEquiv D (cubeState S))).toLinearMap).restrict fun x hx ↦ by
        have hx' :
            reindex R (fun _ ↦ R[ε]) (adjoinCircleResolvedCircleEquiv D (cubeState S)) x ∈
              (circleQuantumGrading R (D.ResolvedCircle (cubeState S) ⊕ Unit)).piece
                (j - #S) := by
          simpa using (isHomogeneous_reindex (R := R)
            (adjoinCircleResolvedCircleEquiv D (cubeState S))).map_mem hx
        have hmem := projOneLinear_mem_piece R hx'
        convert hmem using 2
        omega).comp (D.adjoinCircle.resolutionCubeVertexEquiv
          ((isPlanar_adjoinCircle D).mpr hD) R j S).toLinearMap

private theorem adjoinCircleProjOneApp_comp_resolutionCubeι (S : Finset (Fin n)) (x) :
    D.resolutionCubeι hD R (j - 1) S (adjoinCircleProjOneApp D hD R j S x) =
      projOneLinear R (D.ResolvedCircle (cubeState S))
        (reindex R (fun _ ↦ R[ε]) (adjoinCircleResolvedCircleEquiv D (cubeState S))
          (D.adjoinCircle.resolutionCubeι ((isPlanar_adjoinCircle D).mpr hD) R j S x)) := by
  rw [← coe_resolutionCubeVertexEquiv, ← coe_resolutionCubeVertexEquiv]
  simp [adjoinCircleProjOneApp]

private def adjoinCircleInclEpsApp (S : Finset (Fin n)) :
    (D.resolutionCube hD R (j + 1)).obj S ⟶
      (D.adjoinCircle.resolutionCube ((isPlanar_adjoinCircle D).mpr hD) R j).obj S :=
  ModuleCat.ofHom <|
    (D.adjoinCircle.resolutionCubeVertexEquiv ((isPlanar_adjoinCircle D).mpr hD)
        R j S).symm.toLinearMap.comp <|
      (((reindex R (fun _ ↦ R[ε])
          (adjoinCircleResolvedCircleEquiv D (cubeState S)).symm).toLinearMap.comp
        (inclEpsLinear R (D.ResolvedCircle (cubeState S)))).restrict fun x hx ↦ by
        have hx' : x ∈ (circleQuantumGrading R (D.ResolvedCircle (cubeState S))).piece
            ((j - #S) + 1) := by
          convert hx using 2; omega
        have hmem := inclEpsLinear_mem_piece R hx'
        simpa using (isHomogeneous_reindex (R := R)
          (adjoinCircleResolvedCircleEquiv D (cubeState S)).symm).map_mem hmem).comp
        (D.resolutionCubeVertexEquiv hD R (j + 1) S).toLinearMap

private theorem adjoinCircleInclEpsApp_comp_resolutionCubeι (S : Finset (Fin n)) (x) :
    D.adjoinCircle.resolutionCubeι ((isPlanar_adjoinCircle D).mpr hD) R j S
        (adjoinCircleInclEpsApp D hD R j S x) =
      reindex R (fun _ ↦ R[ε]) (adjoinCircleResolvedCircleEquiv D (cubeState S)).symm
        (inclEpsLinear R (D.ResolvedCircle (cubeState S))
          (D.resolutionCubeι hD R (j + 1) S x)) := by
  rw [← coe_resolutionCubeVertexEquiv, ← coe_resolutionCubeVertexEquiv]
  simp [adjoinCircleInclEpsApp]

private def adjoinCircleInclOneApp (S : Finset (Fin n)) :
    (D.resolutionCube hD R (j - 1)).obj S ⟶
      (D.adjoinCircle.resolutionCube ((isPlanar_adjoinCircle D).mpr hD) R j).obj S :=
  ModuleCat.ofHom <|
    (D.adjoinCircle.resolutionCubeVertexEquiv ((isPlanar_adjoinCircle D).mpr hD)
        R j S).symm.toLinearMap.comp <|
      (((reindex R (fun _ ↦ R[ε])
          (adjoinCircleResolvedCircleEquiv D (cubeState S)).symm).toLinearMap.comp
        (inclOneLinear R (D.ResolvedCircle (cubeState S)))).restrict fun x hx ↦ by
        have hx' : x ∈ (circleQuantumGrading R (D.ResolvedCircle (cubeState S))).piece
            ((j - #S) - 1) := by
          convert hx using 2; omega
        have hmem := inclOneLinear_mem_piece R hx'
        simpa using (isHomogeneous_reindex (R := R)
          (adjoinCircleResolvedCircleEquiv D (cubeState S)).symm).map_mem hmem).comp
        (D.resolutionCubeVertexEquiv hD R (j - 1) S).toLinearMap

private theorem adjoinCircleInclOneApp_comp_resolutionCubeι (S : Finset (Fin n)) (x) :
    D.adjoinCircle.resolutionCubeι ((isPlanar_adjoinCircle D).mpr hD) R j S
        (adjoinCircleInclOneApp D hD R j S x) =
      reindex R (fun _ ↦ R[ε]) (adjoinCircleResolvedCircleEquiv D (cubeState S)).symm
        (inclOneLinear R (D.ResolvedCircle (cubeState S))
          (D.resolutionCubeι hD R (j - 1) S x)) := by
  rw [← coe_resolutionCubeVertexEquiv, ← coe_resolutionCubeVertexEquiv]
  simp [adjoinCircleInclOneApp]

/-- Naturality of a family of morphisms on the cube `Finset (Fin n)` follows from naturality
along every covering edge `S ⋖ T`. -/
theorem cube_nat_of_covBy {F G : Finset (Fin n) ⥤ ModuleCat.{u} R}
    (app : ∀ S, F.obj S ⟶ G.obj S)
    (hcov : ∀ {S T : Finset (Fin n)} (h : S ⋖ T),
      F.map (homOfLE h.le) ≫ app T = app S ≫ G.map (homOfLE h.le))
    {S T : Finset (Fin n)} (f : S ⟶ T) :
    F.map f ≫ app T = app S ≫ G.map f := by
  have hle : S ≤ T := leOfHom f
  have hf : f = homOfLE hle := Subsingleton.elim _ _
  subst hf
  induction hdiff : #(T \ S) generalizing S with
  | zero =>
    have hST : S = T := le_antisymm hle (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hdiff))
    subst hST
    have hid : homOfLE (le_refl S) = 𝟙 S := rfl
    rw [hid]
    simp
  | succ k ih =>
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < #(T \ S))
    rw [mem_sdiff] at ha
    have hcovS : S ⋖ insert a S := covBy_insert ha.2
    have hle' : insert a S ≤ T := insert_subset ha.1 hle
    have hdiff' : #(T \ insert a S) = k := by
      have hsub : T \ insert a S = (T \ S).erase a := by ext x; simp [and_left_comm]
      rw [hsub, card_erase_of_mem (mem_sdiff.mpr ha), hdiff]; omega
    have hfac : homOfLE hle = homOfLE hcovS.le ≫ homOfLE hle' := Subsingleton.elim _ _
    rw [hfac, Functor.map_comp, Functor.map_comp, Category.assoc,
      ih hle' hdiff', ← Category.assoc, hcov hcovS, Category.assoc]

/-- Natural projection onto the `X`-summand of `D.adjoinCircle.resolutionCube`. -/
def adjoinCircleProjEpsNat :
    D.adjoinCircle.resolutionCube ((isPlanar_adjoinCircle D).mpr hD) R j ⟶
      D.resolutionCube hD R (j + 1) where
  app := adjoinCircleProjEpsApp D hD R j
  naturality _ _ f := cube_nat_of_covBy R (adjoinCircleProjEpsApp D hD R j) (fun {S T} h ↦ by
    obtain ⟨a, haS, rfl⟩ := h.exists_finset_insert
    ext x
    apply D.resolutionCubeι_injective hD R (j + 1) (insert a S)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [adjoinCircleProjEpsApp_comp_resolutionCubeι]
    have h1 := congrArg (fun φ ↦ φ x)
      (D.adjoinCircle.resolutionCube_map_homOfLE_insert_comp_resolutionCubeι
        ((isPlanar_adjoinCircle D).mpr hD) R j haS)
    have h2 := congrArg (fun φ ↦ φ (adjoinCircleProjEpsApp D hD R j S x))
      (D.resolutionCube_map_homOfLE_insert_comp_resolutionCubeι hD R (j + 1) haS)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at h1 h2
    rw [h1, h2, adjoinCircleProjEpsApp_comp_resolutionCubeι]
    set y := reindex R (fun _ ↦ R[ε]) (adjoinCircleResolvedCircleEquiv D (cubeState S))
      (D.adjoinCircle.resolutionCubeι ((isPlanar_adjoinCircle D).mpr hD) R j S x)
    have hy : D.adjoinCircle.resolutionCubeι ((isPlanar_adjoinCircle D).mpr hD) R j S x =
        reindex R (fun _ ↦ R[ε]) (adjoinCircleResolvedCircleEquiv D (cubeState S)).symm y := by
      simp [y, ← reindex_symm]
    rw [hy]
    have hst := cubeState_eq_of_covBy h haS (mem_insert_self a S)
    have hc := cubeState_ne_of_notMem_of_mem haS (mem_insert_self a S)
    have hedge := LinearMap.congr_fun
      (adjoinCircle_resolutionEdgeMap_reindex D hst hc
        (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc)
        (((isPlanar_adjoinCircle D).mpr hD).card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc)
        R) y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hedge
    rw [hedge]
    split_ifs with hs
    · rw [D.resolutionEdgeMap_eq_resolutionMergeMap _ _ _ R hs, resolutionMergeMap_def]
      exact LinearMap.congr_fun (projEpsLinear_comp_fiberwiseMul_sumMap R _) y
    · have ht := (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc).resolve_left hs
      rw [D.resolutionEdgeMap_eq_resolutionSplitMap _ _ _ R ht, resolutionSplitMap_def]
      exact LinearMap.congr_fun (projEpsLinear_comp_fiberwiseSplit_sumMap R _) y) f

/-- Natural projection onto the `1`-summand of `D.adjoinCircle.resolutionCube`. -/
def adjoinCircleProjOneNat :
    D.adjoinCircle.resolutionCube ((isPlanar_adjoinCircle D).mpr hD) R j ⟶
      D.resolutionCube hD R (j - 1) where
  app := adjoinCircleProjOneApp D hD R j
  naturality _ _ f := cube_nat_of_covBy R (adjoinCircleProjOneApp D hD R j) (fun {S T} h ↦ by
    obtain ⟨a, haS, rfl⟩ := h.exists_finset_insert
    ext x
    apply D.resolutionCubeι_injective hD R (j - 1) (insert a S)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [adjoinCircleProjOneApp_comp_resolutionCubeι]
    have h1 := congrArg (fun φ ↦ φ x)
      (D.adjoinCircle.resolutionCube_map_homOfLE_insert_comp_resolutionCubeι
        ((isPlanar_adjoinCircle D).mpr hD) R j haS)
    have h2 := congrArg (fun φ ↦ φ (adjoinCircleProjOneApp D hD R j S x))
      (D.resolutionCube_map_homOfLE_insert_comp_resolutionCubeι hD R (j - 1) haS)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at h1 h2
    rw [h1, h2, adjoinCircleProjOneApp_comp_resolutionCubeι]
    set y := reindex R (fun _ ↦ R[ε]) (adjoinCircleResolvedCircleEquiv D (cubeState S))
      (D.adjoinCircle.resolutionCubeι ((isPlanar_adjoinCircle D).mpr hD) R j S x)
    have hy : D.adjoinCircle.resolutionCubeι ((isPlanar_adjoinCircle D).mpr hD) R j S x =
        reindex R (fun _ ↦ R[ε]) (adjoinCircleResolvedCircleEquiv D (cubeState S)).symm y := by
      simp [y, ← reindex_symm]
    rw [hy]
    have hst := cubeState_eq_of_covBy h haS (mem_insert_self a S)
    have hc := cubeState_ne_of_notMem_of_mem haS (mem_insert_self a S)
    have hedge := LinearMap.congr_fun
      (adjoinCircle_resolutionEdgeMap_reindex D hst hc
        (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc)
        (((isPlanar_adjoinCircle D).mpr hD).card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc)
        R) y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hedge
    rw [hedge]
    split_ifs with hs
    · rw [D.resolutionEdgeMap_eq_resolutionMergeMap _ _ _ R hs, resolutionMergeMap_def]
      exact LinearMap.congr_fun (projOneLinear_comp_fiberwiseMul_sumMap R _) y
    · have ht := (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc).resolve_left hs
      rw [D.resolutionEdgeMap_eq_resolutionSplitMap _ _ _ R ht, resolutionSplitMap_def]
      exact LinearMap.congr_fun (projOneLinear_comp_fiberwiseSplit_sumMap R _) y) f

/-- Natural inclusion of the `X`-summand into `D.adjoinCircle.resolutionCube`. -/
def adjoinCircleInclEpsNat :
    D.resolutionCube hD R (j + 1) ⟶
      D.adjoinCircle.resolutionCube ((isPlanar_adjoinCircle D).mpr hD) R j where
  app := adjoinCircleInclEpsApp D hD R j
  naturality _ _ f := cube_nat_of_covBy R (adjoinCircleInclEpsApp D hD R j) (fun {S T} h ↦ by
    obtain ⟨a, haS, rfl⟩ := h.exists_finset_insert
    ext x
    apply D.adjoinCircle.resolutionCubeι_injective
      ((isPlanar_adjoinCircle D).mpr hD) R j (insert a S)
    apply (reindex R (fun _ ↦ R[ε])
      (adjoinCircleResolvedCircleEquiv D (cubeState (insert a S)))).injective
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [adjoinCircleInclEpsApp_comp_resolutionCubeι, ← reindex_symm, LinearEquiv.apply_symm_apply]
    have h1 := congrArg (fun φ ↦ φ x)
      (D.resolutionCube_map_homOfLE_insert_comp_resolutionCubeι hD R (j + 1) haS)
    have h2 := congrArg (fun φ ↦ φ (adjoinCircleInclEpsApp D hD R j S x))
      (D.adjoinCircle.resolutionCube_map_homOfLE_insert_comp_resolutionCubeι
        ((isPlanar_adjoinCircle D).mpr hD) R j haS)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at h1 h2
    rw [h1, h2, adjoinCircleInclEpsApp_comp_resolutionCubeι]
    have hst := cubeState_eq_of_covBy h haS (mem_insert_self a S)
    have hc := cubeState_ne_of_notMem_of_mem haS (mem_insert_self a S)
    have hedge := LinearMap.congr_fun
      (adjoinCircle_resolutionEdgeMap_reindex D hst hc
        (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc)
        (((isPlanar_adjoinCircle D).mpr hD).card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc)
        R)
      (inclEpsLinear R _ (D.resolutionCubeι hD R (j + 1) S x))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hedge
    rw [hedge]
    split_ifs with hs
    · rw [D.resolutionEdgeMap_eq_resolutionMergeMap _ _ _ R hs, resolutionMergeMap_def]
      have hcomm := LinearMap.congr_fun (fiberwiseMul_sumMap_comp_inclEpsLinear R
        (D.saddleResolvedCircleMap hst
          (D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs)))
        (D.resolutionCubeι hD R (j + 1) S x)
      simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] using hcomm.symm
    · have ht := (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc).resolve_left hs
      rw [D.resolutionEdgeMap_eq_resolutionSplitMap _ _ _ R ht, resolutionSplitMap_def]
      have hcomm := LinearMap.congr_fun (fiberwiseSplit_sumMap_comp_inclEpsLinear R
        (D.saddleResolvedCircleMap (fun j hj ↦ (hst j hj).symm)
          (D.card_circlesAt_eq_one_of_card_circlesAt_eq_two
            (fun j hj ↦ (hst j hj).symm) hc.symm ht)))
        (D.resolutionCubeι hD R (j + 1) S x)
      simpa only [LinearMap.comp_apply] using hcomm.symm) f

/-- Natural inclusion of the `1`-summand into `D.adjoinCircle.resolutionCube`. -/
def adjoinCircleInclOneNat :
    D.resolutionCube hD R (j - 1) ⟶
      D.adjoinCircle.resolutionCube ((isPlanar_adjoinCircle D).mpr hD) R j where
  app := adjoinCircleInclOneApp D hD R j
  naturality _ _ f := cube_nat_of_covBy R (adjoinCircleInclOneApp D hD R j) (fun {S T} h ↦ by
    obtain ⟨a, haS, rfl⟩ := h.exists_finset_insert
    ext x
    apply D.adjoinCircle.resolutionCubeι_injective
      ((isPlanar_adjoinCircle D).mpr hD) R j (insert a S)
    apply (reindex R (fun _ ↦ R[ε])
      (adjoinCircleResolvedCircleEquiv D (cubeState (insert a S)))).injective
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [adjoinCircleInclOneApp_comp_resolutionCubeι, ← reindex_symm, LinearEquiv.apply_symm_apply]
    have h1 := congrArg (fun φ ↦ φ x)
      (D.resolutionCube_map_homOfLE_insert_comp_resolutionCubeι hD R (j - 1) haS)
    have h2 := congrArg (fun φ ↦ φ (adjoinCircleInclOneApp D hD R j S x))
      (D.adjoinCircle.resolutionCube_map_homOfLE_insert_comp_resolutionCubeι
        ((isPlanar_adjoinCircle D).mpr hD) R j haS)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at h1 h2
    rw [h1, h2, adjoinCircleInclOneApp_comp_resolutionCubeι]
    have hst := cubeState_eq_of_covBy h haS (mem_insert_self a S)
    have hc := cubeState_ne_of_notMem_of_mem haS (mem_insert_self a S)
    have hedge := LinearMap.congr_fun
      (adjoinCircle_resolutionEdgeMap_reindex D hst hc
        (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc)
        (((isPlanar_adjoinCircle D).mpr hD).card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc)
        R)
      (inclOneLinear R _ (D.resolutionCubeι hD R (j - 1) S x))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hedge
    rw [hedge]
    split_ifs with hs
    · rw [D.resolutionEdgeMap_eq_resolutionMergeMap _ _ _ R hs, resolutionMergeMap_def]
      have hcomm := LinearMap.congr_fun (fiberwiseMul_sumMap_comp_inclOneLinear R
        (D.saddleResolvedCircleMap hst
          (D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs)))
        (D.resolutionCubeι hD R (j - 1) S x)
      simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] using hcomm.symm
    · have ht := (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc).resolve_left hs
      rw [D.resolutionEdgeMap_eq_resolutionSplitMap _ _ _ R ht, resolutionSplitMap_def]
      have hcomm := LinearMap.congr_fun (fiberwiseSplit_sumMap_comp_inclOneLinear R
        (D.saddleResolvedCircleMap (fun j hj ↦ (hst j hj).symm)
          (D.card_circlesAt_eq_one_of_card_circlesAt_eq_two
            (fun j hj ↦ (hst j hj).symm) hc.symm ht)))
        (D.resolutionCubeι hD R (j - 1) S x)
      simpa only [LinearMap.comp_apply] using hcomm.symm) f

/-- Action of `adjoinCircleProjEpsNat` on a vertex `S`, read in the ambient `CircleTensor`. -/
theorem adjoinCircleProjEpsNat_app_comp_resolutionCubeι (S : Finset (Fin n)) (x) :
    D.resolutionCubeι hD R (j + 1) S ((adjoinCircleProjEpsNat D hD R j).app S x) =
      projEpsLinear R (D.ResolvedCircle (cubeState S))
        (reindex R (fun _ ↦ R[ε]) (adjoinCircleResolvedCircleEquiv D (cubeState S))
          (D.adjoinCircle.resolutionCubeι ((isPlanar_adjoinCircle D).mpr hD) R j S x)) :=
  adjoinCircleProjEpsApp_comp_resolutionCubeι D hD R j S x

/-- Action of `adjoinCircleInclOneNat` on a vertex `S`, read in the ambient `CircleTensor`. -/
theorem adjoinCircleInclOneNat_app_comp_resolutionCubeι (S : Finset (Fin n)) (x) :
    D.adjoinCircle.resolutionCubeι ((isPlanar_adjoinCircle D).mpr hD) R j S
        ((adjoinCircleInclOneNat D hD R j).app S x) =
      reindex R (fun _ ↦ R[ε]) (adjoinCircleResolvedCircleEquiv D (cubeState S)).symm
        (inclOneLinear R (D.ResolvedCircle (cubeState S))
          (D.resolutionCubeι hD R (j - 1) S x)) :=
  adjoinCircleInclOneApp_comp_resolutionCubeι D hD R j S x

@[simp]
theorem adjoinCircleInclEpsNat_comp_projEpsNat :
    adjoinCircleInclEpsNat D hD R j ≫ adjoinCircleProjEpsNat D hD R j = 𝟙 _ := by
  ext S x
  apply D.resolutionCubeι_injective hD R (j + 1) S
  simp only [NatTrans.comp_app, NatTrans.id_app, ModuleCat.hom_comp, ModuleCat.hom_id,
    LinearMap.comp_apply, LinearMap.id_apply, adjoinCircleInclEpsNat, adjoinCircleProjEpsNat]
  rw [adjoinCircleProjEpsApp_comp_resolutionCubeι, adjoinCircleInclEpsApp_comp_resolutionCubeι,
    ← reindex_symm, LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun (projEpsLinear_comp_inclEpsLinear R)
    (D.resolutionCubeι hD R (j + 1) S x)

@[simp]
theorem adjoinCircleInclOneNat_comp_projOneNat :
    adjoinCircleInclOneNat D hD R j ≫ adjoinCircleProjOneNat D hD R j = 𝟙 _ := by
  ext S x
  apply D.resolutionCubeι_injective hD R (j - 1) S
  simp only [NatTrans.comp_app, NatTrans.id_app, ModuleCat.hom_comp, ModuleCat.hom_id,
    LinearMap.comp_apply, LinearMap.id_apply, adjoinCircleInclOneNat, adjoinCircleProjOneNat]
  rw [adjoinCircleProjOneApp_comp_resolutionCubeι, adjoinCircleInclOneApp_comp_resolutionCubeι,
    ← reindex_symm, LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun (projOneLinear_comp_inclOneLinear R)
    (D.resolutionCubeι hD R (j - 1) S x)

@[simp]
theorem adjoinCircleInclEpsNat_comp_projOneNat :
    adjoinCircleInclEpsNat D hD R j ≫ adjoinCircleProjOneNat D hD R j = 0 := by
  ext S x
  apply D.resolutionCubeι_injective hD R (j - 1) S
  simp only [NatTrans.comp_app, NatTrans.app_zero, ModuleCat.hom_comp, ModuleCat.hom_zero,
    LinearMap.comp_apply, LinearMap.zero_apply, map_zero,
    adjoinCircleInclEpsNat, adjoinCircleProjOneNat]
  rw [adjoinCircleProjOneApp_comp_resolutionCubeι, adjoinCircleInclEpsApp_comp_resolutionCubeι,
    ← reindex_symm, LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun (projOneLinear_comp_inclEpsLinear R)
    (D.resolutionCubeι hD R (j + 1) S x)

@[simp]
theorem adjoinCircleInclOneNat_comp_projEpsNat :
    adjoinCircleInclOneNat D hD R j ≫ adjoinCircleProjEpsNat D hD R j = 0 := by
  ext S x
  apply D.resolutionCubeι_injective hD R (j + 1) S
  simp only [NatTrans.comp_app, NatTrans.app_zero, ModuleCat.hom_comp, ModuleCat.hom_zero,
    LinearMap.comp_apply, LinearMap.zero_apply, map_zero,
    adjoinCircleInclOneNat, adjoinCircleProjEpsNat]
  rw [adjoinCircleProjEpsApp_comp_resolutionCubeι, adjoinCircleInclOneApp_comp_resolutionCubeι,
    ← reindex_symm, LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun (projEpsLinear_comp_inclOneLinear R)
    (D.resolutionCubeι hD R (j - 1) S x)

theorem adjoinCircle_total_nat :
    adjoinCircleProjEpsNat D hD R j ≫ adjoinCircleInclEpsNat D hD R j +
      adjoinCircleProjOneNat D hD R j ≫ adjoinCircleInclOneNat D hD R j = 𝟙 _ := by
  ext S x
  apply D.adjoinCircle.resolutionCubeι_injective ((isPlanar_adjoinCircle D).mpr hD) R j S
  apply (reindex R (fun _ ↦ R[ε]) (adjoinCircleResolvedCircleEquiv D (cubeState S))).injective
  simp only [NatTrans.app_add, NatTrans.comp_app, NatTrans.id_app, ModuleCat.hom_add,
    ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.id_apply, map_add, adjoinCircleInclEpsNat, adjoinCircleProjEpsNat,
    adjoinCircleInclOneNat, adjoinCircleProjOneNat]
  rw [adjoinCircleInclEpsApp_comp_resolutionCubeι, adjoinCircleProjEpsApp_comp_resolutionCubeι,
    adjoinCircleInclOneApp_comp_resolutionCubeι, adjoinCircleProjOneApp_comp_resolutionCubeι,
    ← reindex_symm, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun
    (inclEpsLinear_comp_projEpsLinear_add_inclOneLinear_comp_projOneLinear (R := R)
      (ι := D.ResolvedCircle (cubeState S)))
    (reindex R (fun _ ↦ R[ε]) (adjoinCircleResolvedCircleEquiv D (cubeState S))
      (D.adjoinCircle.resolutionCubeι ((isPlanar_adjoinCircle D).mpr hD) R j S x))

private theorem cubeComplexMap_zero {F G : Finset (Fin n) ⥤ ModuleCat.{u} R} :
    NatTrans.cubeComplexMap (0 : F ⟶ G) = 0 :=
  add_right_cancel (b := NatTrans.cubeComplexMap (0 : F ⟶ G)) (by
    rw [zero_add, ← NatTrans.cubeComplexMap_add, zero_add])

/-- Direct-sum splitting of `(D.adjoinCircle.resolutionCube ... R j).cubeComplex`. -/
def adjoinCircleCubeComplexIso :
    (D.adjoinCircle.resolutionCube ((isPlanar_adjoinCircle D).mpr hD) R j).cubeComplex ≅
      (D.resolutionCube hD R (j + 1)).cubeComplex ⊞
        (D.resolutionCube hD R (j - 1)).cubeComplex where
  hom := biprod.lift
    (NatTrans.cubeComplexMap (adjoinCircleProjEpsNat D hD R j))
    (NatTrans.cubeComplexMap (adjoinCircleProjOneNat D hD R j))
  inv := biprod.desc
    (NatTrans.cubeComplexMap (adjoinCircleInclEpsNat D hD R j))
    (NatTrans.cubeComplexMap (adjoinCircleInclOneNat D hD R j))
  hom_inv_id := by
    rw [biprod.lift_desc, ← NatTrans.cubeComplexMap_comp, ← NatTrans.cubeComplexMap_comp,
      ← NatTrans.cubeComplexMap_add, adjoinCircle_total_nat, NatTrans.cubeComplexMap_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext
    · simp [← NatTrans.cubeComplexMap_comp, NatTrans.cubeComplexMap_id]
    · simp [← NatTrans.cubeComplexMap_comp, cubeComplexMap_zero]
    · simp [← NatTrans.cubeComplexMap_comp, cubeComplexMap_zero]
    · simp [← NatTrans.cubeComplexMap_comp, NatTrans.cubeComplexMap_id]

@[simp]
theorem adjoinCircleCubeComplexIso_hom_fst :
    (adjoinCircleCubeComplexIso D hD R j).hom ≫ biprod.fst =
      NatTrans.cubeComplexMap (adjoinCircleProjEpsNat D hD R j) := by
  simp [adjoinCircleCubeComplexIso]

@[simp]
theorem adjoinCircleCubeComplexIso_hom_snd :
    (adjoinCircleCubeComplexIso D hD R j).hom ≫ biprod.snd =
      NatTrans.cubeComplexMap (adjoinCircleProjOneNat D hD R j) := by
  simp [adjoinCircleCubeComplexIso]

@[simp]
theorem biprod_inl_adjoinCircleCubeComplexIso_inv :
    biprod.inl ≫ (adjoinCircleCubeComplexIso D hD R j).inv =
      NatTrans.cubeComplexMap (adjoinCircleInclEpsNat D hD R j) := by
  simp [adjoinCircleCubeComplexIso]

@[simp]
theorem biprod_inr_adjoinCircleCubeComplexIso_inv :
    biprod.inr ≫ (adjoinCircleCubeComplexIso D hD R j).inv =
      NatTrans.cubeComplexMap (adjoinCircleInclOneNat D hD R j) := by
  simp [adjoinCircleCubeComplexIso]

/-- **Direct-sum splitting of `⟦D.adjoinCircle⟧ʲ`**: the unnormalized Khovanov bracket of
`D.adjoinCircle` in quantum degree `j` splits as `⟦D⟧ʲ⁺¹ ⊞ ⟦D⟧ʲ⁻¹`, with the `X`-summand
first and the `1`-summand second. -/
def adjoinCircleKhovanovBracketIso :
    D.adjoinCircle.khovanovBracket ((isPlanar_adjoinCircle D).mpr hD) R j ≅
      D.khovanovBracket hD R (j + 1) ⊞ D.khovanovBracket hD R (j - 1) :=
  eqToIso (D.adjoinCircle.khovanovBracket_apply ((isPlanar_adjoinCircle D).mpr hD) R j) ≪≫
    adjoinCircleCubeComplexIso D hD R j ≪≫
    biprod.mapIso (eqToIso (D.khovanovBracket_apply hD R (j + 1))).symm
      (eqToIso (D.khovanovBracket_apply hD R (j - 1))).symm

/-- Swapped direct-sum splitting of `(D.adjoinCircle.resolutionCube ... R j).cubeComplex` with
the `1`-summand first and the `X`-summand second (convenient for split-epi contraction). -/
def adjoinCircleCubeComplexIsoSwap :
    (D.adjoinCircle.resolutionCube ((isPlanar_adjoinCircle D).mpr hD) R j).cubeComplex ≅
      (D.resolutionCube hD R (j - 1)).cubeComplex ⊞
        (D.resolutionCube hD R (j + 1)).cubeComplex where
  hom := biprod.lift
    (NatTrans.cubeComplexMap (adjoinCircleProjOneNat D hD R j))
    (NatTrans.cubeComplexMap (adjoinCircleProjEpsNat D hD R j))
  inv := biprod.desc
    (NatTrans.cubeComplexMap (adjoinCircleInclOneNat D hD R j))
    (NatTrans.cubeComplexMap (adjoinCircleInclEpsNat D hD R j))
  hom_inv_id := by
    rw [biprod.lift_desc, ← NatTrans.cubeComplexMap_comp, ← NatTrans.cubeComplexMap_comp,
      ← NatTrans.cubeComplexMap_add, add_comm, adjoinCircle_total_nat, NatTrans.cubeComplexMap_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext
    · simp [← NatTrans.cubeComplexMap_comp, NatTrans.cubeComplexMap_id]
    · simp [← NatTrans.cubeComplexMap_comp, cubeComplexMap_zero]
    · simp [← NatTrans.cubeComplexMap_comp, cubeComplexMap_zero]
    · simp [← NatTrans.cubeComplexMap_comp, NatTrans.cubeComplexMap_id]

@[simp]
theorem biprod_inl_adjoinCircleCubeComplexIsoSwap_inv :
    biprod.inl ≫ (adjoinCircleCubeComplexIsoSwap D hD R j).inv =
      NatTrans.cubeComplexMap (adjoinCircleInclOneNat D hD R j) := by
  simp [adjoinCircleCubeComplexIsoSwap]

end AdjoinCircleSplit

end PaperLib.KhovanovReidemeister
