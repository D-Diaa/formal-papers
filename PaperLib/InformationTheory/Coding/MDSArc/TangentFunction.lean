module

public import PaperLib.InformationTheory.Coding.MDSArc.BasisSet
public import Mathlib.LinearAlgebra.Dual.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tangent Hyperplanes, Tangent Functional Systems, and Exact Pencil Enumeration

This module develops the geometric and linear-algebraic foundations of tangent hyperplanes and
tangent functional systems for MDS basis sets `S ⊆ V` over finite fields `F`:

1. **Hyperplane dual functionals**:
   Scalar uniqueness up to `Fˣ` (`PaperLib.InformationTheory.ker_eq_ker_iff_exists_unit_smul`),
   pairwise linear independence of functionals with distinct kernels
   (`PaperLib.InformationTheory.linearIndependent_pair_of_ker_ne`), and codimension-`1` kernel
   characterization (`PaperLib.InformationTheory.exists_dual_ker_eq_iff_finrank_add_one`).
2. **Tangent hyperplanes and functional systems**:
   `PaperLib.InformationTheory.IsTangentHyperplane`,
   `PaperLib.InformationTheory.tangentHyperplanes`,
   `PaperLib.InformationTheory.IsTangentFunctionalSystem`, existence, canonical choice, unit-scalar
   uniqueness of `PaperLib.InformationTheory.tangentFunOf`, non-vanishing on `S \ Y`, vanishing
   on `Y`, and linear-equivalence invariance.
3. **Explicit `(q + 1)`-hyperplane pencil and exact tangent count**:
   Parametrizing all hyperplanes containing a `(k - 2)`-subset `Y ⊆ S` by `Option F` via
   `PaperLib.InformationTheory.pencilFunctional` and `PaperLib.InformationTheory.secantParam`
   establishes the exact count `#(tangentHyperplanes F S Y) = q + k - 1 - #S`
   (`PaperLib.InformationTheory.card_tangentHyperplanes_fin`,
   `PaperLib.InformationTheory.card_tangentHyperplanes`).

## Main definitions

* `PaperLib.InformationTheory.IsTangentHyperplane`,
  `PaperLib.InformationTheory.tangentHyperplanes`: tangent hyperplanes to `S` at `Y`.
* `PaperLib.InformationTheory.IsTangentFunctionalSystem`,
  `PaperLib.InformationTheory.canonicalTangentSystem`,
  `PaperLib.InformationTheory.tangentFunOf`, `PaperLib.InformationTheory.tangentFun`: tangent
  functional systems and their product tangent functions.
* `PaperLib.InformationTheory.pencilFunctional`, `PaperLib.InformationTheory.secantParam`:
  `(q + 1)`-hyperplane pencil functionals and secant parameters.

## Main results

* `PaperLib.InformationTheory.ker_eq_ker_iff_exists_unit_smul`,
  `PaperLib.InformationTheory.linearIndependent_pair_of_ker_ne`,
  `PaperLib.InformationTheory.exists_dual_ker_eq_iff_finrank_add_one`.
* `PaperLib.InformationTheory.exists_isTangentFunctionalSystem`,
  `PaperLib.InformationTheory.tangentFunOf_eq_unit_mul`,
  `PaperLib.InformationTheory.tangentFunOf_ne_zero_of_mem_sdiff`,
  `PaperLib.InformationTheory.tangentFunOf_eq_zero_of_mem`.
* `PaperLib.InformationTheory.card_tangentHyperplanes_fin`,
  `PaperLib.InformationTheory.card_tangentHyperplanes`.

## References

* S. Ball, *On sets of vectors of a finite vector space in which every subset of basis size is a
  basis*, Journal of the European Mathematical Society **14** (2012), no. 3, 733–748,
  `doi:10.4171/jems/316`.
* J. W. P. Hirschfeld, *Projective Geometries over Finite Fields*, 2nd ed., Oxford University
  Press, 1998, `doi:10.1093/oso/9780198502951.001.0001`, ISBN 978-0-19-850295-1.
-/

public section

noncomputable section

open Finset Function Polynomial

namespace PaperLib.InformationTheory

/-! ### 1. Hyperplane dual functionals and scalar uniqueness -/

section DualHelpers

/-- Two nonzero linear functionals on an `F`-vector space `V` have the same kernel if and only if
one is a unit scalar multiple of the other. -/
theorem ker_eq_ker_iff_exists_unit_smul {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {α₁ α₂ : Module.Dual F V} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    LinearMap.ker α₁ = LinearMap.ker α₂ ↔ ∃ u : Fˣ, α₁ = (u : F) • α₂ := by
  constructor
  · intro hker
    obtain ⟨v₀, hv₀⟩ : ∃ v : V, α₂ v ≠ 0 := by
      by_contra! hall
      exact h₂ (LinearMap.ext hall)
    have hv₀_1 : α₁ v₀ ≠ 0 := by
      intro h0
      have hmem : v₀ ∈ LinearMap.ker α₁ := h0
      rw [hker] at hmem
      exact hv₀ hmem
    let u : Fˣ := Units.mk0 (α₁ v₀ / α₂ v₀) (div_ne_zero hv₀_1 hv₀)
    refine ⟨u, LinearMap.ext fun x ↦ ?_⟩
    have hx_ker : x - (α₂ x / α₂ v₀) • v₀ ∈ LinearMap.ker α₂ := by
      simp [LinearMap.mem_ker, div_mul_cancel₀ _ hv₀]
    rw [← hker, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hx_ker
    simp only [LinearMap.smul_apply, smul_eq_mul, u, Units.val_mk0]
    rw [hx_ker]
    ring
  · rintro ⟨u, rfl⟩
    ext x
    simp [LinearMap.mem_ker, u.ne_zero]

/-- Two nonzero linear functionals with distinct kernels are linearly independent. -/
theorem linearIndependent_pair_of_ker_ne {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {α₁ α₂ : Module.Dual F V} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0)
    (hker : LinearMap.ker α₁ ≠ LinearMap.ker α₂) :
    LinearIndependent F ![α₁, α₂] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  by_cases hg0 : g 0 = 0
  · rw [hg0, zero_smul, zero_add] at hg
    have hg1 : g 1 = 0 :=
      (smul_eq_zero.mp hg).resolve_right h₂
    fin_cases i <;> assumption
  · exfalso
    have hg1 : g 1 ≠ 0 := by
      intro h0
      rw [h0, zero_smul, add_zero] at hg
      exact h₁ ((smul_eq_zero.mp hg).resolve_left hg0)
    let u : Fˣ := Units.mk0 (-g 1 / g 0) (div_ne_zero (neg_ne_zero.mpr hg1) hg0)
    apply hker ((ker_eq_ker_iff_exists_unit_smul h₁ h₂).mpr ⟨u, ?_⟩)
    ext x
    have hx := LinearMap.congr_fun hg x
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at hx
    simp only [LinearMap.smul_apply, smul_eq_mul, u, Units.val_mk0]
    field_simp [hg0]
    linear_combination hx

/-- Every codimension-`1` subspace `H` of a finite-dimensional `F`-vector space `V` is the kernel of
some nonzero linear functional `α : Module.Dual F V`, and conversely every nonzero linear functional
has codimension-`1` kernel. -/
theorem exists_dual_ker_eq_iff_finrank_add_one {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (H : Submodule F V) :
    (Module.finrank F H + 1 = Module.finrank F V) ↔
      ∃ α : Module.Dual F V, α ≠ 0 ∧ LinearMap.ker α = H := by
  constructor
  · intro hdim
    have hq_dim : Module.finrank F (V ⧸ H) = 1 := by
      have hsum := H.finrank_quotient_add_finrank
      omega
    let bQ : Module.Basis (Fin 1) F (V ⧸ H) :=
      (Module.finBasis F (V ⧸ H)).reindex (finCongr hq_dim)
    let α : Module.Dual F V := (bQ.coord 0).comp H.mkQ
    refine ⟨α, ?_, ?_⟩
    · intro h0
      obtain ⟨v, hv⟩ : ∃ v : V, H.mkQ v = bQ 0 := Submodule.mkQ_surjective H (bQ 0)
      have := LinearMap.congr_fun h0 v
      simp [α, hv] at this
    · ext x
      simp only [LinearMap.mem_ker, α, LinearMap.comp_apply]
      constructor
      · intro hx0
        have hq0 : H.mkQ x = 0 := bQ.repr.injective
          (Finsupp.ext fun i ↦ by fin_cases i; simpa using hx0)
        exact (Submodule.Quotient.mk_eq_zero H).mp hq0
      · intro hxH
        have hq0 : H.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero H).mpr hxH
        simp [hq0]
  · rintro ⟨α, hα, rfl⟩
    obtain ⟨v₀, hv₀⟩ : ∃ v : V, α v ≠ 0 := by
      by_contra! hall
      exact hα (LinearMap.ext hall)
    have hsurj : Function.Surjective α := fun c ↦
      ⟨(c / α v₀) • v₀, by simp [div_mul_cancel₀ _ hv₀]⟩
    have hdim_range : Module.finrank F (LinearMap.range α) = 1 := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
    have h := LinearMap.finrank_range_add_finrank_ker α
    omega

end DualHelpers

/-! ### 2. Tangent hyperplanes and tangent functional systems -/

section TangentDefinitions

/-- A subspace `H : Submodule F V` is a **tangent hyperplane** to `S` at `Y` if `H` has codimension
`1`, contains `Y`, and contains no vector of `S \ Y`. -/
def IsTangentHyperplane (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (S Y : Finset V) (H : Submodule F V) : Prop :=
  Module.finrank F H + 1 = Module.finrank F V ∧
    (Y : Set V) ⊆ (H : Set V) ∧ ∀ s ∈ S, s ∈ H → s ∈ Y

/-- Explicit definition of `IsTangentHyperplane`. -/
theorem isTangentHyperplane_def (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (S Y : Finset V) (H : Submodule F V) :
    IsTangentHyperplane F S Y H ↔
      Module.finrank F H + 1 = Module.finrank F V ∧
        (Y : Set V) ⊆ (H : Set V) ∧ ∀ s ∈ S, s ∈ H → s ∈ Y := (Iff.rfl)

/-- Over a finite field `F` and finite-dimensional `V`, the finite set of all tangent hyperplanes to
`S` at `Y`. -/
def tangentHyperplanes (F : Type*) [Field F] [Fintype F] {V : Type*} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (S Y : Finset V) : Finset (Submodule F V) := by
  classical
  have : Finite V := Module.finite_of_finite F
  have : Finite (Submodule F V) :=
    Finite.of_injective (fun H : Submodule F V ↦ (H : Set V)) SetLike.coe_injective
  let _ : Fintype (Submodule F V) := Fintype.ofFinite (Submodule F V)
  exact Finset.univ.filter (IsTangentHyperplane F S Y)

/-- A submodule `H` belongs to `tangentHyperplanes F S Y` if and only if
`IsTangentHyperplane F S Y H` holds. -/
@[simp]
theorem mem_tangentHyperplanes_iff {F V : Type*} [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {S Y : Finset V} {H : Submodule F V} :
    H ∈ tangentHyperplanes F S Y ↔ IsTangentHyperplane F S Y H := by
  classical
  simp [tangentHyperplanes]

/-- A finite set `φ ⊆ Module.Dual F V` is a **tangent functional system** for `(S, Y)` if every
`α ∈ φ` is nonzero and `LinearMap.ker` maps `φ` bijectively onto the set of tangent hyperplanes to
`S` at `Y`. -/
def IsTangentFunctionalSystem (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (S Y : Finset V) (φ : Finset (Module.Dual F V)) : Prop :=
  (∀ α ∈ φ, α ≠ 0) ∧
    Set.BijOn LinearMap.ker (φ : Set (Module.Dual F V))
      {H : Submodule F V | IsTangentHyperplane F S Y H}

/-- Explicit definition of `IsTangentFunctionalSystem`. -/
theorem isTangentFunctionalSystem_def (F : Type*) [Field F] {V : Type*} [AddCommGroup V]
    [Module F V] (S Y : Finset V) (φ : Finset (Module.Dual F V)) :
    IsTangentFunctionalSystem F S Y φ ↔
      (∀ α ∈ φ, α ≠ 0) ∧
        Set.BijOn LinearMap.ker (φ : Set (Module.Dual F V))
          {H : Submodule F V | IsTangentHyperplane F S Y H} := (Iff.rfl)

/-- Pairwise linear independence of distinct functionals in any tangent functional system. -/
theorem pairwise_linearIndependent_of_isTangentFunctionalSystem {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {S Y : Finset V} {φ : Finset (Module.Dual F V)}
    (hφ : IsTangentFunctionalSystem F S Y φ) {α₁ α₂ : Module.Dual F V}
    (h₁ : α₁ ∈ φ) (h₂ : α₂ ∈ φ) (hne : α₁ ≠ α₂) :
    LinearIndependent F ![α₁, α₂] :=
  linearIndependent_pair_of_ker_ne (hφ.1 α₁ h₁) (hφ.1 α₂ h₂)
    fun hker ↦ hne (hφ.2.injOn h₁ h₂ hker)

/-- Cardinality of any tangent functional system equals `#(tangentHyperplanes F S Y)`. -/
theorem IsTangentFunctionalSystem.card_eq {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {S Y : Finset V}
    {φ : Finset (Module.Dual F V)} (hφ : IsTangentFunctionalSystem F S Y φ) :
    #φ = #(tangentHyperplanes F S Y) := by
  classical
  refine Finset.card_bij (fun α _ ↦ LinearMap.ker α) ?_ ?_ ?_
  · intro α hα
    exact mem_tangentHyperplanes_iff.mpr (hφ.2.mapsTo hα)
  · intro α₁ h₁ α₂ h₂ hker
    exact hφ.2.injOn h₁ h₂ hker
  · intro H hH
    obtain ⟨α, hα, rfl⟩ := hφ.2.surjOn (mem_tangentHyperplanes_iff.mp hH)
    exact ⟨α, hα, rfl⟩

/-- Existence of a tangent functional system over any finite field `F` and
finite-dimensional `V`. -/
theorem exists_isTangentFunctionalSystem (F : Type*) [Field F] [Finite F] {V : Type*}
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (S Y : Finset V) :
    ∃ φ : Finset (Module.Dual F V), IsTangentFunctionalSystem F S Y φ := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let pick : ↥(tangentHyperplanes F S Y) → Module.Dual F V := fun H ↦
    ((exists_dual_ker_eq_iff_finrank_add_one H.1).mp
      (mem_tangentHyperplanes_iff.mp H.2).1).choose
  have hpick_spec : ∀ H : ↥(tangentHyperplanes F S Y),
      pick H ≠ 0 ∧ LinearMap.ker (pick H) = H.1 := fun H ↦
    ((exists_dual_ker_eq_iff_finrank_add_one H.1).mp
      (mem_tangentHyperplanes_iff.mp H.2).1).choose_spec
  let φ : Finset (Module.Dual F V) := Finset.univ.image pick
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · intro α hα
    obtain ⟨H, -, rfl⟩ := Finset.mem_image.mp hα
    exact (hpick_spec H).1
  · intro α hα
    obtain ⟨H, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hα)
    rw [(hpick_spec H).2]
    exact mem_tangentHyperplanes_iff.mp H.2
  · intro α₁ h₁ α₂ h₂ hker
    obtain ⟨H₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₁)
    obtain ⟨H₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₂)
    have hH : H₁ = H₂ := Subtype.ext (by rw [← (hpick_spec H₁).2, ← (hpick_spec H₂).2, hker])
    rw [hH]
  · intro H hH
    let H' : ↥(tangentHyperplanes F S Y) := ⟨H, mem_tangentHyperplanes_iff.mpr hH⟩
    exact ⟨pick H', Finset.mem_coe.mpr (Finset.mem_image_of_mem pick (Finset.mem_univ H')),
      (hpick_spec H').2⟩

/-- Canonical choice of tangent functional system `φ_Y`. -/
def canonicalTangentSystem (F : Type*) [Field F] [Fintype F] {V : Type*} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (S Y : Finset V) : Finset (Module.Dual F V) :=
  (exists_isTangentFunctionalSystem F S Y).choose

/-- The canonical choice `canonicalTangentSystem F S Y` forms a tangent functional system for
`(S, Y)`. -/
theorem isTangentFunctionalSystem_canonical (F : Type*) [Field F] [Fintype F] {V : Type*}
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (S Y : Finset V) :
    IsTangentFunctionalSystem F S Y (canonicalTangentSystem F S Y) :=
  (exists_isTangentFunctionalSystem F S Y).choose_spec

/-- The **tangent function** `T_Y(x) = ∏_{α ∈ φ} α(x)` associated to a functional system `φ`. -/
def tangentFunOf {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (φ : Finset (Module.Dual F V)) (x : V) : F :=
  ∏ α ∈ φ, α x

/-- Evaluating `tangentFunOf φ` at `x` equals the product `∏ α ∈ φ, α x`. -/
@[simp]
theorem tangentFunOf_apply {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (φ : Finset (Module.Dual F V)) (x : V) :
    tangentFunOf φ x = ∏ α ∈ φ, α x := (rfl)

/-- Canonical **tangent function** `T_Y(x)` for `(S, Y)`. -/
def tangentFun (F : Type*) [Field F] [Fintype F] {V : Type*} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (S Y : Finset V) (x : V) : F :=
  tangentFunOf (canonicalTangentSystem F S Y) x

/-- Explicit definition of `tangentFun`. -/
theorem tangentFun_def (F : Type*) [Field F] [Fintype F] {V : Type*} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (S Y : Finset V) (x : V) :
    tangentFun F S Y x = tangentFunOf (canonicalTangentSystem F S Y) x := (rfl)

/-- Any two tangent functional systems `φ₁, φ₂` for `(S, Y)` determine the same tangent function up
to a single global unit scalar `c ∈ Fˣ`. -/
theorem tangentFunOf_eq_unit_mul {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {S Y : Finset V} {φ₁ φ₂ : Finset (Module.Dual F V)}
    (h₁ : IsTangentFunctionalSystem F S Y φ₁) (h₂ : IsTangentFunctionalSystem F S Y φ₂) :
    ∃ c : Fˣ, ∀ x : V, tangentFunOf φ₁ x = (c : F) * tangentFunOf φ₂ x := by
  classical
  have hbij : ∀ α₁ ∈ φ₁, ∃ α₂ ∈ φ₂, LinearMap.ker α₁ = LinearMap.ker α₂ := by
    intro α₁ hα₁
    obtain ⟨α₂, hα₂, hker⟩ := h₂.2.surjOn (h₁.2.mapsTo hα₁)
    exact ⟨α₂, hα₂, hker.symm⟩
  let f : ∀ α₁ ∈ φ₁, Module.Dual F V := fun α₁ hα₁ ↦ (hbij α₁ hα₁).choose
  have hf_mem : ∀ α₁ (hα₁ : α₁ ∈ φ₁), f α₁ hα₁ ∈ φ₂ :=
    fun α₁ hα₁ ↦ (hbij α₁ hα₁).choose_spec.1
  have hf_ker : ∀ α₁ (hα₁ : α₁ ∈ φ₁), LinearMap.ker α₁ = LinearMap.ker (f α₁ hα₁) :=
    fun α₁ hα₁ ↦ (hbij α₁ hα₁).choose_spec.2
  have hu : ∀ α₁ (hα₁ : α₁ ∈ φ₁), ∃ u : Fˣ, α₁ = (u : F) • f α₁ hα₁ := fun α₁ hα₁ ↦
    (ker_eq_ker_iff_exists_unit_smul (h₁.1 α₁ hα₁) (h₂.1 _ (hf_mem α₁ hα₁))).mp (hf_ker α₁ hα₁)
  let uOf : ∀ α₁ ∈ φ₁, Fˣ := fun α₁ hα₁ ↦ (hu α₁ hα₁).choose
  have huOf_spec : ∀ α₁ (hα₁ : α₁ ∈ φ₁), α₁ = (uOf α₁ hα₁ : F) • f α₁ hα₁ :=
    fun α₁ hα₁ ↦ (hu α₁ hα₁).choose_spec
  let c : Fˣ := ∏ α₁ ∈ φ₁.attach, uOf α₁.1 α₁.2
  refine ⟨c, fun x ↦ ?_⟩
  have hprod_f : (∏ α₁ ∈ φ₁.attach, f α₁.1 α₁.2 x) = ∏ α₂ ∈ φ₂, α₂ x := by
    refine Finset.prod_bij (fun a _ ↦ f a.1 a.2) (fun a _ ↦ hf_mem a.1 a.2) ?_ ?_
      (fun _ _ ↦ rfl)
    · intro a₁ _ a₂ _ heq
      apply Subtype.ext
      apply h₁.2.injOn a₁.2 a₂.2
      rw [hf_ker a₁.1 a₁.2, hf_ker a₂.1 a₂.2, heq]
    · intro α₂ hα₂
      obtain ⟨α₁, hα₁, hker⟩ := h₁.2.surjOn (h₂.2.mapsTo hα₂)
      refine ⟨⟨α₁, hα₁⟩, Finset.mem_attach _ _, ?_⟩
      apply h₂.2.injOn (hf_mem α₁ hα₁) hα₂
      rw [← hf_ker α₁ hα₁, hker]
  have hc_val : (c : F) = ∏ a ∈ φ₁.attach, (uOf a.1 a.2 : F) := by
    simp [c]
  rw [tangentFunOf_apply, tangentFunOf_apply, ← Finset.prod_attach φ₁ (fun α ↦ α x), hc_val,
    ← hprod_f, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hspec := LinearMap.congr_fun (huOf_spec a.1 a.2) x
  simpa [LinearMap.smul_apply, smul_eq_mul] using hspec

/-- Transport of `IsTangentFunctionalSystem` across an `F`-linear equivalence `e : V ≃ₗ[F] W`. -/
theorem IsTangentFunctionalSystem.map_linearEquiv {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]
    {S Y : Finset V} {φ : Finset (Module.Dual F W)}
    (e : V ≃ₗ[F] W)
    (hφ : IsTangentFunctionalSystem F (S.map e.toEmbedding) (Y.map e.toEmbedding) φ) :
    let emb : Module.Dual F W ↪ Module.Dual F V :=
      ⟨fun β ↦ β.comp (e : V →ₗ[F] W), fun β₁ β₂ h ↦
        LinearMap.ext fun w ↦ by
          simpa using LinearMap.congr_fun h (e.symm w)⟩
    IsTangentFunctionalSystem F S Y (φ.map emb) := by
  dsimp only
  set emb : Module.Dual F W ↪ Module.Dual F V :=
    ⟨fun β ↦ β.comp (e : V →ₗ[F] W), fun β₁ β₂ h ↦
      LinearMap.ext fun w ↦ by simpa using LinearMap.congr_fun h (e.symm w)⟩
  have hemb_apply : ∀ (β : Module.Dual F W) (v : V), emb β v = β (e v) := fun _ _ ↦ rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α hα h0
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_map.mp hα
    refine hφ.1 β hβ (LinearMap.ext fun w ↦ ?_)
    have hw := LinearMap.congr_fun h0 (e.symm w)
    simpa [hemb_apply] using hw
  · intro α hα
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hα)
    obtain ⟨hdimW, hYW, hdisjW⟩ := hφ.2.mapsTo hβ
    have heqv_ker : LinearMap.ker (emb β) ≃ₗ[F] LinearMap.ker β :=
      { toFun := fun x ↦ ⟨e x.1, x.2⟩
        invFun := fun y ↦ ⟨e.symm y.1, by
          simp only [LinearMap.mem_ker, hemb_apply, e.apply_symm_apply]
          exact y.2⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
        map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add e x₁.1 x₂.1)
        map_smul' := fun c x ↦ Subtype.ext (map_smul e c x.1) }
    refine ⟨?_, ?_, ?_⟩
    · rw [LinearEquiv.finrank_eq heqv_ker, hdimW, LinearEquiv.finrank_eq e]
    · intro y hy
      exact hYW (Finset.mem_coe.mpr (Finset.mem_map_of_mem e.toEmbedding hy))
    · intro s hsS hs_ker
      have hsW := hdisjW (e s) (Finset.mem_map_of_mem e.toEmbedding hsS) hs_ker
      obtain ⟨y, hy, heq⟩ := Finset.mem_map.mp hsW
      exact e.injective heq ▸ hy
  · intro α₁ h₁ α₂ h₂ hker
    obtain ⟨β₁, hβ₁, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp h₁)
    obtain ⟨β₂, hβ₂, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp h₂)
    congr 1
    apply hφ.2.injOn hβ₁ hβ₂
    ext w
    have hmem := SetLike.ext_iff.mp hker (e.symm w)
    simpa [LinearMap.mem_ker, hemb_apply] using hmem
  · intro H hH
    obtain ⟨hdim, hYH, hdisj⟩ := hH
    let HW : Submodule F W := Submodule.map (e : V →ₗ[F] W) H
    have heqv_H : H ≃ₗ[F] HW := e.submoduleMap H
    have hHW_tan : IsTangentHyperplane F (S.map e.toEmbedding) (Y.map e.toEmbedding) HW := by
      refine ⟨?_, ?_, ?_⟩
      · rw [← LinearEquiv.finrank_eq heqv_H, hdim, LinearEquiv.finrank_eq e]
      · intro w hw
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hw)
        exact ⟨y, hYH hy, rfl⟩
      · intro w hwS hwHW
        obtain ⟨s, hsS, rfl⟩ := Finset.mem_map.mp hwS
        obtain ⟨h, hhH, heq⟩ := hwHW
        have hsH : s ∈ H := e.injective heq ▸ hhH
        exact Finset.mem_map_of_mem e.toEmbedding (hdisj s hsS hsH)
    obtain ⟨β, hβ, hkerβ⟩ := hφ.2.surjOn hHW_tan
    refine ⟨emb β, Finset.mem_coe.mpr (Finset.mem_map_of_mem emb hβ), ?_⟩
    ext v
    simp only [LinearMap.mem_ker, hemb_apply]
    change e v ∈ LinearMap.ker β ↔ v ∈ H
    rw [hkerβ]
    exact ⟨fun ⟨h, hhH, heq⟩ ↦ e.injective heq ▸ hhH, fun hvH ↦ ⟨v, hvH, rfl⟩⟩

/-- For any `s ∈ S \ Y`, `tangentFunOf φ s ≠ 0`. -/
theorem tangentFunOf_ne_zero_of_mem_sdiff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {S Y : Finset V} {φ : Finset (Module.Dual F V)}
    (hφ : IsTangentFunctionalSystem F S Y φ) {s : V} (hsS : s ∈ S) (hsY : s ∉ Y) :
    tangentFunOf φ s ≠ 0 := by
  rw [tangentFunOf_apply, Finset.prod_ne_zero_iff]
  intro α hα h0
  have htan : IsTangentHyperplane F S Y (LinearMap.ker α) := hφ.2.mapsTo hα
  exact hsY (htan.2.2 s hsS h0)

/-- When `φ` is nonempty (`1 ≤ t`) and `y ∈ Y`, `tangentFunOf φ y = 0`. -/
theorem tangentFunOf_eq_zero_of_mem {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {S Y : Finset V} {φ : Finset (Module.Dual F V)}
    (hφ : IsTangentFunctionalSystem F S Y φ) (hφ_ne : φ.Nonempty) {y : V} (hy : y ∈ Y) :
    tangentFunOf φ y = 0 := by
  obtain ⟨α₀, hα₀⟩ := hφ_ne
  rw [tangentFunOf_apply]
  apply Finset.prod_eq_zero hα₀
  exact (hφ.2.mapsTo hα₀).2.1 hy

end TangentDefinitions

/-! ### 3. Explicit `(q + 1)`-hyperplane pencil, exact tangent count, and Segre's Lemma -/

section PencilAndSegre

/-- Pencil functional `α_p : (Fin k → F) →ₗ[F] F` (`p : Option F`) around `Y_list` with respect to
complement vectors `(u, v)`. -/
def pencilFunctional {k : ℕ} {F : Type*} [Field F]
    (u v : Fin k → F) (Y_list : List (Fin k → F)) : Option F → Module.Dual F (Fin k → F)
  | none => vecListDetConsLinear (u :: Y_list)
  | some c => vecListDetConsLinear (v :: Y_list) - c • vecListDetConsLinear (u :: Y_list)

/-- At `none`, `pencilFunctional u v Y_list` evaluates to `vecListDetConsLinear (u :: Y_list)`. -/
@[simp]
theorem pencilFunctional_none {k : ℕ} {F : Type*} [Field F]
    (u v : Fin k → F) (Y_list : List (Fin k → F)) :
    pencilFunctional u v Y_list none = vecListDetConsLinear (u :: Y_list) := (rfl)

/-- At `some c`, `pencilFunctional u v Y_list` evaluates to
`vecListDetConsLinear (v :: Y_list) - c • vecListDetConsLinear (u :: Y_list)`. -/
@[simp]
theorem pencilFunctional_some {k : ℕ} {F : Type*} [Field F]
    (u v : Fin k → F) (Y_list : List (Fin k → F)) (c : F) :
    pencilFunctional u v Y_list (some c) =
      vecListDetConsLinear (v :: Y_list) - c • vecListDetConsLinear (u :: Y_list) := (rfl)

/-- Whenever `u :: v :: Y_list` has nonzero determinant, every functional in the pencil
`pencilFunctional u v Y_list` is nonzero. -/
theorem pencilFunctional_ne_zero {k : ℕ} {F : Type*} [Field F]
    {u v : Fin k → F} {Y_list : List (Fin k → F)}
    (hbasis : vecListDet (u :: v :: Y_list) ≠ 0) (p : Option F) :
    pencilFunctional u v Y_list p ≠ 0 := by
  intro h0
  cases p with
  | none =>
    have := LinearMap.congr_fun h0 v
    simp only [pencilFunctional, vecListDetConsLinear_apply, LinearMap.zero_apply] at this
    have hswap := vecListDet_swap_adjacent [] Y_list u v
    simp only [List.nil_append] at hswap
    rw [this] at hswap
    exact hbasis (neg_eq_zero.mp hswap.symm)
  | some c =>
    have := LinearMap.congr_fun h0 u
    simp only [pencilFunctional, LinearMap.sub_apply, LinearMap.smul_apply,
      vecListDetConsLinear_apply, smul_eq_mul, LinearMap.zero_apply] at this
    have huu : vecListDet (u :: u :: Y_list) = 0 :=
      vecListDet_eq_zero_of_not_nodup (by simp)
    rw [huu, mul_zero, sub_zero] at this
    exact hbasis this

/-- Every vector in `Y_list` lies in the kernel of `pencilFunctional u v Y_list p`. -/
theorem y_subset_ker_pencilFunctional {k : ℕ} {F : Type*} [Field F]
    (u v : Fin k → F) (Y_list : List (Fin k → F)) (p : Option F) :
    ∀ y ∈ Y_list, y ∈ LinearMap.ker (pencilFunctional u v Y_list p) := by
  intro y hy
  have hyu : vecListDet (y :: u :: Y_list) = 0 :=
    vecListDet_eq_zero_of_not_nodup fun h ↦
      (List.nodup_cons.mp h).1 (List.mem_cons_of_mem u hy)
  have hyv : vecListDet (y :: v :: Y_list) = 0 :=
    vecListDet_eq_zero_of_not_nodup fun h ↦
      (List.nodup_cons.mp h).1 (List.mem_cons_of_mem v hy)
  cases p <;> simp [pencilFunctional, LinearMap.mem_ker, hyu, hyv]

/-- Distinct parameters in `Option F` yield distinct hyperplane kernels under
`pencilFunctional u v Y_list` whenever `vecListDet (u :: v :: Y_list) ≠ 0`. -/
theorem pencilFunctional_ker_inj {k : ℕ} {F : Type*} [Field F]
    {u v : Fin k → F} {Y_list : List (Fin k → F)}
    (hbasis : vecListDet (u :: v :: Y_list) ≠ 0) :
    Function.Injective (fun p : Option F ↦ LinearMap.ker (pencilFunctional u v Y_list p)) := by
  intro p₁ p₂ hker
  dsimp only at hker
  have hswap : vecListDet (v :: u :: Y_list) = -vecListDet (u :: v :: Y_list) := by
    simpa using vecListDet_swap_adjacent [] Y_list u v
  have huu : vecListDet (u :: u :: Y_list) = 0 := vecListDet_eq_zero_of_not_nodup (by simp)
  have hvv : vecListDet (v :: v :: Y_list) = 0 := vecListDet_eq_zero_of_not_nodup (by simp)
  cases p₁ with
  | none =>
    cases p₂ with
    | none => rfl
    | some c =>
      have hu_mem : u ∈ LinearMap.ker (pencilFunctional u v Y_list none) := by
        simp [pencilFunctional, LinearMap.mem_ker, huu]
      rw [hker] at hu_mem
      simp only [pencilFunctional, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        vecListDetConsLinear_apply, smul_eq_mul, huu, mul_zero, sub_zero] at hu_mem
      exact absurd hu_mem hbasis
  | some c₁ =>
    cases p₂ with
    | none =>
      have hu_mem : u ∈ LinearMap.ker (pencilFunctional u v Y_list none) := by
        simp [pencilFunctional, LinearMap.mem_ker, huu]
      rw [← hker] at hu_mem
      simp only [pencilFunctional, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        vecListDetConsLinear_apply, smul_eq_mul, huu, mul_zero, sub_zero] at hu_mem
      exact absurd hu_mem hbasis
    | some c₂ =>
      congr 1
      obtain ⟨wit, hwit⟩ := (ker_eq_ker_iff_exists_unit_smul
        (pencilFunctional_ne_zero hbasis (some c₁))
        (pencilFunctional_ne_zero hbasis (some c₂))).mp hker
      have eval_u := LinearMap.congr_fun hwit u
      have eval_v := LinearMap.congr_fun hwit v
      simp only [pencilFunctional, LinearMap.sub_apply, LinearMap.smul_apply,
        vecListDetConsLinear_apply, smul_eq_mul, huu, hvv, mul_zero, sub_zero,
        zero_sub] at eval_u eval_v
      have hw1 : (wit : F) = 1 := mul_right_cancel₀ hbasis (by linear_combination -eval_u)
      rw [hw1, one_mul, hswap] at eval_v
      exact mul_right_cancel₀ hbasis (by linear_combination eval_v)

/-- Every hyperplane containing `Y_list` equals the kernel of `pencilFunctional u v Y_list p` for
some `p : Option F` whenever `(u :: v :: Y_list)` forms a basis of `Fin k → F`. -/
theorem exists_pencil_of_hyperplane_containing {k : ℕ} {F : Type*} [Field F]
    {u v : Fin k → F} {Y_list : List (Fin k → F)}
    (hlen : (u :: v :: Y_list).length = k)
    (hbasis : vecListDet (u :: v :: Y_list) ≠ 0)
    {H : Submodule F (Fin k → F)} (hdim : Module.finrank F H + 1 = k)
    (hYH : ∀ y ∈ Y_list, y ∈ H) :
    ∃ p : Option F, LinearMap.ker (pencilFunctional u v Y_list p) = H := by
  obtain ⟨α, hα_ne, rfl⟩ :=
    (exists_dual_ker_eq_iff_finrank_add_one H).mp (by rwa [Module.finrank_fin_fun])
  let b : Fin k → (Fin k → F) := fun r ↦ (u :: v :: Y_list)[r.1]'(by rw [hlen]; exact r.2)
  have hli : LinearIndependent F b := by
    have hb_eq : b = fun i : Fin k ↦ (u :: v :: Y_list).get (i.cast hlen.symm) := rfl
    rw [hb_eq]
    exact (vecListDet_ne_zero_iff_linearIndependent hlen).mp hbasis
  have hspan_top : Submodule.span F (Set.range b) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun]
  have hswap : vecListDet (v :: u :: Y_list) = -vecListDet (u :: v :: Y_list) := by
    simpa using vecListDet_swap_adjacent [] Y_list u v
  have huu : vecListDet (u :: u :: Y_list) = 0 := vecListDet_eq_zero_of_not_nodup (by simp)
  have hvv : vecListDet (v :: v :: Y_list) = 0 := vecListDet_eq_zero_of_not_nodup (by simp)
  set Δ := vecListDet (u :: v :: Y_list)
  by_cases hαu : α u = 0
  · refine ⟨none, ?_⟩
    have hαv : α v ≠ 0 := by
      intro hαv0
      apply hα_ne (LinearMap.ext fun x ↦ ?_)
      have hx_mem : x ∈ Submodule.span F (Set.range b) := hspan_top.symm ▸ Submodule.mem_top
      refine Submodule.span_induction (p := fun w _ ↦ α w = 0) ?_ (by simp)
        (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2]) (fun a _ _ h1 ↦ by simp [h1]) hx_mem
      rintro _ ⟨r, rfl⟩
      rcases r with ⟨_ | _ | m, hm⟩
      · exact hαu
      · exact hαv0
      · exact hYH (Y_list[m]'(by simp at hlen; omega)) (List.getElem_mem _)
    let wit : Fˣ := Units.mk0 (-α v / Δ) (div_ne_zero (neg_ne_zero.mpr hαv) hbasis)
    apply (ker_eq_ker_iff_exists_unit_smul (pencilFunctional_ne_zero hbasis none) hα_ne).mpr
    refine ⟨wit⁻¹, ?_⟩
    have hon_b : ∀ r : Fin k,
        pencilFunctional u v Y_list none (b r) = ((wit⁻¹ : F) • α) (b r) := by
      intro r
      rcases r with ⟨_ | _ | m, hm⟩
      · simp [b, pencilFunctional, huu, hαu]
      · simp only [b, List.getElem_cons_succ, List.getElem_cons_zero, pencilFunctional,
          vecListDetConsLinear_apply, hswap, LinearMap.smul_apply, smul_eq_mul,
          wit]
        change -Δ = (-α v / Δ)⁻¹ * α v
        field_simp [hαv, hbasis]
      · have hy := y_subset_ker_pencilFunctional u v Y_list none
          (Y_list[m]'(by simp at hlen; omega)) (List.getElem_mem _)
        have hyα : α (Y_list[m]'(by simp at hlen; omega)) = 0 := hYH _ (List.getElem_mem _)
        simpa [b, LinearMap.mem_ker, hyα] using hy
    exact (Module.Basis.mk hli hspan_top.ge).ext fun r ↦ by
      simpa [Module.Basis.mk_apply] using hon_b r
  · let c : F := α v / α u
    refine ⟨some c, ?_⟩
    let wit : Fˣ := Units.mk0 (Δ / α u) (div_ne_zero hbasis hαu)
    apply (ker_eq_ker_iff_exists_unit_smul (pencilFunctional_ne_zero hbasis (some c)) hα_ne).mpr
    refine ⟨wit, ?_⟩
    have hon_b : ∀ r : Fin k,
        pencilFunctional u v Y_list (some c) (b r) = ((wit : F) • α) (b r) := by
      intro r
      rcases r with ⟨_ | _ | m, hm⟩
      · simp only [b, List.getElem_cons_zero, pencilFunctional, LinearMap.sub_apply,
          LinearMap.smul_apply, vecListDetConsLinear_apply, smul_eq_mul, huu, mul_zero, sub_zero,
          wit, Units.val_mk0]
        exact (div_mul_cancel₀ Δ hαu).symm
      · simp only [b, List.getElem_cons_succ, List.getElem_cons_zero, pencilFunctional,
          LinearMap.sub_apply, LinearMap.smul_apply, vecListDetConsLinear_apply, smul_eq_mul, hvv,
          hswap, zero_sub, wit, Units.val_mk0, c]
        field_simp [hαu]
      · have hy := y_subset_ker_pencilFunctional u v Y_list (some c)
          (Y_list[m]'(by simp at hlen; omega)) (List.getElem_mem _)
        have hyα : α (Y_list[m]'(by simp at hlen; omega)) = 0 := hYH _ (List.getElem_mem _)
        simpa [b, LinearMap.mem_ker, hyα] using hy
    exact (Module.Basis.mk hli hspan_top.ge).ext fun r ↦ by
      simpa [Module.Basis.mk_apply] using hon_b r

/-- Exact parameter `p_s : Option F` of the unique hyperplane through `Y_list` containing `s`. -/
def secantParam {k : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (u v : Fin k → F) (Y_list : List (Fin k → F)) (s : Fin k → F) : Option F :=
  if s = u then none else some (vecListDet (s :: v :: Y_list) / vecListDet (s :: u :: Y_list))

/-- Explicit unfolding formula for the pencil parameter `secantParam u v Y_list s` of the unique
hyperplane through `Y_list` and `s`. -/
theorem secantParam_def {k : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (u v : Fin k → F) (Y_list : List (Fin k → F)) (s : Fin k → F) :
    secantParam u v Y_list s =
      if s = u then none
      else some (vecListDet (s :: v :: Y_list) / vecListDet (s :: u :: Y_list)) := (rfl)

/-- For an MDS basis set `S ⊆ Fin k → F` with `Y_list` enumerating `Y ⊆ S` (`Y_list.length + 2 = k`)
and distinct points `a, b ∈ S \ Y`, the list `a :: b :: Y_list` has nonzero determinant
`vecListDet (a :: b :: Y_list) ≠ 0`. -/
theorem det_pair_cons_ne_zero {k : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {S Y : Finset (Fin k → F)} {Y_list : List (Fin k → F)}
    (hS : IsMDSBasisSet F S) (hY_sub : Y ⊆ S) (hY_nd : Y_list.Nodup)
    (hY_fin : Y_list.toFinset = Y) (hlen : Y_list.length + 2 = k)
    {a b : Fin k → F} (ha : a ∈ S \ Y) (hb : b ∈ S \ Y) (hab : a ≠ b) :
    vecListDet (a :: b :: Y_list) ≠ 0 := by
  have hnd : (a :: b :: Y_list).Nodup := by
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ⟨?_, hY_nd⟩⟩
    · simp only [List.mem_cons]
      rintro (rfl | haY)
      · exact hab rfl
      · exact (Finset.mem_sdiff.mp ha).2 (hY_fin ▸ List.mem_toFinset.mpr haY)
    · intro hbY
      exact (Finset.mem_sdiff.mp hb).2 (hY_fin ▸ List.mem_toFinset.mpr hbY)
  refine (isMDSBasisSet_fin_iff_vecListDet_ne_zero S).mp hS _ hnd (by simp; omega) ?_
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw1
  · exact (Finset.mem_sdiff.mp ha).1
  · rcases List.mem_cons.mp hw1 with rfl | hw2
    · exact (Finset.mem_sdiff.mp hb).1
    · exact hY_sub (hY_fin ▸ List.mem_toFinset.mpr hw2)

/-- A point `s ∈ S \ Y` lies in the kernel of `pencilFunctional u v Y_list p` if and only if
`p = secantParam u v Y_list s`. -/
theorem mem_ker_pencilFunctional_iff_eq_secantParam {k : ℕ} {F : Type*} [Field F]
    [DecidableEq F] {S Y : Finset (Fin k → F)} {u v : Fin k → F}
    {Y_list : List (Fin k → F)} (hS : IsMDSBasisSet F S)
    (hY_sub : Y ⊆ S) (hY_nd : Y_list.Nodup) (hY_fin : Y_list.toFinset = Y)
    (hlen : Y_list.length + 2 = k)
    (huS : u ∈ S \ Y) (hvS : v ∈ S \ Y) (huv : u ≠ v)
    {s : Fin k → F} (hsS : s ∈ S \ Y) (p : Option F) :
    s ∈ LinearMap.ker (pencilFunctional u v Y_list p) ↔
      p = secantParam u v Y_list s := by
  by_cases hsu : s = u
  · subst s
    simp only [secantParam, ↓reduceIte]
    have huu : vecListDet (u :: u :: Y_list) = 0 :=
      vecListDet_eq_zero_of_not_nodup (by simp)
    cases p with
    | none =>
      simp [pencilFunctional, LinearMap.mem_ker, huu]
    | some c =>
      simp only [pencilFunctional, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        vecListDetConsLinear_apply, smul_eq_mul,
        vecListDet_eq_zero_of_not_nodup (by simp : ¬ (u :: u :: Y_list).Nodup),
        mul_zero, sub_zero, reduceCtorEq, iff_false]
      exact det_pair_cons_ne_zero hS hY_sub hY_nd hY_fin hlen huS hvS huv
  · have hsu_det : vecListDet (s :: u :: Y_list) ≠ 0 :=
      det_pair_cons_ne_zero hS hY_sub hY_nd hY_fin hlen hsS huS hsu
    simp only [secantParam, hsu, ↓reduceIte]
    cases p with
    | none =>
      simp [pencilFunctional, LinearMap.mem_ker, hsu_det]
    | some c =>
      simp only [pencilFunctional, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        vecListDetConsLinear_apply, smul_eq_mul, Option.some.injEq]
      constructor
      · intro h0
        have heq : vecListDet (s :: v :: Y_list) = c * vecListDet (s :: u :: Y_list) :=
          sub_eq_zero.mp h0
        exact (eq_div_iff hsu_det).mpr heq.symm
      · rintro rfl
        rw [div_mul_cancel₀ _ hsu_det, sub_self]

/-- For an MDS basis set `S` and `#Y + 2 = k`, the secant parameter map `secantParam u v Y_list`
is injective on `S \ Y`. -/
theorem secantParam_injOn {k : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {S Y : Finset (Fin k → F)} {u v : Fin k → F} {Y_list : List (Fin k → F)}
    (hS : IsMDSBasisSet F S) (hY_sub : Y ⊆ S) (hY_nd : Y_list.Nodup)
    (hY_fin : Y_list.toFinset = Y) (hlen : Y_list.length + 2 = k)
    (huS : u ∈ S \ Y) (hvS : v ∈ S \ Y) (huv : u ≠ v) :
    Set.InjOn (secantParam u v Y_list) ↑(S \ Y) := by
  intro s₁ hs₁ s₂ hs₂ heq
  by_contra hne
  have hs₁' : s₁ ∈ S \ Y := Finset.mem_coe.mp hs₁
  have hs₂' : s₂ ∈ S \ Y := Finset.mem_coe.mp hs₂
  have hbasis := det_pair_cons_ne_zero hS hY_sub hY_nd hY_fin hlen huS hvS huv
  let p := secantParam u v Y_list s₁
  have hm1 := (mem_ker_pencilFunctional_iff_eq_secantParam hS hY_sub hY_nd hY_fin hlen
    huS hvS huv hs₁' p).mpr rfl
  have hm2 := (mem_ker_pencilFunctional_iff_eq_secantParam hS hY_sub hY_nd hY_fin hlen
    huS hvS huv hs₂' p).mpr heq
  let H := LinearMap.ker (pencilFunctional u v Y_list p)
  have hH_dim : Module.finrank F H + 1 = k := by
    have := (exists_dual_ker_eq_iff_finrank_add_one H).mpr
      ⟨pencilFunctional u v Y_list p, pencilFunctional_ne_zero hbasis p, rfl⟩
    rwa [Module.finrank_fin_fun] at this
  let K_set : Finset (Fin k → F) := insert s₁ (insert s₂ Y)
  have hs₂Y : s₂ ∉ Y := (Finset.mem_sdiff.mp hs₂').2
  have hs₁_not : s₁ ∉ insert s₂ Y := fun hm ↦ by
    rcases Finset.mem_insert.mp hm with h12 | hY1
    · exact hne h12
    · exact (Finset.mem_sdiff.mp hs₁').2 hY1
  have hY_card : #Y = Y_list.length := by
    rw [← hY_fin, List.toFinset_card_of_nodup hY_nd]
  have hK_card : #K_set = Module.finrank F (Fin k → F) := by
    rw [Module.finrank_fin_fun, Finset.card_insert_of_notMem hs₁_not,
      Finset.card_insert_of_notMem hs₂Y]
    omega
  have hK_sub : K_set ⊆ S := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw1
    · exact (Finset.mem_sdiff.mp hs₁').1
    · rcases Finset.mem_insert.mp hw1 with rfl | hw2
      · exact (Finset.mem_sdiff.mp hs₂').1
      · exact hY_sub hw2
  have hK_span := ((isMDSBasisSet_def F S).mp hS hK_sub hK_card).2
  have hK_le_H : Submodule.span F (K_set : Set (Fin k → F)) ≤ H := by
    rw [Submodule.span_le]
    intro w hw
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hw) with rfl | hw1
    · exact hm1
    · rcases Finset.mem_insert.mp hw1 with rfl | hw2
      · exact hm2
      · exact y_subset_ker_pencilFunctional u v Y_list p w
          (List.mem_toFinset.mp (hY_fin.symm ▸ hw2))
  have htop_le := Submodule.finrank_mono hK_le_H
  rw [hK_span, finrank_top, Module.finrank_fin_fun] at htop_le
  omega

/-- **Exact tangent hyperplane count in `Fin k → F`**: for an MDS basis set `S ⊆ Fin k → F` with
`k ≤ #S` and `Y ⊆ S` of cardinality `k - 2`, there are `q + k - 1 - #S` tangent
hyperplanes to `S` at `Y`. -/
theorem card_tangentHyperplanes_fin {k : ℕ} {F : Type*} [Field F] [Fintype F]
    {S Y : Finset (Fin k → F)} (hS : IsMDSBasisSet F S) (hk_le : k ≤ #S)
    (hY_sub : Y ⊆ S) (hY_card : #Y + 2 = k) :
    #(tangentHyperplanes F S Y) = Fintype.card F + k - 1 - #S := by
  classical
  have hsdiff_ge : 2 ≤ #(S \ Y) := by rw [Finset.card_sdiff_of_subset hY_sub]; omega
  obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq hsdiff_ge
  obtain ⟨u, v, huv, hU_eq⟩ := Finset.card_eq_two.mp hU_card
  have huS : u ∈ S \ Y := hU_sub (hU_eq ▸ Finset.mem_insert_self u {v})
  have hvS : v ∈ S \ Y := hU_sub (hU_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  let Y_list : List (Fin k → F) := Y.toList
  have hY_nd : Y_list.Nodup := Finset.nodup_toList Y
  have hY_fin : Y_list.toFinset = Y := Finset.toList_toFinset Y
  have hlen_Y : Y_list.length + 2 = k := by simp [Y_list, Finset.length_toList, hY_card]
  have hlen : (u :: v :: Y_list).length = k := by simp [hlen_Y]
  have hbasis : vecListDet (u :: v :: Y_list) ≠ 0 :=
    det_pair_cons_ne_zero hS hY_sub hY_nd hY_fin hlen_Y huS hvS huv
  let secantImg : Finset (Option F) := (S \ Y).image (secantParam u v Y_list)
  have hsec_inj := secantParam_injOn hS hY_sub hY_nd hY_fin hlen_Y huS hvS huv
  have hcard_sec : #secantImg = #S - #Y := by
    rw [Finset.card_image_of_injOn hsec_inj, Finset.card_sdiff_of_subset hY_sub]
  let tanParams : Finset (Option F) := Finset.univ \ secantImg
  have hbij : #(tangentHyperplanes F S Y) = #tanParams := by
    refine (Finset.card_bij (fun p _ ↦ LinearMap.ker (pencilFunctional u v Y_list p)) ?_ ?_ ?_).symm
    · intro p hp
      rw [mem_tangentHyperplanes_iff, isTangentHyperplane_def]
      have hp_not : p ∉ secantImg := (Finset.mem_sdiff.mp hp).2
      refine ⟨(exists_dual_ker_eq_iff_finrank_add_one _).mpr
        ⟨pencilFunctional u v Y_list p, pencilFunctional_ne_zero hbasis p, rfl⟩, ?_, ?_⟩
      · intro y hy
        exact y_subset_ker_pencilFunctional u v Y_list p y (Finset.mem_toList.mpr hy)
      · intro s hsS hsH
        by_contra hsY
        have hs_sdiff : s ∈ S \ Y := Finset.mem_sdiff.mpr ⟨hsS, hsY⟩
        have hp_eq := (mem_ker_pencilFunctional_iff_eq_secantParam hS hY_sub hY_nd hY_fin hlen_Y
          huS hvS huv hs_sdiff p).mp hsH
        exact hp_not (hp_eq ▸ Finset.mem_image_of_mem _ hs_sdiff)
    · intro p₁ _ p₂ _ hker
      exact pencilFunctional_ker_inj hbasis hker
    · intro H hH
      obtain ⟨hdim, hYH, hdisj⟩ := mem_tangentHyperplanes_iff.mp hH
      rw [Module.finrank_fin_fun] at hdim
      obtain ⟨p, rfl⟩ := exists_pencil_of_hyperplane_containing hlen hbasis hdim
        (fun y hy ↦ hYH (Finset.mem_toList.mp hy))
      refine ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, ?_⟩, rfl⟩
      intro hp_sec
      obtain ⟨s, hs_sdiff, hp_eq⟩ := Finset.mem_image.mp hp_sec
      have hs_in := (mem_ker_pencilFunctional_iff_eq_secantParam hS hY_sub hY_nd hY_fin hlen_Y
        huS hvS huv hs_sdiff p).mpr hp_eq.symm
      exact (Finset.mem_sdiff.mp hs_sdiff).2 (hdisj s (Finset.mem_sdiff.mp hs_sdiff).1 hs_in)
  rw [hbij, Finset.card_sdiff_of_subset (Finset.subset_univ secantImg), Finset.card_univ,
    Fintype.card_option, hcard_sec]
  omega

/-- Coordinate-free exact tangent hyperplane count on any finite-dimensional `F`-vector
space `V`. -/
theorem card_tangentHyperplanes {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {S Y : Finset V} (hS : IsMDSBasisSet F S) (hk_le : Module.finrank F V ≤ #S)
    (hY_sub : Y ⊆ S) (hY_card : #Y + 2 = Module.finrank F V) :
    #(tangentHyperplanes F S Y) = Fintype.card F + Module.finrank F V - 1 - #S := by
  set k := Module.finrank F V
  let bV : Module.Basis (Fin k) F V := Module.finBasis F V
  let S' := S.map bV.equivFun.toEmbedding
  let Y' := Y.map bV.equivFun.toEmbedding
  have hcan' := isTangentFunctionalSystem_canonical F S' Y'
  have hsys := hcan'.map_linearEquiv bV.equivFun
  have hcard_eq : #(tangentHyperplanes F S Y) = #(tangentHyperplanes F S' Y') := by
    rw [← hsys.card_eq, Finset.card_map, hcan'.card_eq]
  rw [hcard_eq, card_tangentHyperplanes_fin (hS.map_linearEquiv bV.equivFun)
    (by simpa [S'] using hk_le) (Finset.map_subset_map.mpr hY_sub)
    (by simpa [Y'] using hY_card), Finset.card_map]


end PencilAndSegre

end PaperLib.InformationTheory
