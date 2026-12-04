/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Simple.LascarInequalityCanonical.LascarRankInequality
public import PaperLib.ModelTheory.Fraisse.RamseyTransfer

import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Fintype

/-!
# Canonical Bases and Concrete Models of Simple Forking Systems

Galois definable closure, tuple amalgamation bases, parallelism via common non-forking extensions
over amalgamation bases, hyperimaginary and real canonical bases with parallelism invariance and
stabilizer characterizations, finiteness under supersimplicity, and concrete models connecting
`FirstOrder.Language.NonForking`, `disjointIndependence`, and `autSubgroup`.

## Main definitions

* `PaperLib.ModelTheory.Simple.galoisDcl`: Galois definable closure operator on `Set M`.
* `PaperLib.ModelTheory.Simple.IsTupleAmalgamationBase`,
  `PaperLib.ModelTheory.Simple.ExistsSmallTupleAmalgamationBase`,
  `PaperLib.ModelTheory.Simple.IsTupleSimpleForkingSystem`: tuple amalgamation bases and simple
  forking systems.
* `PaperLib.ModelTheory.Simple.HasCommonNonForkingExtension`,
  `PaperLib.ModelTheory.Simple.AreParallel`: 1-step non-forking compatibility and parallelism.
* `PaperLib.ModelTheory.Simple.canonicalBase`, `PaperLib.ModelTheory.Simple.smulCanonicalBase`,
  `PaperLib.ModelTheory.Simple.IsRealCanonicalBase`: hyperimaginary and real canonical bases.
* `PaperLib.ModelTheory.Simple.autSubgroup`, `PaperLib.ModelTheory.Simple.autSubgroupMulEquiv`:
  automorphism subgroup of an `L`-structure inside `Equiv.Perm M`.

## Main results

* `PaperLib.ModelTheory.Simple.smulCanonicalBase_eq_self_iff`,
  `PaperLib.ModelTheory.Simple.fixesCanonicalBase_of_ind`: hyperimaginary stabilizer theory.
* `PaperLib.ModelTheory.Simple.IsRealCanonicalBase.finite_of_isSupersimple`,
  `PaperLib.ModelTheory.Simple.AreParallel.galoisDcl_realCanonicalBase_eq`,
  `PaperLib.ModelTheory.Simple.AreParallel.realCanonicalBase_eq`,
  `PaperLib.ModelTheory.Simple.IsRealCanonicalBase.fixesPointwise_iff_areParallel`,
  `PaperLib.ModelTheory.Simple.IsTupleAmalgamationBase.canonicalBase_eq`,
  `IsTupleSimpleForkingSystem.exists_amalgamationBase_nonForking_canonicalBase_eq`:
  finiteness, parallelism invariance, stabilizer characterization, and amalgamation-base theory.
* `PaperLib.ModelTheory.Simple.isTupleSimpleForkingSystem_disjointIndependence`,
  `PaperLib.ModelTheory.Simple.isSimpleForkingSystem_disjointIndependence`,
  `PaperLib.ModelTheory.Simple.hasSURank_disjointIndependence`,
  `PaperLib.ModelTheory.Simple.galoisDcl_perm_eq_self`,
  `PaperLib.ModelTheory.Simple.isRealCanonicalBase_disjointIndependence`,
  `PaperLib.ModelTheory.Simple.nonForking_empty_iff_disjointIndependence`,
  `PaperLib.ModelTheory.Simple.isTupleSimpleForkingSystem_disjoint_emptyAut`,
  `PaperLib.ModelTheory.Simple.isSimpleForkingSystem_disjoint_emptyAut`: concrete models and
  `SU`-rank/canonical-base witnesses.

## References

* [K. Tent and M. Ziegler, *A Course in Model Theory*][Tent_Ziegler] (2012), Cambridge University
  Press, Ch. 7–8, doi:10.1017/CBO9781139015417.
* B. Kim and A. Pillay, *Simple theories*, Ann. Pure Appl. Logic **88** (1997), 149–164.
* E. Casanovas, *Simple Theories and Hyperimaginaries*, LNL **39**, Cambridge Univ. Press, 2011.
* F. O. Wagner, *Simple Theories*, Math. Appl. **503**, Kluwer Academic Publishers, 2000.

## Tags

model theory, simple theories, canonical base, amalgamation base, empty language
-/

public section

open FirstOrder FirstOrder.Language FirstOrder.Independence Set Cardinal

namespace PaperLib.ModelTheory.Simple

/-! ### 1. Parallelism, Tuple Amalgamation Bases, and Canonical Bases -/

section CanonicalBases

universe u₁ v w

variable {M : Type w}

private theorem inv_smul_image_smul' {G : Type v} [Group G] [MulAction G M] (g : G) (S : Set M) :
    (g⁻¹ • ·) '' ((g • ·) '' S) = S := by ext x; simp [mem_image, inv_smul_smul]

private theorem smul_image_inv_smul' {G : Type v} [Group G] [MulAction G M] (g : G) (S : Set M) :
    (g • ·) '' ((g⁻¹ • ·) '' S) = S := by ext x; simp [mem_image, smul_inv_smul]

private theorem inv_smul_comp_smul' {ι : Type u₁} {G : Type v} [Group G] [MulAction G M]
    (g : G) (a : ι → M) : (g⁻¹ • ·) ∘ (g • ·) ∘ a = a := by ext i; simp [inv_smul_smul]

private theorem smul_comp_inv_smul' {ι : Type u₁} {G : Type v} [Group G] [MulAction G M]
    (g : G) (a : ι → M) : (g • ·) ∘ (g⁻¹ • ·) ∘ a = a := by ext i; simp [smul_inv_smul]

/-- Galois definable closure operator on `Set M` relative to the action of `G`. -/
@[expose] def galoisDcl (G : Type v) [SMul G M] : ClosureOperator (Set M) :=
  ClosureOperator.mk' (fun S ↦ { x : M | ∀ g : G, FixesPointwise g S → g • x = x })
    (fun _ _ hST _ hx g hg ↦ hx g (hg.mono hST)) (fun _ _ hx _ hg ↦ hg _ hx)
    (fun _ _ hx g hg ↦ hx g fun _ hy ↦ hy g hg)

/-- Explicit formula for `galoisDcl G S`. -/
theorem galoisDcl_apply (G : Type v) [SMul G M] (S : Set M) :
    galoisDcl G S = { x : M | ∀ g : G, FixesPointwise g S → g • x = x } := rfl

/-- Membership characterization for `galoisDcl`. -/
@[grind =] theorem mem_galoisDcl_iff {G : Type v} [SMul G M] {S : Set M} {x : M} :
    x ∈ galoisDcl G S ↔ ∀ g : G, FixesPointwise g S → g • x = x := Iff.rfl

/-- An element `g : G` fixes `galoisDcl G S` pointwise iff it fixes `S` pointwise. -/
@[simp, grind =] theorem fixesPointwise_galoisDcl_iff {G : Type v} [SMul G M]
    {g : G} {S : Set M} : FixesPointwise g (galoisDcl G S) ↔ FixesPointwise g S :=
  ⟨fun hg ↦ hg.mono ((galoisDcl G).le_closure S), fun hg _ hx ↦ hx g hg⟩

/-- Two sets have the same `galoisDcl`-closure iff they share the same pointwise stabilizers. -/
theorem galoisDcl_eq_iff_fixesPointwise_iff {G : Type v} [SMul G M] {S₁ S₂ : Set M} :
    galoisDcl G S₁ = galoisDcl G S₂ ↔ ∀ g : G, FixesPointwise g S₁ ↔ FixesPointwise g S₂ :=
  ⟨fun h g ↦ by rw [← fixesPointwise_galoisDcl_iff (S := S₁), h, fixesPointwise_galoisDcl_iff],
    fun h ↦ by ext x; simp only [mem_galoisDcl_iff, h]⟩

/-- `G`-equivariance of `galoisDcl`. -/
theorem image_galoisDcl {G : Type v} [Group G] [MulAction G M] (g : G) (S : Set M) :
    (g • ·) '' galoisDcl G S = galoisDcl G ((g • ·) '' S) := by
  ext y; refine ⟨?_, fun hy ↦ ⟨g⁻¹ • y, fun k hk ↦ ?_, smul_inv_smul g y⟩⟩
  · rintro ⟨x, hx, rfl⟩ k hk
    have hconj : FixesPointwise (g⁻¹ * k * g) S := by
      have h1 := hk.conj g⁻¹; rwa [inv_smul_image_smul' g S, inv_inv] at h1
    have hx' := hx (g⁻¹ * k * g) hconj; rw [mul_smul, mul_smul] at hx'
    simpa [smul_inv_smul] using congrArg (g • ·) hx'
  · have hy' := hy (g * k * g⁻¹) (hk.conj g); rw [mul_smul, mul_smul] at hy'
    simpa [inv_smul_smul] using congrArg (g⁻¹ • ·) hy'

/-- Tuple `κ`-amalgamation base for `(Ind, G)`: 3-amalgamation holds over `E` for all `κ`-small
bases `B, C` and tuples `a₁, a₂ : ι → M` (`ι : Type w`) with `κ`-small ranges. -/
@[expose] def IsTupleAmalgamationBase (Ind : Set M → Set M → Set M → Prop) (G : Type v)
    [Group G] [MulAction G M] (κ : Cardinal.{w}) (E : Set M) : Prop :=
  ∀ (ι : Type w) (B C : Set M) (a₁ a₂ : ι → M),
    #B < κ → #C < κ → #(range a₁) < κ → #(range a₂) < κ →
    Ind B C E → Ind (range a₁) B E → Ind (range a₂) C E →
    (∃ g : G, FixesPointwise g E ∧ (g • ·) ∘ a₁ = a₂) →
    ∃ (a_star : ι → M) (g₁ g₂ : G), FixesPointwise g₁ (E ∪ B) ∧ FixesPointwise g₂ (E ∪ C) ∧
      (g₁ • ·) ∘ a₁ = a_star ∧ (g₂ • ·) ∘ a₂ = a_star ∧ Ind (range a_star) (B ∪ C) E

/-- Equivalence unfolding `IsTupleAmalgamationBase`. -/
@[grind =] theorem isTupleAmalgamationBase_iff {Ind : Set M → Set M → Set M → Prop}
    {G : Type v} [Group G] [MulAction G M] {κ : Cardinal.{w}} {E : Set M} :
    IsTupleAmalgamationBase Ind G κ E ↔
      ∀ (ι : Type w) (B C : Set M) (a₁ a₂ : ι → M),
        #B < κ → #C < κ → #(range a₁) < κ → #(range a₂) < κ →
        Ind B C E → Ind (range a₁) B E → Ind (range a₂) C E →
        (∃ g : G, FixesPointwise g E ∧ (g • ·) ∘ a₁ = a₂) →
        ∃ (a_star : ι → M) (g₁ g₂ : G), FixesPointwise g₁ (E ∪ B) ∧ FixesPointwise g₂ (E ∪ C) ∧
          (g₁ • ·) ∘ a₁ = a_star ∧ (g₂ • ·) ∘ a₂ = a_star ∧ Ind (range a_star) (B ∪ C) E :=
  Iff.rfl

/-- Tuple amalgamation over a tuple `κ`-amalgamation base extends to arbitrary `ι : Type u₁`. -/
theorem IsTupleAmalgamationBase.amalgamate {Ind : Set M → Set M → Set M → Prop}
    {G : Type v} [Group G] [MulAction G M] {κ : Cardinal.{w}} {E : Set M}
    (hE : IsTupleAmalgamationBase Ind G κ E) {ι : Type u₁} {B C : Set M} {a₁ a₂ : ι → M}
    (hB : #B < κ) (hC : #C < κ) (ha₁ : #(range a₁) < κ) (ha₂ : #(range a₂) < κ)
    (hBC : Ind B C E) (ha₁B : Ind (range a₁) B E) (ha₂C : Ind (range a₂) C E)
    (horb : ∃ g : G, FixesPointwise g E ∧ (g • ·) ∘ a₁ = a₂) :
    ∃ (a_star : ι → M) (g₁ g₂ : G), FixesPointwise g₁ (E ∪ B) ∧ FixesPointwise g₂ (E ∪ C) ∧
      (g₁ • ·) ∘ a₁ = a_star ∧ (g₂ • ·) ∘ a₂ = a_star ∧ Ind (range a_star) (B ∪ C) E := by
  obtain ⟨g, hgfix, hga⟩ := horb
  let S := range a₁; let b₁ : ↥S → M := Subtype.val; let b₂ : ↥S → M := fun x ↦ g • x.1
  have hb₂_rng : range b₂ = range a₂ := by
    rw [← hga]; change range ((g • ·) ∘ b₁) = range ((g • ·) ∘ a₁)
    rw [range_comp, range_comp, Subtype.range_coe]
  obtain ⟨b_star, g₁, g₂, hg₁, hg₂, hb₁, hb₂, hInd⟩ := hE ↥S B C b₁ b₂ hB hC
    (Subtype.range_coe.symm ▸ ha₁) (hb₂_rng ▸ ha₂) hBC (Subtype.range_coe.symm ▸ ha₁B)
    (hb₂_rng ▸ ha₂C) ⟨g, hgfix, rfl⟩
  refine ⟨(g₁ • ·) ∘ a₁, g₁, g₂, hg₁, hg₂, rfl, funext fun i ↦ ?_, ?_⟩
  · rw [← hga]; exact (congrFun hb₂ ⟨a₁ i, mem_range_self i⟩).trans
      (congrFun hb₁ ⟨a₁ i, mem_range_self i⟩).symm
  · rwa [show range ((g₁ • ·) ∘ a₁) = range b_star from by
      ext y; exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨a₁ i, mem_range_self i⟩,
        (congrFun hb₁ ⟨a₁ i, mem_range_self i⟩).symm.trans hi⟩,
        fun ⟨⟨_, i, rfl⟩, hi⟩ ↦ ⟨i, (congrFun hb₁ ⟨a₁ i, mem_range_self i⟩).trans hi⟩⟩]

/-- Every tuple `κ`-amalgamation base is a set-level `κ`-amalgamation base. -/
theorem IsTupleAmalgamationBase.isAmalgamationBase {Ind : Set M → Set M → Set M → Prop}
    {G : Type v} [Group G] [MulAction G M] {κ : Cardinal.{w}} {E : Set M}
    (hE : IsTupleAmalgamationBase Ind G κ E) : IsAmalgamationBase Ind G κ E := by
  intro B C X₁ X₂ hB hC hX₁ hX₂ hBC hX₁B hX₂C ⟨g, hgfix, hgX⟩
  let b₁ : ↥X₁ → M := Subtype.val; let b₂ : ↥X₁ → M := fun x ↦ g • x.1
  have hb₁_rng : range b₁ = X₁ := Subtype.range_coe
  have hb₂_rng : range b₂ = X₂ := by
    rw [← hgX]; change range ((g • ·) ∘ b₁) = (g • ·) '' X₁; rw [range_comp, hb₁_rng]
  obtain ⟨b_star, g₁, g₂, hg₁, hg₂, hb₁, hb₂, hInd⟩ := hE ↥X₁ B C b₁ b₂ hB hC
    (by simpa [hb₁_rng] using hX₁) (by simpa [hb₂_rng] using hX₂)
    hBC (by rwa [hb₁_rng]) (by rwa [hb₂_rng]) ⟨g, hgfix, rfl⟩
  exact ⟨range b_star, g₁, g₂, hg₁, hg₂, by rw [← hb₁, range_comp, hb₁_rng],
    by rw [← hb₂, range_comp, hb₂_rng], hInd⟩

/-- `G`-invariance of `IsTupleAmalgamationBase`. -/
theorem IsTupleAmalgamationBase.congr_group {Ind : Set M → Set M → Set M → Prop} {G : Type v}
    [Group G] [MulAction G M] (hinv : IsGroupInvariant Ind G) {κ : Cardinal.{w}} (g : G)
    {E : Set M} :
    IsTupleAmalgamationBase Ind G κ ((g • ·) '' E) ↔ IsTupleAmalgamationBase Ind G κ E := by
  have dir : ∀ (k : G) {F : Set M}, IsTupleAmalgamationBase Ind G κ F →
      IsTupleAmalgamationBase Ind G κ ((k • ·) '' F) := by
    intro k F hF ι B C a₁ a₂ hB hC ha₁ ha₂ hBC ha₁B ha₂C ⟨h, hhfix, hha⟩
    let B' := (k⁻¹ • ·) '' B; let C' := (k⁻¹ • ·) '' C
    let a₁' := (k⁻¹ • ·) ∘ a₁; let a₂' := (k⁻¹ • ·) ∘ a₂
    obtain ⟨a_star', g₁', g₂', hg₁', hg₂', ha₁_eq', ha₂_eq', hInd'⟩ := hF ι B' C' a₁' a₂'
      (mk_image_le.trans_lt hB) (mk_image_le.trans_lt hC)
      (by rw [range_comp]; exact mk_image_le.trans_lt ha₁)
      (by rw [range_comp]; exact mk_image_le.trans_lt ha₂)
      (by rw [← hinv k B' C' F, smul_image_inv_smul' k B, smul_image_inv_smul' k C]; exact hBC)
      (by rw [← hinv k _ B' F, ← range_comp, smul_comp_inv_smul' k a₁,
          smul_image_inv_smul' k B]; exact ha₁B)
      (by rw [← hinv k _ C' F, ← range_comp, smul_comp_inv_smul' k a₂,
          smul_image_inv_smul' k C]; exact ha₂C)
      ⟨k⁻¹ * h * k, by have hc := hhfix.conj k⁻¹; rwa [inv_smul_image_smul' k F, inv_inv] at hc,
        by ext i; simp [a₁', a₂', mul_smul, ← hha]⟩
    refine ⟨(k • ·) ∘ a_star', k * g₁' * k⁻¹, k * g₂' * k⁻¹, ?_, ?_, ?_, ?_, ?_⟩
    · have hc := hg₁'.conj k; rwa [image_union, smul_image_inv_smul' k B] at hc
    · have hc := hg₂'.conj k; rwa [image_union, smul_image_inv_smul' k C] at hc
    · ext i; simpa [a₁', mul_smul] using congrArg (k • ·) (congrFun ha₁_eq' i)
    · ext i; simpa [a₂', mul_smul] using congrArg (k • ·) (congrFun ha₂_eq' i)
    · rw [range_comp, ← smul_image_inv_smul' k B, ← smul_image_inv_smul' k C, ← image_union]
      exact (hinv k (range a_star') (B' ∪ C') F).mpr hInd'
  exact ⟨fun h ↦ by simpa only [inv_smul_image_smul' g E] using dir g⁻¹ h, dir g⟩

/-- Every `κ`-small set extends to a `κ`-small tuple amalgamation base. -/
@[expose] def ExistsSmallTupleAmalgamationBase (Ind : Set M → Set M → Set M → Prop) (G : Type v)
    [Group G] [MulAction G M] (κ : Cardinal.{w}) : Prop :=
  ∀ B : Set M, #B < κ → ∃ E : Set M, B ⊆ E ∧ #E < κ ∧ IsTupleAmalgamationBase Ind G κ E

/-- Equivalence unfolding `ExistsSmallTupleAmalgamationBase`. -/
@[grind =] theorem existsSmallTupleAmalgamationBase_iff {Ind : Set M → Set M → Set M → Prop}
    {G : Type v} [Group G] [MulAction G M] {κ : Cardinal.{w}} :
    ExistsSmallTupleAmalgamationBase Ind G κ ↔
      ∀ B : Set M, #B < κ → ∃ E : Set M, B ⊆ E ∧ #E < κ ∧ IsTupleAmalgamationBase Ind G κ E :=
  Iff.rfl

/-- Equivariant Kim–Pillay simple forking system with tuple amalgamation bases. -/
@[expose] def IsTupleSimpleForkingSystem (Ind : Set M → Set M → Set M → Prop) (G : Type v)
    [Group G] [MulAction G M] (κ : Cardinal.{w}) : Prop :=
  Cardinal.aleph0 ≤ κ ∧ IsAbstractIndependence Ind ∧ IsNormal Ind ∧
    IsGroupInvariant Ind G ∧ HasSmallFiniteExtension Ind G κ ∧
    ExistsSmallTupleAmalgamationBase Ind G κ

section TupleSystemProj

variable {Ind : Set M → Set M → Set M → Prop} {G : Type v} [Group G] [MulAction G M]
  {κ : Cardinal.{w}}

/-- Equivalence unfolding `IsTupleSimpleForkingSystem`. -/
@[grind =] theorem isTupleSimpleForkingSystem_iff :
    IsTupleSimpleForkingSystem Ind G κ ↔
      Cardinal.aleph0 ≤ κ ∧ IsAbstractIndependence Ind ∧ IsNormal Ind ∧
        IsGroupInvariant Ind G ∧ HasSmallFiniteExtension Ind G κ ∧
        ExistsSmallTupleAmalgamationBase Ind G κ := Iff.rfl

/-- Cardinality lower bound `Cardinal.aleph0 ≤ κ` of `IsTupleSimpleForkingSystem`. -/
theorem IsTupleSimpleForkingSystem.aleph0_le (h : IsTupleSimpleForkingSystem Ind G κ) :
    Cardinal.aleph0 ≤ κ := h.1

/-- Abstract independence projection of `IsTupleSimpleForkingSystem`. -/
theorem IsTupleSimpleForkingSystem.isAbstractIndependence
    (h : IsTupleSimpleForkingSystem Ind G κ) : IsAbstractIndependence Ind := h.2.1

/-- Normality projection of `IsTupleSimpleForkingSystem`. -/
theorem IsTupleSimpleForkingSystem.isNormal (h : IsTupleSimpleForkingSystem Ind G κ) :
    IsNormal Ind := h.2.2.1

/-- Group invariance projection of `IsTupleSimpleForkingSystem`. -/
theorem IsTupleSimpleForkingSystem.isGroupInvariant (h : IsTupleSimpleForkingSystem Ind G κ) :
    IsGroupInvariant Ind G := h.2.2.2.1

/-- Small finite extension projection of `IsTupleSimpleForkingSystem`. -/
theorem IsTupleSimpleForkingSystem.hasSmallFiniteExtension
    (h : IsTupleSimpleForkingSystem Ind G κ) : HasSmallFiniteExtension Ind G κ := h.2.2.2.2.1

/-- Small tuple amalgamation base projection of `IsTupleSimpleForkingSystem`. -/
theorem IsTupleSimpleForkingSystem.existsSmallTupleAmalgamationBase
    (h : IsTupleSimpleForkingSystem Ind G κ) : ExistsSmallTupleAmalgamationBase Ind G κ :=
  h.2.2.2.2.2

/-- Every tuple simple forking system satisfies set-level `ExistsSmallAmalgamationBase`. -/
theorem IsTupleSimpleForkingSystem.existsSmallAmalgamationBase
    (h : IsTupleSimpleForkingSystem Ind G κ) : ExistsSmallAmalgamationBase Ind G κ :=
  fun B hB ↦ let ⟨E, hBE, hEκ, hEbase⟩ := h.existsSmallTupleAmalgamationBase B hB
    ⟨E, hBE, hEκ, hEbase.isAmalgamationBase⟩

/-- Every tuple simple forking system induces a set-level `IsSimpleForkingSystem`. -/
theorem IsTupleSimpleForkingSystem.toIsSimpleForkingSystem
    (h : IsTupleSimpleForkingSystem Ind G κ) : IsSimpleForkingSystem Ind G κ :=
  ⟨h.aleph0_le, h.isAbstractIndependence, h.isNormal, h.isGroupInvariant,
    h.hasSmallFiniteExtension, h.existsSmallAmalgamationBase⟩

end TupleSystemProj

/-- Direct 1-step compatibility of `(a₁, E₁)` and `(a₂, E₂)` via a common non-forking extension
`a_star : ι → M` realizing the `G`-orbits of `a₁` over `E₁` and `a₂` over `E₂`. -/
@[expose] def HasCommonNonForkingExtension {ι : Type u₁} (Ind : Set M → Set M → Set M → Prop)
    (G : Type v) [Group G] [MulAction G M] (a₁ : ι → M) (E₁ : Set M)
    (a₂ : ι → M) (E₂ : Set M) : Prop :=
  ∃ a_star : ι → M, (∃ g₁ : G, FixesPointwise g₁ E₁ ∧ (g₁ • ·) ∘ a₁ = a_star) ∧
    (∃ g₂ : G, FixesPointwise g₂ E₂ ∧ (g₂ • ·) ∘ a₂ = a_star) ∧
    Ind (range a_star) (E₁ ∪ E₂) E₁ ∧ Ind (range a_star) (E₁ ∪ E₂) E₂

/-- `G`-equivariance of `HasCommonNonForkingExtension`. -/
theorem HasCommonNonForkingExtension.congr_group {ι : Type u₁}
    {Ind : Set M → Set M → Set M → Prop} {G : Type v} [Group G] [MulAction G M]
    (hinv : IsGroupInvariant Ind G) (g : G) {a₁ : ι → M} {E₁ : Set M} {a₂ : ι → M} {E₂ : Set M} :
    HasCommonNonForkingExtension Ind G ((g • ·) ∘ a₁) ((g • ·) '' E₁)
      ((g • ·) ∘ a₂) ((g • ·) '' E₂) ↔ HasCommonNonForkingExtension Ind G a₁ E₁ a₂ E₂ := by
  have dir : ∀ (k : G) {x₁ : ι → M} {X₁ : Set M} {x₂ : ι → M} {X₂ : Set M},
      HasCommonNonForkingExtension Ind G x₁ X₁ x₂ X₂ → HasCommonNonForkingExtension Ind G
        ((k • ·) ∘ x₁) ((k • ·) '' X₁) ((k • ·) ∘ x₂) ((k • ·) '' X₂) := by
    rintro k x₁ X₁ x₂ X₂ ⟨a_star, ⟨g₁, hg₁, ha₁⟩, ⟨g₂, hg₂, ha₂⟩, hInd₁, hInd₂⟩
    exact ⟨(k • ·) ∘ a_star, ⟨k * g₁ * k⁻¹, hg₁.conj k, by ext i; simp [mul_smul, ← ha₁]⟩,
      ⟨k * g₂ * k⁻¹, hg₂.conj k, by ext i; simp [mul_smul, ← ha₂]⟩,
      by rw [range_comp, ← image_union]; exact (hinv k _ (X₁ ∪ X₂) X₁).mpr hInd₁,
      by rw [range_comp, ← image_union]; exact (hinv k _ (X₁ ∪ X₂) X₂).mpr hInd₂⟩
  exact ⟨fun h ↦ by simpa only [inv_smul_comp_smul' g a₁, inv_smul_image_smul' g E₁,
    inv_smul_comp_smul' g a₂, inv_smul_image_smul' g E₂] using dir g⁻¹ h, dir g⟩

/-- Parallelism equivalence relation over tuple `κ`-amalgamation bases generated by common
non-forking extensions restricted to pairs over tuple `κ`-amalgamation bases. -/
@[expose] def AreParallel {ι : Type u₁} (Ind : Set M → Set M → Set M → Prop) (G : Type v)
    [Group G] [MulAction G M] (κ : Cardinal.{w})
    (a₁ : ι → M) (E₁ : Set M) (a₂ : ι → M) (E₂ : Set M) : Prop :=
  IsTupleAmalgamationBase Ind G κ E₁ ∧ IsTupleAmalgamationBase Ind G κ E₂ ∧
    Relation.EqvGen (fun p q : (ι → M) × Set M ↦
        IsTupleAmalgamationBase Ind G κ p.2 ∧ IsTupleAmalgamationBase Ind G κ q.2 ∧
        HasCommonNonForkingExtension Ind G p.1 p.2 q.1 q.2) (a₁, E₁) (a₂, E₂)

section ParallelLemmas

variable {ι : Type u₁} {Ind : Set M → Set M → Set M → Prop} {G : Type v}
  [Group G] [MulAction G M] {κ : Cardinal.{w}}

/-- Reflexivity of `AreParallel` on pairs over tuple `κ`-amalgamation bases. -/
theorem areParallel_refl (a : ι → M) {E : Set M} (hE : IsTupleAmalgamationBase Ind G κ E) :
    AreParallel Ind G κ a E a E := ⟨hE, hE, Relation.EqvGen.refl (a, E)⟩

/-- Symmetry of `AreParallel`. -/
theorem areParallel_symm {a₁ : ι → M} {E₁ : Set M} {a₂ : ι → M} {E₂ : Set M}
    (h : AreParallel Ind G κ a₁ E₁ a₂ E₂) : AreParallel Ind G κ a₂ E₂ a₁ E₁ :=
  ⟨h.2.1, h.1, Relation.EqvGen.symm _ _ h.2.2⟩

/-- Transitivity of `AreParallel`. -/
theorem areParallel_trans {a₁ : ι → M} {E₁ : Set M} {a₂ : ι → M} {E₂ : Set M}
    {a₃ : ι → M} {E₃ : Set M} (h₁₂ : AreParallel Ind G κ a₁ E₁ a₂ E₂)
    (h₂₃ : AreParallel Ind G κ a₂ E₂ a₃ E₃) : AreParallel Ind G κ a₁ E₁ a₃ E₃ :=
  ⟨h₁₂.1, h₂₃.2.1, Relation.EqvGen.trans _ _ _ h₁₂.2.2 h₂₃.2.2⟩

/-- Left base projection of `AreParallel`. -/
theorem AreParallel.isTupleAmalgamationBase_left {a₁ : ι → M} {E₁ : Set M}
    {a₂ : ι → M} {E₂ : Set M} (h : AreParallel Ind G κ a₁ E₁ a₂ E₂) :
    IsTupleAmalgamationBase Ind G κ E₁ := h.1

/-- Right base projection of `AreParallel`. -/
theorem AreParallel.isTupleAmalgamationBase_right {a₁ : ι → M} {E₁ : Set M}
    {a₂ : ι → M} {E₂ : Set M} (h : AreParallel Ind G κ a₁ E₁ a₂ E₂) :
    IsTupleAmalgamationBase Ind G κ E₂ := h.2.1

/-- `G`-equivariance of `AreParallel`. -/
theorem AreParallel.congr_group (hinv : IsGroupInvariant Ind G) (g : G)
    {a₁ : ι → M} {E₁ : Set M} {a₂ : ι → M} {E₂ : Set M} :
    AreParallel Ind G κ ((g • ·) ∘ a₁) ((g • ·) '' E₁) ((g • ·) ∘ a₂) ((g • ·) '' E₂) ↔
      AreParallel Ind G κ a₁ E₁ a₂ E₂ := by
  have dir : ∀ (k : G) {x₁ : ι → M} {X₁ : Set M} {x₂ : ι → M} {X₂ : Set M},
      AreParallel Ind G κ x₁ X₁ x₂ X₂ → AreParallel Ind G κ ((k • ·) ∘ x₁) ((k • ·) '' X₁)
        ((k • ·) ∘ x₂) ((k • ·) '' X₂) := fun k _ _ _ _ ⟨hX₁, hX₂, hpq⟩ ↦ by
    let R (a b : (ι → M) × Set M) : Prop :=
      IsTupleAmalgamationBase Ind G κ a.2 ∧ IsTupleAmalgamationBase Ind G κ b.2 ∧
      HasCommonNonForkingExtension Ind G a.1 a.2 b.1 b.2
    have hstep : ∀ u v : (ι → M) × Set M, Relation.EqvGen R u v →
        Relation.EqvGen R ((k • ·) ∘ u.1, (k • ·) '' u.2) ((k • ·) ∘ v.1, (k • ·) '' v.2) := by
      intro u v huv; induction huv with
      | rel _ _ huv =>
        exact Relation.EqvGen.rel _ _ ⟨(IsTupleAmalgamationBase.congr_group hinv k).mpr huv.1,
          (IsTupleAmalgamationBase.congr_group hinv k).mpr huv.2.1,
          (HasCommonNonForkingExtension.congr_group hinv k).mpr huv.2.2⟩
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    exact ⟨(IsTupleAmalgamationBase.congr_group hinv k).mpr hX₁,
      (IsTupleAmalgamationBase.congr_group hinv k).mpr hX₂, hstep _ _ hpq⟩
  exact ⟨fun h ↦ by simpa only [inv_smul_comp_smul' g a₁, inv_smul_image_smul' g E₁,
    inv_smul_comp_smul' g a₂, inv_smul_image_smul' g E₂] using dir g⁻¹ h, dir g⟩

/-- Non-forking restriction to a tuple amalgamation base `E₂ ⊆ E₁` is parallel to `(a, E₁)`. -/
theorem areParallel_of_subset_ind (hind : IsAbstractIndependence Ind) {a : ι → M} {E₁ E₂ : Set M}
    (hE₁ : IsTupleAmalgamationBase Ind G κ E₁) (hE₂ : IsTupleAmalgamationBase Ind G κ E₂)
    (hE₂₁ : E₂ ⊆ E₁) (hInd : Ind (range a) E₁ E₂) : AreParallel Ind G κ a E₁ a E₂ :=
  ⟨hE₁, hE₂, Relation.EqvGen.rel _ _ ⟨hE₁, hE₂, ⟨a, ⟨1, FixesPointwise.one E₁, by ext; simp⟩,
    ⟨1, FixesPointwise.one E₂, by ext; simp⟩,
    by rw [union_eq_self_of_subset_right hE₂₁]; exact hind.base_refl_right (range a) E₁,
    by rw [union_eq_self_of_subset_right hE₂₁]; exact hInd⟩⟩⟩

/-- If `g : G` fixes a tuple `κ`-amalgamation base `E` pointwise, then `(a, E)` is parallel to
`((g • ·) ∘ a, (g • ·) '' E)`. -/
theorem AreParallel.of_fixesPointwise (hind : IsAbstractIndependence Ind) {E : Set M}
    (hE : IsTupleAmalgamationBase Ind G κ E) (a : ι → M) {g : G} (hg : FixesPointwise g E) :
    AreParallel Ind G κ a E ((g • ·) ∘ a) ((g • ·) '' E) := by
  have hEg : IsTupleAmalgamationBase Ind G κ ((g • ·) '' E) := by rw [hg.image_eq]; exact hE
  refine ⟨hE, hEg, Relation.EqvGen.rel _ _ ⟨hE, hEg, ⟨(g • ·) ∘ a, ⟨g, hg, rfl⟩,
    ⟨1, FixesPointwise.one ((g • ·) '' E), by ext; simp⟩,
    by rw [hg.image_eq, union_self]; exact hind.base_refl_right _ E,
    by rw [hg.image_eq, union_self]; exact hind.base_refl_right _ E⟩⟩⟩

end ParallelLemmas

/-- Hyperimaginary canonical base of `(a, E)`: the `AreParallel` equivalence class of `(a, E)`. -/
@[expose] def canonicalBase {ι : Type u₁} (Ind : Set M → Set M → Set M → Prop) (G : Type v)
    [Group G] [MulAction G M] (κ : Cardinal.{w}) (a : ι → M) (E : Set M) :
    Set ((ι → M) × Set M) :=
  { p : (ι → M) × Set M | AreParallel Ind G κ a E p.1 p.2 }

/-- Membership characterization for `canonicalBase`. -/
@[simp, grind =] theorem mem_canonicalBase_iff {ι : Type u₁}
    {Ind : Set M → Set M → Set M → Prop} {G : Type v} [Group G] [MulAction G M]
    {κ : Cardinal.{w}} {a : ι → M} {E : Set M} {p : (ι → M) × Set M} :
    p ∈ canonicalBase Ind G κ a E ↔ AreParallel Ind G κ a E p.1 p.2 := Iff.rfl

/-- Action of `G` on canonical bases via simultaneous action on `(b, F)` pairs. -/
@[expose] def smulCanonicalBase {ι : Type u₁} {G : Type v} [SMul G M] (g : G)
    (S : Set ((ι → M) × Set M)) : Set ((ι → M) × Set M) :=
  (fun p : (ι → M) × Set M ↦ ((g • ·) ∘ p.1, (g • ·) '' p.2)) '' S

/-- Membership characterization for `smulCanonicalBase`. -/
@[grind =] theorem mem_smulCanonicalBase_iff {ι : Type u₁} {G : Type v} [SMul G M] {g : G}
    {S : Set ((ι → M) × Set M)} {p : (ι → M) × Set M} :
    p ∈ smulCanonicalBase g S ↔ ∃ q ∈ S, ((g • ·) ∘ q.1, (g • ·) '' q.2) = p := Iff.rfl

section CanonicalBaseLemmas

variable {ι : Type u₁} {Ind : Set M → Set M → Set M → Prop} {G : Type v}
  [Group G] [MulAction G M] {κ : Cardinal.{w}}

/-- Over tuple `κ`-amalgamation bases, equality of canonical bases characterizes parallelism. -/
theorem canonicalBase_eq_iff {a₁ : ι → M} {E₁ : Set M} {a₂ : ι → M} {E₂ : Set M}
    (hE₁ : IsTupleAmalgamationBase Ind G κ E₁) (hE₂ : IsTupleAmalgamationBase Ind G κ E₂) :
    canonicalBase Ind G κ a₁ E₁ = canonicalBase Ind G κ a₂ E₂ ↔
      AreParallel Ind G κ a₁ E₁ a₂ E₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by ext p; exact ⟨fun hp ↦
    areParallel_trans (areParallel_symm h) hp, fun hp ↦ areParallel_trans h hp⟩⟩
  have hmem₁ := areParallel_refl a₁ hE₁
  have hmem₂ : (a₂, E₂) ∈ canonicalBase Ind G κ a₂ E₂ := areParallel_refl a₂ hE₂
  rw [← h] at hmem₂; exact ⟨hmem₁.1, hmem₂.2.1, hmem₂.2.2⟩

/-- `G`-action on `canonicalBase Ind G κ a E` equals
`canonicalBase Ind G κ ((g • ·) ∘ a) ((g • ·) '' E)`. -/
theorem smulCanonicalBase_canonicalBase (hinv : IsGroupInvariant Ind G)
    (κ : Cardinal.{w}) (g : G) (a : ι → M) (E : Set M) :
    smulCanonicalBase g (canonicalBase Ind G κ a E) =
      canonicalBase Ind G κ ((g • ·) ∘ a) ((g • ·) '' E) := by
  ext ⟨b, F⟩; refine ⟨fun ⟨⟨_, _⟩, hb₀, hEq⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hEq; exact (AreParallel.congr_group hinv g).mpr hb₀
  · refine ⟨((g⁻¹ • ·) ∘ b, (g⁻¹ • ·) '' F), ?_,
      Prod.ext (smul_comp_inv_smul' g b) (smul_image_inv_smul' g F)⟩
    have h' := (AreParallel.congr_group hinv g⁻¹).mpr h
    rwa [inv_smul_comp_smul' g a, inv_smul_image_smul' g E] at h'

/-- **Stabilizer Characterization of the Canonical Base**: over a tuple `κ`-amalgamation base `E`,
`g` stabilizes `canonicalBase Ind G κ a E` iff `(a, E)` and `((g • ·) ∘ a, (g • ·) '' E)` are
parallel. -/
theorem smulCanonicalBase_eq_self_iff (hinv : IsGroupInvariant Ind G)
    (g : G) (a : ι → M) {E : Set M} (hE : IsTupleAmalgamationBase Ind G κ E) :
    smulCanonicalBase g (canonicalBase Ind G κ a E) = canonicalBase Ind G κ a E ↔
      AreParallel Ind G κ a E ((g • ·) ∘ a) ((g • ·) '' E) := by
  rw [smulCanonicalBase_canonicalBase hinv κ g a E,
    canonicalBase_eq_iff ((IsTupleAmalgamationBase.congr_group hinv g).mpr hE) hE]
  exact ⟨fun h ↦ areParallel_symm h, fun h ↦ areParallel_symm h⟩

/-- Pointwise stabilization of a tuple `κ`-amalgamation base `E₂` stabilizes
`canonicalBase Ind G κ a E₁` whenever `Ind (range a) (E₁ ∪ E₂) E₂` and `Ind (range a) E₂ E₁`. -/
theorem fixesCanonicalBase_of_ind (hind : IsAbstractIndependence Ind) (hnorm : IsNormal Ind)
    (hinv : IsGroupInvariant Ind G) {a : ι → M} {E₁ E₂ : Set M}
    (hE₁ : IsTupleAmalgamationBase Ind G κ E₁) (hE₂ : IsTupleAmalgamationBase Ind G κ E₂)
    (h1 : Ind (range a) (E₁ ∪ E₂) E₂) (h2 : Ind (range a) E₂ E₁)
    {g : G} (hg : FixesPointwise g E₂) :
    smulCanonicalBase g (canonicalBase Ind G κ a E₁) = canonicalBase Ind G κ a E₁ := by
  have hpar₁₂ : AreParallel Ind G κ a E₁ a E₂ :=
    ⟨hE₁, hE₂, Relation.EqvGen.rel _ _ ⟨hE₁, hE₂, ⟨a, ⟨1, FixesPointwise.one E₁, by ext; simp⟩,
      ⟨1, FixesPointwise.one E₂, by ext; simp⟩, by rw [union_comm]; exact hnorm h2, h1⟩⟩⟩
  rw [smulCanonicalBase_eq_self_iff hinv g a hE₁]
  exact areParallel_trans hpar₁₂ (areParallel_trans (AreParallel.of_fixesPointwise hind hE₂ a hg)
    ((AreParallel.congr_group hinv g).mpr (areParallel_symm hpar₁₂)))

end CanonicalBaseLemmas

/-- Real canonical base `C` of `(a, E)` relative to a closure operator `cl`. -/
@[expose] def IsRealCanonicalBase {ι : Type u₁} (Ind : Set M → Set M → Set M → Prop) (G : Type v)
    [Group G] [MulAction G M] (κ : Cardinal.{w}) (cl : ClosureOperator (Set M))
    (a : ι → M) (E C : Set M) : Prop :=
  IsTupleAmalgamationBase Ind G κ E ∧ C ⊆ cl E ∧
    (∀ B ⊆ cl E, Ind (range a) E B ↔ C ⊆ cl B) ∧
    (∀ g : G, AreParallel Ind G κ a E ((g • ·) ∘ a) ((g • ·) '' E) ↔ FixesPointwise g C)

section RealCanonicalBaseLemmas

variable {ι : Type u₁} {Ind : Set M → Set M → Set M → Prop} {G : Type v}
  [Group G] [MulAction G M] {κ : Cardinal.{w}}

/-- Unfolding equivalence for `IsRealCanonicalBase`. -/
@[grind =] theorem isRealCanonicalBase_iff {cl : ClosureOperator (Set M)}
    {a : ι → M} {E C : Set M} :
    IsRealCanonicalBase Ind G κ cl a E C ↔
      IsTupleAmalgamationBase Ind G κ E ∧ C ⊆ cl E ∧
        (∀ B ⊆ cl E, Ind (range a) E B ↔ C ⊆ cl B) ∧
        (∀ g : G, AreParallel Ind G κ a E ((g • ·) ∘ a) ((g • ·) '' E) ↔ FixesPointwise g C) :=
  Iff.rfl

/-- Base amalgamation projection of `IsRealCanonicalBase`. -/
theorem IsRealCanonicalBase.isTupleAmalgamationBase {cl : ClosureOperator (Set M)}
    {a : ι → M} {E C : Set M} (hC : IsRealCanonicalBase Ind G κ cl a E C) :
    IsTupleAmalgamationBase Ind G κ E := hC.1

/-- Closure containment projection `C ⊆ cl E` of `IsRealCanonicalBase`. -/
theorem IsRealCanonicalBase.subset_closure {cl : ClosureOperator (Set M)}
    {a : ι → M} {E C : Set M} (hC : IsRealCanonicalBase Ind G κ cl a E C) : C ⊆ cl E := hC.2.1

/-- Independence over a real canonical base: `Ind (range a) E C`. -/
theorem IsRealCanonicalBase.ind {cl : ClosureOperator (Set M)} {a : ι → M} {E C : Set M}
    (hC : IsRealCanonicalBase Ind G κ cl a E C) : Ind (range a) E C :=
  (hC.2.2.1 C hC.2.1).mpr (cl.le_closure C)

/-- Every real canonical base of `(a, E)` is contained in `galoisDcl G E`. -/
theorem IsRealCanonicalBase.subset_galoisDcl (hind : IsAbstractIndependence Ind)
    {cl : ClosureOperator (Set M)} {a : ι → M} {E C : Set M}
    (hC : IsRealCanonicalBase Ind G κ cl a E C) : C ⊆ galoisDcl G E := fun _ hc g hg ↦
  ((hC.2.2.2 g).mp (AreParallel.of_fixesPointwise hind hC.isTupleAmalgamationBase a hg)) _ hc

/-- Any two real canonical bases of `(a, E)` relative to `cl` have equal `cl`-closures. -/
theorem IsRealCanonicalBase.closure_eq {cl : ClosureOperator (Set M)}
    {a : ι → M} {E C₁ C₂ : Set M} (h₁ : IsRealCanonicalBase Ind G κ cl a E C₁)
    (h₂ : IsRealCanonicalBase Ind G κ cl a E C₂) : cl C₁ = cl C₂ :=
  Subset.antisymm (cl.le_closure_iff.mp ((h₁.2.2.1 C₂ h₂.subset_closure).mp h₂.ind))
    (cl.le_closure_iff.mp ((h₂.2.2.1 C₁ h₁.subset_closure).mp h₁.ind))

/-- Any two real canonical bases of `(a, E)` relative to `cl` have equal `galoisDcl`-closures. -/
theorem IsRealCanonicalBase.galoisDcl_eq {cl : ClosureOperator (Set M)}
    {a : ι → M} {E C₁ C₂ : Set M} (h₁ : IsRealCanonicalBase Ind G κ cl a E C₁)
    (h₂ : IsRealCanonicalBase Ind G κ cl a E C₂) : galoisDcl G C₁ = galoisDcl G C₂ :=
  galoisDcl_eq_iff_fixesPointwise_iff.mpr fun g ↦ (h₁.2.2.2 g).symm.trans (h₂.2.2.2 g)

/-- Uniqueness of `cl`-closed real canonical bases of `(a, E)`. -/
theorem IsRealCanonicalBase.unique {cl : ClosureOperator (Set M)}
    {a : ι → M} {E C₁ C₂ : Set M} (h₁ : IsRealCanonicalBase Ind G κ cl a E C₁)
    (h₂ : IsRealCanonicalBase Ind G κ cl a E C₂)
    (hc₁ : cl.IsClosed C₁) (hc₂ : cl.IsClosed C₂) : C₁ = C₂ :=
  hc₁.closure_eq.symm.trans ((h₁.closure_eq h₂).trans hc₂.closure_eq)

/-- Group-action transport of `IsRealCanonicalBase` for `G`-equivariant `Ind` and `cl`. -/
theorem IsRealCanonicalBase.image (hinv : IsGroupInvariant Ind G) {cl : ClosureOperator (Set M)}
    (hcl : ∀ (g : G) (S : Set M), (g • ·) '' cl S = cl ((g • ·) '' S))
    {a : ι → M} {E C : Set M} (hC : IsRealCanonicalBase Ind G κ cl a E C) (g : G) :
    IsRealCanonicalBase Ind G κ cl ((g • ·) ∘ a) ((g • ·) '' E) ((g • ·) '' C) := by
  refine ⟨(IsTupleAmalgamationBase.congr_group hinv g).mpr hC.isTupleAmalgamationBase,
    (hcl g E) ▸ image_mono hC.subset_closure, fun B hB ↦ ?_, fun k ↦ ?_⟩
  · let B' := (g⁻¹ • ·) '' B
    have hB' : B' ⊆ cl E :=
      (inv_smul_image_smul' g (cl E)) ▸ image_mono (f := (g⁻¹ • ·)) ((hcl g E).symm ▸ hB)
    rw [range_comp, ← smul_image_inv_smul' g B, hinv g (range a) E B', hC.2.2.1 B' hB', ← hcl g B']
    refine ⟨fun h _ ⟨c, hc, hgc⟩ ↦ hgc ▸ mem_image_of_mem (g • ·) (h hc), fun h c hc ↦ ?_⟩
    obtain ⟨y, hy, hyc⟩ := h (mem_image_of_mem (g • ·) hc)
    exact (by simpa [inv_smul_smul] using congrArg (g⁻¹ • ·) hyc : y = c) ▸ hy
  · rw [show (k • ·) ∘ (g • ·) ∘ a = (g • ·) ∘ ((g⁻¹ * k * g) • ·) ∘ a from by
        ext i; simp [mul_smul],
      show (k • ·) '' ((g • ·) '' E) = (g • ·) '' (((g⁻¹ * k * g) • ·) '' E) from by
        ext x; simp [mem_image, mul_smul],
      AreParallel.congr_group hinv g, hC.2.2.2 (g⁻¹ * k * g)]
    exact ⟨fun hc ↦ by simpa [mul_assoc, smul_image_inv_smul'] using hc.conj g,
      fun hk ↦ by have h1 := hk.conj g⁻¹; rwa [inv_smul_image_smul' g C, inv_inv] at h1⟩

/-- Under supersimplicity, a real canonical base lies in `cl B₀` for finite `B₀ ⊆ E`. -/
theorem IsRealCanonicalBase.subset_closure_finite_of_isSupersimple
    (hind : IsAbstractIndependence Ind) (hsup : IsSupersimple Ind)
    {cl : ClosureOperator (Set M)} {a : ι → M} {E C : Set M}
    (ha : (range a).Finite) (hC : IsRealCanonicalBase Ind G κ cl a E C) :
    ∃ B₀ : Set M, B₀ ⊆ E ∧ B₀.Finite ∧ C ⊆ cl B₀ :=
  let ⟨B₀, hB₀sub, hB₀fin, hB₀Ind⟩ :=
    PaperLib.ModelTheory.TypesNIPSimple.hasFiniteLocalCharacter_iff.mp
      (hsup.hasFiniteLocalCharacter hind) (B := E) ha
  ⟨B₀, hB₀sub, hB₀fin, (hC.2.2.1 B₀ (hB₀sub.trans (cl.le_closure E))).mp hB₀Ind⟩

/-- Under supersimplicity and finiteness-preservation of `cl`, real canonical bases are finite. -/
theorem IsRealCanonicalBase.finite_of_isSupersimple
    (hind : IsAbstractIndependence Ind) (hsup : IsSupersimple Ind)
    {cl : ClosureOperator (Set M)} (hclfin : ∀ S : Set M, S.Finite → (cl S).Finite)
    {a : ι → M} {E C : Set M} (ha : (range a).Finite)
    (hC : IsRealCanonicalBase Ind G κ cl a E C) : C.Finite :=
  let ⟨B₀, _, hB₀fin, hCsub⟩ := hC.subset_closure_finite_of_isSupersimple hind hsup ha
  (hclfin B₀ hB₀fin).subset hCsub

/-- **Parallelism Invariance of Real Canonical Bases (Galois Closure)**. -/
theorem AreParallel.galoisDcl_realCanonicalBase_eq (hinv : IsGroupInvariant Ind G)
    {cl₁ cl₂ : ClosureOperator (Set M)} {a₁ : ι → M} {E₁ : Set M} {a₂ : ι → M} {E₂ : Set M}
    {C₁ C₂ : Set M} (hpar : AreParallel Ind G κ a₁ E₁ a₂ E₂)
    (hC₁ : IsRealCanonicalBase Ind G κ cl₁ a₁ E₁ C₁)
    (hC₂ : IsRealCanonicalBase Ind G κ cl₂ a₂ E₂ C₂) : galoisDcl G C₁ = galoisDcl G C₂ := by
  have hcb := (canonicalBase_eq_iff hpar.isTupleAmalgamationBase_left
    hpar.isTupleAmalgamationBase_right).mpr hpar
  refine galoisDcl_eq_iff_fixesPointwise_iff.mpr fun g ↦ ?_
  rw [← hC₁.2.2.2 g, ← smulCanonicalBase_eq_self_iff hinv g a₁ hC₁.isTupleAmalgamationBase,
    hcb, smulCanonicalBase_eq_self_iff hinv g a₂ hC₂.isTupleAmalgamationBase, hC₂.2.2.2 g]

/-- **Parallelism Invariance of Real Canonical Bases (`cl`-Closure)**. -/
theorem AreParallel.closure_realCanonicalBase_eq (hinv : IsGroupInvariant Ind G)
    {cl : ClosureOperator (Set M)} (hgal : ∀ S : Set M, galoisDcl G S ⊆ cl S)
    {a₁ : ι → M} {E₁ : Set M} {a₂ : ι → M} {E₂ : Set M} {C₁ C₂ : Set M}
    (hpar : AreParallel Ind G κ a₁ E₁ a₂ E₂)
    (hC₁ : IsRealCanonicalBase Ind G κ cl a₁ E₁ C₁)
    (hC₂ : IsRealCanonicalBase Ind G κ cl a₂ E₂ C₂) : cl C₁ = cl C₂ :=
  have hgalEq := hpar.galoisDcl_realCanonicalBase_eq hinv hC₁ hC₂
  have hsub : ∀ {X Y : Set M}, galoisDcl G X = galoisDcl G Y → cl X ⊆ cl Y := fun hXY ↦
    cl.le_closure_iff.mp (((galoisDcl G).le_closure _).trans (hXY ▸ hgal _))
  Subset.antisymm (hsub hgalEq) (hsub hgalEq.symm)

/-- **Parallelism Invariance of Real Canonical Bases**. -/
theorem AreParallel.realCanonicalBase_eq (hinv : IsGroupInvariant Ind G)
    {cl₁ cl₂ : ClosureOperator (Set M)} {a₁ : ι → M} {E₁ : Set M} {a₂ : ι → M} {E₂ : Set M}
    {C₁ C₂ : Set M} (hpar : AreParallel Ind G κ a₁ E₁ a₂ E₂)
    (hC₁ : IsRealCanonicalBase Ind G κ cl₁ a₁ E₁ C₁)
    (hC₂ : IsRealCanonicalBase Ind G κ cl₂ a₂ E₂ C₂)
    (hc₁ : (galoisDcl G).IsClosed C₁) (hc₂ : (galoisDcl G).IsClosed C₂) : C₁ = C₂ :=
  hc₁.closure_eq.symm.trans
    ((hpar.galoisDcl_realCanonicalBase_eq hinv hC₁ hC₂).trans hc₂.closure_eq)

/-- Stabilizer equivalence for real canonical bases. -/
theorem IsRealCanonicalBase.fixesPointwise_iff_areParallel {cl : ClosureOperator (Set M)}
    {a : ι → M} {E C : Set M} (hC : IsRealCanonicalBase Ind G κ cl a E C) (g : G) :
    FixesPointwise g C ↔ AreParallel Ind G κ a E ((g • ·) ∘ a) ((g • ·) '' E) :=
  (hC.2.2.2 g).symm

/-- Setwise stabilization of a real canonical base from parallelism stabilization. -/
theorem IsRealCanonicalBase.smul_image_eq_of_areParallel {cl : ClosureOperator (Set M)}
    {a : ι → M} {E C : Set M} (hC : IsRealCanonicalBase Ind G κ cl a E C) {g : G}
    (hpar : AreParallel Ind G κ a E ((g • ·) ∘ a) ((g • ·) '' E)) : (g • ·) '' C = C :=
  ((hC.2.2.2 g).mp hpar).image_eq

/-- Parallelism stabilization from pointwise stabilization of a real canonical base. -/
theorem IsRealCanonicalBase.areParallel_of_fixesPointwise {cl : ClosureOperator (Set M)}
    {a : ι → M} {E C : Set M} (hC : IsRealCanonicalBase Ind G κ cl a E C)
    {g : G} (hg : FixesPointwise g C) :
    AreParallel Ind G κ a E ((g • ·) ∘ a) ((g • ·) '' E) := (hC.2.2.2 g).mpr hg

/-- **Amalgamation-Base Compatibility**: direct common non-forking extension over a tuple
`κ`-amalgamation base `E`. -/
theorem IsTupleAmalgamationBase.hasCommonNonForkingExtension (hbm : IsBaseMonotone Ind)
    {E : Set M} (hE : IsTupleAmalgamationBase Ind G κ E) {E₁ E₂ : Set M} {a₁ a₂ : ι → M}
    (hE₁ : #E₁ < κ) (hE₂ : #E₂ < κ) (ha₁ : #(range a₁) < κ) (ha₂ : #(range a₂) < κ)
    (hEE₁ : E ⊆ E₁) (hEE₂ : E ⊆ E₂) (hInd₁₂ : Ind E₁ E₂ E)
    (hInd₁ : Ind (range a₁) E₁ E) (hInd₂ : Ind (range a₂) E₂ E)
    (horb : ∃ g : G, FixesPointwise g E ∧ (g • ·) ∘ a₁ = a₂) :
    HasCommonNonForkingExtension Ind G a₁ E₁ a₂ E₂ :=
  let ⟨a_star, g₁, g₂, hg₁, hg₂, ha₁_eq, ha₂_eq, hInd_star⟩ :=
    hE.amalgamate hE₁ hE₂ ha₁ ha₂ hInd₁₂ hInd₁ hInd₂ horb
  ⟨a_star, ⟨g₁, hg₁.mono subset_union_right, ha₁_eq⟩, ⟨g₂, hg₂.mono subset_union_right, ha₂_eq⟩,
    hbm hInd_star hEE₁ (subset_union_left.trans subset_union_left),
    hbm hInd_star hEE₂ (subset_union_right.trans subset_union_left)⟩

/-- Equality of canonical bases over tuple amalgamation bases extending a common base `E`. -/
theorem IsTupleAmalgamationBase.canonicalBase_eq (hbm : IsBaseMonotone Ind) {E : Set M}
    (hE : IsTupleAmalgamationBase Ind G κ E) {E₁ E₂ : Set M} {a₁ a₂ : ι → M}
    (hE₁base : IsTupleAmalgamationBase Ind G κ E₁) (hE₂base : IsTupleAmalgamationBase Ind G κ E₂)
    (hE₁ : #E₁ < κ) (hE₂ : #E₂ < κ) (ha₁ : #(range a₁) < κ) (ha₂ : #(range a₂) < κ)
    (hEE₁ : E ⊆ E₁) (hEE₂ : E ⊆ E₂) (hInd₁₂ : Ind E₁ E₂ E)
    (hInd₁ : Ind (range a₁) E₁ E) (hInd₂ : Ind (range a₂) E₂ E)
    (horb : ∃ g : G, FixesPointwise g E ∧ (g • ·) ∘ a₁ = a₂) :
    canonicalBase Ind G κ a₁ E₁ = canonicalBase Ind G κ a₂ E₂ :=
  (canonicalBase_eq_iff hE₁base hE₂base).mpr ⟨hE₁base, hE₂base, Relation.EqvGen.rel _ _ ⟨hE₁base,
    hE₂base, hE.hasCommonNonForkingExtension hbm hE₁ hE₂ ha₁ ha₂ hEE₁ hEE₂ hInd₁₂ hInd₁ hInd₂ horb⟩⟩

/-- Existence of a `κ`-small tuple amalgamation base `E ⊇ A` and non-forking realization `b`. -/
theorem IsTupleSimpleForkingSystem.exists_amalgamationBase_nonForking
    (hsys : IsTupleSimpleForkingSystem Ind G κ) {a : ι → M} {A : Set M}
    (ha : (range a).Finite) (hA : #A < κ) :
    ∃ (E : Set M) (b : ι → M) (g : G), A ⊆ E ∧ #E < κ ∧ #(range b) < κ ∧
      IsTupleAmalgamationBase Ind G κ E ∧ FixesPointwise g A ∧ (g • ·) ∘ a = b ∧
      Ind (range b) E A := by
  obtain ⟨E, hAE, hEκ, hEbase⟩ := hsys.existsSmallTupleAmalgamationBase A hA
  obtain ⟨g, hgfix, hgInd⟩ := hsys.hasSmallFiniteExtension (range a) E A ha hEκ hA
  let b : ι → M := (g • ·) ∘ a; have hbrng : range b = (g • ·) '' range a := range_comp (g • ·) a
  exact ⟨E, b, g, hAE, hEκ, (Cardinal.lt_aleph0_iff_finite.mpr (hbrng ▸ ha.image _)).trans_le
    hsys.aleph0_le, hEbase, hgfix, rfl, hbrng ▸ hgInd⟩

/-- Extending `(a, E₀)` over `A ⊇ E₀` to a `κ`-small tuple amalgamation base `E ⊇ A` preserves
non-forking over `E₀` and the canonical base. -/
theorem IsTupleSimpleForkingSystem.exists_amalgamationBase_nonForking_canonicalBase_eq
    (hsys : IsTupleSimpleForkingSystem Ind G κ) {a : ι → M} {A E₀ : Set M}
    (ha : (range a).Finite) (hA : #A < κ) (hE₀A : E₀ ⊆ A)
    (hE₀base : IsTupleAmalgamationBase Ind G κ E₀) (hInd₀ : Ind (range a) A E₀) :
    ∃ (E : Set M) (b : ι → M) (g : G), A ⊆ E ∧ #E < κ ∧ #(range b) < κ ∧
      IsTupleAmalgamationBase Ind G κ E ∧ FixesPointwise g A ∧ (g • ·) ∘ a = b ∧
      Ind (range b) E E₀ ∧ canonicalBase Ind G κ b E = canonicalBase Ind G κ a E₀ := by
  obtain ⟨E, b, g, hAE, hEκ, hbκ, hEbase, hgfix, hgb, hIndbA⟩ :=
    hsys.exists_amalgamationBase_nonForking ha hA
  have hgfixE₀ := hgfix.mono hE₀A
  have hIndbA₀ : Ind (range b) A E₀ := by
    have h1 := (hsys.isGroupInvariant g (range a) A E₀).mpr hInd₀
    rwa [← range_comp, hgb, hgfix.image_eq, hgfixE₀.image_eq] at h1
  have hIndbE₀ := hsys.isAbstractIndependence.right_trans hE₀A hAE hIndbA₀ hIndbA
  have hpar₁ := areParallel_of_subset_ind hsys.isAbstractIndependence hEbase hE₀base
    (hE₀A.trans hAE) hIndbE₀
  have hpar₂ : AreParallel Ind G κ a E₀ b E₀ := by
    have h := AreParallel.of_fixesPointwise hsys.isAbstractIndependence hE₀base a hgfixE₀
    rwa [hgb, hgfixE₀.image_eq] at h
  exact ⟨E, b, g, hAE, hEκ, hbκ, hEbase, hgfix, hgb, hIndbE₀,
    (canonicalBase_eq_iff hEbase hE₀base).mpr (areParallel_trans hpar₁ (areParallel_symm hpar₂))⟩

end RealCanonicalBaseLemmas

end CanonicalBases

/-! ### 2. Concrete First-Order Models, Rank Witnesses, and Separations -/

section ModelsAndWitnesses

attribute [local instance] FirstOrder.Language.emptyStructure

open scoped PaperLib.FirstOrder.Language.AutGroup

universe u v u₁ w

/-- First-order automorphism group of an `L`-structure `M` as a subgroup of `Equiv.Perm M`. -/
@[expose] def autSubgroup (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    Subgroup (Equiv.Perm M) where
  carrier := { σ : Equiv.Perm M |
    (∀ {n} (f : L.Functions n) (x), σ (Structure.funMap f x) = Structure.funMap f (σ ∘ x)) ∧
    (∀ {n} (r : L.Relations n) (x), Structure.RelMap r (σ ∘ x) ↔ Structure.RelMap r x) }
  one_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩
  mul_mem' {σ τ} hσ hτ :=
    ⟨fun f x ↦ by change σ (τ (Structure.funMap f x)) = _; rw [hτ.1, hσ.1]; rfl,
     fun r x ↦ (hσ.2 r (τ ∘ x)).trans (hτ.2 r x)⟩
  inv_mem' {σ} hσ :=
    ⟨fun f x ↦ σ.injective (by
      change σ (σ.symm (Structure.funMap f x)) = σ (Structure.funMap f (σ.symm ∘ x))
      rw [σ.apply_symm_apply, hσ.1]; congr 1; ext i; exact (σ.apply_symm_apply (x i)).symm),
     fun r x ↦ by simpa [Function.comp_def] using (hσ.2 r (σ.symm ∘ x)).symm⟩

/-- Membership characterization for `autSubgroup L M`. -/
theorem mem_autSubgroup_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {σ : Equiv.Perm M} : σ ∈ autSubgroup L M ↔
      (∀ {n} (f : L.Functions n) (x), σ (Structure.funMap f x) = Structure.funMap f (σ ∘ x)) ∧
      (∀ {n} (r : L.Relations n) (x), Structure.RelMap r (σ ∘ x) ↔ Structure.RelMap r x) := Iff.rfl

/-- Canonical group isomorphism identifying `autSubgroup L M` with `M ≃[L] M`. -/
@[expose] def autSubgroupMulEquiv (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    autSubgroup L M ≃* (M ≃[L] M) where
  toFun σ := { toEquiv := σ.1, map_fun' := σ.2.1, map_rel' := σ.2.2 }
  invFun σ := ⟨σ.toEquiv, ⟨σ.map_fun, σ.map_rel⟩⟩
  left_inv _ := Subtype.ext (Equiv.ext fun _ ↦ rfl)
  right_inv _ := Language.Equiv.ext fun _ ↦ rfl
  map_mul' _ _ := Language.Equiv.ext fun _ ↦ rfl

/-- Evaluation of `autSubgroupMulEquiv L M σ` coincides with the underlying permutation. -/
@[simp, grind =] theorem autSubgroupMulEquiv_apply {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (σ : autSubgroup L M) (x : M) :
    autSubgroupMulEquiv L M σ x = (σ : Equiv.Perm M) x := rfl

/-- Coercion of `(autSubgroupMulEquiv L M).symm σ` coincides with `σ`. -/
@[simp, grind =] theorem autSubgroupMulEquiv_symm_coe {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (σ : M ≃[L] M) (x : M) :
    (((autSubgroupMulEquiv L M).symm σ : autSubgroup L M) : Equiv.Perm M) x = σ x := rfl

/-- In `Language.empty`, every permutation of `M` belongs to `autSubgroup Language.empty M`. -/
theorem mem_autSubgroup_empty (M : Type w) [Language.empty.Structure M] (σ : Equiv.Perm M) :
    σ ∈ autSubgroup Language.empty M := ⟨fun f ↦ Empty.elim f, fun r ↦ Empty.elim r⟩

private def permToEmptyEquiv {M : Type w} [Language.empty.Structure M] (σ : Equiv.Perm M) :
    M ≃[Language.empty] M where
  toEquiv := σ; map_fun' f := Empty.elim f; map_rel' r := Empty.elim r

private theorem exists_perm_fixes_equiv {U : Type w} {S₁ S₂ F : Set U}
    (hS₁ : S₁.Finite) (hDisj₁ : Disjoint S₁ F) (hDisj₂ : Disjoint S₂ F) (e : S₁ ≃ S₂) :
    ∃ σ : Equiv.Perm U, FixesPointwise σ F ∧ ∀ x : S₁, σ x.1 = (e x).1 := by
  classical
  let g₁ : {x : ↥Fᶜ // x.1 ∈ S₁} ≃ S₁ := ⟨fun x ↦ ⟨x.1.1, x.2⟩,
    fun x ↦ ⟨⟨x.1, Set.disjoint_left.mp hDisj₁ x.2⟩, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let g₂ : S₂ ≃ {x : ↥Fᶜ // x.1 ∈ S₂} := ⟨fun y ↦ ⟨⟨y.1, Set.disjoint_left.mp hDisj₂ y.2⟩, y.2⟩,
    fun y ↦ ⟨y.1.1, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have := hS₁.to_subtype; have : Finite {x : ↥Fᶜ // x.1 ∈ S₁} := Finite.of_equiv S₁ g₁.symm
  refine ⟨((g₁.trans e).trans g₂).extendSubtype.extendDomain (Equiv.refl ↥Fᶜ),
    fun c hc ↦ Equiv.Perm.extendDomain_apply_not_subtype _ _ (not_not.mpr hc), fun x ↦ ?_⟩
  have hx : x.1 ∈ Fᶜ := Set.disjoint_left.mp hDisj₁ x.2
  rw [Equiv.Perm.extendDomain_apply_subtype _ _ hx]
  simp [g₁, g₂, Equiv.extendSubtype_apply_of_mem]

private noncomputable def setFinsetCardEquiv {U K : Type*} {S₁ : Set U} (hS₁ : S₁.Finite)
    (T₀ : Finset K) (f : K → U) (hf : Function.Injective f) (hcard : T₀.card = hS₁.toFinset.card) :
    S₁ ≃ ↥(f '' (T₀ : Set K)) :=
  ((Equiv.subtypeEquivRight fun _ ↦ hS₁.mem_toFinset.symm).trans
    (hS₁.toFinset.equivOfCardEq hcard.symm)).trans
    ((Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe).trans (Equiv.Set.image f (T₀ : Set K) hf))

private theorem exists_perm_fixes_disjoint {U : Type w} {S₁ K F : Set U}
    (hS₁ : S₁.Finite) (hK : K.Finite) (hFc : Fᶜ.Infinite) (hDisjF : Disjoint S₁ F) :
    ∃ σ : Equiv.Perm U, FixesPointwise σ F ∧ Disjoint (σ '' S₁) K := by
  classical
  have : Infinite ↥(Fᶜ \ (S₁ ∪ K)) := (hFc.sdiff (hS₁.union hK)).to_subtype
  obtain ⟨T₀, hT₀⟩ := Infinite.exists_subset_card_eq ↥(Fᶜ \ (S₁ ∪ K)) hS₁.toFinset.card
  let e := setFinsetCardEquiv hS₁ T₀ Subtype.val Subtype.coe_injective hT₀
  let S₂ : Set U := Subtype.val '' (T₀ : Set ↥(Fᶜ \ (S₁ ∪ K)))
  have hD₂ : Disjoint S₂ F := Set.disjoint_left.mpr fun _ ⟨u, _, hu⟩ ↦ hu ▸ u.2.1
  obtain ⟨σ, hfix, hmap⟩ := exists_perm_fixes_equiv hS₁ hDisjF hD₂ e
  refine ⟨σ, hfix, Set.disjoint_left.mpr fun _ ⟨x, hx, hy⟩ hyK ↦ ?_⟩
  obtain ⟨u, _, hu⟩ := (e ⟨x, hx⟩).2
  exact u.2.2 (Or.inr ((hu.trans ((hmap ⟨x, hx⟩).symm.trans hy)) ▸ hyK))

private def permDiffEquiv {U : Type w} {a₁ a₂ C₁ C₂ : Set U} (g : Equiv.Perm U)
    (hga : (g • ·) '' a₁ = a₂) (hC : ∀ x ∈ a₁, x ∈ C₁ ↔ g x ∈ C₂) :
    ↥(a₁ \ C₁) ≃ ↥(a₂ \ C₂) where
  toFun x := ⟨g x.1, hga ▸ ⟨x.1, x.2.1, rfl⟩, fun h ↦ x.2.2 ((hC x.1 x.2.1).mpr h)⟩
  invFun y :=
    let hx' : g.symm y.1 ∈ a₁ := by
      obtain ⟨x, _, hgx⟩ := Eq.mp (congrArg (y.1 ∈ ·) hga.symm) y.2.1
      change g x = y.1 at hgx; rwa [← hgx, g.symm_apply_apply]
    ⟨g.symm y.1, hx', fun hx ↦ y.2.2 (by have h := (hC _ hx').mp hx; rwa [g.apply_symm_apply] at h)⟩
  left_inv x := Subtype.ext (g.symm_apply_apply x.1)
  right_inv y := Subtype.ext (g.apply_symm_apply y.1)

private theorem exists_perm_amalgamate_tuples {U : Type w} [Infinite U] {ι : Type u₁}
    {a₁ a₂ : ι → U} {E₁ E₂ C₁ C₂ K_all : Set U}
    (ha₁ : (range a₁).Finite) (ha₂ : (range a₂).Finite) (hKa : K_all.Finite)
    (hE₁ : E₁ ⊆ K_all) (hE₂ : E₂ ⊆ K_all)
    (hD₁ : Disjoint (range a₁ \ C₁) E₁) (hD₂ : Disjoint (range a₂ \ C₂) E₂)
    (g : Equiv.Perm U) (hga : (g • ·) ∘ a₁ = a₂) (hC : ∀ x ∈ range a₁, x ∈ C₁ ↔ g x ∈ C₂)
    (hmatch : ∀ i, a₁ i ∈ C₁ → a₁ i ∈ E₁ ∧ a₂ i ∈ E₂ ∧ g (a₁ i) = a₁ i) :
    ∃ (T : Set U) (g₁ g₂ : Equiv.Perm U), Disjoint T K_all ∧
      FixesPointwise g₁ E₁ ∧ FixesPointwise g₂ E₂ ∧ (g₁ • ·) ∘ a₁ = (g₂ • ·) ∘ a₂ ∧
      ∀ i, (a₁ i ∈ C₁ → ((g₁ • ·) ∘ a₁) i = a₁ i) ∧ (a₁ i ∉ C₁ → ((g₁ • ·) ∘ a₁) i ∈ T) := by
  classical
  let S₁ := range a₁ \ C₁; let S₂ := range a₂ \ C₂
  have hS₁ : S₁.Finite := ha₁.subset sdiff_subset; have hS₂ : S₂.Finite := ha₂.subset sdiff_subset
  have : Infinite ↥K_allᶜ := hKa.infinite_compl.to_subtype
  obtain ⟨T₀, hT₀⟩ := Infinite.exists_subset_card_eq ↥K_allᶜ hS₁.toFinset.card
  let T : Set U := Subtype.val '' (T₀ : Set ↥K_allᶜ)
  have hTdisj : Disjoint T K_all := Set.disjoint_left.mpr fun _ ⟨u, _, hu⟩ ↦ hu ▸ u.2
  let e₁ : ↥S₁ ≃ T := setFinsetCardEquiv hS₁ T₀ Subtype.val Subtype.coe_injective hT₀
  let e₁₂ : ↥S₁ ≃ ↥S₂ := permDiffEquiv g (by rw [← hga, range_comp]) hC
  obtain ⟨g₁, hg₁f, hg₁m⟩ := exists_perm_fixes_equiv hS₁ hD₁ (hTdisj.mono_right hE₁) e₁
  obtain ⟨g₂, hg₂f, hg₂m⟩ := exists_perm_fixes_equiv hS₂ hD₂ (hTdisj.mono_right hE₂)
    (e₁₂.symm.trans e₁)
  refine ⟨T, g₁, g₂, hTdisj, hg₁f, hg₂f, funext fun i ↦ ?_, fun i ↦ ⟨fun hiC ↦ ?_, fun hiC ↦ ?_⟩⟩
  · change g₁ (a₁ i) = g₂ (a₂ i); by_cases haC : a₁ i ∈ C₁
    · obtain ⟨h1, h2, h3⟩ := hmatch i haC
      rw [← Equiv.Perm.smul_def, hg₁f _ h1, ← Equiv.Perm.smul_def, hg₂f _ h2, ← congrFun hga i]
      exact h3.symm
    · have hga_i : a₂ i = g (a₁ i) := (congrFun hga i).symm
      have hx₁ : a₁ i ∈ S₁ := ⟨mem_range_self i, haC⟩
      have hx₂ : a₂ i ∈ S₂ := ⟨mem_range_self i, fun hm ↦
        haC ((hC (a₁ i) (mem_range_self i)).mpr (hga_i ▸ hm))⟩
      have hinv : e₁₂.symm ⟨a₂ i, hx₂⟩ = ⟨a₁ i, hx₁⟩ := e₁₂.symm_apply_eq.mpr (Subtype.ext hga_i)
      rw [hg₁m ⟨a₁ i, hx₁⟩, hg₂m ⟨a₂ i, hx₂⟩, Equiv.trans_apply, hinv]
  · exact hg₁f (a₁ i) (hmatch i hiC).1
  · change g₁ (a₁ i) ∈ T; rw [hg₁m ⟨a₁ i, ⟨mem_range_self i, hiC⟩⟩]
    exact (e₁ ⟨a₁ i, ⟨mem_range_self i, hiC⟩⟩).2

/-- Every finite subset of an infinite set is a tuple amalgamation base for
`disjointIndependence`. -/
theorem isTupleAmalgamationBase_disjointIndependence {U : Type w} [Infinite U] {A : Set U}
    (hA : A.Finite) :
    IsTupleAmalgamationBase (disjointIndependence (U := U)) (Equiv.Perm U) Cardinal.aleph0 A := by
  intro ι B C a₁ a₂ hB hC ha₁ ha₂ _ ha₁B ha₂C ⟨g, hgfix, hga⟩
  have hfin : ∀ {S : Set U}, #S < Cardinal.aleph0 → S.Finite := fun h ↦
    Set.finite_coe_iff.mp (Cardinal.lt_aleph0_iff_finite.mp h)
  obtain ⟨T, g₁, g₂, hTdisj, hg₁f, hg₂f, hEq, hspec⟩ := exists_perm_amalgamate_tuples
    (hfin ha₁) (hfin ha₂) ((hA.union (hfin hB)).union (hfin hC)) subset_union_left
    (union_subset (subset_union_left.trans subset_union_left) subset_union_right)
    (Set.disjoint_left.mpr fun _ ⟨h1, hA'⟩ hAB ↦ hAB.elim hA' fun hB' ↦ hA' (ha₁B ⟨h1, hB'⟩))
    (Set.disjoint_left.mpr fun _ ⟨h2, hA'⟩ hAC ↦ hAC.elim hA' fun hC' ↦ hA' (ha₂C ⟨h2, hC'⟩))
    g hga (fun x _ ↦ ⟨fun hxA ↦ (show g x = x from hgfix x hxA).symm ▸ hxA,
      fun hgxA ↦ g.injective (show g (g x) = g x from hgfix (g x) hgxA) ▸ hgxA⟩)
    (fun i haA ↦ ⟨Or.inl haA, Or.inl (by
      rw [← congrFun hga i]; change g (a₁ i) ∈ A; rwa [show g (a₁ i) = a₁ i from hgfix _ haA]),
      hgfix (a₁ i) haA⟩)
  refine ⟨(g₁ • ·) ∘ a₁, g₁, g₂, hg₁f, hg₂f, rfl, hEq.symm, fun z ⟨⟨i, hi⟩, hzBC⟩ ↦ ?_⟩
  by_cases haA : a₁ i ∈ A
  · rw [← hi, (hspec i).1 haA]; exact haA
  · exact (Set.disjoint_left.mp hTdisj (hi ▸ (hspec i).2 haA)
      (hzBC.elim (fun h ↦ Or.inl (Or.inr h)) Or.inr)).elim

/-- Every finite subset of an infinite set is an amalgamation base for `disjointIndependence`. -/
theorem isAmalgamationBase_disjointIndependence {U : Type w} [Infinite U] {A : Set U}
    (hA : A.Finite) : IsAmalgamationBase (disjointIndependence (U := U)) (Equiv.Perm U)
      Cardinal.aleph0 A := (isTupleAmalgamationBase_disjointIndependence hA).isAmalgamationBase

/-- `disjointIndependence` with `Equiv.Perm U` forms a tuple simple forking system over `ℵ₀`. -/
theorem isTupleSimpleForkingSystem_disjointIndependence {U : Type w} [Infinite U] :
    IsTupleSimpleForkingSystem (disjointIndependence (U := U)) (Equiv.Perm U)
      Cardinal.aleph0 := by
  refine ⟨le_rfl, isAbstractIndependence_disjointIndependence, isNormal_disjointIndependence,
    fun g A B C ↦ ⟨fun h x ⟨hxA, hxB⟩ ↦ ?_, ?_⟩, fun A₀ B C hA₀ hB hC ↦ ?_, fun B hB ↦ ?_⟩
  · obtain ⟨c, hc, hgc⟩ := h ⟨⟨x, hxA, rfl⟩, ⟨x, hxB, rfl⟩⟩; exact (g.injective hgc) ▸ hc
  · rintro h y ⟨⟨a, ha, rfl⟩, ⟨b, hb, hgab⟩⟩; exact ⟨a, h ⟨ha, (g.injective hgab) ▸ hb⟩, rfl⟩
  · rw [Cardinal.lt_aleph0_iff_finite] at hB hC
    obtain ⟨σ, hfix, hdisj⟩ := exists_perm_fixes_disjoint (hA₀.subset sdiff_subset) hB
      (Set.Finite.infinite_compl hC) disjoint_sdiff_self_left
    refine ⟨σ, hfix, fun y ⟨⟨x, hx, hy⟩, hyB⟩ ↦ ?_⟩; change σ x = y at hy; by_cases hxC : x ∈ C
    · have hfx : σ x = x := hfix x hxC; rwa [← hy, hfx]
    · exact (Set.disjoint_left.mp hdisj ⟨x, ⟨hx, hxC⟩, hy⟩ hyB).elim
  · rw [Cardinal.lt_aleph0_iff_finite] at hB
    exact ⟨B, subset_rfl, Cardinal.lt_aleph0_iff_finite.mpr hB,
      isTupleAmalgamationBase_disjointIndependence hB⟩

/-- `disjointIndependence` with `Equiv.Perm U` forms a simple forking system over `ℵ₀`. -/
theorem isSimpleForkingSystem_disjointIndependence {U : Type w} [Infinite U] :
    IsSimpleForkingSystem (disjointIndependence (U := U)) (Equiv.Perm U) Cardinal.aleph0 :=
  (isTupleSimpleForkingSystem_disjointIndependence (U := U)).toIsSimpleForkingSystem

/-- `disjointIndependence` is always supersimple. -/
theorem isSupersimple_disjointIndependence {U : Type w} :
    IsSupersimple (disjointIndependence (U := U)) := by
  intro A B _ ⟨C, _, hchain⟩
  have hpick : ∀ n : ℕ, ∃ x ∈ A, x ∈ C (n + 1) ∧ x ∉ C n := fun n ↦ by_contra fun hall ↦
    (hchain n).2 fun x ⟨hxA, hx1⟩ ↦ by_contra fun hx0 ↦ hall ⟨x, hxA, hx1, hx0⟩
  let seq : ℕ → U := fun n ↦ Classical.choose (hpick n)
  have hCmono : ∀ {m n : ℕ}, m ≤ n → C m ⊆ C n := fun hle ↦ by
    induction hle with | refl => exact subset_rfl | step _ ih => exact ih.trans (hchain _).1
  have hinj : Function.Injective seq := fun m n hEq ↦ by_contra fun hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm : seq m ∈ C n := hCmono hlt (Classical.choose_spec (hpick m)).2.1
      rw [hEq] at hm; exact (Classical.choose_spec (hpick n)).2.2 hm
    · have hn : seq n ∈ C m := hCmono hgt (Classical.choose_spec (hpick n)).2.1
      rw [← hEq] at hn; exact (Classical.choose_spec (hpick m)).2.2 hn
  exact ‹A.Finite›.not_infinite
    (Set.infinite_of_injective_forall_mem hinj fun n ↦ (Classical.choose_spec (hpick n)).1)

/-- Exact `SU`-rank formula for `disjointIndependence`: `SU(A / B) = (A \ B).ncard`. -/
theorem hasSURank_disjointIndependence {U : Type w} {A B : Set U} (hA : A.Finite) :
    HasSURank (disjointIndependence (U := U)) A B ((A \ B).ncard : Ordinal.{w}) := by
  have hmain : ∀ (n : ℕ) (B' : Set U), (A \ B').ncard = n →
      HasSURank (disjointIndependence (U := U)) A B' (n : Ordinal.{w}) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro B' hn; rcases eq_or_ne n 0 with rfl | hn0
      · refine ⟨(suRankGe_zero _ _ _).mpr trivial, fun hge ↦ ?_⟩
        rcases (suRankGe_add_one _ _ _ _).mp hge with ⟨C, _, hfork, _⟩
        exact hfork fun x ⟨hxA, _⟩ ↦ by_contra fun hxB ↦ (Set.notMem_empty x)
          ((Set.ncard_eq_zero (hA.subset sdiff_subset)).mp hn ▸ ⟨hxA, hxB⟩)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        obtain ⟨x, hxA, hxB⟩ := Set.nonempty_of_ncard_ne_zero (hn ▸ Nat.succ_ne_zero k)
        have hxCard : (A \ insert x B').ncard = k := by
          have hEq : insert x (A \ insert x B') = A \ B' := by
            ext y; by_cases hy : y = x <;> simp [hy, hxA, hxB]
          have hnc := Set.ncard_insert_of_notMem
            (fun (h : x ∈ A \ insert x B') ↦ h.2 (Set.mem_insert x B')) (hA.subset sdiff_subset)
          rw [hEq, hn] at hnc; exact Nat.succ_inj.mp hnc.symm
        refine ⟨(suRankGe_add_one _ _ _ _).mpr ⟨insert x B', Set.subset_insert x B',
          fun hInd ↦ hxB (hInd ⟨hxA, Set.mem_insert x B'⟩),
          (ih k (Nat.lt_succ_self k) (insert x B') hxCard).1⟩, fun hge ↦ ?_⟩
        rcases (suRankGe_add_one _ _ _ _).mp hge with ⟨C, hBC, hfork, hC⟩
        obtain ⟨y, ⟨hyA, hyB⟩, hyC⟩ : ∃ y ∈ A \ B', y ∈ C := by_contra fun hall ↦
          hfork fun y ⟨hyA, hyC⟩ ↦ by_contra fun hyB ↦ hall ⟨y, ⟨hyA, hyB⟩, hyC⟩
        have hlt : (A \ C).ncard < k + 1 := by
          rw [← Nat.succ_eq_add_one, ← hn]; exact Set.ncard_lt_ncard
            ⟨Set.sdiff_subset_sdiff_right hBC, fun hrev ↦ (hrev ⟨hyA, hyB⟩).2 hyC⟩
            (hA.subset sdiff_subset)
        exact (ih (A \ C).ncard hlt C rfl).2 <| hC.mono_rank
          isAbstractIndependence_disjointIndependence.isBaseMonotone <| by
            rw [Nat.cast_succ]
            exact add_le_add (Nat.cast_le (α := Ordinal.{w}).mpr (Nat.lt_succ_iff.mp hlt)) le_rfl
  exact hmain (A \ B).ncard B rfl

/-- In `Equiv.Perm U`, every subset with infinite complement is `galoisDcl`-closed. -/
theorem galoisDcl_perm_eq_self {U : Type w} {C : Set U} (hC : Cᶜ.Infinite) :
    galoisDcl (Equiv.Perm U) C = C := by
  classical
  refine Subset.antisymm (fun x hx ↦ by_contra fun hxC ↦ ?_)
    ((galoisDcl (Equiv.Perm U)).le_closure C)
  obtain ⟨y, hy⟩ := (hC.sdiff (Set.finite_singleton x)).nonempty
  have hmov := hx (Equiv.swap x y) fun c hc ↦
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ hxC (h ▸ hc)) (fun h ↦ hy.1 (h ▸ hc))
  rw [Equiv.Perm.smul_def, Equiv.swap_apply_left] at hmov; exact hy.2 hmov

/-- In `disjointIndependence`, the real canonical base of `(a, E)` (for `range a` and `E`
finite) relative to `ClosureOperator.id (Set U)` is `range a ∩ E`. -/
theorem isRealCanonicalBase_disjointIndependence {U : Type w} [Infinite U] {ι : Type u₁}
    (a : ι → U) {E : Set U} (ha : (range a).Finite) (hE : E.Finite) :
    IsRealCanonicalBase (disjointIndependence (U := U)) (Equiv.Perm U) Cardinal.aleph0
      (ClosureOperator.id (Set U)) a E (range a ∩ E) := by
  have hEbase := isTupleAmalgamationBase_disjointIndependence hE
  refine ⟨hEbase, inter_subset_right,
    fun B _ ↦ ⟨fun h _ ⟨hxa, hxE⟩ ↦ h ⟨hxa, hxE⟩, fun h _ ⟨hxa, hxE⟩ ↦ h ⟨hxa, hxE⟩⟩,
    fun g ↦ ⟨fun hpar ↦ ?_, fun hg ↦ ?_⟩⟩
  · let Q (p : (ι → U) × Set U) : Prop := ∀ i : ι, a i ∈ E → p.1 i = a i ∧ p.1 i ∈ p.2
    have hstep : ∀ {p q : (ι → U) × Set U}, HasCommonNonForkingExtension
        (disjointIndependence (U := U)) (Equiv.Perm U) p.1 p.2 q.1 q.2 → Q p → Q q := by
      rintro p q ⟨a_star, ⟨g₁, hg₁, ha₁⟩, ⟨g₂, hg₂, ha₂⟩, _, hInd₂⟩ hp i hiE
      obtain ⟨hpi, hpmem⟩ := hp i hiE
      have ha_star_i : a_star i = a i := by
        have h1 : g₁ (p.1 i) = a_star i := congrFun ha₁ i
        rw [← h1, ← Equiv.Perm.smul_def, hg₁ (p.1 i) hpmem, hpi]
      have hmem_q : a_star i ∈ q.2 := hInd₂ ⟨mem_range_self i, Or.inl (ha_star_i ▸ hpi ▸ hpmem)⟩
      have hqi : q.1 i = a_star i :=
        g₂.injective ((congrFun ha₂ i).trans (hg₂ (a_star i) hmem_q).symm)
      exact ⟨hqi.trans ha_star_i, hqi ▸ hmem_q⟩
    have hQ : Q ((g • ·) ∘ a, (g • ·) '' E) :=
      (Relation.EqvGen.recOn (motive := fun p q _ ↦ Q p ↔ Q q) hpar.2.2
        (fun _ _ ⟨_, _, a_s, h1, h2, hI1, hI2⟩ ↦ ⟨hstep ⟨a_s, h1, h2, hI1, hI2⟩,
          hstep ⟨a_s, h2, h1, by rwa [union_comm], by rwa [union_comm]⟩⟩)
        (fun _ ↦ Iff.rfl) (fun _ _ _ ih ↦ ih.symm) fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂).mp
        fun i hiE ↦ ⟨rfl, hiE⟩
    rintro x ⟨⟨i, rfl⟩, hiE⟩; exact (hQ i hiE).1
  · have hEgbase := isTupleAmalgamationBase_disjointIndependence (hE.image g)
    obtain ⟨T, g₁, g₂, hTdisj, hg₁f, hg₂f, hEq, hspec⟩ := exists_perm_amalgamate_tuples ha
      (by rw [range_comp]; exact ha.image g) (hE.union (hE.image g)) subset_union_left
      subset_union_right disjoint_sdiff_self_left disjoint_sdiff_self_left g rfl
      (fun x _ ↦ ⟨fun hxE ↦ ⟨x, hxE, rfl⟩, fun ⟨_, hyE, hgy⟩ ↦ g.injective hgy ▸ hyE⟩)
      (fun i hiE ↦ ⟨hiE, ⟨a i, hiE, rfl⟩, hg (a i) ⟨mem_range_self i, hiE⟩⟩)
    refine ⟨hEbase, hEgbase, Relation.EqvGen.rel _ _ ⟨hEbase, hEgbase,
      ⟨(g₁ • ·) ∘ a, ⟨g₁, hg₁f, rfl⟩, ⟨g₂, hg₂f, hEq.symm⟩, ?_, ?_⟩⟩⟩
    · rintro z ⟨⟨i, rfl⟩, hzK⟩; exact (Classical.em (a i ∈ E)).elim
        (fun haE ↦ by rwa [(hspec i).1 haE])
        fun haE ↦ (Set.disjoint_left.mp hTdisj ((hspec i).2 haE) hzK).elim
    · rintro z ⟨⟨i, rfl⟩, hzK⟩; by_cases haE : a i ∈ E
      · rw [(hspec i).1 haE]; exact ⟨a i, haE, hg (a i) ⟨mem_range_self i, haE⟩⟩
      · exact (Set.disjoint_left.mp hTdisj ((hspec i).2 haE) hzK).elim

private theorem realize_empty_withConstants_perm {M : Type w} [Language.empty.Structure M]
    {S : Set M} {α : Type*} (ψ : Language.empty[[S]].Formula α) :
    ∃ K : Finset M, (K : Set M) ⊆ S ∧
      ∀ (σ : Equiv.Perm M) (v : α → M), (∀ m ∈ K, σ m = m) →
        (ψ.Realize (σ ∘ v) ↔ ψ.Realize v) := by
  classical
  let φ : Language.empty.Formula (↥S ⊕ α) := BoundedFormula.constantsVarsEquiv ψ
  refine ⟨φ.freeVarFinset.biUnion (Sum.elim (fun c ↦ {c.1}) (fun _ ↦ ∅)), fun m hm ↦ ?_,
    fun σ v hfix ↦ ?_⟩
  · rcases Finset.mem_biUnion.mp hm with ⟨c | _, _, hm'⟩
    · exact (Finset.mem_singleton.mp hm') ▸ c.2
    · simp at hm'
  · have hcoe : (fun c : ↥S ↦ (Language.empty.con c : M)) = Subtype.val :=
      funext fun _ ↦ coe_con Language.empty S
    let r (w : α → M) := BoundedFormula.realize_constantsVarsEquiv (L := Language.empty)
      (α := ↥S) (φ := ψ) (v := w) (xs := default)
    have h1 := r (σ ∘ v); have h2 := r v
    have h3 := StrongHomClass.realize_formula (permToEmptyEquiv σ) φ (v := Sum.elim Subtype.val v)
    rw [hcoe] at h1 h2; simp only [Formula.Realize] at h3 ⊢; rw [← h1, ← h2, ← h3]
    rw [← BoundedFormula.realize_restrictFreeVar (φ := φ) (f := Subtype.val)
        (Sum.elim Subtype.val (σ ∘ v)) (fun _ ↦ rfl),
      BoundedFormula.realize_restrictFreeVar (φ := φ) (f := Subtype.val)
        (permToEmptyEquiv σ ∘ Sum.elim Subtype.val v) fun ⟨a, ha⟩ ↦ ?_]
    cases a with
    | inl c => exact (hfix c.1 (Finset.mem_biUnion.mpr ⟨Sum.inl c, ha, by simp⟩)).symm
    | inr _ => rfl

private theorem perm_of_eq_iff_empty {M : Type w} {C : Set M} :
    ∀ {d : ℕ} {b b' : Fin d → M}, (∀ i, b i ∈ C → b' i = b i) →
      (∀ i, b i ∈ C ↔ b' i ∈ C) → (∀ i j, b i = b j ↔ b' i = b' j) →
      ∃ σ : Equiv.Perm M, FixesPointwise σ C ∧ σ ∘ b = b'
  | 0, _, _, _, _, _ => ⟨1, FixesPointwise.one C, funext finZeroElim⟩
  | m + 1, b, b', hfixC, hmemC, heq => by
    classical
    obtain ⟨σ₀, hσ₀, hb₀⟩ := perm_of_eq_iff_empty (b := b ∘ Fin.castSucc)
      (b' := b' ∘ Fin.castSucc) (fun i ↦ hfixC i.castSucc) (fun i ↦ hmemC i.castSucc)
      fun i j ↦ heq i.castSucc j.castSucc
    have hprev : ∀ j : Fin m, σ₀ (b j.castSucc) = b' j.castSucc := congrFun hb₀
    by_cases hC : b (Fin.last m) ∈ C
    · exact ⟨σ₀, hσ₀, funext (Fin.lastCases ((hσ₀ _ hC).trans (hfixC _ hC).symm) hprev)⟩
    · by_cases hex : ∃ j : Fin m, b (Fin.last m) = b j.castSucc
      · rcases hex with ⟨j, hj⟩; exact ⟨σ₀, hσ₀, funext (Fin.lastCases
          (by simp only [Function.comp_apply, hj, hprev j, (heq _ _).mp hj]) hprev)⟩
      · push Not at hex; let x₀ := σ₀ (b (Fin.last m)); let y₀ := b' (Fin.last m)
        have hxC : x₀ ∉ C := fun hx ↦ hC (σ₀.injective ((hσ₀ x₀ hx).symm) ▸ hx)
        have hyC : y₀ ∉ C := fun hy ↦ hC ((hmemC (Fin.last m)).mpr hy)
        refine ⟨Equiv.swap x₀ y₀ * σ₀, fun c hc ↦ ?_, funext (Fin.lastCases ?_ fun j ↦ ?_)⟩
        · rw [Equiv.Perm.smul_def, Equiv.Perm.mul_apply, ← Equiv.Perm.smul_def (f := σ₀), hσ₀ c hc]
          exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hxC (h ▸ hc)) (fun h ↦ hyC (h ▸ hc))
        · exact Equiv.swap_apply_left x₀ y₀
        · simpa [hprev j] using Equiv.swap_apply_of_ne_of_ne
            (hprev j ▸ fun h ↦ hex j (σ₀.injective h).symm) (fun h ↦ hex j ((heq _ _).mpr h.symm))

private theorem perm_of_sameTupleTypeOver_empty {M : Type w} [Language.empty.Structure M]
    {C : Set M} {d : ℕ} {b b' : Fin d → M} (h : Language.empty.SameTupleTypeOver C b b') :
    ∃ σ : Equiv.Perm M, FixesPointwise σ C ∧ σ ∘ b = b' := by
  rw [sameTupleTypeOver_iff] at h
  have hfixC : ∀ i, b i ∈ C → b' i = b i := fun i hc ↦ by
    simpa [Formula.realize_equal, Term.realize_var, Term.realize_constants, coe_con] using
      (h ((Term.var i).equal (Language.empty.con (⟨b i, hc⟩ : C)).term)).mp
        (by simp [Formula.realize_equal, Term.realize_constants, coe_con])
  exact perm_of_eq_iff_empty hfixC (fun i ↦ ⟨fun hc ↦ hfixC i hc ▸ hc, fun hc ↦ by
    have hψ := (h ((Term.var i).equal (Language.empty.con (⟨b' i, hc⟩ : C)).term)).mpr
      (by simp [Formula.realize_equal, Term.realize_constants, coe_con])
    simp only [Formula.realize_equal, Term.realize_var, Term.realize_constants, coe_con] at hψ
    exact hψ ▸ hc⟩) fun i j ↦ by
      simpa [Formula.realize_equal] using h ((Term.var i).equal (Term.var j))

private theorem disjointIndependence_of_nonForking_empty {M : Type w} [Language.empty.Structure M]
    [Infinite M] {A B C : Set M} (hC : Cᶜ.Infinite)
    (hnf : Language.empty.NonForking C (Subtype.val : A → M) B) : disjointIndependence A B C := by
  classical
  have : Nonempty M := Infinite.nonempty (α := M); intro x ⟨hxA, hxB⟩; by_contra hxC
  have := hC.to_subtype; let f : ℕ → M := fun n ↦ (Infinite.natEmbedding ↥Cᶜ n : M)
  have hfmem : ∀ n, f n ∉ C := fun n ↦ (Infinite.natEmbedding ↥Cᶜ n).2
  let φ : Language.empty.Formula (A ⊕ Fin 1) :=
    (Term.var (Sum.inl ⟨x, hxA⟩)).equal (Term.var (Sum.inr 0))
  have hdiv : φ.KDividesOver M C 2 ![x] := by
    refine ⟨le_rfl, fun i ↦ ![f i], fun i ↦ ?_, fun J hJ ⟨a, ha⟩ ↦ ?_⟩
    · let σ := permToEmptyEquiv (Equiv.swap (f i) x)
      have hcomp : σ ∘ ![f i] = ![x] := funext fun j ↦ by
        fin_cases j; change Equiv.swap (f i) x (f i) = x; simp
      rw [← hcomp]
      exact Equiv.FixesPointwise.sameTupleTypeOver (σ := σ) (fun c hc ↦
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ hfmem i (h ▸ hc)) (fun h ↦ hxC (h ▸ hc))) ![f i]
    · obtain ⟨i, hiJ, j, hjJ, hij⟩ := Finset.one_lt_card.mp (hJ.symm ▸ Nat.one_lt_two)
      have hfn (k) (hk : k ∈ J) : a ⟨x, hxA⟩ = f k := by
        simpa [φ, Formula.realize_equal] using ha k hk
      exact hij ((Infinite.natEmbedding ↥Cᶜ).injective (Subtype.ext ((hfn i hiJ).symm.trans
        (hfn j hjJ))))
  let ψ : Language.empty[[↑(C ∪ B)]].Formula A :=
    (Term.var ⟨x, hxA⟩).equal (Language.empty.con ⟨x, Or.inr hxB⟩).term
  refine hnf ψ (by simp [ψ, Formula.realize_equal, Term.realize_constants, coe_con])
    (Formula.ForksOver.of_imp (fun v hv ↦ ?_) hdiv.dividesOver.forksOver_instParam)
  rw [Formula.realize_instParam]; rw [Formula.realize_toAmbient] at hv
  simpa [ψ, φ, Formula.realize_equal, Term.realize_constants] using hv

private abbrev emptyConstEq {M : Type w} (A : Set M) (v : A) (m : M) :
    Language.empty[[M]].Formula A := (Term.var v).equal (Language.empty.con m).term

private def emptyExtensionTheory {M : Type w} [Language.empty.Structure M]
    (A B C : Set M) (ψ : Language.empty[[↑(C ∪ B)]].Formula A) :
    Language.empty[[M]][[A]].Theory :=
  ((Language.empty[[M]].lhomWithConstants A).onTheory (Language.empty[[M]].completeTheory M)) ∪
    { Formula.equivSentence ψ.toAmbient } ∪
    { s | ∃ v : A, v.1 ∈ C ∧ s = Formula.equivSentence (emptyConstEq A v v.1) } ∪
    { s | ∃ (v : A) (m : M), v.1 ∉ C ∧ s = Formula.equivSentence (emptyConstEq A v m).not }

private theorem empty_theory_isFinitelySatisfiable {M : Type w} [Language.empty.Structure M]
    [Infinite M] {A B C : Set M} (hC : Cᶜ.Infinite) (hdisj : disjointIndependence A B C)
    (ψ : Language.empty[[↑(C ∪ B)]].Formula A) (hψ : ψ.Realize (Subtype.val : A → M)) :
    (emptyExtensionTheory A B C ψ).IsFinitelySatisfiable := by
  classical
  have : Nonempty M := Infinite.nonempty (α := M)
  obtain ⟨K, hKsub, hKperm⟩ := realize_empty_withConstants_perm ψ
  let L₁ := Language.empty[[M]]; let L₂ := L₁[[A]]
  let isNeg (s : L₂.Sentence) : Prop :=
    ∃ (v : A) (m : M), v.1 ∉ C ∧ s = Formula.equivSentence (emptyConstEq A v m).not
  have eqAt_inj : ∀ {v₁ v₂ : A} {m₁ m₂ : M}, Formula.equivSentence (emptyConstEq A v₁ m₁).not =
      Formula.equivSentence (emptyConstEq A v₂ m₂).not → v₁ = v₂ ∧ m₁ = m₂ :=
    fun h ↦ by cases Formula.equivSentence.injective h; exact ⟨rfl, rfl⟩
  intro T₀ hT₀
  let V₀ : Finset A := T₀.biUnion fun s ↦ if h : isNeg s then {Classical.choose h} else ∅
  let F₀ : Finset M := T₀.biUnion fun s ↦
    if h : isNeg s then {Classical.choose (Classical.choose_spec h)} else ∅
  have hV₀ : ∀ v ∈ V₀, v.1 ∉ C := fun v hv ↦ by
    rcases Finset.mem_biUnion.mp hv with ⟨s, _, hs⟩; split_ifs at hs with h
    · obtain rfl := Finset.mem_singleton.mp hs; exact (Classical.choose_spec h).choose_spec.1
    · simp at hs
  have hS₁disj : Disjoint (Subtype.val '' (V₀ : Set A)) (C ∪ (K : Set M)) :=
    Set.disjoint_left.mpr fun _ ⟨v, hv, hx⟩ hck ↦ (hx ▸ hck).elim (hV₀ v hv) fun hxK ↦
      (hKsub hxK).elim (hV₀ v hv) fun hvB ↦ hV₀ v hv (hdisj ⟨v.2, hvB⟩)
  obtain ⟨σ, hfix, hdisjF⟩ := exists_perm_fixes_disjoint (V₀.finite_toSet.image Subtype.val)
    F₀.finite_toSet (by rw [Set.compl_union, ← Set.sdiff_eq]; exact hC.sdiff K.finite_toSet)
    hS₁disj
  let instA : (constantsOn A).Structure M := constantsOn.structure (σ ∘ Subtype.val)
  let instL₂ : L₂.Structure M := @withConstantsStructure L₁ M _ A instA
  have instExp : @LHom.IsExpansionOn L₁ L₂ (L₁.lhomWithConstants A) M _ instL₂ :=
    @withConstants_expansion L₁ M _ A instA
  refine @Theory.Model.isSatisfiable L₂ (T₀ : L₂.Theory) M inferInstance instL₂ ⟨fun s hs ↦ ?_⟩
  rcases hT₀ hs with ((⟨τ, hτ, rfl⟩ | rfl) | ⟨v, hvC, rfl⟩) | ⟨v, m, hvC, rfl⟩
  · exact (@LHom.realize_onSentence L₁ L₂ M _ instL₂ (L₁.lhomWithConstants A) instExp τ).mpr hτ
  · rw [@Formula.realize_equivSentence L₁ M _ A instL₂ instExp, Formula.realize_toAmbient]
    exact (hKperm σ Subtype.val fun m hm ↦ hfix m (Or.inr hm)).mpr hψ
  · rw [@Formula.realize_equivSentence L₁ M _ A instL₂ instExp,
      @Formula.realize_equal L₁ M _ _ (Term.var v) (Language.empty.con v.1).term]
    exact hfix v.1 (Or.inl hvC)
  · have hneg' : isNeg (Formula.equivSentence (emptyConstEq A v m).not) := ⟨v, m, hvC, rfl⟩
    have heq := eqAt_inj (Classical.choose_spec (Classical.choose_spec hneg')).2
    simp only [@Formula.realize_equivSentence L₁ M _ A instL₂ instExp,
      @Formula.realize_not L₁ M _ _ (emptyConstEq A v m),
      @Formula.realize_equal L₁ M _ _ (Term.var v) (Language.empty.con m).term]
    exact fun hEq ↦ Set.disjoint_left.mp hdisjF ⟨v.1, ⟨v, Finset.mem_biUnion.mpr
      ⟨_, hs, by simp only [hneg', ↓reduceDIte, Finset.mem_singleton]; exact heq.1⟩, rfl⟩, hEq⟩
      (Finset.mem_biUnion.mpr
        ⟨_, hs, by simp only [hneg', ↓reduceDIte, Finset.mem_singleton]; exact heq.2⟩)

private theorem completeType_isInvariantOver_of_empty {M : Type w} [Language.empty.Structure M]
    {A C : Set M} {N : Type*} [Language.empty[[M]].Structure N] [Nonempty N]
    (hN_th : N ⊨ Language.empty[[M]].completeTheory M) (aN : A → N)
    (haN_ne : ∀ (v : A), v.1 ∉ C → ∀ m : M, aN v ≠ (Language.empty.con m : N))
    (haN_eqC : ∀ (v : A), v.1 ∈ C → aN v = (Language.empty.con v.1 : N)) :
    ((Language.empty[[M]].completeTheory M).typeOf aN).IsInvariantOver C := by
  classical
  let L₁ := Language.empty[[M]]
  have hcon_inj : Function.Injective (fun m : M ↦ (Language.empty.con m : N)) := fun m₁ m₂ hEq ↦
    by_contra fun hne ↦ by
      have hNne := hN_th.realize_of_mem _ (by
        rw [mem_completeTheory, Sentence.Realize, Formula.realize_not, Formula.realize_equal]
        simp only [Term.realize_constants]; exact hne :
        ((Language.empty.con m₁).term.equal (Language.empty.con m₂).term : L₁.Sentence).not ∈
          L₁.completeTheory M)
      simp_all [Sentence.Realize, Formula.realize_not, Formula.realize_equal]
  intro d φ b b' hsame; obtain ⟨σM, hσfix, hσb⟩ := perm_of_sameTupleTypeOver_empty hsame
  let eRange := Equiv.ofInjective (fun m : M ↦ (Language.empty.con m : N)) hcon_inj
  let instEmptyN : Language.empty.Structure N := (Language.empty.lhomWithConstants M).reduct N
  have instExpN : (Language.empty.lhomWithConstants M).IsExpansionOn N :=
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  let τ := permToEmptyEquiv (σM.extendDomain eRange)
  have hτcon (m : M) : τ (Language.empty.con m : N) = (Language.empty.con (σM m) : N) :=
    Equiv.Perm.extendDomain_apply_image σM eRange m
  have hτ_aN : τ ∘ aN = aN := funext fun v ↦ by
    by_cases hvC : v.1 ∈ C
    · rw [Function.comp_apply, haN_eqC v hvC, hτcon, ← Equiv.Perm.smul_def, hσfix v.1 hvC]
    · exact Equiv.Perm.extendDomain_apply_not_subtype _ _ fun ⟨m, hm⟩ ↦ haN_ne v hvC m hm.symm
  have hcomp : τ ∘ Sum.elim aN (fun j : Fin d ↦ (Language.empty.con (b j) : N)) =
      Sum.elim aN (fun j ↦ (Language.empty.con (b' j) : N)) := by
    ext (v | j)
    · exact congrFun hτ_aN v
    · exact (hτcon (b j)).trans (congrArg (fun m ↦ (Language.empty.con m : N)) (congrFun hσb j))
  have hreal (b₀ : Fin d → M) : (φ.instParam b₀).Realize aN ↔
      φ.Realize (Sum.elim aN fun j ↦ (Language.empty.con (b₀ j) : N)) := by
    rw [Formula.instParam_def, Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize,
      LHom.realize_onFormula]
    refine Eq.to_iff (congrArg φ.Realize ?_); ext (v | j) <;> simp [Term.realize_constants]
  rw [Theory.CompleteType.formula_mem_typeOf, Theory.CompleteType.formula_mem_typeOf,
    hreal b, hreal b']
  exact (StrongHomClass.realize_formula τ φ
    (v := Sum.elim aN (fun j ↦ (Language.empty.con (b j) : N)))).symm.trans (by rw [hcomp])

/-- First-order `Language.empty.NonForking` over `C` with `Cᶜ.Infinite` coincides with
`disjointIndependence`. -/
theorem nonForking_empty_iff_disjointIndependence {M : Type w} [Language.empty.Structure M]
    [Infinite M] {A B C : Set M} (hC : Cᶜ.Infinite) :
    Language.empty.NonForking C (Subtype.val : A → M) B ↔ disjointIndependence A B C := by
  classical
  refine ⟨disjointIndependence_of_nonForking_empty hC, fun hdisj ψ hψ hfork ↦ ?_⟩
  let L₁ := Language.empty[[M]]; let Γ := emptyExtensionTheory A B C ψ
  obtain ⟨N⟩ := Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr
    (empty_theory_isFinitelySatisfiable hC hdisj ψ hψ)
  let instL₁ : L₁.Structure N := (L₁.lhomWithConstants A).reduct N
  have instExpL₁ : (L₁.lhomWithConstants A).IsExpansionOn (N : Type _) :=
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hN_th : (N : Type _) ⊨ L₁.completeTheory M := ⟨fun σ hσ ↦
    (LHom.realize_onSentence (N : Type _) (L₁.lhomWithConstants A) σ).mp
      (Theory.Model.realize_of_mem (T := Γ) _ (Or.inl (Or.inl (Or.inl ⟨σ, hσ, rfl⟩))))⟩
  let aN : A → N := fun v ↦ (L₁.con v : N)
  have hp_mem : Formula.equivSentence ψ.toAmbient ∈ (L₁.completeTheory M).typeOf aN := by
    rw [Theory.CompleteType.formula_mem_typeOf]
    exact (Formula.realize_equivSentence (N : Type _) ψ.toAmbient).mp
      (Theory.Model.realize_of_mem (T := Γ) _ (Or.inl (Or.inl (Or.inr rfl))))
  have haN_ne : ∀ (v : A), v.1 ∉ C → ∀ m : M, aN v ≠ (Language.empty.con m : N) := fun v hvC m ↦ by
    simpa [emptyConstEq] using Theory.Model.realize_of_mem (T := Γ) (M := (N : Type _)) _
      (Or.inr ⟨v, m, hvC, rfl⟩)
  have haN_eqC : ∀ (v : A), v.1 ∈ C → aN v = (Language.empty.con v.1 : N) := fun v hvC ↦ by
    simpa [emptyConstEq, aN] using Theory.Model.realize_of_mem (T := Γ) (M := (N : Type _)) _
      (Or.inl (Or.inr ⟨v, hvC, rfl⟩))
  exact ((completeType_isInvariantOver_of_empty hN_th aN haN_ne haN_eqC).not_forksOver hp_mem) hfork

/-- `disjointIndependence` with `autSubgroup Language.empty M` forms a tuple simple forking
system. -/
theorem isTupleSimpleForkingSystem_disjoint_emptyAut {M : Type w} [Language.empty.Structure M]
    [Infinite M] :
    IsTupleSimpleForkingSystem (disjointIndependence (U := M)) (autSubgroup Language.empty M)
      Cardinal.aleph0 := by
  have hsys := isTupleSimpleForkingSystem_disjointIndependence (U := M)
  refine ⟨hsys.aleph0_le, hsys.isAbstractIndependence, hsys.isNormal,
    fun g A B C ↦ hsys.isGroupInvariant (g : Equiv.Perm M) A B C,
    fun A₀ B C hA₀ hB hC ↦ ?_, fun B hB ↦ ?_⟩
  · obtain ⟨σ, hfix, hInd⟩ := hsys.hasSmallFiniteExtension A₀ B C hA₀ hB hC
    exact ⟨⟨σ, mem_autSubgroup_empty M σ⟩, hfix, hInd⟩
  · obtain ⟨E, hBE, hEκ, hEbase⟩ := hsys.existsSmallTupleAmalgamationBase B hB
    refine ⟨E, hBE, hEκ, fun ι B' C' a₁ a₂ hB' hC' ha₁ ha₂ hBC ha₁B ha₂C ⟨g, hgfix, hga⟩ ↦ by
      obtain ⟨a_star, g₁, g₂, hg₁, hg₂, h1, h2, hInd⟩ :=
        hEbase ι B' C' a₁ a₂ hB' hC' ha₁ ha₂ hBC ha₁B ha₂C ⟨(g : Equiv.Perm M), hgfix, hga⟩
      exact ⟨a_star, ⟨g₁, mem_autSubgroup_empty M g₁⟩, ⟨g₂, mem_autSubgroup_empty M g₂⟩,
        hg₁, hg₂, h1, h2, hInd⟩⟩

/-- `disjointIndependence` with `autSubgroup Language.empty M` forms a simple forking system. -/
theorem isSimpleForkingSystem_disjoint_emptyAut {M : Type w} [Language.empty.Structure M]
    [Infinite M] :
    IsSimpleForkingSystem (disjointIndependence (U := M)) (autSubgroup Language.empty M)
      Cardinal.aleph0 :=
  (isTupleSimpleForkingSystem_disjoint_emptyAut (M := M)).toIsSimpleForkingSystem

private def parityEquivSubgroup : Subgroup (Equiv.Perm ℤ) where
  carrier := { σ : Equiv.Perm ℤ |
    (∀ x : ℤ, Even (σ x) ↔ Even x) ∨ (∀ x : ℤ, Even (σ x) ↔ ¬ Even x) }
  one_mem' := Or.inl fun _ ↦ Iff.rfl
  mul_mem' {σ τ} hσ hτ := by
    rcases hσ with hσ | hσ <;> rcases hτ with hτ | hτ
    exacts [Or.inl fun x ↦ (hσ (τ x)).trans (hτ x), Or.inr fun x ↦ (hσ (τ x)).trans (hτ x),
      Or.inr fun x ↦ (hσ (τ x)).trans (not_congr (hτ x)),
      Or.inl fun x ↦ by have h1 := hσ (τ x); have h2 := hτ x; tauto]
  inv_mem' {σ} hσ := by
    rcases hσ with hσ | hσ <;> [left; right] <;> intro x <;>
      have h := hσ (σ.symm x) <;> rw [σ.apply_symm_apply] at h <;> tauto

private theorem paritySubgroup_fixes_preserves (σ : parityEquivSubgroup) {E : Set ℤ}
    (hE : E.Nonempty) (hfix : FixesPointwise σ E) :
    ∀ x : ℤ, Even ((σ : Equiv.Perm ℤ) x) ↔ Even x := by
  rcases σ.2 with h | h; · exact h
  rcases hE with ⟨e, he⟩; have hc := h e
  rw [show (σ : Equiv.Perm ℤ) e = e from hfix e he] at hc; tauto

private theorem parityClass_amalg {ι : Type} (p : ℤ → Prop) [Infinite { x : ℤ // p x }]
    {B C : Set ℤ} {a₁ a₂ : ι → ℤ} (hB : #B < Cardinal.aleph0) (hC : #C < Cardinal.aleph0)
    (ha₁ : #(range a₁) < Cardinal.aleph0) (ha₂ : #(range a₂) < Cardinal.aleph0)
    (hBC : disjointIndependence B C ({0} : Set ℤ))
    (ha₁B : disjointIndependence (range a₁) B ({0} : Set ℤ))
    (ha₂C : disjointIndependence (range a₂) C ({0} : Set ℤ)) {g : Equiv.Perm ℤ}
    (hgfix : FixesPointwise g ({0} : Set ℤ)) (hga : (g • ·) ∘ a₁ = a₂)
    (hp : ∀ x : ℤ, p (g x) ↔ p x) :
    ∃ (a_starP : { i : ι // p (a₁ i) } → { x : ℤ // p x })
      (g₁P g₂P : Equiv.Perm { x : ℤ // p x }),
      FixesPointwise g₁P ((Subtype.val : { x : ℤ // p x } → ℤ) ⁻¹' ({0} ∪ B)) ∧
      FixesPointwise g₂P ((Subtype.val : { x : ℤ // p x } → ℤ) ⁻¹' ({0} ∪ C)) ∧
      (∀ i (hi : p (a₁ i)), (g₁P ⟨a₁ i, hi⟩).1 = (a_starP ⟨i, hi⟩).1) ∧
      (∀ i (hi : p (a₁ i)) (hi2 : p (a₂ i)), (g₂P ⟨a₂ i, hi2⟩).1 = (a_starP ⟨i, hi⟩).1) ∧
      (∀ i (hi : p (a₁ i)), (a_starP ⟨i, hi⟩).1 ∈ B ∪ C →
        (a_starP ⟨i, hi⟩).1 ∈ ({0} : Set ℤ)) := by
  have hpre (S : Set ℤ) (hS : #S < ℵ₀) : #(Subtype.val ⁻¹' S : Set { x : ℤ // p x }) < ℵ₀ :=
    Cardinal.lt_aleph0_iff_finite.mpr ((Set.finite_coe_iff.mp
      (Cardinal.lt_aleph0_iff_finite.mp hS)).preimage Subtype.coe_injective.injOn)
  let gP : Equiv.Perm { x : ℤ // p x } :=
    ⟨fun x ↦ ⟨g x.1, (hp x.1).mpr x.2⟩,
     fun x ↦ ⟨g.symm x.1, (hp (g.symm x.1)).mp (by rw [g.apply_symm_apply]; exact x.2)⟩,
     fun x ↦ Subtype.ext (g.symm_apply_apply x.1), fun x ↦ Subtype.ext (g.apply_symm_apply x.1)⟩
  let a₁P : { i : ι // p (a₁ i) } → { x : ℤ // p x } := fun i ↦ ⟨a₁ i.1, i.2⟩
  let a₂P : { i : ι // p (a₁ i) } → { x : ℤ // p x } :=
    fun i ↦ ⟨a₂ i.1, by rw [← congrFun hga i.1]; exact (hp (a₁ i.1)).mpr i.2⟩
  obtain ⟨a_starP, g₁P, g₂P, hg₁P, hg₂P, ha₁P, ha₂P, hIndP⟩ :=
    isTupleAmalgamationBase_disjointIndependence
      ((Set.finite_singleton 0).preimage Subtype.coe_injective.injOn)
      _ (Subtype.val ⁻¹' B) (Subtype.val ⁻¹' C) a₁P a₂P (hpre B hB) (hpre C hC)
      ((Cardinal.mk_le_mk_of_subset (show range a₁P ⊆ Subtype.val ⁻¹' range a₁ from
        fun _ ⟨i, hi⟩ ↦ hi ▸ mem_range_self i.1)).trans_lt (hpre _ ha₁))
      ((Cardinal.mk_le_mk_of_subset (show range a₂P ⊆ Subtype.val ⁻¹' range a₂ from
        fun _ ⟨i, hi⟩ ↦ hi ▸ mem_range_self i.1)).trans_lt (hpre _ ha₂))
      (fun _ ⟨hxB, hxC⟩ ↦ hBC ⟨hxB, hxC⟩)
      (fun _ ⟨⟨i, hi⟩, hxB⟩ ↦ ha₁B ⟨⟨i.1, congrArg Subtype.val hi⟩, hxB⟩)
      (fun _ ⟨⟨i, hi⟩, hxC⟩ ↦ ha₂C ⟨⟨i.1, congrArg Subtype.val hi⟩, hxC⟩)
      ⟨gP, fun x hx ↦ Subtype.ext (hgfix x.1 hx), funext fun i ↦ Subtype.ext (congrFun hga i.1)⟩
  exact ⟨a_starP, g₁P, g₂P, hg₁P, hg₂P, fun i hi ↦ congrArg Subtype.val (congrFun ha₁P ⟨i, hi⟩),
    fun i hi _ ↦ congrArg Subtype.val (congrFun ha₂P ⟨i, hi⟩),
    fun i hi hmem ↦ hIndP ⟨⟨⟨i, hi⟩, rfl⟩, hmem⟩⟩

private theorem isTupleAmalgamationBase_paritySubgroup_singleton :
    IsTupleAmalgamationBase (disjointIndependence (U := ℤ)) parityEquivSubgroup
      Cardinal.aleph0 {0} := by
  classical
  intro ι B C a₁ a₂ hB hC ha₁ ha₂ hBC ha₁B ha₂C ⟨g, hgfix, hga⟩
  have hgp := paritySubgroup_fixes_preserves g ⟨0, rfl⟩ hgfix
  let ESub := { x : ℤ // Even x }; let OSub := { x : ℤ // ¬ Even x }
  have : Infinite ESub := Infinite.of_injective (fun n : ℤ ↦ ⟨2 * n, ⟨n, by ring⟩⟩)
    fun _ _ h ↦ by have : (2 : ℤ) * _ = 2 * _ := congrArg Subtype.val h; omega
  have : Infinite OSub := Infinite.of_injective (fun n : ℤ ↦ ⟨2 * n + 1, by simp⟩)
    fun _ _ h ↦ by have : (2 : ℤ) * _ + 1 = 2 * _ + 1 := congrArg Subtype.val h; omega
  obtain ⟨a_starE, g₁E, g₂E, hg₁E, hg₂E, h1E, h2E, hIndE⟩ :=
    parityClass_amalg Even hB hC ha₁ ha₂ hBC ha₁B ha₂C hgfix hga hgp
  obtain ⟨a_starO, g₁O, g₂O, hg₁O, hg₂O, h1O, h2O, hIndO⟩ :=
    parityClass_amalg (fun x ↦ ¬ Even x) hB hC ha₁ ha₂ hBC ha₁B ha₂C hgfix hga
      fun x ↦ not_congr (hgp x)
  have hsubE {σE : Equiv.Perm ESub} {σO : Equiv.Perm OSub} {x : ℤ} (hx : Even x) :
      Equiv.Perm.subtypeCongr σE σO x = (σE ⟨x, hx⟩).1 := by
    simp [Equiv.Perm.subtypeCongr, Equiv.sumCompl, dite_eq_left hx]
  have hsubO {σE : Equiv.Perm ESub} {σO : Equiv.Perm OSub} {x : ℤ} (hx : ¬ Even x) :
      Equiv.Perm.subtypeCongr σE σO x = (σO ⟨x, hx⟩).1 := by
    simp [Equiv.Perm.subtypeCongr, Equiv.sumCompl, dite_eq_right hx]
  let mkG (σE : Equiv.Perm ESub) (σO : Equiv.Perm OSub) : parityEquivSubgroup :=
    ⟨Equiv.Perm.subtypeCongr σE σO, Or.inl fun x ↦ by
      by_cases hx : Even x
      · rw [hsubE hx]; exact iff_of_true (σE ⟨x, hx⟩).2 hx
      · rw [hsubO hx]; exact iff_of_false (σO ⟨x, hx⟩).2 hx⟩
  have hfix_sub {σE : Equiv.Perm ESub} {σO : Equiv.Perm OSub} {S : Set ℤ}
      (hE : FixesPointwise σE (Subtype.val ⁻¹' S)) (hO : FixesPointwise σO (Subtype.val ⁻¹' S)) :
      FixesPointwise (mkG σE σO) S := fun x hx ↦
    if hxE : Even x then (hsubE hxE).trans (congrArg Subtype.val (hE ⟨x, hxE⟩ hx))
    else (hsubO hxE).trans (congrArg Subtype.val (hO ⟨x, hxE⟩ hx))
  let a_star : ι → ℤ := fun i ↦
    if hi : Even (a₁ i) then (a_starE ⟨i, hi⟩).1 else (a_starO ⟨i, hi⟩).1
  refine ⟨a_star, mkG g₁E g₁O, mkG g₂E g₂O, hfix_sub hg₁E hg₁O, hfix_sub hg₂E hg₂O,
    funext fun i ↦ ?_, funext fun i ↦ ?_, fun z ⟨⟨i, hi⟩, hzBC⟩ ↦ ?_⟩
  · by_cases hi : Even (a₁ i)
    · exact (hsubE hi).trans ((h1E i hi).trans (by simp [a_star, hi]))
    · exact (hsubO hi).trans ((h1O i hi).trans (by simp [a_star, hi]))
  · by_cases hi : Even (a₁ i)
    · have hi2 : Even (a₂ i) := by rw [← congrFun hga i]; exact (hgp (a₁ i)).mpr hi
      exact (hsubE hi2).trans ((h2E i hi hi2).trans (by simp [a_star, hi]))
    · have hi2 : ¬ Even (a₂ i) := by rw [← congrFun hga i]; exact mt (hgp (a₁ i)).mp hi
      exact (hsubO hi2).trans ((h2O i hi hi2).trans (by simp [a_star, hi]))
  · by_cases hie : Even (a₁ i)
    · have hze : a_star i = (a_starE ⟨i, hie⟩).1 := by simp [a_star, dite_eq_left hie]
      rw [← hi, hze] at hzBC ⊢; exact hIndE i hie hzBC
    · have hzo : a_star i = (a_starO ⟨i, hie⟩).1 := by simp [a_star, dite_eq_right hie]
      rw [← hi, hzo] at hzBC ⊢; exact hIndO i hie hzBC

/-- Concrete non-degenerate `ℤ` witness for `Language.empty.NonForking`, `SU`-rank `0/1/2`,
Lascar `1 + 1 = 2`, finite real canonical base `{0}`, tuple amalgamation base `{0}` under
`autSubgroup Language.empty ℤ`, and `autSubgroupMulEquiv`. -/
example :
    Nontrivial ℤ ∧
    Language.empty.NonForking (∅ : Set ℤ) (Subtype.val : ({0} : Set ℤ) → ℤ) {1} ∧
    ¬ Language.empty.NonForking (∅ : Set ℤ) (Subtype.val : ({0} : Set ℤ) → ℤ) {0} ∧
    HasSURank (disjointIndependence (U := ℤ)) {0} {0} 0 ∧
    HasSURank (disjointIndependence (U := ℤ)) {0} {1} 1 ∧
    HasSURank (disjointIndependence (U := ℤ)) {0, 1} ∅ 2 ∧
    suRank (disjointIndependence (U := ℤ)) ({0} ∪ {1}) ∅ =
      suRank (disjointIndependence (U := ℤ)) {0} ({1} ∪ ∅) +
      suRank (disjointIndependence (U := ℤ)) {1} ∅ ∧
    IsRealCanonicalBase (disjointIndependence (U := ℤ)) (Equiv.Perm ℤ) Cardinal.aleph0
      (ClosureOperator.id (Set ℤ)) ![0, 1] {0, 2} {0} ∧
    IsTupleAmalgamationBase (disjointIndependence (U := ℤ)) (autSubgroup Language.empty ℤ)
      Cardinal.aleph0 {0} ∧
    autSubgroupMulEquiv Language.empty ℤ 1 0 = 0 := by
  have mkS (A B : Set ℤ) (hA : A.Finite) (n : Ordinal.{0})
      (hn : ((A \ B).ncard : Ordinal.{0}) = n) :
      HasSURank (disjointIndependence (U := ℤ)) A B n :=
    hn ▸ hasSURank_disjointIndependence (U := ℤ) (B := B) hA
  have h1 := mkS {0} ({1} ∪ ∅) (by simp) 1 (by simp); have h2 := mkS {1} ∅ (by simp) 1 (by simp)
  have h01eq : ({0} ∪ {1} : Set ℤ) = {0, 1} := by ext z; simp [or_comm]
  have h3 := mkS ({0} ∪ {1}) ∅ (by simp) 2 (by
    rw [h01eq, Set.sdiff_empty, Set.ncard_pair (by omega)]; simp)
  have hsys := isSimpleForkingSystem_disjointIndependence (U := ℤ)
  have hbm := hsys.isAbstractIndependence.isBaseMonotone
  have hls := lascarInequality_ordinalPlus_suRankSandwich hsys (by simp) (by simp)
    (by simpa using Cardinal.aleph0_pos) h2 h1 h3 (mkS {0} ∅ (by simp) 1 (by simp))
  have hcb := isRealCanonicalBase_disjointIndependence (U := ℤ) (![0, 1] : Fin 2 → ℤ)
    (E := {0, 2}) (Set.finite_range _) (by simp)
  rw [show range (![0, 1] : Fin 2 → ℤ) ∩ {0, 2} = {0} from by
    ext z; simp only [Set.mem_inter_iff, Set.mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]; omega] at hcb
  refine ⟨inferInstance,
    (nonForking_empty_iff_disjointIndependence (M := ℤ) Set.finite_empty.infinite_compl).mpr
      (by intro z ⟨hz1, hz2⟩; simp_all),
    fun h ↦ ((nonForking_empty_iff_disjointIndependence (M := ℤ)
      Set.finite_empty.infinite_compl).mp h) ⟨rfl, rfl⟩,
    mkS {0} {0} (by simp) 0 (by simp), by simpa using h1, by rwa [← h01eq],
    by rw [h3.suRank_eq hbm, h1.suRank_eq hbm, h2.suRank_eq hbm]
       exact hls.2.2 (by simp) (by simp),
    hcb, fun ι B C a₁ a₂ hB hC ha₁ ha₂ hBC ha₁B ha₂C ⟨g, hgfix, hga⟩ ↦ by
      obtain ⟨a_star, g₁, g₂, hg₁, hg₂, hEq₁, hEq₂, hInd⟩ :=
        isTupleAmalgamationBase_disjointIndependence (Set.finite_singleton (0 : ℤ))
          ι B C a₁ a₂ hB hC ha₁ ha₂ hBC ha₁B ha₂C ⟨(g : Equiv.Perm ℤ), hgfix, hga⟩
      exact ⟨a_star, ⟨g₁, mem_autSubgroup_empty ℤ g₁⟩, ⟨g₂, mem_autSubgroup_empty ℤ g₂⟩,
        hg₁, hg₂, hEq₁, hEq₂, hInd⟩, by simp⟩

/-- Concrete parity-equivalence separation witness on `ℤ` showing that restricting the group to
permutations preserving or swapping `2ℤ` and `2ℤ + 1` destroys amalgamation over `∅`, prevents
`(![2], {0})` and `(![3], {1})` from being parallel, and refutes `∅` as a real canonical base of
`(![2], {0})` while `{0}` remains a tuple `ℵ₀`-amalgamation base. -/
example :
    ¬ IsTupleAmalgamationBase (disjointIndependence (U := ℤ)) parityEquivSubgroup
      Cardinal.aleph0 ∅ ∧
    IsTupleAmalgamationBase (disjointIndependence (U := ℤ)) parityEquivSubgroup
      Cardinal.aleph0 {0} ∧
    ¬ AreParallel (disjointIndependence (U := ℤ)) parityEquivSubgroup
      Cardinal.aleph0 ![2] {0} ![3] {1} ∧
    ¬ IsRealCanonicalBase (disjointIndependence (U := ℤ)) parityEquivSubgroup
      Cardinal.aleph0 (ClosureOperator.id (Set ℤ)) ![2] {0} ∅ := by
  let addOne : parityEquivSubgroup := ⟨Equiv.addRight (1 : ℤ), Or.inr fun x ↦ by
    change Even (x + 1) ↔ ¬ Even x; exact Int.even_add_one⟩
  have hparity (g : parityEquivSubgroup) {S : Set ℤ} (hS : S.Nonempty) (hg : FixesPointwise g S)
      {u a : Fin 1 → ℤ} (ha : (g • ·) ∘ u = a) : Even (a 0) ↔ Even (u 0) := by
    rw [← congrFun ha 0]; exact paritySubgroup_fixes_preserves g hS hg (u 0)
  have hnot_empty : ¬ IsTupleAmalgamationBase (disjointIndependence (U := ℤ))
      parityEquivSubgroup Cardinal.aleph0 ∅ := fun h0 ↦ by
    have hfin1 (x : ℤ) : #(range (![x] : Fin 1 → ℤ)) < ℵ₀ :=
      Cardinal.lt_aleph0_iff_finite.mpr (Set.finite_range _)
    obtain ⟨a_star, g₁, g₂, hg₁, hg₂, ha₁_eq, ha₂_eq, _⟩ := h0 (Fin 1) {0} {1}
      (![2] : Fin 1 → ℤ) (![3] : Fin 1 → ℤ) (by simp) (by simp) (hfin1 2) (hfin1 3)
      (fun x ⟨hx0, hx1⟩ ↦ by simp_all) (fun x ⟨⟨i, _⟩, hx0⟩ ↦ by fin_cases i; simp_all)
      (fun x ⟨⟨i, _⟩, hx1⟩ ↦ by fin_cases i; simp_all) ⟨addOne, fixesPointwise_empty addOne,
        funext fun i ↦ by fin_cases i; change (addOne : Equiv.Perm ℤ) 2 = 3; simp [addOne]⟩
    exact (by decide : ¬ (Even (2 : ℤ) ↔ Even (3 : ℤ)))
      ((hparity g₁ ⟨0, Or.inr rfl⟩ hg₁ ha₁_eq).symm.trans (hparity g₂ ⟨1, Or.inr rfl⟩ hg₂ ha₂_eq))
  have hnotpar : ¬ AreParallel (disjointIndependence (U := ℤ)) parityEquivSubgroup
      Cardinal.aleph0 ![2] {0} ![3] {1} := by
    rintro ⟨_, _, hp⟩
    let R (p q : (Fin 1 → ℤ) × Set ℤ) : Prop :=
      IsTupleAmalgamationBase (disjointIndependence (U := ℤ)) parityEquivSubgroup ℵ₀ p.2 ∧
      IsTupleAmalgamationBase (disjointIndependence (U := ℤ)) parityEquivSubgroup ℵ₀ q.2 ∧
      HasCommonNonForkingExtension (disjointIndependence (U := ℤ)) parityEquivSubgroup
        p.1 p.2 q.1 q.2
    have hstep : ∀ u v : (Fin 1 → ℤ) × Set ℤ, Relation.EqvGen R u v →
        (Even (u.1 0) ↔ Even (v.1 0)) := fun u v huv ↦ by
      induction huv with
      | rel u v h =>
        rcases h with ⟨hu, hv, a_star, ⟨g₁, hg₁, ha₁⟩, ⟨g₂, hg₂, ha₂⟩, _, _⟩
        have hne {S : Set ℤ} (hS : IsTupleAmalgamationBase (disjointIndependence (U := ℤ))
            parityEquivSubgroup ℵ₀ S) : S.Nonempty :=
          Set.nonempty_iff_ne_empty.mpr fun h0 ↦ hnot_empty (h0 ▸ hS)
        exact (hparity g₁ (hne hu) hg₁ ha₁).symm.trans (hparity g₂ (hne hv) hg₂ ha₂)
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact (by decide : ¬ (Even (2 : ℤ) ↔ Even (3 : ℤ))) (hstep _ _ hp)
  refine ⟨hnot_empty, isTupleAmalgamationBase_paritySubgroup_singleton, hnotpar, fun hcb ↦
    hnotpar ?_⟩
  have h23 : (addOne • ·) ∘ (![2] : Fin 1 → ℤ) = ![3] := funext fun i ↦ by
    fin_cases i; change (addOne : Equiv.Perm ℤ) 2 = 3; simp [addOne]
  have h01 : (addOne • ·) '' ({0} : Set ℤ) = {1} := by ext z; simp [addOne, Equiv.addRight]
  exact h23 ▸ h01 ▸ (hcb.2.2.2 addOne).mpr (fixesPointwise_empty addOne)

end ModelsAndWitnesses

end PaperLib.ModelTheory.Simple
