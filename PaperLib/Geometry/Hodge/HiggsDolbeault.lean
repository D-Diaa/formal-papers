/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.KahlerRicci.Models
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Alternating.Curry
public import Mathlib.RingTheory.Support
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Cohomology
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Plane
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Projectivization
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.RestrictScalars

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Connected.Clopen
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ProjectiveLine.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph

/-!
# Holomorphic 1-Forms, Koszul–Dolbeault Exactness, and Cohomology Jump Loci

This module provides reusable foundations for holomorphic 1-forms on complex manifolds,
pointwise Koszul–Dolbeault exactness, support of torsion-free modules over polynomial rings,
linear translates in Dolbeault moduli spaces, and constancy of jump loci on generic slices.

## Main declarations

- `TauCeti.HolomorphicOneForm`, `TauCeti.HolomorphicOneForm.zeroLocus`,
  `TauCeti.HolomorphicOneForm.zeroLocus_def`, `TauCeti.HolomorphicOneForm.mem_zeroLocus_iff`,
  `TauCeti.HolomorphicOneForm.zeroLocus_zero`,
  `TauCeti.HolomorphicOneForm.zeroLocus_smul_of_ne_zero`,
  `TauCeti.HolomorphicOneForm.preimage_zeroLocus_subset_zeroLocus_mpullback`,
  `TauCeti.HolomorphicOneForm.zeroLocus_mpullback_eq_preimage_of_isLocalDiffeomorph`,
  `TauCeti.HolomorphicOneForm.nonempty_zeroLocus_of_mpullback`,
  `TauCeti.HolomorphicOneForm.nonempty_zeroLocus_mpullback_iff`,
  `TauCeti.HolomorphicOneForm.EverywhereLinearlyIndependent`,
  `TauCeti.HolomorphicOneForm.everywhereLinearlyIndependent_iff_forall_zeroLocus_eq_empty`,
  `TauCeti.HolomorphicOneForm.finrank_quotient_ge_of_everywhereLinearlyIndependent`,
  `TauCeti.HolomorphicOneForm.finrank_quotient_ge`:
  holomorphic 1-forms, zero loci, everywhere linearly independent tuples, codimension lower
  bounds, and descent along holomorphic local diffeomorphisms.
- `TauCeti.altWedgeLeft`, `TauCeti.altWedgeLeft_def`, `TauCeti.altContract`,
  `TauCeti.altContract_def`, `TauCeti.altWedgeLeft_comp_altWedgeLeft`,
  `TauCeti.altContract_zero_altWedgeLeft_zero`,
  `TauCeti.altContract_altWedgeLeft_add_altWedgeLeft_altContract`,
  `TauCeti.ker_altWedgeLeft_zero_eq_bot_of_ne_zero`,
  `TauCeti.ker_altWedgeLeft_eq_range_of_ne_zero`:
  Koszul–Dolbeault exterior multiplication, interior contraction, Cartan's homotopy identity, and
  pointwise exactness for nonzero covectors.
- `TauCeti.eq_univ_of_notMem_support_mvPolynomial`,
  `TauCeti.eq_univ_of_annihilator_notMem_eval_mvPolynomial`:
  torsion-free support theorems over polynomial rings.
- `TauCeti.IsLinearTranslate`, `TauCeti.isLinearTranslate_iff`, `TauCeti.isLinearTranslate_def`,
  `TauCeti.isConnectedComponent_iff_fst_image_eq`,
  `TauCeti.AddSubgroup.interior_eq_empty_of_ne_top`, `TauCeti.IsClosed.interior_biUnion_eq_empty`,
  `TauCeti.exists_notMem_biUnion_proper_closed_cosets`,
  `TauCeti.exists_forall_const_on_slice_of_finite_linear_translates`:
  linear translates, non-covering of connected topological groups by finite unions of proper
  closed cosets, and slice constancy for cohomology jump loci.
- `TauCeti.gaussianTorusHolomorphicOneForm`,
  `TauCeti.zeroLocus_gaussianTorusHolomorphicOneForm`,
  `TauCeti.everywhereLinearlyIndependent_gaussianTorusHolomorphicOneForm`,
  `TauCeti.eq_zero_of_mem_holomorphicOneForm_onePoint`,
  `TauCeti.not_exists_everywhereLinearlyIndependent_onePoint`:
  concrete `[Nontrivial]` witnesses on `GaussianComplexTorus` and `OnePoint ℂ`.
-/

public section

noncomputable section

open scoped Manifold ContDiff Topology TauCeti.ComplexManifold LinearAlgebra.Projectivization

namespace TauCeti

/-! ### 1. Holomorphic 1-forms, zero loci, and everywhere linear independence -/

section HolomorphicOneForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

variable (E M) in
/-- The complex vector space of global holomorphic 1-forms on `M`, defined as `∂bar`-closed
smooth forms of type `(1, 0)`. -/
abbrev HolomorphicOneForm :=
  Dolbeault.closedForms E M ℂ 1 0

/-- The zero locus of a holomorphic 1-form `φ` on `M`. -/
def HolomorphicOneForm.zeroLocus (φ : HolomorphicOneForm E M) : Set M :=
  {x : M | φ.1.1.1 x = 0}

namespace HolomorphicOneForm

/-- Defining characterization of `zeroLocus`. -/
theorem zeroLocus_def (φ : HolomorphicOneForm E M) :
    HolomorphicOneForm.zeroLocus φ = {x : M | φ.1.1.1 x = 0} := by
  rfl

/-- Membership in `zeroLocus` of a holomorphic 1-form. -/
@[simp, grind =]
theorem mem_zeroLocus_iff (φ : HolomorphicOneForm E M) (x : M) :
    x ∈ HolomorphicOneForm.zeroLocus φ ↔ φ.1.1.1 x = 0 := by
  rfl

/-- The zero locus of the zero holomorphic 1-form is the whole manifold. -/
@[simp]
theorem zeroLocus_zero :
    HolomorphicOneForm.zeroLocus (0 : HolomorphicOneForm E M) = Set.univ := by
  ext x
  simp

private lemma coe_smul_apply (c : ℂ) (φ : HolomorphicOneForm E M) (x : M) :
    (c • φ).1.1.1 x = c • φ.1.1.1 x := by
  rfl

/-- Scaling a holomorphic 1-form by a nonzero scalar preserves its zero locus. -/
@[simp]
theorem zeroLocus_smul_of_ne_zero {c : ℂ} (hc : c ≠ 0) (φ : HolomorphicOneForm E M) :
    HolomorphicOneForm.zeroLocus (c • φ) = HolomorphicOneForm.zeroLocus φ := by
  ext x
  rw [mem_zeroLocus_iff, mem_zeroLocus_iff, coe_smul_apply]
  exact smul_eq_zero_iff_right hc

private lemma coe_sum_apply {ι : Type*} (s : Finset ι) (f : ι → HolomorphicOneForm E M)
    (x : M) :
    (∑ i ∈ s, f i).1.1.1 x = ∑ i ∈ s, (f i).1.1.1 x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have hadd : (f a + ∑ i ∈ s, f i).1.1.1 x = (f a).1.1.1 x + (∑ i ∈ s, f i).1.1.1 x := rfl
    rw [hadd, ih]

section Pullback

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℂ, E') ∞ M']

/-- The preimage of the zero locus of `α` under a holomorphic map is contained in the zero
locus of its pullback. -/
theorem preimage_zeroLocus_subset_zeroLocus_mpullback {τ : M' → M}
    (hτ : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ τ)
    (hJ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold E' M')
      (SmoothAlmostComplexStructure.ofComplexManifold E M) τ)
    (α : HolomorphicOneForm E M) :
    τ ⁻¹' HolomorphicOneForm.zeroLocus α ⊆
      HolomorphicOneForm.zeroLocus (Dolbeault.closedForms.mpullback hτ hJ 1 0 α) := by
  intro x hx
  rw [mem_zeroLocus_iff, Dolbeault.closedForms.coe_mpullback, SmoothForm.coe_mpullback]
  ext v
  simp only [TauCeti.mpullback_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  have hx0 : α.1.1.1 (τ x) = 0 := (mem_zeroLocus_iff α (τ x)).mp hx
  rw [hx0]
  rfl

/-- For a holomorphic local diffeomorphism `τ : M' → M`, the zero locus of `τ^* α` is
precisely the preimage `τ ⁻¹' α.zeroLocus`. -/
theorem zeroLocus_mpullback_eq_preimage_of_isLocalDiffeomorph {τ : M' → M}
    (hτ : IsLocalDiffeomorph 𝓘(ℂ, E') 𝓘(ℂ, E) ∞ τ)
    (α : HolomorphicOneForm E M) :
    HolomorphicOneForm.zeroLocus
      (Dolbeault.closedForms.mpullback (hτ.restrictScalars ℝ).contMDiff
        (isPseudoholomorphic_ofComplexManifold_iff.mpr
          (hτ.contMDiff.mdifferentiable (by simp))) 1 0 α) =
      τ ⁻¹' HolomorphicOneForm.zeroLocus α := by
  have hτR := hτ.restrictScalars ℝ
  ext x
  rw [mem_zeroLocus_iff, Set.mem_preimage, mem_zeroLocus_iff,
    Dolbeault.closedForms.coe_mpullback, SmoothForm.coe_mpullback]
  exact (hτR x).mpullback_apply_eq_zero_iff (by simp)

/-- Descent of nonempty zero loci along a holomorphic local diffeomorphism `τ : M' → M`. -/
theorem nonempty_zeroLocus_of_mpullback {τ : M' → M}
    (hτ : IsLocalDiffeomorph 𝓘(ℂ, E') 𝓘(ℂ, E) ∞ τ) (α : HolomorphicOneForm E M)
    (hne : (HolomorphicOneForm.zeroLocus
      (Dolbeault.closedForms.mpullback (hτ.restrictScalars ℝ).contMDiff
        (isPseudoholomorphic_ofComplexManifold_iff.mpr
          (hτ.contMDiff.mdifferentiable (by simp))) 1 0 α)).Nonempty) :
    (HolomorphicOneForm.zeroLocus α).Nonempty := by
  rw [zeroLocus_mpullback_eq_preimage_of_isLocalDiffeomorph hτ α] at hne
  obtain ⟨x, hx⟩ := hne
  exact ⟨τ x, hx⟩

/-- Along a surjective holomorphic local diffeomorphism `τ : M' → M`, `τ^* α` has a
nonempty zero locus if and only if `α` does. -/
theorem nonempty_zeroLocus_mpullback_iff {τ : M' → M}
    (hτ : IsLocalDiffeomorph 𝓘(ℂ, E') 𝓘(ℂ, E) ∞ τ) (hsurj : Function.Surjective τ)
    (α : HolomorphicOneForm E M) :
    (HolomorphicOneForm.zeroLocus
      (Dolbeault.closedForms.mpullback (hτ.restrictScalars ℝ).contMDiff
        (isPseudoholomorphic_ofComplexManifold_iff.mpr
          (hτ.contMDiff.mdifferentiable (by simp))) 1 0 α)).Nonempty ↔
      (HolomorphicOneForm.zeroLocus α).Nonempty := by
  refine ⟨nonempty_zeroLocus_of_mpullback hτ α, fun ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj y
  rw [zeroLocus_mpullback_eq_preimage_of_isLocalDiffeomorph hτ α]
  exact ⟨x, hy⟩

end Pullback

/-- A finite tuple `φ : Fin g → HolomorphicOneForm E M` is everywhere linearly independent if
its values at every point `x : M` are `ℂ`-linearly independent. -/
def EverywhereLinearlyIndependent {g : ℕ} (φ : Fin g → HolomorphicOneForm E M) : Prop :=
  ∀ x : M, LinearIndependent ℂ (fun i : Fin g ↦ (φ i).1.1.1 x)

/-- Defining characterization of `EverywhereLinearlyIndependent`. -/
theorem everywhereLinearlyIndependent_def {g : ℕ} (φ : Fin g → HolomorphicOneForm E M) :
    EverywhereLinearlyIndependent φ ↔
      ∀ x : M, LinearIndependent ℂ (fun i : Fin g ↦ (φ i).1.1.1 x) := by
  rfl

/-- A tuple of holomorphic 1-forms is everywhere linearly independent if and only if every
nontrivial `ℂ`-linear combination has empty zero locus. -/
theorem everywhereLinearlyIndependent_iff_forall_zeroLocus_eq_empty {g : ℕ}
    (φ : Fin g → HolomorphicOneForm E M) :
    EverywhereLinearlyIndependent φ ↔
      ∀ c : Fin g → ℂ, c ≠ 0 → HolomorphicOneForm.zeroLocus (∑ i, c i • φ i) = ∅ := by
  simp only [everywhereLinearlyIndependent_def, Fintype.linearIndependent_iff, ne_eq,
    Set.eq_empty_iff_forall_notMem, mem_zeroLocus_iff]
  constructor
  · intro h c hc x hsum
    apply hc
    ext i
    apply h x c
    simpa only [coe_sum_apply, coe_smul_apply] using hsum
  · intro h x c hsum
    by_contra hc
    have hc_ne : c ≠ 0 := fun hc0 ↦ hc fun i ↦ congrFun hc0 i
    exact h c hc_ne x (by simpa only [coe_sum_apply, coe_smul_apply] using hsum)

/-- **Codimension Lower Bound Theorem**: if `φ : Fin g → HolomorphicOneForm E M` is
everywhere linearly independent on a nonempty complex manifold `M` and every form in a
subspace `W` has a nonempty zero locus, then `span (range φ)` meets `W` trivially and the
induced map `ℂ^g → H^0(M, Ω^1) ⧸ W` is injective. -/
theorem finrank_quotient_ge_of_everywhereLinearlyIndependent [Nonempty M] {g : ℕ}
    (φ : Fin g → HolomorphicOneForm E M) (hφ : EverywhereLinearlyIndependent φ)
    (W : Submodule ℂ (HolomorphicOneForm E M))
    (hW : ∀ α ∈ W, (HolomorphicOneForm.zeroLocus α).Nonempty) :
    Submodule.span ℂ (Set.range φ) ⊓ W = ⊥ ∧
      Function.Injective (W.mkQ ∘ₗ Fintype.linearCombination ℂ φ) := by
  have hdisj : Submodule.span ℂ (Set.range φ) ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    intro α hα
    obtain ⟨hspan, hmem⟩ := Submodule.mem_inf.mp hα
    rw [Submodule.mem_span_range_iff_exists_fun] at hspan
    obtain ⟨c, rfl⟩ := hspan
    by_cases hc : c = 0
    · simp [hc]
    · have hemp : HolomorphicOneForm.zeroLocus (∑ i, c i • φ i) = ∅ :=
        (everywhereLinearlyIndependent_iff_forall_zeroLocus_eq_empty φ).mp hφ c hc
      obtain ⟨x, hx⟩ := hW (∑ i, c i • φ i) hmem
      rw [hemp] at hx
      exact hx.elim
  refine ⟨hdisj, ?_⟩
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro c hc
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, Fintype.linearCombination_apply] at hc
  have hmem_span : (∑ i, c i • φ i) ∈ Submodule.span ℂ (Set.range φ) :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨c, rfl⟩
  have hbot : (∑ i, c i • φ i) ∈ (⊥ : Submodule ℂ (HolomorphicOneForm E M)) := by
    rw [← hdisj]
    exact ⟨hmem_span, hc⟩
  rw [Submodule.mem_bot] at hbot
  obtain ⟨x⟩ := ‹Nonempty M›
  have hsum_pt : ∑ i, c i • (φ i).1.1.1 x = 0 := by
    have h0 := congrArg (fun γ : HolomorphicOneForm E M ↦ γ.1.1.1 x) hbot
    change (∑ i, c i • φ i).1.1.1 x = 0 at h0
    simpa only [coe_sum_apply, coe_smul_apply] using h0
  have hc0 := Fintype.linearIndependent_iff.mp (hφ x) c hsum_pt
  rw [Submodule.mem_bot]
  exact funext hc0

/-- Finite-dimensional rank corollary of the codimension lower bound theorem:
`g ≤ Module.finrank ℂ (HolomorphicOneForm E M ⧸ W)`. -/
theorem finrank_quotient_ge [Nonempty M] [FiniteDimensional ℂ (HolomorphicOneForm E M)]
    {g : ℕ} (φ : Fin g → HolomorphicOneForm E M) (hφ : EverywhereLinearlyIndependent φ)
    (W : Submodule ℂ (HolomorphicOneForm E M))
    (hW : ∀ α ∈ W, (HolomorphicOneForm.zeroLocus α).Nonempty) :
    g ≤ Module.finrank ℂ (HolomorphicOneForm E M ⧸ W) := by
  have hinj := (finrank_quotient_ge_of_everywhereLinearlyIndependent φ hφ W hW).2
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using hle

end HolomorphicOneForm

end HolomorphicOneForms

/-! ### 2. Pointwise Koszul–Dolbeault exactness for nowhere-vanishing 1-forms -/

section KoszulExactness

variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- Exterior left multiplication by a covector `η : Module.Dual 𝕜 V` on alternating `p`-forms:
`(η ∧ α)(u₀, ..., uₚ) = ∑ i, (-1)^i * η(uᵢ) * α(u₀, ..., ûᵢ, ..., uₚ)`. -/
def altWedgeLeft (η : Module.Dual 𝕜 V) (p : ℕ) :
    (V [⋀^Fin p]→ₗ[𝕜] 𝕜) →ₗ[𝕜] (V [⋀^Fin (p + 1)]→ₗ[𝕜] 𝕜) where
  toFun α :=
    AlternatingMap.alternatizeUncurryFin
      { toFun := fun v ↦ η v • α
        map_add' := fun u v ↦ by simp [map_add, add_smul]
        map_smul' := fun c v ↦ by simp [map_smul, smul_smul] }
  map_add' α β := by
    ext u
    simp [AlternatingMap.alternatizeUncurryFin_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c α := by
    ext u
    simp only [AlternatingMap.alternatizeUncurryFin_apply, LinearMap.coe_mk, AddHom.coe_mk,
      RingHom.id_apply, smul_apply, smul_eq_mul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Defining formula for `altWedgeLeft` via `AlternatingMap.alternatizeUncurryFin`. -/
theorem altWedgeLeft_def (η : Module.Dual 𝕜 V) (p : ℕ) (α : V [⋀^Fin p]→ₗ[𝕜] 𝕜) :
    altWedgeLeft η p α =
      AlternatingMap.alternatizeUncurryFin (LinearMap.smulRight η α) := by
  rfl

/-- Evaluation formula for `altWedgeLeft`. -/
@[simp, grind =]
theorem altWedgeLeft_apply (η : Module.Dual 𝕜 V) (p : ℕ) (α : V [⋀^Fin p]→ₗ[𝕜] 𝕜)
    (u : Fin (p + 1) → V) :
    altWedgeLeft η p α u =
      ∑ i : Fin (p + 1), ((-1 : 𝕜) ^ (i : ℕ) * η (u i)) * α (i.removeNth u) := by
  simp only [altWedgeLeft_def, AlternatingMap.alternatizeUncurryFin_apply,
    LinearMap.smulRight_apply, smul_apply, smul_eq_mul, zsmul_eq_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Interior contraction by a vector `v : V` on alternating `(p + 1)`-forms:
`(ιᵥ β)(u₀, ..., uₚ₋₁) = β(v, u₀, ..., uₚ₋₁)`. -/
def altContract (v : V) (p : ℕ) :
    (V [⋀^Fin (p + 1)]→ₗ[𝕜] 𝕜) →ₗ[𝕜] (V [⋀^Fin p]→ₗ[𝕜] 𝕜) where
  toFun β := (AlternatingMap.curryLeft β) v
  map_add' β γ := by ext u; simp
  map_smul' c β := by ext u; simp

/-- Defining formula for `altContract` via `AlternatingMap.curryLeft`. -/
theorem altContract_def (v : V) (p : ℕ) (β : V [⋀^Fin (p + 1)]→ₗ[𝕜] 𝕜) :
    altContract v p β = AlternatingMap.curryLeft β v := by
  rfl

/-- Evaluation formula for `altContract`. -/
@[simp, grind =]
theorem altContract_apply (v : V) (p : ℕ) (β : V [⋀^Fin (p + 1)]→ₗ[𝕜] 𝕜) (u : Fin p → V) :
    altContract v p β u = β (Fin.cons v u) := by
  simp [altContract_def, Matrix.vecCons]

/-- Exterior left multiplication by `η` squares to zero: `η ∧ (η ∧ α) = 0`. -/
theorem altWedgeLeft_comp_altWedgeLeft (η : Module.Dual 𝕜 V) (p : ℕ) :
    altWedgeLeft η (p + 1) ∘ₗ altWedgeLeft η p = 0 := by
  ext α u
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, zero_apply]
  let f : V →ₗ[𝕜] V →ₗ[𝕜] V [⋀^Fin p]→ₗ[𝕜] 𝕜 :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (η x * η y) • α
          map_add' := fun y₁ y₂ ↦ by simp [map_add, mul_add, add_smul]
          map_smul' := fun c y ↦ by simp [map_smul, mul_left_comm, smul_smul] }
      map_add' := fun x₁ x₂ ↦ by ext y w; simp [map_add, add_mul, add_smul]
      map_smul' := fun c x ↦ by ext y w; simp [map_smul, mul_assoc, smul_smul] }
  have hsym : ∀ x y : V, f x y = f y x := fun x y ↦ by
    ext w
    simp [f, mul_comm]
  have hzero := congrArg (fun g : V [⋀^Fin (p + 2)]→ₗ[𝕜] 𝕜 ↦ g u)
    (AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric hsym)
  simpa [altWedgeLeft_apply, f, AlternatingMap.alternatizeUncurryFin_apply,
    Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using hzero

private lemma removeNth_cons_succ {n : ℕ} {α : Type*} (x : α) (u : Fin (n + 1) → α)
    (j : Fin (n + 1)) :
    Fin.removeNth (α := fun _ ↦ α) j.succ (Fin.cons x u) = Fin.cons x (j.removeNth u) :=
  Fin.cons_comp_succ_succAbove x u j

/-- **Cartan's homotopy identity** in degree `0`: `ιᵥ(η ∧ α) = η(v) • α`. -/
theorem altContract_zero_altWedgeLeft_zero (η : Module.Dual 𝕜 V) (v : V)
    (α : V [⋀^Fin 0]→ₗ[𝕜] 𝕜) :
    altContract v 0 (altWedgeLeft η 0 α) = (η v) • α := by
  ext u
  rw [altContract_apply, altWedgeLeft_apply, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_mul,
    Fin.cons_zero, smul_apply, smul_eq_mul]
  exact congrArg (fun w ↦ η v * α w) (Subsingleton.elim _ _)

/-- **Cartan's homotopy identity** in positive degree `p + 1`:
`ιᵥ(η ∧ α) + η ∧ (ιᵥ α) = η(v) • α`. -/
theorem altContract_altWedgeLeft_add_altWedgeLeft_altContract (η : Module.Dual 𝕜 V) (v : V)
    (p : ℕ) (α : V [⋀^Fin (p + 1)]→ₗ[𝕜] 𝕜) :
    altContract v (p + 1) (altWedgeLeft η (p + 1) α) +
      altWedgeLeft η p (altContract v p α) = (η v) • α := by
  ext u
  rw [add_apply, altContract_apply, altWedgeLeft_apply, altWedgeLeft_apply, Fin.sum_univ_succ]
  let w : Fin (p + 2) → V := Fin.cons v u
  have hhead : ((-1 : 𝕜) ^ ((0 : Fin (p + 2)) : ℕ) * η (w 0)) *
      α ((0 : Fin (p + 2)).removeNth w) = η v * α u := by
    have hrem : (0 : Fin (p + 2)).removeNth w = u := by
      ext k
      simp [w, Fin.removeNth_apply]
    simp [w, hrem]
  have htail :
      ∑ i : Fin (p + 1), ((-1 : 𝕜) ^ (i.succ : ℕ) * η (w i.succ)) * α (i.succ.removeNth w) +
        ∑ i : Fin (p + 1), ((-1 : 𝕜) ^ (i : ℕ) * η (u i)) *
          altContract v p α (i.removeNth u) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hw_succ : w i.succ = u i := by simp [w]
    have hw_rem : i.succ.removeNth w = Fin.cons v (i.removeNth u) := removeNth_cons_succ v u i
    rw [Fin.val_succ, pow_succ', neg_one_mul, hw_succ, hw_rem, altContract_apply]
    ring
  change ((-1 : 𝕜) ^ ((0 : Fin (p + 2)) : ℕ) * η (w 0)) * α ((0 : Fin (p + 2)).removeNth w) +
      ∑ i : Fin (p + 1), ((-1 : 𝕜) ^ (i.succ : ℕ) * η (w i.succ)) * α (i.succ.removeNth w) +
      ∑ i : Fin (p + 1), ((-1 : 𝕜) ^ (i : ℕ) * η (u i)) *
        altContract v p α (i.removeNth u) = (η v • α) u
  rw [hhead, add_assoc, htail, add_zero, smul_apply, smul_eq_mul]

/-- **Injectivity in degree 0 of the Koszul–Dolbeault complex** for a nonzero covector `η ≠ 0`. -/
theorem ker_altWedgeLeft_zero_eq_bot_of_ne_zero {η : Module.Dual 𝕜 V} (hη : η ≠ 0) :
    LinearMap.ker (altWedgeLeft η 0) = ⊥ := by
  obtain ⟨v, hv⟩ : ∃ v : V, η v ≠ 0 := by
    by_contra h
    push Not at h
    exact hη (LinearMap.ext h)
  rw [eq_bot_iff]
  intro α hα
  rw [LinearMap.mem_ker] at hα
  have hcartan := altContract_zero_altWedgeLeft_zero η v α
  rw [hα, map_zero] at hcartan
  have hsmul : η v • α = 0 := hcartan.symm
  rcases smul_eq_zero.mp hsmul with hc | hzero
  · exact absurd hc hv
  · exact hzero

/-- **Exactness of the Koszul–Dolbeault complex** for a nonzero covector `η ≠ 0`:
`ker (η ∧ ·) = range (η ∧ ·)` in every positive degree `p + 1`. -/
theorem ker_altWedgeLeft_eq_range_of_ne_zero {η : Module.Dual 𝕜 V} (hη : η ≠ 0) (p : ℕ) :
    LinearMap.ker (altWedgeLeft η (p + 1)) = LinearMap.range (altWedgeLeft η p) := by
  apply le_antisymm
  · obtain ⟨v, hv⟩ : ∃ v : V, η v ≠ 0 := by
      by_contra h
      push Not at h
      exact hη (LinearMap.ext h)
    intro α hα
    rw [LinearMap.mem_ker] at hα
    have hcartan := altContract_altWedgeLeft_add_altWedgeLeft_altContract η v p α
    rw [hα, map_zero, zero_add] at hcartan
    refine ⟨(η v)⁻¹ • altContract v p α, ?_⟩
    rw [map_smul, hcartan, smul_smul, inv_mul_cancel₀ hv, one_smul]
  · rintro _ ⟨α, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, altWedgeLeft_comp_altWedgeLeft,
      LinearMap.zero_apply]

end KoszulExactness

/-! ### 3. Support of torsion-free modules over polynomial rings -/

section TorsionFreeSupport

/-- If `L` is a submodule of a torsion-free `S`-module `N` over `S = MvPolynomial (Fin g) ℂ`
such that for every `v ∉ Z` the maximal ideal `ker (MvPolynomial.aeval v)` is not in
`Module.support S L`, then `Z = Set.univ` whenever `L ≠ ⊥`. -/
theorem eq_univ_of_notMem_support_mvPolynomial {g : ℕ} {N : Type*}
    [AddCommGroup N] [Module (MvPolynomial (Fin g) ℂ) N]
    [Module.IsTorsionFree (MvPolynomial (Fin g) ℂ) N]
    (L : Submodule (MvPolynomial (Fin g) ℂ) N) (hL : L ≠ ⊥)
    {Z : Set (Fin g → ℂ)}
    (hZ : ∀ v ∉ Z, (⟨RingHom.ker (MvPolynomial.aeval v).toRingHom, RingHom.ker_isPrime _⟩ :
      PrimeSpectrum (MvPolynomial (Fin g) ℂ)) ∉ Module.support (MvPolynomial (Fin g) ℂ) L) :
    Z = Set.univ := by
  have : Nontrivial L := Submodule.nontrivial_iff_ne_bot.mpr hL
  have hsupp : Module.support (MvPolynomial (Fin g) ℂ) L = Set.univ :=
    Module.support_of_isTorsionFree
  ext v
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  by_contra hv
  have hnot := hZ v hv
  rw [hsupp] at hnot
  exact hnot trivial

/-- Annihilator-polynomial formulation: if `L ≠ ⊥` inside a torsion-free `MvPolynomial (Fin g) ℂ`
module `N` and for every `v ∉ Z` some polynomial `f` with `MvPolynomial.eval v f ≠ 0`
annihilates `L`, then `Z = Set.univ`. -/
theorem eq_univ_of_annihilator_notMem_eval_mvPolynomial {g : ℕ} {N : Type*}
    [AddCommGroup N] [Module (MvPolynomial (Fin g) ℂ) N]
    [Module.IsTorsionFree (MvPolynomial (Fin g) ℂ) N]
    (L : Submodule (MvPolynomial (Fin g) ℂ) N) (hL : L ≠ ⊥)
    {Z : Set (Fin g → ℂ)}
    (hZ : ∀ v ∉ Z, ∃ f : MvPolynomial (Fin g) ℂ,
      MvPolynomial.eval v f ≠ 0 ∧ ∀ m ∈ L, f • m = 0) :
    Z = Set.univ := by
  refine eq_univ_of_notMem_support_mvPolynomial L hL fun v hv ↦ ?_
  rw [Module.notMem_support_iff']
  obtain ⟨f, hf_ne, hf_ann⟩ := hZ v hv
  intro m
  refine ⟨f, ?_, Subtype.ext (hf_ann m.1 m.2)⟩
  simpa [RingHom.mem_ker, MvPolynomial.aeval_eq_eval] using hf_ne

end TorsionFreeSupport

/-! ### 4. Linear translates and cohomology jump-locus constancy -/

section JumpLoci

/-- A subset `L ⊆ P × V` is a *linear translate* relative to `P₀ : AddSubgroup P` if it is a
coset `(p₀, v₀) + Q × W` where `Q ≤ P₀` is an additive subgroup and `W` is a `ℂ`-subspace of
`V` satisfying `Q = P₀ → W = ⊤`. -/
def IsLinearTranslate {P V : Type*} [AddCommGroup P] [AddCommGroup V] [Module ℂ V]
    (P₀ : AddSubgroup P) (L : Set (P × V)) : Prop :=
  ∃ (p₀ : P) (v₀ : V) (Q : AddSubgroup P) (W : Submodule ℂ V),
    Q ≤ P₀ ∧ (Q = P₀ → W = ⊤) ∧ L = {x : P × V | x.1 - p₀ ∈ Q ∧ x.2 - v₀ ∈ W}

/-- Defining characterization of `IsLinearTranslate`. -/
@[simp, grind =]
theorem isLinearTranslate_iff {P V : Type*} [AddCommGroup P] [AddCommGroup V] [Module ℂ V]
    (P₀ : AddSubgroup P) (L : Set (P × V)) :
    IsLinearTranslate P₀ L ↔
      ∃ (p₀ : P) (v₀ : V) (Q : AddSubgroup P) (W : Submodule ℂ V),
        Q ≤ P₀ ∧ (Q = P₀ → W = ⊤) ∧ L = {x : P × V | x.1 - p₀ ∈ Q ∧ x.2 - v₀ ∈ W} := by
  rfl

/-- Untracked defining equation of `IsLinearTranslate`. -/
theorem isLinearTranslate_def {P V : Type*} [AddCommGroup P] [AddCommGroup V] [Module ℂ V]
    (P₀ : AddSubgroup P) (L : Set (P × V)) :
    IsLinearTranslate P₀ L =
      ∃ (p₀ : P) (v₀ : V) (Q : AddSubgroup P) (W : Submodule ℂ V),
        Q ≤ P₀ ∧ (Q = P₀ → W = ⊤) ∧ L = {x : P × V | x.1 - p₀ ∈ Q ∧ x.2 - v₀ ∈ W} := by
  rfl

/-- **Connected-component criterion**: for a linear translate `L` anchored at `(p₀, v₀)` with
`(p₀, v₀) ∈ L`, `L` equals the whole fiber `(p₀ + P₀) × V` if and only if its first projection
equals the coset `p₀ + P₀`. -/
theorem isConnectedComponent_iff_fst_image_eq {P V : Type*} [AddCommGroup P]
    [AddCommGroup V] [Module ℂ V] (P₀ : AddSubgroup P) (L : Set (P × V))
    (p₀ : P) (v₀ : V) (Q : AddSubgroup P) (W : Submodule ℂ V)
    (hQ : Q ≤ P₀) (hQP : Q = P₀ → W = ⊤)
    (hL : L = {x : P × V | x.1 - p₀ ∈ Q ∧ x.2 - v₀ ∈ W}) :
    L = {x : P × V | x.1 - p₀ ∈ P₀} ↔ Prod.fst '' L = (p₀ + ·) '' (P₀ : Set P) := by
  constructor
  · intro h
    subst h
    ext p
    simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists, exists_and_right, exists_eq_right]
    refine ⟨fun ⟨v, hp⟩ ↦ ⟨p - p₀, hp, by abel⟩, fun ⟨q, hq, hqp⟩ ↦ ⟨v₀, ?_⟩⟩
    rw [← hqp]
    simpa [add_sub_cancel_left] using hq
  · intro hfst
    have hQP_eq : Q = P₀ := by
      refine le_antisymm hQ fun q hq ↦ ?_
      have hp_mem : p₀ + q ∈ (p₀ + ·) '' (P₀ : Set P) := ⟨q, hq, rfl⟩
      rw [← hfst] at hp_mem
      obtain ⟨⟨p, v⟩, hpv, hp_eq⟩ := hp_mem
      simp only at hp_eq
      rw [hL, Set.mem_ofPred_eq] at hpv
      simpa [hp_eq, add_sub_cancel_left] using hpv.1
    have hW : W = ⊤ := hQP hQP_eq
    ext ⟨p, v⟩
    simp [hL, hQP_eq, hW]

/-- In a connected topological additive group, every proper closed subgroup has empty
interior. -/
theorem AddSubgroup.interior_eq_empty_of_ne_top {P : Type*} [AddCommGroup P]
    [TopologicalSpace P] [IsTopologicalAddGroup P] [ConnectedSpace P]
    {Q : AddSubgroup P} (hQ_closed : IsClosed (Q : Set P)) (hQ_ne : Q ≠ ⊤) :
    interior (Q : Set P) = ∅ := by
  by_contra hne
  obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hQ_open : IsOpen (Q : Set P) :=
    Q.isOpen_of_mem_nhds (mem_interior_iff_mem_nhds.mp hq)
  have hclopen : IsClopen (Q : Set P) := ⟨hQ_closed, hQ_open⟩
  rcases isClopen_iff.mp hclopen with hbot | htop
  · have h0 : (0 : P) ∈ (Q : Set P) := Q.zero_mem
    rw [hbot] at h0
    exact h0
  · apply hQ_ne
    ext x
    have hx : x ∈ (Q : Set P) := htop ▸ Set.mem_univ x
    exact ⟨fun _ ↦ trivial, fun _ ↦ hx⟩

/-- A finite union of closed sets with empty interior has empty interior (in any topological
space, with no Baire hypothesis). -/
theorem IsClosed.interior_biUnion_eq_empty {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (F : ι → Set X)
    (hclosed : ∀ i ∈ s, IsClosed (F i)) (hint : ∀ i ∈ s, interior (F i) = ∅) :
    interior (⋃ i ∈ s, F i) = ∅ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hcons : (⋃ i ∈ Finset.cons a s ha, F i) = F a ∪ ⋃ i ∈ s, F i := by
      ext x
      simp [Finset.mem_cons]
    rw [hcons]
    have hFa : IsClosed (F a) := hclosed a (Finset.mem_cons_self a s)
    have ha_int : interior (F a) = ∅ := hint a (Finset.mem_cons_self a s)
    have hs_int : interior (⋃ i ∈ s, F i) = ∅ :=
      ih (fun i hi ↦ hclosed i (Finset.mem_cons_of_mem hi))
        (fun i hi ↦ hint i (Finset.mem_cons_of_mem hi))
    by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hopen : IsOpen (interior (F a ∪ ⋃ i ∈ s, F i)) := isOpen_interior
    have hdiff_open : IsOpen (interior (F a ∪ ⋃ i ∈ s, F i) \ F a) :=
      hopen.sdiff hFa
    have hdiff_sub : interior (F a ∪ ⋃ i ∈ s, F i) \ F a ⊆ ⋃ i ∈ s, F i := by
      intro y ⟨hy1, hy2⟩
      exact (interior_subset hy1).resolve_left hy2
    have hdiff_sub_int : interior (F a ∪ ⋃ i ∈ s, F i) \ F a ⊆ interior (⋃ i ∈ s, F i) :=
      interior_maximal hdiff_sub hdiff_open
    rw [hs_int, Set.subset_empty_iff, Set.sdiff_eq_empty] at hdiff_sub_int
    have hsub_a : interior (F a ∪ ⋃ i ∈ s, F i) ⊆ interior (F a) :=
      interior_maximal hdiff_sub_int hopen
    rw [ha_int, Set.subset_empty_iff] at hsub_a
    exact hne hsub_a

/-- **Connected Topological Group Non-Covering Lemma**: in a connected topological additive
group `P`, the complement of any finite union of proper closed cosets `pᵢ + Qᵢ` (`Qᵢ ≠ ⊤`) is
dense and open, hence nonempty. -/
theorem exists_notMem_biUnion_proper_closed_cosets {P ι : Type*} [AddCommGroup P]
    [TopologicalSpace P] [IsTopologicalAddGroup P] [ConnectedSpace P]
    (s : Finset ι) (p : ι → P) (Q : ι → AddSubgroup P)
    (hQ_closed : ∀ i ∈ s, IsClosed (Q i : Set P)) (hQ_ne : ∀ i ∈ s, Q i ≠ ⊤) :
    IsOpen (⋃ i ∈ s, (p i + ·) '' (Q i : Set P))ᶜ ∧
      Dense (⋃ i ∈ s, (p i + ·) '' (Q i : Set P))ᶜ ∧
      ∃ α : P, α ∉ ⋃ i ∈ s, (p i + ·) '' (Q i : Set P) := by
  have hcoset_closed : ∀ i ∈ s, IsClosed ((p i + ·) '' (Q i : Set P)) := by
    intro i hi
    have heq : (p i + ·) '' (Q i : Set P) = (fun x ↦ x - p i) ⁻¹' (Q i : Set P) := by
      ext x
      simp only [Set.mem_image, SetLike.mem_coe, Set.mem_preimage]
      exact ⟨fun ⟨q, hq, hqp⟩ ↦ by rw [← hqp, add_sub_cancel_left]; exact hq,
        fun hx ↦ ⟨x - p i, hx, by abel⟩⟩
    rw [heq]
    exact (hQ_closed i hi).preimage (continuous_id.sub continuous_const)
  have hcoset_int : ∀ i ∈ s, interior ((p i + ·) '' (Q i : Set P)) = ∅ := by
    intro i hi
    have hint_Q : interior (Q i : Set P) = ∅ :=
      AddSubgroup.interior_eq_empty_of_ne_top (hQ_closed i hi) (hQ_ne i hi)
    have hhomeo : Homeomorph.addLeft (p i) '' (Q i : Set P) = (p i + ·) '' (Q i : Set P) :=
      rfl
    rw [← hhomeo, ← Homeomorph.image_interior, hint_Q, Set.image_empty]
  have hunion_closed : IsClosed (⋃ i ∈ s, (p i + ·) '' (Q i : Set P)) :=
    isClosed_biUnion_finset hcoset_closed
  have hunion_int : interior (⋃ i ∈ s, (p i + ·) '' (Q i : Set P)) = ∅ :=
    IsClosed.interior_biUnion_eq_empty s _ hcoset_closed hcoset_int
  have hdense : Dense (⋃ i ∈ s, (p i + ·) '' (Q i : Set P))ᶜ :=
    interior_eq_empty_iff_dense_compl.mp hunion_int
  exact ⟨hunion_closed.isOpen_compl, hdense, hdense.nonempty⟩

/-- **Jump-Locus Constancy Dichotomy**: let `P` be a connected topological additive group, `V` a
complex vector space, and `r : P × V → ℕ` a bounded rank function (`∀ x, r x ≤ B`) whose
superlevel sets `{x | m ≤ r x}` are finite unions of closed linear translates relative to `⊤`.
Then there exists `α : P` (in fact on a dense open subset of `P`) such that `v ↦ r (α, v)` is
constant on `V`. -/
theorem exists_forall_const_on_slice_of_finite_linear_translates {P V : Type*}
    [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P] [ConnectedSpace P]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (r : P × V → ℕ) (B : ℕ) (hB : ∀ x, r x ≤ B)
    (hsup : ∀ m ≤ B, ∃ (ι : Type*) (s : Finset ι) (L : ι → Set (P × V)),
      (∀ i ∈ s, IsLinearTranslate (⊤ : AddSubgroup P) (L i) ∧ IsClosed (L i)) ∧
      {x : P × V | m ≤ r x} = ⋃ i ∈ s, L i) :
    ∃ U : Set P, IsOpen U ∧ Dense U ∧ U.Nonempty ∧
      ∀ α ∈ U, ∀ v w : V, r (α, v) = r (α, w) := by
  classical
  have hlevel : ∀ m ≤ B, ∃ U : Set P, IsOpen U ∧ Dense U ∧
      ∀ α ∈ U, ∀ v w : V, (m ≤ r (α, v) ↔ m ≤ r (α, w)) := by
    intro m hm
    obtain ⟨ι, s, L, hL, heq⟩ := hsup m hm
    have hL_data : ∀ i, i ∈ s → ∃ (p₀ : P) (v₀ : V) (Q : AddSubgroup P) (W : Submodule ℂ V),
        (Q = ⊤ → W = ⊤) ∧ L i = {x : P × V | x.1 - p₀ ∈ Q ∧ x.2 - v₀ ∈ W} := by
      intro i hi
      obtain ⟨p₀, v₀, Q, W, _, hQW, hLi⟩ := (hL i hi).1
      exact ⟨p₀, v₀, Q, W, hQW, hLi⟩
    choose p₀ v₀ Q W hQW hLi using fun i (hi : i ∈ s) ↦ hL_data i hi
    let sProp : Finset {i // i ∈ s} := s.attach.filter fun i ↦ Q i.1 i.2 ≠ ⊤
    have hQ_closed : ∀ i ∈ sProp, IsClosed (Q i.1 i.2 : Set P) := by
      intro i _
      have hL_closed : IsClosed (L i.1) := (hL i.1 i.2).2
      have hcont : Continuous (fun p : P ↦ (p, v₀ i.1 i.2)) :=
        continuous_id.prodMk continuous_const
      have hpre : (fun p : P ↦ (p, v₀ i.1 i.2)) ⁻¹' (L i.1) =
          (p₀ i.1 i.2 + ·) '' (Q i.1 i.2 : Set P) := by
        ext p
        rw [Set.mem_preimage, hLi i.1 i.2, Set.mem_ofPred_eq, sub_self, Set.mem_image]
        exact ⟨fun hp ↦ ⟨p - p₀ i.1 i.2, hp.1, by abel⟩,
          fun ⟨q, hq, hqp⟩ ↦ ⟨by rw [← hqp, add_sub_cancel_left]; exact hq, W i.1 i.2 |>.zero_mem⟩⟩
      have himg_closed : IsClosed ((p₀ i.1 i.2 + ·) '' (Q i.1 i.2 : Set P)) := by
        rw [← hpre]
        exact hL_closed.preimage hcont
      have hQeq : (Q i.1 i.2 : Set P) =
          (fun p : P ↦ p₀ i.1 i.2 + p) ⁻¹' ((p₀ i.1 i.2 + ·) '' (Q i.1 i.2 : Set P)) := by
        ext q
        simp
      rw [hQeq]
      exact himg_closed.preimage (continuous_const.add continuous_id)
    have hQ_ne : ∀ i ∈ sProp, Q i.1 i.2 ≠ ⊤ := fun i hi ↦ (Finset.mem_filter.mp hi).2
    obtain ⟨hopen, hdense, _⟩ := exists_notMem_biUnion_proper_closed_cosets sProp
      (fun i ↦ p₀ i.1 i.2) (fun i ↦ Q i.1 i.2) hQ_closed hQ_ne
    refine ⟨(⋃ i ∈ sProp, (p₀ i.1 i.2 + ·) '' (Q i.1 i.2 : Set P))ᶜ, hopen, hdense, ?_⟩
    intro α hα v w
    have hmem_iff : ∀ u : V, m ≤ r (α, u) ↔
        ∃ (i : ι) (hi : i ∈ s), Q i hi = ⊤ := by
      intro u
      change (α, u) ∈ {x : P × V | m ≤ r x} ↔ _
      rw [heq, Set.mem_iUnion₂]
      constructor
      · rintro ⟨i, hi, hu⟩
        refine ⟨i, hi, ?_⟩
        by_contra hne
        apply hα
        rw [Set.mem_iUnion₂]
        refine ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hne⟩, ?_⟩
        rw [hLi i hi, Set.mem_ofPred_eq] at hu
        exact ⟨α - p₀ i hi, hu.1, by abel_nf⟩
      · rintro ⟨i, hi, htop⟩
        refine ⟨i, hi, ?_⟩
        rw [hLi i hi, Set.mem_ofPred_eq, htop, hQW i hi htop]
        exact ⟨trivial, trivial⟩
    rw [hmem_iff v, hmem_iff w]
  choose U hU_open hU_dense hU_const using fun m (hm : m ≤ B) ↦ hlevel m hm
  let Uall : Set P := ⋂ m ∈ Finset.range (B + 1),
    if hm : m ≤ B then U m hm else Set.univ
  have hUall_open : IsOpen Uall := by
    refine isOpen_biInter_finset fun m hm ↦ ?_
    have hmB : m ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp only [hmB, ↓reduceDIte]
    exact hU_open m hmB
  have hUall_dense : Dense Uall := by
    have h_ind : ∀ (t : Finset ℕ),
        Dense (⋂ m ∈ t, if hm : m ≤ B then U m hm else Set.univ) := by
      intro t
      induction t using Finset.cons_induction with
      | empty => simp [dense_univ]
      | cons a s ha ih =>
        have hcons : (⋂ m ∈ Finset.cons a s ha, if hm : m ≤ B then U m hm else Set.univ) =
            (if hm : a ≤ B then U a hm else Set.univ) ∩
              (⋂ m ∈ s, if hm : m ≤ B then U m hm else Set.univ) := by
          ext p
          simp
        rw [hcons]
        by_cases haB : a ≤ B
        · simp only [haB, ↓reduceDIte]
          exact (hU_dense a haB).inter_of_isOpen_left ih (hU_open a haB)
        · simp only [haB, ↓reduceDIte, Set.univ_inter]
          exact ih
    exact h_ind (Finset.range (B + 1))
  refine ⟨Uall, hUall_open, hUall_dense, hUall_dense.nonempty, fun α hα v w ↦ ?_⟩
  apply Nat.le_antisymm
  · have hm : r (α, v) ≤ B := hB (α, v)
    have hαm : α ∈ U (r (α, v)) hm := by
      have hmem := Set.mem_iInter₂.mp hα (r (α, v)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
      simpa [hm] using hmem
    exact (hU_const (r (α, v)) hm α hαm v w).mp le_rfl
  · have hm : r (α, w) ≤ B := hB (α, w)
    have hαm : α ∈ U (r (α, w)) hm := by
      have hmem := Set.mem_iInter₂.mp hα (r (α, w)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
      simpa [hm] using hmem
    exact (hU_const (r (α, w)) hm α hαm v w).mpr le_rfl

end JumpLoci

/-! ### 5. Concrete `[Nontrivial]` manifold witnesses -/

section Witnesses

private noncomputable def dzComplexPlaneSmooth : SmoothForm 𝓘(ℝ, ℂ) ℂ ℂ 1 :=
  SmoothForm.const (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ 0 (ContinuousLinearMap.id ℝ ℂ))

private theorem dzComplexPlaneSmooth_apply (z v : ℂ) :
    dzComplexPlaneSmooth.1 z ![v] = v := by
  change (SmoothForm.const
    (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ 0 (ContinuousLinearMap.id ℝ ℂ))).1 z ![v] = v
  rw [SmoothForm.const_apply]
  rfl

private theorem dzComplexPlaneSmooth_isOfType :
    dzComplexPlaneSmooth.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) 1 0 := by
  rw [SmoothForm.isOfType_one_zero_iff]
  intro z v
  let v' : ℂ := v
  change dzComplexPlaneSmooth.1 z ![SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ z v'] =
    Complex.I • dzComplexPlaneSmooth.1 z ![v']
  rw [SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ) z v',
    dzComplexPlaneSmooth_apply, dzComplexPlaneSmooth_apply]

private theorem dzComplexPlaneSmooth_delBar :
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ).delBar dzComplexPlaneSmooth = 0 := by
  rw [dzComplexPlaneSmooth_isOfType.delBar_eq_zero_iff]
  have hfun : (fun y : ℂ ↦ dzComplexPlaneSmooth.1 y ![(1 : ℂ)]) = fun _ ↦ (1 : ℂ) := by
    funext y
    exact dzComplexPlaneSmooth_apply y 1
  rw [hfun]
  exact differentiable_const (1 : ℂ)

private lemma exists_gaussianTorusHolomorphicSmoothForm :
    ∃ β : SmoothForm 𝓘(ℝ, ℂ) PaperLib.Geometry.Complex.GaussianComplexTorus ℂ 1,
      SmoothForm.mpullback
        (Quotient.mk (AddAction.orbitRel PaperLib.Geometry.Complex.gaussianLattice ℂ))
        ((TauCeti.isLocalDiffeomorph_addQuotientMk
          (G := PaperLib.Geometry.Complex.gaussianLattice) (M := ℂ)
          (I := 𝓘(ℂ, ℂ)) (n := ∞)).restrictScalars ℝ).contMDiff β =
        dzComplexPlaneSmooth := by
  have hqR := (TauCeti.isLocalDiffeomorph_addQuotientMk
    (G := PaperLib.Geometry.Complex.gaussianLattice) (M := ℂ)
    (I := 𝓘(ℂ, ℂ)) (n := ∞)).restrictScalars ℝ
  refine (hqR.exists_smoothForm_mpullback_eq_iff Quotient.mk_surjective
    (σ := fun (a : PaperLib.Geometry.Complex.gaussianLattice) (z : ℂ) ↦ a +ᵥ z)
    (fun a ↦ (contDiff_const.add contDiff_id).contMDiff)
    (fun a ↦ funext fun z ↦ Quotient.sound ⟨a, rfl⟩)
    (fun x y hxy ↦ Or.inr (by obtain ⟨a, rfl⟩ := Quotient.exact hxy; exact ⟨-a, by simp⟩))).mpr
    fun a ↦ SmoothBundleForm.ext fun z v ↦ ?_
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  have ha (w : TangentSpace 𝓘(ℝ, ℂ) z) :
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (a +ᵥ · : ℂ → ℂ) z w = w :=
    DFunLike.congr_fun (((hasFDerivAt_id z).const_add (a : ℂ)).hasMFDerivAt :
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (a +ᵥ · : ℂ → ℂ) z
        (ContinuousLinearMap.id ℝ ℂ)).mfderiv w
  rw [hv, SmoothForm.mpullback_apply]
  have hcomp : (fun i : Fin 1 ↦
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (a +ᵥ · : ℂ → ℂ) z (![v 0] i)) = ![v 0] := by
    ext i
    fin_cases i
    exact ha (v 0)
  rw [hcomp]
  exact (dzComplexPlaneSmooth_apply (a +ᵥ z) (v 0)).trans
    (dzComplexPlaneSmooth_apply z (v 0)).symm

private noncomputable def gaussianTorusHolomorphicSmoothForm :
    SmoothForm 𝓘(ℝ, ℂ) PaperLib.Geometry.Complex.GaussianComplexTorus ℂ 1 :=
  Classical.choose exists_gaussianTorusHolomorphicSmoothForm

private theorem mpullback_gaussianTorusHolomorphicSmoothForm :
    SmoothForm.mpullback
      (Quotient.mk (AddAction.orbitRel PaperLib.Geometry.Complex.gaussianLattice ℂ))
      ((TauCeti.isLocalDiffeomorph_addQuotientMk
        (G := PaperLib.Geometry.Complex.gaussianLattice) (M := ℂ)
        (I := 𝓘(ℂ, ℂ)) (n := ∞)).restrictScalars ℝ).contMDiff
      gaussianTorusHolomorphicSmoothForm = dzComplexPlaneSmooth :=
  Classical.choose_spec exists_gaussianTorusHolomorphicSmoothForm

/-- The canonical global nowhere-vanishing holomorphic 1-form `dz` on
`PaperLib.Geometry.Complex.GaussianComplexTorus`, descended from `ℂ`. -/
def gaussianTorusHolomorphicOneForm :
    HolomorphicOneForm ℂ PaperLib.Geometry.Complex.GaussianComplexTorus := by
  have hqℂ : IsLocalDiffeomorph 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞
      (Quotient.mk (AddAction.orbitRel PaperLib.Geometry.Complex.gaussianLattice ℂ)) :=
    TauCeti.isLocalDiffeomorph_addQuotientMk
  have hqR := hqℂ.restrictScalars ℝ
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr
    (hqℂ.contMDiff.mdifferentiable (by simp))
  have htype : gaussianTorusHolomorphicSmoothForm.IsOfType
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ
        PaperLib.Geometry.Complex.GaussianComplexTorus) 1 0 := by
    rw [SmoothForm.isOfType_one_zero_iff]
    intro x v
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨v₀, rfl⟩ := (hqR.isInvertible_mfderiv (by simp) z).surjective v
    have hvJ := (isPseudoholomorphic_iff.mp hJ z).mfderiv_apply_commute v₀
    have h1 := congrArg (fun γ : SmoothForm 𝓘(ℝ, ℂ) ℂ ℂ 1 ↦ γ.1 z ![v₀])
      mpullback_gaussianTorusHolomorphicSmoothForm
    have h2 := congrArg (fun γ : SmoothForm 𝓘(ℝ, ℂ) ℂ ℂ 1 ↦
      γ.1 z ![SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ z v₀])
      mpullback_gaussianTorusHolomorphicSmoothForm
    simp only [SmoothForm.mpullback_apply] at h1 h2
    have hm1 : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
        (Quotient.mk (AddAction.orbitRel PaperLib.Geometry.Complex.gaussianLattice ℂ)) z
          (![v₀] i)) =
        ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
          (Quotient.mk (AddAction.orbitRel PaperLib.Geometry.Complex.gaussianLattice ℂ)) z v₀] := by
      ext i; fin_cases i; rfl
    have hm2 : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
        (Quotient.mk (AddAction.orbitRel PaperLib.Geometry.Complex.gaussianLattice ℂ)) z
          (![SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ z v₀] i)) =
        ![SmoothAlmostComplexStructure.ofComplexManifold ℂ
          PaperLib.Geometry.Complex.GaussianComplexTorus
          (Quotient.mk (AddAction.orbitRel PaperLib.Geometry.Complex.gaussianLattice ℂ) z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
            (Quotient.mk (AddAction.orbitRel PaperLib.Geometry.Complex.gaussianLattice ℂ)) z
              v₀)] := by
      ext i; fin_cases i; exact hvJ
    rw [hm1] at h1
    rw [hm2] at h2
    have hdz := (SmoothForm.isOfType_one_zero_iff.mp dzComplexPlaneSmooth_isOfType) z v₀
    rw [← h1, ← h2] at hdz
    exact hdz
  have hdelBar : (SmoothAlmostComplexStructure.ofComplexManifold ℂ
      PaperLib.Geometry.Complex.GaussianComplexTorus).delBar
      gaussianTorusHolomorphicSmoothForm = 0 := by
    have hinj : Function.Injective (SmoothForm.mpullback
        (Quotient.mk (AddAction.orbitRel PaperLib.Geometry.Complex.gaussianLattice ℂ))
        hqR.contMDiff (F := ℂ) (k := 2)) :=
      fun a b hab ↦ Subtype.ext (hqR.mpullback_injective (by simp) Quotient.mk_surjective
        (by simpa [SmoothForm.coe_mpullback] using congrArg Subtype.val hab))
    apply hinj
    rw [SmoothAlmostComplexStructure.mpullback_delBar _ hqR.contMDiff hJ,
      mpullback_gaussianTorusHolomorphicSmoothForm, dzComplexPlaneSmooth_delBar, map_zero]
  exact ⟨⟨gaussianTorusHolomorphicSmoothForm,
    ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
      PaperLib.Geometry.Complex.GaussianComplexTorus).mem_typeForms
      1 0 gaussianTorusHolomorphicSmoothForm).mpr htype⟩,
    (Dolbeault.mem_closedForms 1 0 _).mpr hdelBar⟩

private theorem mpullback_gaussianTorusHolomorphicOneForm :
    SmoothForm.mpullback
      (Quotient.mk (AddAction.orbitRel PaperLib.Geometry.Complex.gaussianLattice ℂ))
      ((TauCeti.isLocalDiffeomorph_addQuotientMk
        (G := PaperLib.Geometry.Complex.gaussianLattice) (M := ℂ)
        (I := 𝓘(ℂ, ℂ)) (n := ∞)).restrictScalars ℝ).contMDiff
      gaussianTorusHolomorphicOneForm.1.1 = dzComplexPlaneSmooth :=
  mpullback_gaussianTorusHolomorphicSmoothForm

/-- The zero locus of `gaussianTorusHolomorphicOneForm` on `GaussianComplexTorus` is empty. -/
@[simp]
theorem zeroLocus_gaussianTorusHolomorphicOneForm :
    HolomorphicOneForm.zeroLocus gaussianTorusHolomorphicOneForm = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
  have hqℂ : IsLocalDiffeomorph 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞
      (Quotient.mk (AddAction.orbitRel PaperLib.Geometry.Complex.gaussianLattice ℂ)) :=
    TauCeti.isLocalDiffeomorph_addQuotientMk
  have hqR := hqℂ.restrictScalars ℝ
  have hx' : (SmoothForm.mpullback
      (Quotient.mk (AddAction.orbitRel PaperLib.Geometry.Complex.gaussianLattice ℂ))
      hqR.contMDiff gaussianTorusHolomorphicOneForm.1.1).1 z = 0 := by
    rw [SmoothForm.coe_mpullback]
    exact ((hqR z).mpullback_apply_eq_zero_iff (by simp)).mpr
      ((HolomorphicOneForm.mem_zeroLocus_iff _ _).mp hx)
  rw [mpullback_gaussianTorusHolomorphicOneForm] at hx'
  have h1 : dzComplexPlaneSmooth.1 z ![(1 : ℂ)] = 0 := by
    rw [hx']
    rfl
  rw [dzComplexPlaneSmooth_apply] at h1
  exact one_ne_zero h1

/-- The singleton family `![gaussianTorusHolomorphicOneForm]` is everywhere linearly
independent on `PaperLib.Geometry.Complex.GaussianComplexTorus`. -/
theorem everywhereLinearlyIndependent_gaussianTorusHolomorphicOneForm :
    HolomorphicOneForm.EverywhereLinearlyIndependent ![gaussianTorusHolomorphicOneForm] := by
  rw [HolomorphicOneForm.everywhereLinearlyIndependent_iff_forall_zeroLocus_eq_empty]
  intro c hc
  have hc0 : c 0 ≠ 0 := by
    intro h0
    apply hc
    ext i
    fin_cases i
    exact h0
  have hsum : (∑ i : Fin 1, c i • ![gaussianTorusHolomorphicOneForm] i) =
      c 0 • gaussianTorusHolomorphicOneForm := by
    simp
  rw [hsum, HolomorphicOneForm.zeroLocus_smul_of_ne_zero hc0,
    zeroLocus_gaussianTorusHolomorphicOneForm]

/-- Every holomorphic 1-form on the Riemann sphere `OnePoint ℂ` vanishes identically. -/
theorem eq_zero_of_mem_holomorphicOneForm_onePoint
    (φ : HolomorphicOneForm ℂ (OnePoint ℂ)) : φ = 0 := by
  let Φ := (OnePoint.diffeomorphProjectivization ℂ ∞).symm
  have hΦR := Φ.isLocalDiffeomorph.restrictScalars ℝ
  have hJ : IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ)))
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) Φ :=
    isPseudoholomorphic_ofComplexManifold_iff.mpr
      (Φ.contMDiff.mdifferentiable (by simp))
  let ψ := SmoothForm.mpullback Φ hΦR.contMDiff φ.1.1
  have htype : ψ.IsOfType
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ))) 1 0 :=
    (((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).mem_typeForms 1 0
      φ.1.1).mp φ.1.2).mpullback hΦR.contMDiff hJ
  have hdelBar : (SmoothAlmostComplexStructure.ofComplexManifold (Fin 1 → ℂ)
      (ℙ ℂ (Fin 2 → ℂ))).delBar ψ = 0 := by
    rw [← SmoothAlmostComplexStructure.mpullback_delBar _ hΦR.contMDiff hJ,
      (Dolbeault.mem_closedForms 1 0 φ.1).mp φ.2, map_zero]
  have hψ0 : ψ = 0 := htype.eq_zero_of_delBar_eq_zero_projectivization hdelBar
  have h0 : SmoothForm.mpullback Φ hΦR.contMDiff φ.1.1 =
      SmoothForm.mpullback Φ hΦR.contMDiff (0 : SmoothForm 𝓘(ℝ, ℂ) (OnePoint ℂ) ℂ 1) := by
    rw [map_zero]
    exact hψ0
  have hinj := hΦR.mpullback_injective (F := ℂ) (k := 1) (by simp) Φ.surjective
  apply Subtype.ext
  apply Subtype.ext
  exact Subtype.ext (hinj (by simpa [SmoothForm.coe_mpullback] using congrArg Subtype.val h0))

/-- There does not exist an everywhere linearly independent holomorphic 1-form on `OnePoint ℂ`. -/
theorem not_exists_everywhereLinearlyIndependent_onePoint :
    ¬ ∃ φ : Fin 1 → HolomorphicOneForm ℂ (OnePoint ℂ),
      HolomorphicOneForm.EverywhereLinearlyIndependent φ := by
  rintro ⟨φ, hφ⟩
  have h0 : φ 0 = 0 := eq_zero_of_mem_holomorphicOneForm_onePoint (φ 0)
  have hli := (HolomorphicOneForm.everywhereLinearlyIndependent_iff_forall_zeroLocus_eq_empty φ).mp
    hφ (fun _ ↦ (1 : ℂ)) (by simp [funext_iff])
  have hsum : (∑ i : Fin 1, (1 : ℂ) • φ i) = 0 := by
    simp [h0]
  rw [hsum, HolomorphicOneForm.zeroLocus_zero] at hli
  have hmem : ((0 : ℂ) : OnePoint ℂ) ∈ (∅ : Set (OnePoint ℂ)) := by
    rw [← hli]
    trivial
  exact hmem

end Witnesses

end TauCeti
