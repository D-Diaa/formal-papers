/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NonarchimedeanExtension.CompactMap
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Strict Short Exact Sequences, Dual Exactness, Spaces of Compact Type, and Nuclearity

Strict short exact sequences of topological vector spaces over a normed field `K`, topological
splittings, contravariant continuous-dual (`→L[K] W` and `StrongDual K`) exactness on split and
finite-dimensional strict extensions, compactness descent and lifting, spaces of compact type,
non-archimedean nuclear spaces, and `ℚ_[p]` / `ℓ^∞(ℕ; ℚ_[p])` / `ℝ` witnesses.

## Main declarations

- `LocallyConvex.Nonarchimedean.IsStrictShortExact`, `.liftKer`, `.retractionOfSection`,
  `.equivProdOfSection`, `.sectionOfRetraction`, `.equivProdOfRetraction`,
  `.splits_of_finite_left`, `.splits_of_finite_right`
- `LocallyConvex.Nonarchimedean.IsStrictShortExact.isStrictShortExact_precomp_of_section`,
  `.isStrictShortExact_precomp_of_retraction`, `.isStrictShortExact_strongDual_of_section`,
  `.isStrictShortExact_strongDual_of_retraction`, `.equivProdPrecompOfSection`,
  `.equivProdStrongDualOfSection`, `.isStrictShortExact_precomp_of_finite_right`,
  `.isStrictShortExact_precomp_of_finite_left`, `.isStrictShortExact_strongDual_of_finite_right`,
  `.isStrictShortExact_strongDual_of_finite_left`
- `LocallyConvex.Nonarchimedean.isCompactMap_of_isStrictShortExact_right`,
  `LocallyConvex.Nonarchimedean.isCompactMap_of_isStrictShortExact_left`,
  `LocallyConvex.Nonarchimedean.isCompactMap_of_isStrictShortExact_compatible`,
  `LocallyConvex.Nonarchimedean.isCompactMap_of_isStrictShortExact_finite_left`,
  `LocallyConvex.Nonarchimedean.isCompactMap_of_isStrictShortExact_finite_left_of_separating`,
  `LocallyConvex.Nonarchimedean.isCompactMap_of_isStrictShortExact_finite_right`
- `LocallyConvex.Nonarchimedean.IsCompactType`, `.of_continuousLinearEquiv`, `.of_finite`, `.prod`,
  `.of_isStrictShortExact_finite_left`, `.of_isStrictShortExact_finite_right`
- `LocallyConvex.Nonarchimedean.IsNonarchimedeanNuclear`, `.of_continuousLinearEquiv`,
  `.of_finite`, `.prod`, `.of_isStrictShortExact_finite_left`,
  `.of_isStrictShortExact_finite_right`
- `LocallyConvex.Nonarchimedean.isCompactType_padic`, `isNonarchimedeanNuclear_padic`,
  `not_isCompactMap_id_lp_top_padic`, `not_isNonarchimedeanNuclear_lp_top_padic`
-/

@[expose] public section

universe u

open Filter Set Topology UniformSpace
open scoped Pointwise Uniformity ENNReal NNReal

namespace LocallyConvex.Nonarchimedean

/-! ### Strict short exact sequences and topological splittings -/

section StrictExact

variable {K E₁ E E₂ : Type*} [NormedField K]
  [AddCommGroup E₁] [Module K E₁] [TopologicalSpace E₁]
  [AddCommGroup E] [Module K E] [TopologicalSpace E]
  [AddCommGroup E₂] [Module K E₂] [TopologicalSpace E₂]

/-- Continuous linear maps `f : E₁ →L[K] E` and `g : E →L[K] E₂` form a *strict short exact
sequence* `0 → E₁ → E → E₂ → 0` if `f` is an injective topological embedding onto `ker g` and
`g` is a surjective open map. -/
def IsStrictShortExact (f : E₁ →L[K] E) (g : E →L[K] E₂) : Prop :=
  Function.Injective f ∧ Function.Surjective g ∧
    LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap ∧
    Topology.IsInducing f ∧ IsOpenMap g

theorem isStrictShortExact_def {f : E₁ →L[K] E} {g : E →L[K] E₂} :
    IsStrictShortExact f g = (Function.Injective f ∧ Function.Surjective g ∧
      LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap ∧
      Topology.IsInducing f ∧ IsOpenMap g) := rfl

@[simp, grind =]
theorem isStrictShortExact_iff {f : E₁ →L[K] E} {g : E →L[K] E₂} :
    IsStrictShortExact f g ↔ Function.Injective f ∧ Function.Surjective g ∧
      LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap ∧
      Topology.IsInducing f ∧ IsOpenMap g := Iff.rfl

namespace IsStrictShortExact

variable {f : E₁ →L[K] E} {g : E →L[K] E₂}

theorem injective (h : IsStrictShortExact f g) : Function.Injective f := h.1

theorem surjective (h : IsStrictShortExact f g) : Function.Surjective g := h.2.1

theorem range_eq_ker (h : IsStrictShortExact f g) :
    LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap := h.2.2.1

theorem isInducing (h : IsStrictShortExact f g) : Topology.IsInducing f := h.2.2.2.1

theorem isOpenMap (h : IsStrictShortExact f g) : IsOpenMap g := h.2.2.2.2

theorem isEmbedding (h : IsStrictShortExact f g) : Topology.IsEmbedding f :=
  ⟨h.isInducing, h.injective⟩

theorem apply_apply (h : IsStrictShortExact f g) (x : E₁) : g (f x) = 0 :=
  show f x ∈ LinearMap.ker g.toLinearMap from h.range_eq_ker ▸ LinearMap.mem_range_self _ x

theorem comp_eq_zero (h : IsStrictShortExact f g) : g.comp f = 0 := by ext x; exact h.apply_apply x

theorem mem_range_iff (h : IsStrictShortExact f g) {y : E} :
    (∃ x : E₁, f x = y) ↔ g y = 0 := by
  change y ∈ LinearMap.range f.toLinearMap ↔ y ∈ LinearMap.ker g.toLinearMap
  rw [h.range_eq_ker]

/-- Factor a continuous linear map whose post-composition with `g` vanishes via `f`. -/
@[no_expose] noncomputable def liftKer {D : Type*} [AddCommGroup D] [Module K D]
    [TopologicalSpace D] (h : IsStrictShortExact f g) (u : D →L[K] E) (hu : g.comp u = 0) :
    D →L[K] E₁ :=
  have hex : ∀ d : D, ∃ x : E₁, f x = u d := fun d ↦
    h.mem_range_iff.2 (by simpa using DFunLike.congr_fun hu d)
  let rfun : D → E₁ := fun d ↦ Classical.choose (hex d)
  have hrfun : ∀ d, f (rfun d) = u d := fun d ↦ Classical.choose_spec (hex d)
  { toFun := rfun
    map_add' := fun d₁ d₂ ↦ h.injective (by simp [hrfun, map_add])
    map_smul' := fun c d ↦ h.injective (by simp [hrfun, map_smul])
    cont := h.isInducing.continuous_iff.2 (by
      have : f ∘ rfun = u := funext hrfun; rw [this]; exact u.continuous) }

@[simp] theorem comp_liftKer {D : Type*} [AddCommGroup D] [Module K D] [TopologicalSpace D]
    (h : IsStrictShortExact f g) (u : D →L[K] E) (hu : g.comp u = 0) :
    f.comp (h.liftKer u hu) = u := by
  ext d; exact Classical.choose_spec (h.mem_range_iff.2 (by simpa using DFunLike.congr_fun hu d))

@[simp] theorem apply_liftKer_apply {D : Type*} [AddCommGroup D] [Module K D] [TopologicalSpace D]
    (h : IsStrictShortExact f g) (u : D →L[K] E) (hu : g.comp u = 0) (d : D) :
    f (h.liftKer u hu d) = u d := DFunLike.congr_fun (h.comp_liftKer u hu) d

section Splitting

variable [IsTopologicalAddGroup E]

/-- Canonical continuous retraction `r : E →L[K] E₁` from a section `s`
(`f (r x) = x - s (g x)`). -/
noncomputable def retractionOfSection (h : IsStrictShortExact f g)
    (s : E₂ →L[K] E) (hs : g.comp s = ContinuousLinearMap.id K E₂) : E →L[K] E₁ :=
  h.liftKer (ContinuousLinearMap.id K E - s.comp g) (by
    ext x; have hsx : g (s (g x)) = g x := DFunLike.congr_fun hs (g x); simp [hsx])

@[simp] theorem apply_retractionOfSection (h : IsStrictShortExact f g)
    (s : E₂ →L[K] E) (hs : g.comp s = ContinuousLinearMap.id K E₂) (x : E) :
    f (h.retractionOfSection s hs x) = x - s (g x) :=
  h.apply_liftKer_apply _ _ x

@[simp] theorem retractionOfSection_comp (h : IsStrictShortExact f g)
    (s : E₂ →L[K] E) (hs : g.comp s = ContinuousLinearMap.id K E₂) :
    (h.retractionOfSection s hs).comp f = ContinuousLinearMap.id K E₁ := by
  ext x; exact h.injective (by simp [h.apply_apply])

@[simp] theorem retractionOfSection_comp_section (h : IsStrictShortExact f g)
    (s : E₂ →L[K] E) (hs : g.comp s = ContinuousLinearMap.id K E₂) :
    (h.retractionOfSection s hs).comp s = 0 := by
  ext y; have hsy : g (s y) = y := DFunLike.congr_fun hs y; exact h.injective (by simp [hsy])

/-- Topological splitting `E ≃L[K] E₁ × E₂` induced by a continuous linear section. -/
noncomputable def equivProdOfSection (h : IsStrictShortExact f g)
    (s : E₂ →L[K] E) (hs : g.comp s = ContinuousLinearMap.id K E₂) :
    E ≃L[K] E₁ × E₂ where
  toFun := (h.retractionOfSection s hs).prod g
  invFun := f.coprod s
  map_add' := map_add ((h.retractionOfSection s hs).prod g)
  map_smul' := map_smul ((h.retractionOfSection s hs).prod g)
  left_inv x := by simp [ContinuousLinearMap.coprod_apply]
  right_inv := fun ⟨x₁, x₂⟩ ↦ by
    have hsx₂ : g (s x₂) = x₂ := DFunLike.congr_fun hs x₂
    have hg : g (f x₁ + s x₂) = x₂ := by simp [h.apply_apply, hsx₂]
    have hr : h.retractionOfSection s hs (f x₁ + s x₂) = x₁ :=
      h.injective (by rw [h.apply_retractionOfSection, hg]; abel)
    ext <;> [simpa [ContinuousLinearMap.coprod_apply] using hr;
      simpa [ContinuousLinearMap.coprod_apply] using hg]
  continuous_toFun := ((h.retractionOfSection s hs).prod g).continuous
  continuous_invFun := (f.coprod s).continuous

@[simp] theorem equivProdOfSection_apply (h : IsStrictShortExact f g)
    (s : E₂ →L[K] E) (hs : g.comp s = ContinuousLinearMap.id K E₂) (x : E) :
    h.equivProdOfSection s hs x = (h.retractionOfSection s hs x, g x) := rfl

@[simp] theorem equivProdOfSection_symm_apply (h : IsStrictShortExact f g)
    (s : E₂ →L[K] E) (hs : g.comp s = ContinuousLinearMap.id K E₂) (p : E₁ × E₂) :
    (h.equivProdOfSection s hs).symm p = f p.1 + s p.2 := rfl

omit [IsTopologicalAddGroup E] in
private lemma choose_sub_retraction_eq (h : IsStrictShortExact f g) (r : E →L[K] E₁)
    (hr : r.comp f = ContinuousLinearMap.id K E₁) (x : E) :
    let x' := Classical.choose (h.surjective (g x)); x' - f (r x') = x - f (r x) := by
  intro x'; have hx' : g x' = g x := Classical.choose_spec (h.surjective (g x))
  obtain ⟨z, hz⟩ := h.mem_range_iff.2 (show g (x' - x) = 0 by simp [hx'])
  have hrz : r (f z) = z := DFunLike.congr_fun hr z
  have hdiff : f (r x') - f (r x) = x' - x := by rw [← map_sub, ← map_sub, ← hz, hrz]
  rw [sub_eq_iff_eq_add]; calc x' = (x' - x) + x := by abel
    _ = (f (r x') - f (r x)) + x := by rw [← hdiff]
    _ = x - f (r x) + f (r x') := by abel

/-- Canonical continuous linear section `s : E₂ →L[K] E` from a continuous retraction `r`. -/
@[no_expose] noncomputable def sectionOfRetraction (h : IsStrictShortExact f g)
    (r : E →L[K] E₁) (hr : r.comp f = ContinuousLinearMap.id K E₁) : E₂ →L[K] E :=
  let sfun : E₂ → E := fun y ↦ let x := Classical.choose (h.surjective y); x - f (r x)
  have hs_eq : ∀ x : E, sfun (g x) = x - f (r x) := choose_sub_retraction_eq h r hr
  have hquot : Topology.IsQuotientMap g := h.isOpenMap.isQuotientMap g.continuous h.surjective
  { toFun := sfun
    map_add' := fun y₁ y₂ ↦ by
      obtain ⟨x₁, rfl⟩ := h.surjective y₁; obtain ⟨x₂, rfl⟩ := h.surjective y₂
      rw [← map_add, hs_eq, hs_eq, hs_eq, map_add, map_add]; abel
    map_smul' := fun c y ↦ by
      obtain ⟨x, rfl⟩ := h.surjective y
      rw [← map_smul, hs_eq, hs_eq, map_smul, map_smul, smul_sub]; rfl
    cont := hquot.continuous_iff.2 (by
      have hcomp : sfun ∘ g = fun x ↦ x - f (r x) := funext hs_eq
      rw [hcomp]; exact continuous_id.sub (f.continuous.comp r.continuous)) }

@[simp] theorem sectionOfRetraction_apply_apply (h : IsStrictShortExact f g)
    (r : E →L[K] E₁) (hr : r.comp f = ContinuousLinearMap.id K E₁) (x : E) :
    h.sectionOfRetraction r hr (g x) = x - f (r x) := choose_sub_retraction_eq h r hr x

@[simp] theorem comp_sectionOfRetraction (h : IsStrictShortExact f g)
    (r : E →L[K] E₁) (hr : r.comp f = ContinuousLinearMap.id K E₁) :
    g.comp (h.sectionOfRetraction r hr) = ContinuousLinearMap.id K E₂ := by
  ext y; obtain ⟨x, rfl⟩ := h.surjective y; simp [h.apply_apply]

@[simp] theorem retraction_comp_sectionOfRetraction (h : IsStrictShortExact f g)
    (r : E →L[K] E₁) (hr : r.comp f = ContinuousLinearMap.id K E₁) :
    r.comp (h.sectionOfRetraction r hr) = 0 := by
  ext y; obtain ⟨x, rfl⟩ := h.surjective y
  have hrx : r (f (r x)) = r x := DFunLike.congr_fun hr (r x); simp [hrx]

/-- Topological splitting `E ≃L[K] E₁ × E₂` induced by a continuous linear retraction. -/
noncomputable def equivProdOfRetraction (h : IsStrictShortExact f g)
    (r : E →L[K] E₁) (hr : r.comp f = ContinuousLinearMap.id K E₁) : E ≃L[K] E₁ × E₂ :=
  h.equivProdOfSection (h.sectionOfRetraction r hr) (h.comp_sectionOfRetraction r hr)

/-- **Topological splitting for a finite-dimensional subspace**: if `E₁` is finite-dimensional and
`StrongDual K E` separates points of `f(E₁)`, every strict short exact sequence
`0 → E₁ → E → E₂ → 0` admits a continuous linear retraction and splits topologically. -/
theorem splits_of_finite_left [IsTopologicalAddGroup E₁] [ContinuousSMul K E₁]
    [Module.Finite K E₁] (h : IsStrictShortExact f g)
    (hsep : ∀ x : E₁, x ≠ 0 → ∃ φ : StrongDual K E, φ (f x) ≠ 0) :
    ∃ r : E →L[K] E₁,
      r.comp f = ContinuousLinearMap.id K E₁ ∧ Nonempty (E ≃L[K] E₁ × E₂) := by
  let res : StrongDual K E →ₗ[K] Module.Dual K E₁ :=
    { toFun := fun φ ↦ φ.toLinearMap.comp f.toLinearMap
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  let W : Submodule K (Module.Dual K E₁) := LinearMap.range res
  have hW_top : W = ⊤ := by
    let ev : E₁ →ₗ[K] Module.Dual K W :=
      { toFun := fun x ↦ ⟨⟨fun ψ ↦ ψ.1 x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
        map_add' := fun x y ↦ by ext ψ; exact map_add ψ.1 x y
        map_smul' := fun c x ↦ by ext ψ; exact map_smul ψ.1 c x }
    have hev_inj : Function.Injective ev := by
      rw [injective_iff_map_eq_zero]; intro x hx; by_contra hx0
      obtain ⟨φ, hφ⟩ := hsep x hx0
      exact hφ (show ev x ⟨res φ, LinearMap.mem_range_self res φ⟩ = 0 by rw [hx]; rfl)
    have hle1 : Module.finrank K E₁ ≤ Module.finrank K (Module.Dual K W) :=
      LinearMap.finrank_le_finrank_of_injective hev_inj
    have hW_dim : Module.finrank K (Module.Dual K W) = Module.finrank K W :=
      Subspace.dual_finrank_eq
    have hE₁_dim : Module.finrank K (Module.Dual K E₁) = Module.finrank K E₁ :=
      Subspace.dual_finrank_eq
    exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le W) (by omega))
  let b := Module.finBasis K E₁
  choose φ hφ using fun i : Fin (Module.finrank K E₁) ↦
    LinearMap.mem_range.1 (show b.coord i ∈ W by rw [hW_top]; trivial)
  let r : E →L[K] E₁ := ∑ i : Fin (Module.finrank K E₁), (φ i).smulRight (b i)
  have hr : r.comp f = ContinuousLinearMap.id K E₁ := by
    ext x; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, r,
      FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
    have hcoord : ∀ i, φ i (f x) = b.repr x i := fun i ↦ by
      simpa [res] using DFunLike.congr_fun (hφ i) x
    simp_rw [hcoord]; exact b.sum_repr x
  exact ⟨r, hr, ⟨h.equivProdOfRetraction r hr⟩⟩

end Splitting

end IsStrictShortExact

/-- The canonical split sequence `0 → E₁ → E₁ × E₂ → E₂ → 0` is strictly short exact. -/
theorem isStrictShortExact_inl_snd :
    IsStrictShortExact (ContinuousLinearMap.inl K E₁ E₂)
      (ContinuousLinearMap.snd K E₁ E₂) := by
  refine ⟨fun x y h ↦ by simpa using congrArg Prod.fst h, fun y ↦ ⟨(0, y), rfl⟩, ?_, ?_,
    isOpenMap_snd⟩
  · ext ⟨x, y⟩
    simp only [LinearMap.mem_range, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.inl_apply]
    exact ⟨fun ⟨a, ha⟩ ↦ by simpa using congrArg Prod.snd ha.symm,
      fun hy ↦ ⟨x, by change y = 0 at hy; simp [hy]⟩⟩
  · rw [Topology.isInducing_iff_nhds]; intro x
    change 𝓝 x = Filter.comap (fun a : E₁ ↦ (a, (0 : E₂))) (𝓝 (x, (0 : E₂)))
    rw [nhds_prod_eq, Filter.comap_prod]
    change 𝓝 x =
      Filter.comap id (𝓝 x) ⊓ Filter.comap (fun _ : E₁ ↦ (0 : E₂)) (𝓝 (0 : E₂))
    rw [Filter.comap_id, Filter.comap_const_of_mem fun _ h ↦ mem_of_mem_nhds h, inf_top_eq]

end StrictExact

/-- **Topological splitting for a finite-dimensional quotient**: if `E₂` is finite-dimensional and
Hausdorff over a complete nontrivially normed field `K`, every strict short exact sequence
`0 → E₁ → E → E₂ → 0` admits a continuous linear section and splits topologically. -/
theorem IsStrictShortExact.splits_of_finite_right {K E₁ E E₂ : Type*}
    [NontriviallyNormedField K] [CompleteSpace K]
    [AddCommGroup E₁] [Module K E₁] [TopologicalSpace E₁]
    [AddCommGroup E] [Module K E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul K E] [AddCommGroup E₂] [Module K E₂] [TopologicalSpace E₂]
    [IsTopologicalAddGroup E₂] [ContinuousSMul K E₂] [T2Space E₂] [Module.Finite K E₂]
    {f : E₁ →L[K] E} {g : E →L[K] E₂} (h : IsStrictShortExact f g) :
    ∃ s : E₂ →L[K] E,
      g.comp s = ContinuousLinearMap.id K E₂ ∧ Nonempty (E ≃L[K] E₁ × E₂) := by
  obtain ⟨s₀, hs₀⟩ := g.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 h.surjective)
  let s : E₂ →L[K] E := ⟨s₀, s₀.continuous_of_finiteDimensional⟩
  have hs : g.comp s = ContinuousLinearMap.id K E₂ := by ext y; exact DFunLike.congr_fun hs₀ y
  exact ⟨s, hs, ⟨h.equivProdOfSection s hs⟩⟩

/-! ### Contravariant continuous-dual (`→L[K] W` and `StrongDual K`) exactness -/

namespace IsStrictShortExact

section DualSplit

variable {K E₁ E E₂ W : Type*} [NormedField K]
  [AddCommGroup E₁] [Module K E₁] [TopologicalSpace E₁]
  [AddCommGroup E] [Module K E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup E₂] [Module K E₂] [TopologicalSpace E₂]
  [AddCommGroup W] [Module K W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [ContinuousConstSMul K W] {f : E₁ →L[K] E} {g : E →L[K] E₂}

/-- **Contravariant continuous-Hom (`→L[K] W`) strict exactness from a continuous section**:
precomposition along a strict short exact sequence with continuous section `s` yields a strict
short exact sequence `0 → (E₂ →L[K] W) → (E →L[K] W) → (E₁ →L[K] W) → 0` in strong topology. -/
theorem isStrictShortExact_precomp_of_section (h : IsStrictShortExact f g) (s : E₂ →L[K] E)
    (hs : g.comp s = ContinuousLinearMap.id K E₂) :
    IsStrictShortExact (g.precomp W : (E₂ →L[K] W) →L[K] (E →L[K] W))
      (f.precomp W : (E →L[K] W) →L[K] (E₁ →L[K] W)) := by
  let r : E →L[K] E₁ := h.retractionOfSection s hs
  have hr : r.comp f = ContinuousLinearMap.id K E₁ := h.retractionOfSection_comp s hs
  have hdecomp : ∀ x : E, f (r x) + s (g x) = x := fun x ↦ by simp [r]
  have hleft : (s.precomp W).comp (g.precomp W) = ContinuousLinearMap.id K (E₂ →L[K] W) := by
    ext ψ y; have hsy : g (s y) = y := DFunLike.congr_fun hs y
    simp [ContinuousLinearMap.precomp_apply, hsy]
  have hright : (f.precomp W).comp (r.precomp W) = ContinuousLinearMap.id K (E₁ →L[K] W) := by
    ext φ x₁; have hrx₁ : r (f x₁) = x₁ := DFunLike.congr_fun hr x₁
    simp [ContinuousLinearMap.precomp_apply, hrx₁]
  refine ⟨fun ψ₁ ψ₂ hψ ↦ ?_, fun φ ↦ ⟨r.precomp W φ, DFunLike.congr_fun hright φ⟩,
    ?_, ?_, ?_⟩
  · have := congrArg (s.precomp W) hψ
    simpa [ContinuousLinearMap.precomp_apply] using
      (DFunLike.congr_fun hleft ψ₁).symm.trans (this.trans (DFunLike.congr_fun hleft ψ₂))
  · ext χ; simp only [LinearMap.mem_range, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.precomp_apply]
    refine ⟨fun ⟨ψ, hψ⟩ ↦ by subst hψ; ext x₁; simp [h.apply_apply],
      fun hχ ↦ ⟨s.precomp W χ, ?_⟩⟩
    ext x; have hχf : ∀ x₁, χ (f x₁) = 0 := fun x₁ ↦ DFunLike.congr_fun hχ x₁
    calc χ (s (g x)) = χ (f (r x)) + χ (s (g x)) := by rw [hχf, zero_add]
      _ = χ (f (r x) + s (g x)) := (map_add χ _ _).symm
      _ = χ x := by rw [hdecomp]
  · refine Topology.IsInducing.of_comp (g.precomp W).continuous (s.precomp W).continuous ?_
    have heq : (s.precomp W : (E →L[K] W) → (E₂ →L[K] W)) ∘ (g.precomp W) = id :=
      funext fun ψ ↦ DFunLike.congr_fun hleft ψ
    rw [heq]; exact Topology.IsInducing.id
  · refine IsOpenMap.of_sections fun χ ↦
      ⟨fun φ' ↦ r.precomp W φ' + (χ - r.precomp W (f.precomp W χ)), ?_, add_sub_cancel _ _,
        fun φ' ↦ ?_⟩
    · exact ((r.precomp W).continuous.add continuous_const).continuousAt
    · have h1 : f.precomp W (r.precomp W φ') = φ' := DFunLike.congr_fun hright φ'
      have h2 : f.precomp W (r.precomp W (f.precomp W χ)) = f.precomp W χ :=
        DFunLike.congr_fun hright (f.precomp W χ)
      rw [map_add, map_sub, h1, h2, sub_self, add_zero]

/-- **Explicit strong-topology decomposition `(E →L[K] W) ≃L[K] (E₂ →L[K] W) × (E₁ →L[K] W)`**
induced by a continuous linear section `s` of a strict short exact sequence. -/
noncomputable def equivProdPrecompOfSection (h : IsStrictShortExact f g) (s : E₂ →L[K] E)
    (hs : g.comp s = ContinuousLinearMap.id K E₂) :
    (E →L[K] W) ≃L[K] (E₂ →L[K] W) × (E₁ →L[K] W) :=
  let r : E →L[K] E₁ := h.retractionOfSection s hs
  have hr : r.comp f = ContinuousLinearMap.id K E₁ := h.retractionOfSection_comp s hs
  have hrs : r.comp s = 0 := h.retractionOfSection_comp_section s hs
  { toFun := (s.precomp W).prod (f.precomp W)
    invFun := (g.precomp W).coprod (r.precomp W)
    map_add' := map_add ((s.precomp W).prod (f.precomp W))
    map_smul' := map_smul ((s.precomp W).prod (f.precomp W))
    left_inv := fun χ ↦ by
      ext x; simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.precomp_apply, add_apply, ContinuousLinearMap.comp_apply]
      rw [← map_add]; congr 1
      calc s (g x) + f (r x) = f (r x) + s (g x) := add_comm _ _
        _ = x := by simp [r]
    right_inv := fun ⟨ψ₂, ψ₁⟩ ↦ by
      ext
      · rename_i y
        have hsy : g (s y) = y := DFunLike.congr_fun hs y
        have hrsy : r (s y) = 0 := DFunLike.congr_fun hrs y
        simp [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.precomp_apply, hsy, hrsy]
      · rename_i x₁
        have hrx₁ : r (f x₁) = x₁ := DFunLike.congr_fun hr x₁
        simp [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.precomp_apply, h.apply_apply,
          hrx₁]
    continuous_toFun := ((s.precomp W).prod (f.precomp W)).continuous
    continuous_invFun := ((g.precomp W).coprod (r.precomp W)).continuous }

@[simp] theorem equivProdPrecompOfSection_apply (h : IsStrictShortExact f g) (s : E₂ →L[K] E)
    (hs : g.comp s = ContinuousLinearMap.id K E₂) (χ : E →L[K] W) :
    h.equivProdPrecompOfSection (W := W) s hs χ = (χ.comp s, χ.comp f) := rfl

@[simp] theorem equivProdPrecompOfSection_symm_apply (h : IsStrictShortExact f g)
    (s : E₂ →L[K] E) (hs : g.comp s = ContinuousLinearMap.id K E₂)
    (p : (E₂ →L[K] W) × (E₁ →L[K] W)) :
    (h.equivProdPrecompOfSection (W := W) s hs).symm p =
      p.1.comp g + p.2.comp (h.retractionOfSection s hs) := rfl

/-- Contravariant continuous-Hom (`→L[K] W`) strict exactness from a continuous retraction. -/
theorem isStrictShortExact_precomp_of_retraction (h : IsStrictShortExact f g) (r : E →L[K] E₁)
    (hr : r.comp f = ContinuousLinearMap.id K E₁) :
    IsStrictShortExact (g.precomp W : (E₂ →L[K] W) →L[K] (E →L[K] W))
      (f.precomp W : (E →L[K] W) →L[K] (E₁ →L[K] W)) :=
  h.isStrictShortExact_precomp_of_section (h.sectionOfRetraction r hr)
    (h.comp_sectionOfRetraction r hr)

/-- Automatic continuous-Hom (`→L[K] W`) strict exactness and splitting for a finite-dimensional
subspace separated by `StrongDual K E`. -/
theorem isStrictShortExact_precomp_of_finite_left
    [IsTopologicalAddGroup E₁] [ContinuousSMul K E₁] [Module.Finite K E₁]
    (h : IsStrictShortExact f g)
    (hsep : ∀ x : E₁, x ≠ 0 → ∃ φ : StrongDual K E, φ (f x) ≠ 0) :
    IsStrictShortExact (g.precomp W : (E₂ →L[K] W) →L[K] (E →L[K] W))
      (f.precomp W : (E →L[K] W) →L[K] (E₁ →L[K] W)) ∧
      Nonempty ((E →L[K] W) ≃L[K] (E₂ →L[K] W) × (E₁ →L[K] W)) := by
  obtain ⟨r, hr, -⟩ := h.splits_of_finite_left hsep
  let s := h.sectionOfRetraction r hr
  have hs := h.comp_sectionOfRetraction r hr
  exact ⟨h.isStrictShortExact_precomp_of_section s hs, ⟨h.equivProdPrecompOfSection s hs⟩⟩

end DualSplit

section StrongDualSplit

variable {K E₁ E E₂ : Type*} [NormedField K]
  [AddCommGroup E₁] [Module K E₁] [TopologicalSpace E₁]
  [AddCommGroup E] [Module K E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup E₂] [Module K E₂] [TopologicalSpace E₂]
  {f : E₁ →L[K] E} {g : E →L[K] E₂}

/-- Strong-dual (`StrongDual K`) strict exactness from a continuous section. -/
theorem isStrictShortExact_strongDual_of_section (h : IsStrictShortExact f g) (s : E₂ →L[K] E)
    (hs : g.comp s = ContinuousLinearMap.id K E₂) :
    IsStrictShortExact (g.precomp K : StrongDual K E₂ →L[K] StrongDual K E)
      (f.precomp K : StrongDual K E →L[K] StrongDual K E₁) :=
  h.isStrictShortExact_precomp_of_section s hs

/-- Strong-dual (`StrongDual K`) strict exactness from a continuous retraction. -/
theorem isStrictShortExact_strongDual_of_retraction (h : IsStrictShortExact f g)
    (r : E →L[K] E₁) (hr : r.comp f = ContinuousLinearMap.id K E₁) :
    IsStrictShortExact (g.precomp K : StrongDual K E₂ →L[K] StrongDual K E)
      (f.precomp K : StrongDual K E →L[K] StrongDual K E₁) :=
  h.isStrictShortExact_precomp_of_retraction r hr

/-- Strong-dual splitting `StrongDual K E ≃L[K] StrongDual K E₂ × StrongDual K E₁` from `s`. -/
noncomputable def equivProdStrongDualOfSection (h : IsStrictShortExact f g) (s : E₂ →L[K] E)
    (hs : g.comp s = ContinuousLinearMap.id K E₂) :
    StrongDual K E ≃L[K] StrongDual K E₂ × StrongDual K E₁ :=
  h.equivProdPrecompOfSection (W := K) s hs

/-- Automatic strong-dual (`StrongDual K`) strict exactness and splitting for a finite-dimensional
subspace separated by `StrongDual K E`. -/
theorem isStrictShortExact_strongDual_of_finite_left
    [IsTopologicalAddGroup E₁] [ContinuousSMul K E₁] [Module.Finite K E₁]
    (h : IsStrictShortExact f g)
    (hsep : ∀ x : E₁, x ≠ 0 → ∃ φ : StrongDual K E, φ (f x) ≠ 0) :
    IsStrictShortExact (g.precomp K : StrongDual K E₂ →L[K] StrongDual K E)
      (f.precomp K : StrongDual K E →L[K] StrongDual K E₁) ∧
      Nonempty (StrongDual K E ≃L[K] StrongDual K E₂ × StrongDual K E₁) :=
  h.isStrictShortExact_precomp_of_finite_left (W := K) hsep

end StrongDualSplit

section DualFiniteRight

variable {K E₁ E E₂ W : Type*} [NontriviallyNormedField K] [CompleteSpace K]
  [AddCommGroup E₁] [Module K E₁] [TopologicalSpace E₁]
  [AddCommGroup E] [Module K E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul K E]
  [AddCommGroup E₂] [Module K E₂] [TopologicalSpace E₂] [IsTopologicalAddGroup E₂]
  [ContinuousSMul K E₂] [T2Space E₂] [Module.Finite K E₂]
  {f : E₁ →L[K] E} {g : E →L[K] E₂}

/-- Automatic continuous-Hom (`→L[K] W`) strict exactness and splitting for a finite-dimensional
quotient. -/
theorem isStrictShortExact_precomp_of_finite_right
    [AddCommGroup W] [Module K W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousConstSMul K W] (h : IsStrictShortExact f g) :
    IsStrictShortExact (g.precomp W : (E₂ →L[K] W) →L[K] (E →L[K] W))
      (f.precomp W : (E →L[K] W) →L[K] (E₁ →L[K] W)) ∧
      Nonempty ((E →L[K] W) ≃L[K] (E₂ →L[K] W) × (E₁ →L[K] W)) := by
  obtain ⟨s, hs, -⟩ := h.splits_of_finite_right
  exact ⟨h.isStrictShortExact_precomp_of_section s hs, ⟨h.equivProdPrecompOfSection s hs⟩⟩

/-- Automatic strong-dual (`StrongDual K`) strict exactness and splitting for a finite-dimensional
quotient. -/
theorem isStrictShortExact_strongDual_of_finite_right (h : IsStrictShortExact f g) :
    IsStrictShortExact (g.precomp K : StrongDual K E₂ →L[K] StrongDual K E)
      (f.precomp K : StrongDual K E →L[K] StrongDual K E₁) ∧
      Nonempty (StrongDual K E ≃L[K] StrongDual K E₂ × StrongDual K E₁) :=
  h.isStrictShortExact_precomp_of_finite_right (W := K)

end DualFiniteRight

end IsStrictShortExact

/-! ### Compactness lifting along morphisms of strict short exact sequences -/

section CompactDescent

variable {K E₁ E E₂ F₁ F F₂ : Type*} [NormedField K]
  [AddCommGroup E₁] [Module K E₁] [TopologicalSpace E₁]
  [AddCommGroup E] [Module K E] [TopologicalSpace E]
  [AddCommGroup E₂] [Module K E₂] [TopologicalSpace E₂]
  [AddCommGroup F₁] [Module K F₁] [TopologicalSpace F₁]
  [AddCommGroup F] [Module K F] [TopologicalSpace F]
  [AddCommGroup F₂] [Module K F₂] [TopologicalSpace F₂]

/-- In a morphism of strict short exact sequences, compactness of the middle map descends to the
quotient map. -/
theorem isCompactMap_of_isStrictShortExact_right
    {f₁ : E₁ →L[K] E} {g₁ : E →L[K] E₂} (hE : IsStrictShortExact f₁ g₁)
    {g₂ : F →L[K] F₂} {u : E →L[K] F} {u₂ : E₂ →L[K] F₂}
    (hright : g₂.comp u = u₂.comp g₁) (hu : u.IsCompactMap) : u₂.IsCompactMap := by
  rw [ContinuousLinearMap.isCompactMap_iff] at hu ⊢
  obtain ⟨U, hU, huU⟩ := hu; obtain ⟨V, hVU, hVo, hV0⟩ := mem_nhds_iff.1 hU
  refine ⟨g₁ '' V, (hE.isOpenMap V hVo).mem_nhds ⟨0, hV0, map_zero g₁⟩,
    (huU.image g₂).mono ?_⟩
  rintro _ ⟨_, ⟨x, hxV, rfl⟩, rfl⟩
  have hcomm : u₂ (g₁ x) = g₂ (u x) := (DFunLike.congr_fun hright x).symm
  rw [hcomm]; exact Set.mem_image_of_mem g₂ (Set.mem_image_of_mem u (hVU hxV))

/-- Over a proper normed field, in a morphism of strict short exact sequences, compactness of the
middle map descends to the subspace map. -/
theorem isCompactMap_of_isStrictShortExact_left [ProperSpace K]
    [IsTopologicalAddGroup F₁] [ContinuousSMul K F₁]
    [IsTopologicalAddGroup F] [ContinuousSMul K F]
    {f₁ : E₁ →L[K] E} {f₂ : F₁ →L[K] F} {g₂ : F →L[K] F₂}
    (hF : IsStrictShortExact f₂ g₂) {u₁ : E₁ →L[K] F₁} {u : E →L[K] F}
    (hleft : u.comp f₁ = f₂.comp u₁) (hu : u.IsCompactMap) : u₁.IsCompactMap := by
  rw [ContinuousLinearMap.isCompactMap_iff] at hu ⊢
  obtain ⟨U, hU, huU⟩ := hu
  refine ⟨f₁ ⁻¹' U, f₁.continuous.tendsto' 0 0 (map_zero f₁) hU,
    isCompactoid_of_isInducing hF.isInducing (huU.mono ?_)⟩
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have hcomm : f₂ (u₁ x) = u (f₁ x) := (DFunLike.congr_fun hleft x).symm
  rw [hcomm]; exact Set.mem_image_of_mem u hx

/-- **Compactness lifting (compatible splittings)**: if `u = f₂ ∘ u₁ ∘ r₁ + s₂ ∘ u₂ ∘ g₁` with
`u₁` and `u₂` compact, then `u` is compact. -/
theorem isCompactMap_of_isStrictShortExact_compatible [IsTopologicalAddGroup F]
    {g₁ : E →L[K] E₂} {f₂ : F₁ →L[K] F}
    {u₁ : E₁ →L[K] F₁} {u : E →L[K] F} {u₂ : E₂ →L[K] F₂}
    (r₁ : E →L[K] E₁) (s₂ : F₂ →L[K] F)
    (hsplit : u = f₂.comp (u₁.comp r₁) + s₂.comp (u₂.comp g₁))
    (hu₁ : u₁.IsCompactMap) (hu₂ : u₂.IsCompactMap) : u.IsCompactMap := by
  rw [hsplit]
  exact ((hu₁.comp_right r₁).comp_left f₂).add ((hu₂.comp_right g₁).comp_left s₂)

end CompactDescent

section CompactLiftFinite

variable {K E₁ E E₂ F₁ F F₂ : Type*} [NontriviallyNormedField K] [CompleteSpace K]
  [AddCommGroup E₁] [Module K E₁] [TopologicalSpace E₁]
  [AddCommGroup E] [Module K E] [TopologicalSpace E]
  [AddCommGroup E₂] [Module K E₂] [TopologicalSpace E₂]
  [AddCommGroup F₁] [Module K F₁] [TopologicalSpace F₁]
  [AddCommGroup F] [Module K F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup F₂] [Module K F₂] [TopologicalSpace F₂]

/-- **Compactness lifting (finite-dimensional subspace)**: over a complete nontrivially normed
field, if the bottom strict short exact sequence splits via `s₂`, `F₁` is finite-dimensional
Hausdorff, and `u₂` is compact, then `u` is compact. -/
theorem isCompactMap_of_isStrictShortExact_finite_left
    [IsTopologicalAddGroup F₁] [ContinuousSMul K F₁] [T2Space F₁] [Module.Finite K F₁]
    {g₁ : E →L[K] E₂} {f₂ : F₁ →L[K] F} {g₂ : F →L[K] F₂}
    (hF : IsStrictShortExact f₂ g₂) {u : E →L[K] F} {u₂ : E₂ →L[K] F₂}
    (hright : g₂.comp u = u₂.comp g₁) (s₂ : F₂ →L[K] F)
    (hs₂ : g₂.comp s₂ = ContinuousLinearMap.id K F₂) (hu₂ : u₂.IsCompactMap) :
    u.IsCompactMap := by
  have hker : g₂.comp (u - s₂.comp (u₂.comp g₁)) = 0 := by
    ext x; have h1 : g₂ (u x) = u₂ (g₁ x) := DFunLike.congr_fun hright x
    have h2 : g₂ (s₂ (u₂ (g₁ x))) = u₂ (g₁ x) := DFunLike.congr_fun hs₂ (u₂ (g₁ x))
    simp [h1, h2]
  let v₁ : E →L[K] F₁ := hF.liftKer (u - s₂.comp (u₂.comp g₁)) hker
  have hv₁_eq : u = f₂.comp v₁ + s₂.comp (u₂.comp g₁) := by
    rw [hF.comp_liftKer]; ext x; simp
  rw [hv₁_eq]
  exact ((ContinuousLinearMap.IsCompactMap.of_finite_codomain v₁).comp_left f₂).add
    ((hu₂.comp_right g₁).comp_left s₂)

/-- Compactness lifting for a finite-dimensional subspace separated by `StrongDual K F`. -/
theorem isCompactMap_of_isStrictShortExact_finite_left_of_separating
    [IsTopologicalAddGroup F₁] [ContinuousSMul K F₁] [T2Space F₁] [Module.Finite K F₁]
    {g₁ : E →L[K] E₂} {f₂ : F₁ →L[K] F} {g₂ : F →L[K] F₂}
    (hF : IsStrictShortExact f₂ g₂)
    (hsep : ∀ y : F₁, y ≠ 0 → ∃ φ : StrongDual K F, φ (f₂ y) ≠ 0)
    {u : E →L[K] F} {u₂ : E₂ →L[K] F₂} (hright : g₂.comp u = u₂.comp g₁)
    (hu₂ : u₂.IsCompactMap) : u.IsCompactMap := by
  obtain ⟨r₂, hr₂, -⟩ := hF.splits_of_finite_left hsep
  exact isCompactMap_of_isStrictShortExact_finite_left hF hright
    (hF.sectionOfRetraction r₂ hr₂) (hF.comp_sectionOfRetraction r₂ hr₂) hu₂

/-- **Compactness lifting (finite-dimensional quotient)**: over a complete nontrivially normed
field, if the source quotient `E₂` is finite-dimensional Hausdorff and `u₁` is compact, then `u`
is compact. -/
theorem isCompactMap_of_isStrictShortExact_finite_right
    [IsTopologicalAddGroup E] [ContinuousSMul K E]
    [IsTopologicalAddGroup E₂] [ContinuousSMul K E₂] [T2Space E₂] [Module.Finite K E₂]
    {f₁ : E₁ →L[K] E} {g₁ : E →L[K] E₂} (hE : IsStrictShortExact f₁ g₁)
    {f₂ : F₁ →L[K] F} {u₁ : E₁ →L[K] F₁} {u : E →L[K] F}
    (hleft : u.comp f₁ = f₂.comp u₁) (hu₁ : u₁.IsCompactMap) : u.IsCompactMap := by
  obtain ⟨s₁, hs₁, -⟩ := hE.splits_of_finite_right
  let r₁ : E →L[K] E₁ := hE.retractionOfSection s₁ hs₁
  have hu_eq : u = f₂.comp (u₁.comp r₁) + (u.comp s₁).comp g₁ := by
    ext x; have hfr : f₁ (r₁ x) = x - s₁ (g₁ x) := hE.apply_retractionOfSection s₁ hs₁ x
    have hcomm : f₂ (u₁ (r₁ x)) = u (f₁ (r₁ x)) :=
      (DFunLike.congr_fun hleft (r₁ x)).symm
    simp only [add_apply, ContinuousLinearMap.comp_apply, hcomm, hfr, map_sub, sub_add_cancel]
  rw [hu_eq]
  exact ((hu₁.comp_right r₁).comp_left f₂).add
    ((ContinuousLinearMap.IsCompactMap.of_finite_codomain g₁).comp_left (u.comp s₁))

end CompactLiftFinite

/-! ### Spaces of compact type -/

section CompactType

private def iterStep {K : Type*} [NormedField K] {B : ℕ → Type*}
    [∀ n, AddCommGroup (B n)] [∀ n, Module K (B n)] [∀ n, TopologicalSpace (B n)]
    (t : ∀ n, B n →L[K] B (n + 1)) (m : ℕ) : ∀ k : ℕ, B m →L[K] B (m + k)
  | 0 => ContinuousLinearMap.id K (B m)
  | k + 1 => (t (m + k)).comp (iterStep t m k)

private lemma exists_common_stage {K E : Type*} [NormedField K] {B : ℕ → Type*}
    [∀ n, AddCommGroup (B n)] [∀ n, Module K (B n)] [∀ n, TopologicalSpace (B n)]
    [AddCommGroup E] [Module K E] [TopologicalSpace E]
    {t : ∀ n, B n →L[K] B (n + 1)} {ι : ∀ n, B n →L[K] E}
    (hcompat : ∀ n, (ι (n + 1)).comp (t n) = ι n) {n m : ℕ} (hnm : n ≤ m) (y : B n) :
    ∃ z : B m, ι m z = ι n y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  have hcomp : (ι (n + k)).comp (iterStep t n k) = ι n := by
    induction k with
    | zero => simp [iterStep]
    | succ k ih =>
      change (ι ((n + k) + 1)).comp ((t (n + k)).comp (iterStep t n k)) = ι n
      rw [← ContinuousLinearMap.comp_assoc, hcompat (n + k), ih (Nat.le_add_right n k)]
  exact ⟨iterStep t n k y, DFunLike.congr_fun hcomp y⟩

/-- A topological `K`-vector space `E` is *of compact type* if it is non-archimedean locally convex
and is the locally convex inductive limit of a countable inductive system of ultrametric Banach
spaces `B n` with injective compact transition maps `t n : B n →L[K] B (n + 1)` and injective
compatible maps `ι n : B n →L[K] E` covering `E`. -/
def IsCompactType (K : Type*) [NormedField K] (E : Type u)
    [AddCommGroup E] [Module K E] [TopologicalSpace E] : Prop :=
  IsNonarchimedeanLocallyConvex K E ∧
    ∃ (B : ℕ → Type u) (_ : ∀ n, NormedAddCommGroup (B n))
      (_ : ∀ n, IsUltrametricDist (B n)) (_ : ∀ n, CompleteSpace (B n))
      (_ : ∀ n, NormedSpace K (B n)) (t : ∀ n, B n →L[K] B (n + 1))
      (ι : ∀ n, B n →L[K] E),
      (∀ n, Function.Injective (t n)) ∧ (∀ n, (t n).IsCompactMap) ∧
      (∀ n, Function.Injective (ι n)) ∧ (∀ n, (ι (n + 1)).comp (t n) = ι n) ∧
      (∀ x : E, ∃ n y, ι n y = x) ∧
      (∀ L : Set E, IsNonarchimedeanLattice K L →
        (∀ n, ι n ⁻¹' L ∈ 𝓝 (0 : B n)) → L ∈ 𝓝 (0 : E))

theorem isCompactType_def {K : Type*} [NormedField K] {E : Type u}
    [AddCommGroup E] [Module K E] [TopologicalSpace E] :
    IsCompactType K E = (IsNonarchimedeanLocallyConvex K E ∧
      ∃ (B : ℕ → Type u) (_ : ∀ n, NormedAddCommGroup (B n))
        (_ : ∀ n, IsUltrametricDist (B n)) (_ : ∀ n, CompleteSpace (B n))
        (_ : ∀ n, NormedSpace K (B n)) (t : ∀ n, B n →L[K] B (n + 1))
        (ι : ∀ n, B n →L[K] E),
        (∀ n, Function.Injective (t n)) ∧ (∀ n, (t n).IsCompactMap) ∧
        (∀ n, Function.Injective (ι n)) ∧ (∀ n, (ι (n + 1)).comp (t n) = ι n) ∧
        (∀ x : E, ∃ n y, ι n y = x) ∧
        (∀ L : Set E, IsNonarchimedeanLattice K L →
          (∀ n, ι n ⁻¹' L ∈ 𝓝 (0 : B n)) → L ∈ 𝓝 (0 : E))) := rfl

@[simp, grind =]
theorem isCompactType_iff {K : Type*} [NormedField K] {E : Type u}
    [AddCommGroup E] [Module K E] [TopologicalSpace E] :
    IsCompactType K E ↔ IsNonarchimedeanLocallyConvex K E ∧
      ∃ (B : ℕ → Type u) (_ : ∀ n, NormedAddCommGroup (B n))
        (_ : ∀ n, IsUltrametricDist (B n)) (_ : ∀ n, CompleteSpace (B n))
        (_ : ∀ n, NormedSpace K (B n)) (t : ∀ n, B n →L[K] B (n + 1))
        (ι : ∀ n, B n →L[K] E),
        (∀ n, Function.Injective (t n)) ∧ (∀ n, (t n).IsCompactMap) ∧
        (∀ n, Function.Injective (ι n)) ∧ (∀ n, (ι (n + 1)).comp (t n) = ι n) ∧
        (∀ x : E, ∃ n y, ι n y = x) ∧
        (∀ L : Set E, IsNonarchimedeanLattice K L →
          (∀ n, ι n ⁻¹' L ∈ 𝓝 (0 : B n)) → L ∈ 𝓝 (0 : E)) := Iff.rfl

namespace IsCompactType

/-- Being of compact type is invariant under topological linear equivalence. -/
theorem of_continuousLinearEquiv {K : Type*} [NormedField K] {E F : Type u}
    [AddCommGroup E] [Module K E] [TopologicalSpace E]
    [AddCommGroup F] [Module K F] [TopologicalSpace F]
    (hE : IsCompactType K E) (e : E ≃L[K] F) : IsCompactType K F := by
  rcases hE with ⟨hElc, B, hN, hU, hC, hS, t, ι, ht_inj, ht_cpt, hι_inj, hcompat, hcov,
    hfinal⟩
  refine ⟨hElc.of_continuousLinearEquiv e, B, hN, hU, hC, hS, t,
    fun n ↦ e.toContinuousLinearMap.comp (ι n), ht_inj, ht_cpt,
    fun n ↦ e.injective.comp (hι_inj n),
    fun n ↦ by rw [ContinuousLinearMap.comp_assoc, hcompat n],
    fun y ↦ let ⟨n, z, hz⟩ := hcov (e.symm y); ⟨n, z, by simp [hz]⟩,
    fun L hLl hLnhds ↦ ?_⟩
  have hpre : e ⁻¹' L ∈ 𝓝 (0 : E) := hfinal (e ⁻¹' L) (hLl.preimage e.toLinearMap) hLnhds
  have heq : L = e.symm ⁻¹' (e ⁻¹' L) := by ext y; simp
  rw [heq]; exact e.symm.continuous.tendsto' 0 0 (map_zero e.symm) hpre

private structure NormedCopy (E : Type u) : Type u where
  ofVal ::
  val : E

/-- Every finite-dimensional Hausdorff topological vector space over a complete ultrametric
nontrivially normed field is of compact type. -/
theorem of_finite {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    {E : Type u} [AddCommGroup E] [Module K E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul K E] [T2Space E] [Module.Finite K E] : IsCompactType K E := by
  let d := Module.finrank K E
  let e : E ≃L[K] (Fin d → K) := (Module.finBasis K E).equivFun.toContinuousLinearEquiv
  have : IsUltrametricDist (Fin d → K) := isUltrametricDist_pi_fin (K := K) d
  have hElc : IsNonarchimedeanLocallyConvex K E :=
    (IsNonarchimedeanLocallyConvex.of_ultrametric (K := K)
      (G := Fin d → K)).of_continuousLinearEquiv e.symm
  let eqv : NormedCopy E ≃ E :=
    ⟨NormedCopy.val, NormedCopy.ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let _ : AddCommGroup (NormedCopy E) := eqv.addCommGroup
  let _ : Module K (NormedCopy E) := eqv.addEquiv.module K
  let linEqv : NormedCopy E ≃ₗ[K] E := eqv.addEquiv.linearEquiv K
  let fCopy : NormedCopy E ≃ₗ[K] (Fin d → K) := linEqv.trans e.toLinearEquiv
  let normB : NormedAddCommGroup (NormedCopy E) :=
    NormedAddCommGroup.induced (NormedCopy E) (Fin d → K) fCopy.toLinearMap fCopy.injective
  let _ : NormedAddCommGroup (NormedCopy E) := normB
  let hnsB : NormedSpace K (NormedCopy E) :=
    NormedSpace.induced K (NormedCopy E) (Fin d → K) fCopy.toLinearMap
  let _ : NormedSpace K (NormedCopy E) := hnsB
  have hultraB : IsUltrametricDist (NormedCopy E) :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y ↦ by
      change ‖fCopy (x + y)‖ ≤ max ‖fCopy x‖ ‖fCopy y‖
      rw [map_add]; exact IsUltrametricDist.norm_add_le_max (fCopy x) (fCopy y)
  have hiso : Isometry fCopy := Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]; rfl
  have hcompB : CompleteSpace (NormedCopy E) := by
    have hcomp_img : IsComplete ((fCopy : NormedCopy E → Fin d → K) '' Set.univ) := by
      rw [Set.image_univ, fCopy.surjective.range_eq]; exact isClosed_univ.isComplete
    exact completeSpace_of_isComplete_univ (hiso.isUniformInducing.isComplete_iff.1 hcomp_img)
  let eB : NormedCopy E ≃L[K] E :=
    { __ := linEqv
      continuous_toFun := (e.symm.continuous.comp hiso.continuous).congr fun x ↦
        e.symm_apply_apply x.val
      continuous_invFun := hiso.isUniformInducing.isInducing.continuous_iff.2 e.continuous }
  have hid_cpt : (ContinuousLinearMap.id K (NormedCopy E)).IsCompactMap := by
    have : Module.Finite K (NormedCopy E) := Module.Finite.equiv linEqv.symm
    exact ContinuousLinearMap.IsCompactMap.of_finite_codomain _
  refine ⟨hElc, fun _ ↦ NormedCopy E, fun _ ↦ normB, fun _ ↦ hultraB, fun _ ↦ hcompB,
    fun _ ↦ hnsB, fun _ ↦ ContinuousLinearMap.id K (NormedCopy E),
    fun _ ↦ eB.toContinuousLinearMap, fun _ ↦ Function.injective_id, fun _ ↦ hid_cpt,
    fun _ ↦ eB.injective, fun _ ↦ rfl, fun x ↦ ⟨0, eB.symm x, eB.apply_symm_apply x⟩,
    fun L _ hL ↦ ?_⟩
  have heq : L = eB.symm ⁻¹' (eB ⁻¹' L) := by ext x; simp
  rw [heq]; exact eB.symm.continuous.tendsto' 0 0 (map_zero eB.symm) (hL 0)

/-- The binary product of two spaces of compact type is of compact type. -/
theorem prod {K : Type*} [NormedField K] {E₁ E₂ : Type u}
    [AddCommGroup E₁] [Module K E₁] [TopologicalSpace E₁]
    [AddCommGroup E₂] [Module K E₂] [TopologicalSpace E₂]
    (h₁ : IsCompactType K E₁) (h₂ : IsCompactType K E₂) :
    IsCompactType K (E₁ × E₂) := by
  rcases h₁ with ⟨h₁lc, B₁, hN₁, hU₁, hC₁, hS₁, t₁, ι₁, ht₁_inj, ht₁_cpt, hι₁_inj,
    hcomp₁, hcov₁, hfin₁⟩
  rcases h₂ with ⟨h₂lc, B₂, hN₂, hU₂, hC₂, hS₂, t₂, ι₂, ht₂_inj, ht₂_cpt, hι₂_inj,
    hcomp₂, hcov₂, hfin₂⟩
  refine ⟨h₁lc.prod h₂lc, fun n ↦ B₁ n × B₂ n,
    fun n ↦ @Prod.normedAddCommGroup (B₁ n) (B₂ n) (hN₁ n) (hN₂ n),
    fun n ↦ by
      let _ := hN₁ n; let _ := hN₂ n; have := hU₁ n; have := hU₂ n
      exact IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y ↦ by
        change max ‖x.1 + y.1‖ ‖x.2 + y.2‖ ≤
          max (max ‖x.1‖ ‖x.2‖) (max ‖y.1‖ ‖y.2‖)
        exact max_le ((IsUltrametricDist.norm_add_le_max x.1 y.1).trans
            (max_le_max (le_max_left _ _) (le_max_left _ _)))
          ((IsUltrametricDist.norm_add_le_max x.2 y.2).trans
            (max_le_max (le_max_right _ _) (le_max_right _ _))),
    fun n ↦ by
      let _ := (hN₁ n).toUniformSpace; let _ := (hN₂ n).toUniformSpace
      have := hC₁ n; have := hC₂ n; infer_instance,
    fun n ↦ @Prod.normedSpace K (B₁ n) (B₂ n) _ (hN₁ n).toSeminormedAddCommGroup
      (hN₂ n).toSeminormedAddCommGroup (hS₁ n) (hS₂ n),
    fun n ↦ (t₁ n).prodMap (t₂ n), fun n ↦ (ι₁ n).prodMap (ι₂ n),
    fun n ↦ (ht₁_inj n).prodMap (ht₂_inj n),
    fun n ↦ by
      let _ := hN₁ (n + 1); let _ := hN₂ (n + 1); exact (ht₁_cpt n).prodMap (ht₂_cpt n),
    fun n ↦ (hι₁_inj n).prodMap (hι₂_inj n),
    fun n ↦ ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ by
      ext <;> [exact DFunLike.congr_fun (hcomp₁ n) x; exact DFunLike.congr_fun (hcomp₂ n) y],
    fun ⟨x₁, x₂⟩ ↦ by
      obtain ⟨n₁, y₁, hy₁⟩ := hcov₁ x₁; obtain ⟨n₂, y₂, hy₂⟩ := hcov₂ x₂
      obtain ⟨z₁, hz₁⟩ := exists_common_stage hcomp₁ (le_max_left n₁ n₂) y₁
      obtain ⟨z₂, hz₂⟩ := exists_common_stage hcomp₂ (le_max_right n₁ n₂) y₂
      refine ⟨max n₁ n₂, (z₁, z₂), ?_⟩
      ext <;> [exact hz₁.trans hy₁; exact hz₂.trans hy₂],
    fun L hLl hLnhds ↦ ?_⟩
  let L₁ : Set E₁ := (ContinuousLinearMap.inl K E₁ E₂) ⁻¹' L
  let L₂ : Set E₂ := (ContinuousLinearMap.inr K E₁ E₂) ⁻¹' L
  have hL₁ : L₁ ∈ 𝓝 (0 : E₁) :=
    hfin₁ L₁ (hLl.preimage (ContinuousLinearMap.inl K E₁ E₂).toLinearMap) fun n ↦ by
      let _ := hN₁ n; let _ := hN₂ n
      have hpre := (continuous_id.prodMk (continuous_const (y := (0 : B₂ n)))).continuousAt
        |>.preimage_mem_nhds (hLnhds n)
      convert hpre using 1; ext x; simp [L₁, map_zero]
  have hL₂ : L₂ ∈ 𝓝 (0 : E₂) :=
    hfin₂ L₂ (hLl.preimage (ContinuousLinearMap.inr K E₁ E₂).toLinearMap) fun n ↦ by
      let _ := hN₁ n; let _ := hN₂ n
      have hpre := ((continuous_const (y := (0 : B₁ n))).prodMk continuous_id).continuousAt
        |>.preimage_mem_nhds (hLnhds n)
      convert hpre using 1; ext y; simp [L₂, map_zero]
  refine Filter.mem_of_superset (prod_mem_nhds hL₁ hL₂) ?_
  rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
  have hsum : (x₁, x₂) = (x₁, 0) + (0, x₂) := by ext <;> simp
  rw [hsum]; exact hLl.add_mem hx₁ hx₂

section Ext

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  {E₁ E E₂ : Type u}
  [AddCommGroup E₁] [Module K E₁] [TopologicalSpace E₁]
  [AddCommGroup E] [Module K E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup E₂] [Module K E₂] [TopologicalSpace E₂]
  {f : E₁ →L[K] E} {g : E →L[K] E₂}

/-- Extension permanence for spaces of compact type (finite-dimensional subspace). -/
theorem of_isStrictShortExact_finite_left
    [IsTopologicalAddGroup E₁] [ContinuousSMul K E₁] [T2Space E₁] [Module.Finite K E₁]
    (h : IsStrictShortExact f g)
    (hsep : ∀ x : E₁, x ≠ 0 → ∃ φ : StrongDual K E, φ (f x) ≠ 0)
    (hE₂ : IsCompactType K E₂) : IsCompactType K E := by
  obtain ⟨-, -, ⟨e⟩⟩ := h.splits_of_finite_left hsep
  exact ((IsCompactType.of_finite (K := K) (E := E₁)).prod hE₂).of_continuousLinearEquiv e.symm

/-- Extension permanence for spaces of compact type (finite-dimensional quotient). -/
theorem of_isStrictShortExact_finite_right [ContinuousSMul K E]
    [IsTopologicalAddGroup E₂] [ContinuousSMul K E₂] [T2Space E₂] [Module.Finite K E₂]
    (h : IsStrictShortExact f g) (hE₁ : IsCompactType K E₁) : IsCompactType K E := by
  obtain ⟨-, -, ⟨e⟩⟩ := h.splits_of_finite_right
  exact (hE₁.prod (IsCompactType.of_finite (K := K) (E := E₂))).of_continuousLinearEquiv e.symm

end Ext

end IsCompactType

end CompactType

/-! ### Non-archimedean nuclear spaces -/

/-- A topological `K`-vector space `E` is *non-archimedean nuclear* if it is non-archimedean
locally convex and every open non-archimedean lattice `L₁` contains an open non-archimedean
lattice `L₂` that is compactoid relative to `L₁`. -/
def IsNonarchimedeanNuclear (K E : Type*) [NormedField K] [AddCommGroup E] [Module K E]
    [TopologicalSpace E] : Prop :=
  IsNonarchimedeanLocallyConvex K E ∧
    ∀ L₁ : Set E, IsOpen L₁ → IsNonarchimedeanLattice K L₁ →
      ∃ L₂ : Set E, IsOpen L₂ ∧ IsNonarchimedeanLattice K L₂ ∧
        L₂ ⊆ L₁ ∧ IsCompactoidRel K L₂ L₁

theorem isNonarchimedeanNuclear_def {K E : Type*} [NormedField K] [AddCommGroup E] [Module K E]
    [TopologicalSpace E] :
    IsNonarchimedeanNuclear K E = (IsNonarchimedeanLocallyConvex K E ∧
      ∀ L₁ : Set E, IsOpen L₁ → IsNonarchimedeanLattice K L₁ →
        ∃ L₂ : Set E, IsOpen L₂ ∧ IsNonarchimedeanLattice K L₂ ∧ L₂ ⊆ L₁ ∧
          IsCompactoidRel K L₂ L₁) := rfl

@[simp, grind =]
theorem isNonarchimedeanNuclear_iff {K E : Type*} [NormedField K] [AddCommGroup E] [Module K E]
    [TopologicalSpace E] :
    IsNonarchimedeanNuclear K E ↔ IsNonarchimedeanLocallyConvex K E ∧
      ∀ L₁ : Set E, IsOpen L₁ → IsNonarchimedeanLattice K L₁ →
        ∃ L₂ : Set E, IsOpen L₂ ∧ IsNonarchimedeanLattice K L₂ ∧ L₂ ⊆ L₁ ∧
          IsCompactoidRel K L₂ L₁ := Iff.rfl

namespace IsNonarchimedeanNuclear

/-- Non-archimedean nuclearity is invariant under topological linear equivalences. -/
theorem of_continuousLinearEquiv {K E F : Type*} [NormedField K]
    [AddCommGroup E] [Module K E] [TopologicalSpace E]
    [AddCommGroup F] [Module K F] [TopologicalSpace F]
    (hE : IsNonarchimedeanNuclear K E) (e : E ≃L[K] F) : IsNonarchimedeanNuclear K F := by
  classical
  refine ⟨hE.1.of_continuousLinearEquiv e, fun L₁ hL₁o hL₁l ↦ ?_⟩
  obtain ⟨L₂, hL₂o, hL₂l, hL₂sub, hrel⟩ :=
    hE.2 (e ⁻¹' L₁) (hL₁o.preimage e.continuous) (hL₁l.preimage e.toLinearMap)
  refine ⟨e.symm ⁻¹' L₂, hL₂o.preimage e.symm.continuous,
    hL₂l.preimage e.symm.toLinearMap, fun y hy ↦ by simpa using hL₂sub hy, fun c hc ↦ ?_⟩
  obtain ⟨F₀, hF₀⟩ := hrel c hc
  refine ⟨F₀.image e, fun y hy ↦ ?_⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, a, ha, hyeq⟩ := hF₀ (e.symm y) hy
  refine ⟨e (c • z), ⟨e z, hz, (map_smul e c z).symm⟩, fun w ↦ a (e.symm w), ?_, ?_⟩
  · intro w hw; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw; simpa using ha v hv
  · have hsum : ∑ w ∈ F₀.image e, a (e.symm w) • w = e (∑ v ∈ F₀, a v • v) := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ e.injective h), map_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by simp [map_smul]
    rw [hsum, ← map_add, ← hyeq, e.apply_symm_apply]

/-- Every finite-dimensional Hausdorff topological vector space over a complete ultrametric
nontrivially normed field is non-archimedean nuclear. -/
theorem of_finite {K E : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [AddCommGroup E] [Module K E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul K E] [T2Space E] [Module.Finite K E] : IsNonarchimedeanNuclear K E := by
  let b := Module.finBasis K E
  let e : E ≃L[K] (Fin (Module.finrank K E) → K) := b.equivFun.toContinuousLinearEquiv
  have : IsUltrametricDist (Fin (Module.finrank K E) → K) :=
    isUltrametricDist_pi_fin (K := K) (Module.finrank K E)
  have hElc : IsNonarchimedeanLocallyConvex K E :=
    (IsNonarchimedeanLocallyConvex.of_ultrametric (K := K)
      (G := Fin (Module.finrank K E) → K)).of_continuousLinearEquiv e.symm
  refine ⟨hElc, fun L₁ hL₁o hL₁l ↦ ?_⟩
  let B : Set E := e ⁻¹' Metric.ball 0 1
  have hBl : IsNonarchimedeanLattice K B :=
    (isNonarchimedeanLattice_ball (K := K) (G := Fin (Module.finrank K E) → K) one_pos).preimage
      e.toLinearMap
  refine ⟨L₁ ∩ B, hL₁o.inter (Metric.isOpen_ball.preimage e.continuous), hL₁l.inter hBl,
    Set.inter_subset_left, fun c _ ↦ ?_⟩
  obtain ⟨F₀, hF₀⟩ := exists_finset_span_unitBall (K := K) b
  refine ⟨F₀, fun x hx ↦ ?_⟩
  have hcoord : ∀ i, ‖b.repr x i‖ ≤ 1 := fun i ↦
    (norm_le_pi_norm (e x) i).trans (mem_ball_zero_iff.1 hx.2).le
  obtain ⟨a, ha, hsum⟩ := hF₀ (fun i ↦ b.repr x i) hcoord
  exact ⟨0, ⟨0, hL₁l.zero_mem, smul_zero c⟩, a, ha, by rw [zero_add, hsum, b.sum_repr x]⟩

/-- The binary product of two non-archimedean nuclear spaces is non-archimedean nuclear. -/
theorem prod {K E F : Type*} [NormedField K]
    [AddCommGroup E] [Module K E] [TopologicalSpace E]
    [AddCommGroup F] [Module K F] [TopologicalSpace F]
    (hE : IsNonarchimedeanNuclear K E) (hF : IsNonarchimedeanNuclear K F) :
    IsNonarchimedeanNuclear K (E × F) := by
  refine ⟨hE.1.prod hF.1, fun L₁ hL₁o hL₁l ↦ ?_⟩
  have hL₁nhds : L₁ ∈ 𝓝 (0 : E × F) := hL₁o.mem_nhds hL₁l.zero_mem
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hL₁nhds
  obtain ⟨W₁, hW₁, W₂, hW₂, hWsub⟩ := hL₁nhds
  obtain ⟨U₁, hU₁o, hU₁l, hU₁W⟩ := isNonarchimedeanLocallyConvex_iff.1 hE.1 W₁ hW₁
  obtain ⟨U₂, hU₂o, hU₂l, hU₂W⟩ := isNonarchimedeanLocallyConvex_iff.1 hF.1 W₂ hW₂
  obtain ⟨V₁, hV₁o, hV₁l, hV₁U, hrel₁⟩ := hE.2 U₁ hU₁o hU₁l
  obtain ⟨V₂, hV₂o, hV₂l, hV₂U, hrel₂⟩ := hF.2 U₂ hU₂o hU₂l
  refine ⟨V₁ ×ˢ V₂, hV₁o.prod hV₂o, hV₁l.prod hV₂l,
    (Set.prod_mono (hV₁U.trans hU₁W) (hV₂U.trans hU₂W)).trans hWsub, fun c hc ↦ ?_⟩
  obtain ⟨F₁, hF₁⟩ := hrel₁ c hc; obtain ⟨F₂, hF₂⟩ := hrel₂ c hc
  let v₁ : Fin F₁.card → E × F := fun i ↦ ((F₁.equivFin.symm i : E), 0)
  let v₂ : Fin F₂.card → E × F := fun j ↦ (0, (F₂.equivFin.symm j : F))
  obtain ⟨F₀, hF₀⟩ := exists_finset_span_unitBall (K := K) (Fin.append v₁ v₂)
  refine ⟨F₀, fun ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩ ↦ ?_⟩
  obtain ⟨_, ⟨z₁, hz₁, rfl⟩, a₁, ha₁, hx₁eq⟩ := hF₁ x₁ hx₁
  obtain ⟨_, ⟨z₂, hz₂, rfl⟩, a₂, ha₂, hx₂eq⟩ := hF₂ x₂ hx₂
  let a : Fin (F₁.card + F₂.card) → K :=
    Fin.append (fun i ↦ a₁ (F₁.equivFin.symm i)) (fun j ↦ a₂ (F₂.equivFin.symm j))
  have ha : ∀ k, ‖a k‖ ≤ 1 := fun k ↦
    Fin.addCases (fun i ↦ by simpa [a] using ha₁ _ (F₁.equivFin.symm i).2)
      (fun j ↦ by simpa [a] using ha₂ _ (F₂.equivFin.symm j).2) k
  obtain ⟨b, hb, hsum⟩ := hF₀ a ha
  refine ⟨c • (z₁, z₂), ⟨(z₁, z₂), hWsub ⟨hU₁W hz₁, hU₂W hz₂⟩, rfl⟩,
    b, hb, ?_⟩
  rw [hsum, Fin.sum_univ_add]; simp only [a, Fin.append_left, Fin.append_right, v₁, v₂]
  have hs₁ : ∑ i : Fin F₁.card,
      a₁ (F₁.equivFin.symm i) • ((F₁.equivFin.symm i : E), (0 : F)) =
      (∑ v ∈ F₁, a₁ v • v, 0) := by
    rw [Equiv.sum_comp F₁.equivFin.symm (fun v : F₁ ↦ a₁ v • ((v : E), (0 : F))),
      Finset.sum_coe_sort F₁ (fun v ↦ a₁ v • (v, (0 : F)))]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  have hs₂ : ∑ j : Fin F₂.card,
      a₂ (F₂.equivFin.symm j) • ((0 : E), (F₂.equivFin.symm j : F)) =
      (0, ∑ w ∈ F₂, a₂ w • w) := by
    rw [Equiv.sum_comp F₂.equivFin.symm (fun w : F₂ ↦ a₂ w • ((0 : E), (w : F))),
      Finset.sum_coe_sort F₂ (fun w ↦ a₂ w • ((0 : E), w))]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [hs₁, hs₂]; ext <;> [simpa using hx₁eq; simpa using hx₂eq]

section Ext

variable {K E₁ E E₂ : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [AddCommGroup E₁] [Module K E₁] [TopologicalSpace E₁]
  [AddCommGroup E] [Module K E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup E₂] [Module K E₂] [TopologicalSpace E₂]
  {f : E₁ →L[K] E} {g : E →L[K] E₂}

/-- Extension permanence for non-archimedean nuclear spaces (finite-dimensional subspace). -/
theorem of_isStrictShortExact_finite_left
    [IsTopologicalAddGroup E₁] [ContinuousSMul K E₁] [T2Space E₁] [Module.Finite K E₁]
    (h : IsStrictShortExact f g)
    (hsep : ∀ x : E₁, x ≠ 0 → ∃ φ : StrongDual K E, φ (f x) ≠ 0)
    (hE₂ : IsNonarchimedeanNuclear K E₂) : IsNonarchimedeanNuclear K E := by
  obtain ⟨-, -, ⟨e⟩⟩ := h.splits_of_finite_left hsep
  exact ((IsNonarchimedeanNuclear.of_finite (K := K) (E := E₁)).prod hE₂
    ).of_continuousLinearEquiv e.symm

/-- Extension permanence for non-archimedean nuclear spaces (finite-dimensional quotient). -/
theorem of_isStrictShortExact_finite_right [ContinuousSMul K E]
    [IsTopologicalAddGroup E₂] [ContinuousSMul K E₂] [T2Space E₂] [Module.Finite K E₂]
    (h : IsStrictShortExact f g) (hE₁ : IsNonarchimedeanNuclear K E₁) :
    IsNonarchimedeanNuclear K E := by
  obtain ⟨-, -, ⟨e⟩⟩ := h.splits_of_finite_right
  exact (hE₁.prod (IsNonarchimedeanNuclear.of_finite (K := K) (E := E₂)
    )).of_continuousLinearEquiv e.symm

end Ext

end IsNonarchimedeanNuclear

/-! ### Concrete `ℚ_[p]` witnesses and infinite-dimensional sharpness -/

section PadicWitnesses

variable {p : ℕ} [Fact p.Prime]

/-- `ℚ_[p]` is a nontrivial non-archimedean locally convex space. -/
theorem isNonarchimedeanLocallyConvex_padic : IsNonarchimedeanLocallyConvex ℚ_[p] ℚ_[p] :=
  .of_ultrametric

/-- `ℚ_[p] × ℚ_[p]` is a nontrivial non-archimedean locally convex space. -/
theorem isNonarchimedeanLocallyConvex_padic_prod :
    IsNonarchimedeanLocallyConvex ℚ_[p] (ℚ_[p] × ℚ_[p]) :=
  isNonarchimedeanLocallyConvex_padic.prod isNonarchimedeanLocallyConvex_padic

/-- `ℚ_[p]` is of compact type over `ℚ_[p]`. -/
theorem isCompactType_padic : IsCompactType ℚ_[p] ℚ_[p] := .of_finite

/-- `ℚ_[p] × ℚ_[p]` is of compact type over `ℚ_[p]`. -/
theorem isCompactType_padic_prod : IsCompactType ℚ_[p] (ℚ_[p] × ℚ_[p]) :=
  isCompactType_padic.prod isCompactType_padic

/-- `ℚ_[p]` is non-archimedean nuclear over `ℚ_[p]`. -/
theorem isNonarchimedeanNuclear_padic : IsNonarchimedeanNuclear ℚ_[p] ℚ_[p] := .of_finite

/-- `ℚ_[p] × ℚ_[p]` is non-archimedean nuclear over `ℚ_[p]`. -/
theorem isNonarchimedeanNuclear_padic_prod : IsNonarchimedeanNuclear ℚ_[p] (ℚ_[p] × ℚ_[p]) :=
  isNonarchimedeanNuclear_padic.prod isNonarchimedeanNuclear_padic

/-- Splitting and strong-dual exactness witness for `0 → ℚ_[p] → ℚ_[p] × ℚ_[p] → ℚ_[p] → 0`. -/
theorem splits_padic_prod :
    IsStrictShortExact (ContinuousLinearMap.inl ℚ_[p] ℚ_[p] ℚ_[p])
      (ContinuousLinearMap.snd ℚ_[p] ℚ_[p] ℚ_[p]) ∧
      IsStrictShortExact
        ((ContinuousLinearMap.snd ℚ_[p] ℚ_[p] ℚ_[p]).precomp ℚ_[p] :
          StrongDual ℚ_[p] ℚ_[p] →L[ℚ_[p]] StrongDual ℚ_[p] (ℚ_[p] × ℚ_[p]))
        ((ContinuousLinearMap.inl ℚ_[p] ℚ_[p] ℚ_[p]).precomp ℚ_[p] :
          StrongDual ℚ_[p] (ℚ_[p] × ℚ_[p]) →L[ℚ_[p]] StrongDual ℚ_[p] ℚ_[p]) ∧
      Nonempty ((ℚ_[p] × ℚ_[p]) ≃L[ℚ_[p]] (ℚ_[p] × ℚ_[p])) :=
  ⟨isStrictShortExact_inl_snd,
    (isStrictShortExact_inl_snd.isStrictShortExact_strongDual_of_finite_right).1,
    ⟨ContinuousLinearEquiv.refl ℚ_[p] (ℚ_[p] × ℚ_[p])⟩⟩

/-- The bounded sequence space `ℓ^∞(ℕ, ℚ_[p])` is ultrametric. -/
theorem isUltrametricDist_lp_top_padic : IsUltrametricDist (lp (fun _ : ℕ ↦ ℚ_[p]) ⊤) := by
  refine IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y ↦ ?_
  rw [lp.norm_eq_ciSup]; refine ciSup_le fun n ↦ ?_
  exact (IsUltrametricDist.norm_add_le_max (x n) (y n)).trans
    (max_le_max (lp.norm_apply_le_norm ENNReal.top_ne_zero x n)
      (lp.norm_apply_le_norm ENNReal.top_ne_zero y n))

/-- **Sharpness witness**: the identity operator on `ℓ^∞(ℕ, ℚ_[p])` is not compact. -/
theorem not_isCompactMap_id_lp_top_padic :
    ¬ (ContinuousLinearMap.id ℚ_[p] (lp (fun _ : ℕ ↦ ℚ_[p]) ⊤)).IsCompactMap := by
  intro hid
  have hcb : TauCeti.IsCompactoidSet ℚ_[p]
      ((ContinuousLinearMap.id ℚ_[p] (lp (fun _ : ℕ ↦ ℚ_[p]) ⊤)) ''
        Metric.closedBall 0 1) :=
    ContinuousLinearMap.hasCompactoidImage_iff.1
      (ContinuousLinearMap.isCompactMap_iff_hasCompactoidImage.1 hid)
  have htb : TotallyBounded (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℚ_[p]) ⊤) 1) := by
    simpa using TauCeti.isCompactoidSet_iff_totallyBounded.1 hcb
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.1 htb (1 / 2) (by norm_num)
  let e : ℕ → lp (fun _ : ℕ ↦ ℚ_[p]) ⊤ := fun n ↦ lp.single ⊤ n (1 : ℚ_[p])
  have he_mem : ∀ n,
      e n ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℚ_[p]) ⊤) 1 := fun n ↦ by
    rw [mem_closedBall_zero_iff]; simp [e, lp.norm_single]
  have hchoice : ∀ n : ℕ, ∃ y ∈ t, e n ∈ Metric.ball y (1 / 2) := fun n ↦ by
    obtain ⟨y, hy, hye⟩ := Set.mem_iUnion₂.1 (hcov (he_mem n)); exact ⟨y, hy, hye⟩
  choose f hft hfb using hchoice
  have : Finite t := ht.to_subtype
  obtain ⟨m, n, hmn, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k ↦ (⟨f k, hft k⟩ : t))
  have hfm : f m = f n := congrArg Subtype.val heq
  have hdist_lt : dist (e m) (e n) < 1 := by
    calc dist (e m) (e n) ≤ dist (e m) (f m) + dist (f m) (e n) := dist_triangle _ _ _
      _ = dist (e m) (f m) + dist (e n) (f n) := by rw [hfm, dist_comm (f n) (e n)]
      _ < 1 / 2 + 1 / 2 := add_lt_add (Metric.mem_ball.1 (hfb m)) (Metric.mem_ball.1 (hfb n))
      _ = 1 := by norm_num
  have hdist_ge : 1 ≤ dist (e m) (e n) := by
    rw [dist_eq_norm]
    have h1 : ‖(e m - e n) m‖ ≤ ‖e m - e n‖ :=
      lp.norm_apply_le_norm ENNReal.top_ne_zero _ m
    have h2 : (e m - e n) m = 1 := by simp [e, lp.single_apply, Ne.symm hmn]
    simpa [h2] using h1
  linarith

/-- **Sharpness witness**: `ℓ^∞(ℕ, ℚ_[p])` is ultrametric locally convex but not
non-archimedean nuclear. -/
theorem not_isNonarchimedeanNuclear_lp_top_padic :
    ¬ IsNonarchimedeanNuclear ℚ_[p] (lp (fun _ : ℕ ↦ ℚ_[p]) ⊤) := by
  intro hnuc
  have : IsUltrametricDist (lp (fun _ : ℕ ↦ ℚ_[p]) ⊤) := isUltrametricDist_lp_top_padic
  obtain ⟨L₂, hL₂o, hL₂l, _, hrel⟩ :=
    hnuc.2 (Metric.ball 0 1) Metric.isOpen_ball (isNonarchimedeanLattice_ball one_pos)
  have hL₂_cpt : IsCompactoid ℚ_[p] L₂ := isCompactoid_iff.2 fun U hU ↦ by
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨c, hc₀, hcr⟩ := NormedField.exists_norm_lt ℚ_[p] hr
    obtain ⟨F, hF⟩ := hrel c (norm_pos_iff.1 hc₀)
    refine ⟨F, fun x hx ↦ ?_⟩; obtain ⟨_, ⟨z, hz, rfl⟩, a, ha, rfl⟩ := hF x hx
    refine ⟨c • z, hrU ?_, a, ha, rfl⟩; rw [mem_ball_zero_iff] at hz ⊢
    exact (norm_smul_le c z).trans_lt <|
      (mul_lt_mul_of_pos_left hz hc₀).trans (by simpa using hcr)
  exact not_isCompactMap_id_lp_top_padic (ContinuousLinearMap.isCompactMap_iff.2
    ⟨L₂, hL₂o.mem_nhds hL₂l.zero_mem, by rwa [ContinuousLinearMap.coe_id', Set.image_id]⟩)

/-- **Negative witness**: `ℝ` over `ℝ` is not non-archimedean locally convex. -/
theorem not_isNonarchimedeanLocallyConvex_real : ¬ IsNonarchimedeanLocallyConvex ℝ ℝ := by
  intro hlc
  obtain ⟨L, hLo, hLl, hLsub⟩ :=
    isNonarchimedeanLocallyConvex_iff.1 hlc (Metric.ball 0 1) (Metric.ball_mem_nhds 0 one_pos)
  obtain ⟨r, hr, hrL⟩ := Metric.mem_nhds_iff.1 (hLo.mem_nhds hLl.zero_mem)
  have hmem_nat : ∀ n : ℕ, (n : ℝ) * (r / 2) ∈ L := fun n ↦ by
    induction n with
    | zero => simpa using hLl.zero_mem
    | succ n ih =>
      have hr2 : r / 2 ∈ L := hrL (by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (half_pos hr)]; linarith)
      have heq : ((n + 1 : ℕ) : ℝ) * (r / 2) = (n : ℝ) * (r / 2) + r / 2 := by push_cast; ring
      rw [heq]; exact hLl.add_mem ih hr2
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (r / 2))
  have hgt : 1 < (n : ℝ) * (r / 2) := (div_lt_iff₀ (half_pos hr)).1 hn
  have hlt : ‖(n : ℝ) * (r / 2)‖ < 1 := mem_ball_zero_iff.1 (hLsub (hmem_nat n))
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)] at hlt; linarith

/-- **Negative witness**: `ℝ` over `ℝ` is not of compact type. -/
theorem not_isCompactType_real : ¬ IsCompactType ℝ ℝ :=
  fun h ↦ not_isNonarchimedeanLocallyConvex_real h.1

/-- **Negative witness**: the closed unit ball of `ℓ^∞(ℕ, ℚ_[p])` is not compactoid. -/
theorem not_isCompactoid_closedBall_lp_top_padic :
    ¬ IsCompactoid ℚ_[p]
      (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℚ_[p]) ⊤) 1) := fun hcpt ↦
  not_isCompactMap_id_lp_top_padic (p := p) (ContinuousLinearMap.isCompactMap_iff.2
    ⟨Metric.closedBall 0 1, Metric.closedBall_mem_nhds 0 one_pos, by
      rwa [ContinuousLinearMap.coe_id', Set.image_id]⟩)

/-- **Negative witness**: the zero pair on `ℚ_[p]` is not strictly short exact. -/
theorem not_isStrictShortExact_zero_padic :
    ¬ IsStrictShortExact (0 : ℚ_[p] →L[ℚ_[p]] ℚ_[p]) (0 : ℚ_[p] →L[ℚ_[p]] ℚ_[p]) :=
  fun h ↦ one_ne_zero (h.injective (by simp : (0 : ℚ_[p] →L[ℚ_[p]] ℚ_[p]) 1 =
    (0 : ℚ_[p] →L[ℚ_[p]] ℚ_[p]) 0))

end PadicWitnesses

end LocallyConvex.Nonarchimedean
