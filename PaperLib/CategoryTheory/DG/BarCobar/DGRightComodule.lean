/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.QuasiIso
public import PaperLib.CategoryTheory.DG.BarCobar.BarConstruction
public import TauCeti.Algebra.Homology.Contraction.Linear.Basic
public import TauCeti.Algebra.Homology.DG.Algebra.CochainComplex
public import TauCeti.Algebra.Homology.DG.Algebra.Hom.CochainComplex
public import TauCeti.Algebra.Homology.DG.Module.Right.QuasiIso

import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Homology.ModuleCat.QuasiIso
import TauCeti.LinearAlgebra.TensorProduct.Decomposition

/-!
# Graded Quasi-Isomorphisms and Right Differential Graded Comodules

This module introduces the degreewise quasi-isomorphism predicate `IsGradedQuasiIso` for
homogeneous chain maps over a commutative ring `R`, bridges it with `QuasiIso` on
`CochainComplex (ModuleCat R) ℤ`, `TauCeti.DGAlgHom.toCochainMap`,
`TauCeti.DGRightModuleHom.IsQuasiIso`, and `TauCeti.LinearContraction`, and develops right
differential graded comodules (`IsDGRightComodule`, `DGRightComoduleHom`, `DGRightComoduleCat`)
over a coaugmented DG coalgebra `(C, G, dC)`, under standard Lean axioms.

## Main definitions

* `PaperLib.BarCobar.IsGradedQuasiIso`: degreewise cohomology isomorphism condition for
  homogeneous degree-zero chain maps.
* `PaperLib.BarCobar.IsDGRightComodule`: right differential graded comodule predicate over a
  coaugmented DG coalgebra.
* `PaperLib.BarCobar.DGRightComoduleHom`, `PaperLib.BarCobar.DGRightComoduleCat`,
  `PaperLib.BarCobar.DGRightComoduleCat.quasiIsos`: morphisms, bundled category, and
  quasi-isomorphism class of right DG `C`-comodules.

## Main results

* `PaperLib.BarCobar.IsGradedQuasiIso.comp`, `PaperLib.BarCobar.IsGradedQuasiIso.of_comp_left`,
  `PaperLib.BarCobar.IsGradedQuasiIso.of_comp_right`: two-out-of-three laws.
* `PaperLib.BarCobar.isGradedQuasiIso_incl_of_linearContraction`,
  `PaperLib.BarCobar.isGradedQuasiIso_proj_of_linearContraction`: contraction quasi-isomorphisms.
* `PaperLib.BarCobar.isGradedQuasiIso_iff_dgRightModuleHom_isQuasiIso`,
  `PaperLib.BarCobar.isGradedQuasiIso_iff_quasiIso_dgAlgHom`: bridges to `TauCeti` DG modules
  and DG algebras.
* `PaperLib.BarCobar.IsCoaugDGCoalgebra.isDGRightComodule`: self-comodule structure on a
  coaugmented DG coalgebra.

## References

* J.-L. Loday and B. Vallette, *Algebraic Operads*, Grundlehren der mathematischen Wissenschaften
  346, Springer (2012), Chapter 2, ISBN 978-3-642-30361-6.

## Tags

differential graded comodule, quasi-isomorphism, coaugmented coalgebra
-/

public section

noncomputable section

open scoped BigOperators DirectSum TensorProduct

namespace PaperLib.BarCobar

universe uR uC uA uB uM uN uK

/-! ### 1. Degreewise Quasi-Isomorphisms -/

section GradedQuasiIso

variable {R : Type uR} [CommRing R]

private theorem decompose_map_apply_eq {M : Type uM} {N : Type uN}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {ℳ : ℤ → Submodule R M} {𝒩 : ℤ → Submodule R N}
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
    {k : ℤ} {φ : M →ₗ[R] N} (hφ : TauCeti.LinearMap.IsHomogeneous φ ℳ 𝒩 k)
    (x : M) (q : ℤ) :
    (DirectSum.decompose 𝒩 (φ x) q : N) = φ (DirectSum.decompose ℳ x (q - k) : M) := by
  classical
  induction x using DirectSum.Decomposition.inductionOn ℳ with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ =>
    simp only [map_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, ih₁, ih₂]
  | @homogeneous p x =>
    by_cases hp : p = q - k
    · subst hp
      rw [DirectSum.decompose_of_mem_same ℳ x.2]
      exact DirectSum.decompose_of_mem_same 𝒩
        (by simpa only [sub_add_cancel] using hφ.map_mem x.2)
    · rw [DirectSum.decompose_of_mem_ne ℳ x.2 hp]
      rw [DirectSum.decompose_of_mem_ne 𝒩 (hφ.map_mem x.2) (fun h ↦ hp (eq_sub_of_add_eq h))]
      simp

/-- A homogeneous degree-zero chain map `f : M →ₗ[R] N` is a **graded quasi-isomorphism** if
it induces bijections on cohomology in every degree `n : ℤ`. -/
def IsGradedQuasiIso {M : Type uM} {N : Type uN} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (ℳ : ℤ → Submodule R M) (dM : M →ₗ[R] M)
    (𝒩 : ℤ → Submodule R N) (dN : N →ₗ[R] N) (f : M →ₗ[R] N) : Prop :=
  ∀ (n : ℤ) (x : M) (y : N), x ∈ ℳ (n + 1) → y ∈ 𝒩 n → dM x = 0 → f x = dN y →
    ∃ u ∈ ℳ n, ∃ v ∈ 𝒩 (n - 1), dM u = x ∧ f u + dN v = y

/-- The identity linear map is a graded quasi-isomorphism. -/
theorem isGradedQuasiIso_id {M : Type uM} [AddCommGroup M] [Module R M]
    (ℳ : ℤ → Submodule R M) (dM : M →ₗ[R] M) :
    IsGradedQuasiIso ℳ dM ℳ dM (LinearMap.id : M →ₗ[R] M) := by
  intro n x y _ hy _ hxy
  exact ⟨y, hy, 0, zero_mem _, hxy.symm, by simp⟩

/-- Composition of two graded quasi-isomorphisms is a graded quasi-isomorphism. -/
theorem IsGradedQuasiIso.comp {M : Type uM} {N : Type uN} {Q : Type uK}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup Q] [Module R Q]
    {ℳ : ℤ → Submodule R M} {dM : M →ₗ[R] M}
    {𝒩 : ℤ → Submodule R N} {dN : N →ₗ[R] N}
    {𝒬 : ℤ → Submodule R Q} {dQ : Q →ₗ[R] Q}
    {f : M →ₗ[R] N} {g : N →ₗ[R] Q}
    (hf_hom : TauCeti.LinearMap.IsHomogeneous f ℳ 𝒩 0)
    (hg_hom : TauCeti.LinearMap.IsHomogeneous g 𝒩 𝒬 0)
    (hf_comm : ∀ x, dN (f x) = f (dM x)) (hg_comm : ∀ y, dQ (g y) = g (dN y))
    (hg : IsGradedQuasiIso 𝒩 dN 𝒬 dQ g) (hf : IsGradedQuasiIso ℳ dM 𝒩 dN f) :
    IsGradedQuasiIso ℳ dM 𝒬 dQ (g ∘ₗ f) := by
  intro n x z hx hz hdx hgf
  have hfx_mem : f x ∈ 𝒩 (n + 1) := by simpa only [add_zero] using hf_hom.map_mem hx
  have hdfx : dN (f x) = 0 := by rw [hf_comm, hdx, map_zero]
  obtain ⟨y, hy, w, hw, hdy, hgyw⟩ := hg n (f x) z hfx_mem hz hdfx hgf
  obtain ⟨u, hu, v, hv, hdu, hfuv⟩ := hf n x y hx hy hdx hdy.symm
  have hgv_mem : g v ∈ 𝒬 (n - 1) := by simpa only [add_zero] using hg_hom.map_mem hv
  refine ⟨u, hu, g v + w, add_mem hgv_mem hw, hdu, ?_⟩
  calc g (f u) + dQ (g v + w)
      = g (f u) + g (dN v) + dQ w := by rw [map_add, hg_comm, add_assoc]
    _ = g (f u + dN v) + dQ w := by rw [← map_add]
    _ = z := by rw [hfuv, hgyw]

/-- Two-out-of-three for graded quasi-isomorphisms: left factor from composite and right factor. -/
theorem IsGradedQuasiIso.of_comp_left {M : Type uM} {N : Type uN} {Q : Type uK}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup Q] [Module R Q]
    {ℳ : ℤ → Submodule R M} {dM : M →ₗ[R] M}
    {𝒩 : ℤ → Submodule R N} {dN : N →ₗ[R] N}
    {𝒬 : ℤ → Submodule R Q} {dQ : Q →ₗ[R] Q}
    {f : M →ₗ[R] N} {g : N →ₗ[R] Q}
    (hf_hom : TauCeti.LinearMap.IsHomogeneous f ℳ 𝒩 0)
    (hg_hom : TauCeti.LinearMap.IsHomogeneous g 𝒩 𝒬 0)
    (hf_comm : ∀ x, dN (f x) = f (dM x)) (hg_comm : ∀ y, dQ (g y) = g (dN y))
    (hg : IsGradedQuasiIso 𝒩 dN 𝒬 dQ g) (hgf : IsGradedQuasiIso ℳ dM 𝒬 dQ (g ∘ₗ f)) :
    IsGradedQuasiIso ℳ dM 𝒩 dN f := by
  intro n x y hx hy hdx hfxy
  have hgx_eq : (g ∘ₗ f) x = dQ (g y) := by rw [LinearMap.comp_apply, hg_comm, hfxy]
  have hgy_mem : g y ∈ 𝒬 n := by simpa only [add_zero] using hg_hom.map_mem hy
  obtain ⟨u, hu, w, hw, hdu, hguw⟩ := hgf n x (g y) hx hgy_mem hdx hgx_eq
  have hfu_mem : f u ∈ 𝒩 n := by simpa only [add_zero] using hf_hom.map_mem hu
  have hdfu : dN (f u) = f x := by rw [hf_comm, hdu]
  have hdiff_mem : y - f u ∈ 𝒩 (n - 1 + 1) := by
    simpa only [sub_add_cancel] using sub_mem hy hfu_mem
  have hdiff_d : dN (y - f u) = 0 := by rw [map_sub, ← hfxy, hdfu, sub_self]
  have hgw : g (y - f u) = dQ w := by
    rw [map_sub]
    exact sub_eq_of_eq_add' hguw.symm
  obtain ⟨v, hv, _, _, hdv, _⟩ := hg (n - 1) (y - f u) w hdiff_mem hw hdiff_d hgw
  exact ⟨u, hu, v, hv, hdu, by rw [hdv, add_sub_cancel]⟩

/-- Two-out-of-three for graded quasi-isomorphisms: right factor from composite and left factor. -/
theorem IsGradedQuasiIso.of_comp_right {M : Type uM} {N : Type uN} {Q : Type uK}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup Q] [Module R Q]
    {ℳ : ℤ → Submodule R M} {dM : M →ₗ[R] M}
    {𝒩 : ℤ → Submodule R N} {dN : N →ₗ[R] N}
    {𝒬 : ℤ → Submodule R Q} {dQ : Q →ₗ[R] Q}
    {f : M →ₗ[R] N} {g : N →ₗ[R] Q}
    (hf_hom : TauCeti.LinearMap.IsHomogeneous f ℳ 𝒩 0)
    (hg_hom : TauCeti.LinearMap.IsHomogeneous g 𝒩 𝒬 0)
    (hf_comm : ∀ x, dN (f x) = f (dM x)) (hg_comm : ∀ y, dQ (g y) = g (dN y))
    (hf : IsGradedQuasiIso ℳ dM 𝒩 dN f) (hgf : IsGradedQuasiIso ℳ dM 𝒬 dQ (g ∘ₗ f)) :
    IsGradedQuasiIso 𝒩 dN 𝒬 dQ g := by
  intro n y z hy hz hdy hgyz
  obtain ⟨u₀, hu₀, v₀, hv₀, hdu₀, hfuv₀⟩ :=
    hf (n + 1) 0 y (zero_mem _) hy (map_zero dM) (by rw [map_zero, hdy])
  have hv₀' : v₀ ∈ 𝒩 n := by simpa only [add_sub_cancel_right] using hv₀
  have hgv₀_mem : g v₀ ∈ 𝒬 n := by simpa only [add_zero] using hg_hom.map_mem hv₀'
  have hgf_eq : (g ∘ₗ f) u₀ = dQ (z - g v₀) := by
    rw [LinearMap.comp_apply, map_sub, ← hgyz, ← hfuv₀, map_add, hg_comm]
    abel
  obtain ⟨u₁, hu₁, w, hw, hdu₁, hguw⟩ :=
    hgf n u₀ (z - g v₀) hu₀ (sub_mem hz hgv₀_mem) hdu₀ hgf_eq
  have hfu₁_mem : f u₁ ∈ 𝒩 n := by simpa only [add_zero] using hf_hom.map_mem hu₁
  refine ⟨f u₁ + v₀, add_mem hfu₁_mem hv₀', w, hw, ?_, ?_⟩
  · rw [map_add, hf_comm, hdu₁, hfuv₀]
  · change g (f u₁ + v₀) + dQ w = z
    rw [map_add, add_assoc, add_comm (g v₀), ← add_assoc]
    change (g ∘ₗ f) u₁ + dQ w + g v₀ = z
    rw [hguw, sub_add_cancel]

/-- The inclusion of a homogeneous linear contraction is a graded quasi-isomorphism. -/
theorem isGradedQuasiIso_incl_of_linearContraction {M : Type uM} {N : Type uN}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {ℳ : ℤ → Submodule R M} {𝒩 : ℤ → Submodule R N}
    {dM : Module.End R M} {dN : Module.End R N}
    (c : TauCeti.LinearContraction dM dN)
    (hincl : TauCeti.LinearMap.IsHomogeneous c.incl 𝒩 ℳ 0)
    (hproj : TauCeti.LinearMap.IsHomogeneous c.proj ℳ 𝒩 0)
    (hh : TauCeti.LinearMap.IsHomogeneous c.homotopy ℳ ℳ (-1)) :
    IsGradedQuasiIso 𝒩 dN ℳ dM c.incl := by
  intro n x y hx hy hdx hxy
  have hpx_mem : c.proj y ∈ 𝒩 n := by simpa only [add_zero] using hproj.map_mem hy
  have hpy_eq : dN (c.proj y) = x := by
    calc dN (c.proj y) = c.proj (dM y) := (LinearMap.congr_fun c.proj_comp_dM y).symm
      _ = c.proj (c.incl x) := by rw [← hxy]
      _ = x := LinearMap.congr_fun c.proj_comp_incl x
  have hhom := LinearMap.congr_fun c.dM_comp_homotopy_add_homotopy_comp_dM y
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.id_apply] at hhom
  have hdm_hy : dM (c.homotopy y) + c.homotopy (c.incl x) = y - c.incl (c.proj y) := by
    rw [← hxy] at hhom; exact hhom
  have hhi_mem : c.homotopy (c.incl x) ∈ ℳ n := by
    have h1 : c.incl x ∈ ℳ (n + 1) := by simpa only [add_zero] using hincl.map_mem hx
    simpa only [add_neg_cancel_right] using hh.map_mem h1
  have hdh_mem : c.homotopy y ∈ ℳ (n - 1) := by
    simpa only [sub_eq_add_neg] using hh.map_mem hy
  have hc_hi : dM (c.homotopy (c.incl x)) = 0 := by
    have h1 := LinearMap.congr_fun c.dM_comp_homotopy_add_homotopy_comp_dM (c.incl x)
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.id_apply] at h1
    have hdix : dM (c.incl x) = 0 := by
      rw [← LinearMap.comp_apply dM c.incl, c.dM_comp_incl, LinearMap.comp_apply, hdx, map_zero]
    have hp_ix : c.incl (c.proj (c.incl x)) = c.incl x := by
      rw [← LinearMap.comp_apply c.proj, c.proj_comp_incl, LinearMap.id_apply]
    rw [hdix, map_zero, add_zero, hp_ix, sub_self] at h1
    exact h1
  have hhi_contract : c.homotopy (c.incl x) = dM (c.homotopy (c.homotopy (c.incl x))) +
      c.incl (c.proj (c.homotopy (c.incl x))) := by
    have h2 := LinearMap.congr_fun c.dM_comp_homotopy_add_homotopy_comp_dM (c.homotopy (c.incl x))
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.id_apply, hc_hi, map_zero, add_zero] at h2
    exact (sub_eq_iff_eq_add.mp h2.symm)
  have h_final : c.incl (c.proj y + c.proj (c.homotopy (c.incl x))) +
      dM (c.homotopy y + c.homotopy (c.homotopy (c.incl x))) = y := by
    rw [map_add, map_add]
    have hsum : c.incl (c.proj y) + (dM (c.homotopy y) + c.homotopy (c.incl x)) = y := by
      rw [hdm_hy, add_sub_cancel]
    calc c.incl (c.proj y) + c.incl (c.proj (c.homotopy (c.incl x))) +
          (dM (c.homotopy y) + dM (c.homotopy (c.homotopy (c.incl x))))
        = c.incl (c.proj y) + (dM (c.homotopy y) +
            (dM (c.homotopy (c.homotopy (c.incl x))) +
              c.incl (c.proj (c.homotopy (c.incl x))))) := by abel
      _ = y := by rw [← hhi_contract]; exact hsum
  have hproj_hi_mem : c.proj (c.homotopy (c.incl x)) ∈ 𝒩 n := by
    simpa only [add_zero] using hproj.map_mem hhi_mem
  have hhhi_mem : c.homotopy (c.homotopy (c.incl x)) ∈ ℳ (n - 1) := by
    simpa only [sub_eq_add_neg] using hh.map_mem hhi_mem
  refine ⟨c.proj y + c.proj (c.homotopy (c.incl x)), add_mem hpx_mem hproj_hi_mem,
    c.homotopy y + c.homotopy (c.homotopy (c.incl x)), add_mem hdh_mem hhhi_mem, ?_, h_final⟩
  rw [map_add, hpy_eq]
  have hdp : dN (c.proj (c.homotopy (c.incl x))) = 0 := by
    rw [← LinearMap.comp_apply dN c.proj, ← c.proj_comp_dM, LinearMap.comp_apply, hc_hi, map_zero]
  rw [hdp, add_zero]

/-- The projection of a homogeneous linear contraction is a graded quasi-isomorphism. -/
theorem isGradedQuasiIso_proj_of_linearContraction {M : Type uM} {N : Type uN}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {ℳ : ℤ → Submodule R M} {𝒩 : ℤ → Submodule R N}
    {dM : Module.End R M} {dN : Module.End R N}
    (c : TauCeti.LinearContraction dM dN)
    (hincl : TauCeti.LinearMap.IsHomogeneous c.incl 𝒩 ℳ 0)
    (hproj : TauCeti.LinearMap.IsHomogeneous c.proj ℳ 𝒩 0)
    (hh : TauCeti.LinearMap.IsHomogeneous c.homotopy ℳ ℳ (-1)) :
    IsGradedQuasiIso ℳ dM 𝒩 dN c.proj := by
  have hincl_qi := isGradedQuasiIso_incl_of_linearContraction c hincl hproj hh
  have hid_qi : IsGradedQuasiIso 𝒩 dN 𝒩 dN (c.proj ∘ₗ c.incl) := by
    rw [c.proj_comp_incl]
    exact isGradedQuasiIso_id 𝒩 dN
  exact IsGradedQuasiIso.of_comp_right hincl hproj
    (fun x ↦ LinearMap.congr_fun c.dM_comp_incl x)
    (fun y ↦ (LinearMap.congr_fun c.proj_comp_dM y).symm) hincl_qi hid_qi

/-- Graded quasi-isomorphism coincides with Mathlib `QuasiIso` on `gradedCochainComplexHom`. -/
theorem isGradedQuasiIso_iff_quasiIso_gradedCochainComplexHom
    {M : Type uM} {N : Type uM} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {ℳ : ℤ → Submodule R M} {dM : M →ₗ[R] M}
    (hdegM : TauCeti.LinearMap.IsHomogeneous dM ℳ ℳ 1)
    (hsqM : ∀ (p : ℤ) (x : ℳ p), dM (dM x) = 0)
    {𝒩 : ℤ → Submodule R N} {dN : N →ₗ[R] N}
    (hdegN : TauCeti.LinearMap.IsHomogeneous dN 𝒩 𝒩 1)
    (hsqN : ∀ (p : ℤ) (x : 𝒩 p), dN (dN x) = 0)
    (f : M →ₗ[R] N) (hf : TauCeti.LinearMap.IsHomogeneous f ℳ 𝒩 0)
    (hcomm : ∀ (p : ℤ) (x : ℳ p), dN (f x) = f (dM x)) :
    IsGradedQuasiIso ℳ dM 𝒩 dN f ↔
      QuasiIso (TauCeti.gradedCochainComplexHom (hdeg := hdegM) (hsq := hsqM)
        (hdegN := hdegN) (hsqN := hsqN) f hf hcomm) :=
  (TauCeti.quasiIso_gradedCochainComplexHom_iff (hdeg := hdegM) (hsq := hsqM)
    (hdegN := hdegN) (hsqN := hsqN) f hf hcomm).symm

/-- Graded quasi-isomorphism coincides with `DGRightModuleHom.IsQuasiIso`. -/
theorem isGradedQuasiIso_iff_dgRightModuleHom_isQuasiIso {A : Type uA}
    [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {dA : A →ₗ[R] A}
    {hA : TauCeti.IsDGAlgebra 𝒜 dA} {M : Type uM} {N : Type uN}
    [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
    [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N]
    {ℳ : ℤ → Submodule R M} {𝒩 : ℤ → Submodule R N}
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
    [SetLike.GradedSMul (TauCeti.InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
    [SetLike.GradedSMul (TauCeti.InternalGrading.ofDecomposition 𝒜).opposite.piece 𝒩]
    {dM : M →ₗ[R] M} {dN : N →ₗ[R] N}
    {hM : TauCeti.IsDGRightModule hA ℳ dM} {hN : TauCeti.IsDGRightModule hA 𝒩 dN}
    (f : TauCeti.DGRightModuleHom hM hN) :
    IsGradedQuasiIso ℳ dM 𝒩 dN (f.toLinearMap.restrictScalars R) ↔ f.IsQuasiIso := by
  classical
  rw [TauCeti.DGRightModuleHom.isQuasiIso_iff_forall_exists]
  have hf_hom : TauCeti.LinearMap.IsHomogeneous (f.toLinearMap.restrictScalars R) ℳ 𝒩 0 :=
    TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
      simpa only [add_zero, LinearMap.coe_restrictScalars] using f.map_mem' hx
  constructor
  · intro h x y hdx hfx
    let S : Finset ℤ :=
      (DirectSum.decompose ℳ x).support.image (· - 1) ∪ (DirectSum.decompose 𝒩 y).support
    have hex : ∀ n : ℤ, ∃ u ∈ ℳ n, ∃ v ∈ 𝒩 (n - 1),
        dM u = (DirectSum.decompose ℳ x (n + 1) : M) ∧
          (f.toLinearMap.restrictScalars R) u + dN v = (DirectSum.decompose 𝒩 y n : N) := by
      intro n
      have hdx_i : dM (DirectSum.decompose ℳ x (n + 1) : M) = 0 := by
        have := decompose_map_apply_eq hM.isHomogeneous x (n + 2)
        rw [show n + 2 - 1 = n + 1 by omega, hdx, DirectSum.decompose_zero,
          DirectSum.zero_apply, ZeroMemClass.coe_zero] at this
        exact this.symm
      have hfx_i : (f.toLinearMap.restrictScalars R) (DirectSum.decompose ℳ x (n + 1) : M) =
          dN (DirectSum.decompose 𝒩 y n : N) := by
        have h1 := decompose_map_apply_eq hf_hom x (n + 1)
        have h2 := decompose_map_apply_eq hN.isHomogeneous y (n + 1)
        rw [sub_zero] at h1
        rw [add_sub_cancel_right] at h2
        rw [← h1, ← h2]
        exact congrArg (fun w : N ↦ (DirectSum.decompose 𝒩 w (n + 1) : N)) hfx
      exact h n _ _ (DirectSum.decompose ℳ x (n + 1)).2 (DirectSum.decompose 𝒩 y n).2
        hdx_i hfx_i
    choose u _ v _ hdu hfuv using hex
    refine ⟨∑ n ∈ S, u n, ∑ n ∈ S, v n, ?_, ?_⟩
    · rw [map_sum]
      calc ∑ n ∈ S, dM (u n)
          = ∑ n ∈ S, (DirectSum.decompose ℳ x (n + 1) : M) :=
            Finset.sum_congr rfl fun n _ ↦ hdu n
        _ = ∑ n ∈ (DirectSum.decompose ℳ x).support.image (· - 1),
              (DirectSum.decompose ℳ x (n + 1) : M) := by
            symm
            refine Finset.sum_subset Finset.subset_union_left fun n _ hn ↦ ?_
            have hnot : n + 1 ∉ (DirectSum.decompose ℳ x).support := fun hmem ↦
              hn (Finset.mem_image.mpr ⟨n + 1, hmem, add_sub_cancel_right n 1⟩)
            simp [DFinsupp.notMem_support_iff.mp hnot]
        _ = ∑ j ∈ (DirectSum.decompose ℳ x).support, (DirectSum.decompose ℳ x j : M) := by
            rw [Finset.sum_image (f := fun j ↦ (DirectSum.decompose ℳ x (j + 1) : M))
              (g := fun j ↦ j - 1) (fun a _ b _ hab ↦ by dsimp only at hab; omega)]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [sub_add_cancel]
        _ = x := DirectSum.sum_support_decompose ℳ x
    · calc f (∑ n ∈ S, u n) + dN (∑ n ∈ S, v n)
          = ∑ n ∈ S, ((f.toLinearMap.restrictScalars R) (u n) + dN (v n)) := by
            rw [map_sum, map_sum, ← Finset.sum_add_distrib]; rfl
        _ = ∑ n ∈ S, (DirectSum.decompose 𝒩 y n : N) :=
            Finset.sum_congr rfl fun n _ ↦ hfuv n
        _ = ∑ n ∈ (DirectSum.decompose 𝒩 y).support, (DirectSum.decompose 𝒩 y n : N) := by
            symm
            refine Finset.sum_subset Finset.subset_union_right fun n _ hn ↦ ?_
            simp [DFinsupp.notMem_support_iff.mp hn]
        _ = y := DirectSum.sum_support_decompose 𝒩 y
  · intro h n x y hx hy hdx hfx
    obtain ⟨u, v, hdu, hfuv⟩ := h x y hdx hfx
    refine ⟨(DirectSum.decompose ℳ u n : M), (DirectSum.decompose ℳ u n).2,
      (DirectSum.decompose 𝒩 v (n - 1) : N), (DirectSum.decompose 𝒩 v (n - 1)).2, ?_, ?_⟩
    · have h1 := decompose_map_apply_eq hM.isHomogeneous u (n + 1)
      rw [add_sub_cancel_right] at h1
      rw [← h1, hdu, DirectSum.decompose_of_mem_same ℳ hx]
    · have h1 := decompose_map_apply_eq hf_hom u n
      have h2 := decompose_map_apply_eq hN.isHomogeneous v n
      rw [sub_zero] at h1
      have h2' : (DirectSum.decompose 𝒩 (dN v) n : N) =
          dN (DirectSum.decompose 𝒩 v (n - 1) : N) := h2
      rw [← h1, ← h2']
      have h3 := congrArg (fun w : N ↦ (DirectSum.decompose 𝒩 w n : N)) hfuv
      rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
        DirectSum.decompose_of_mem_same 𝒩 hy] at h3
      exact h3

/-- Graded quasi-isomorphism coincides with `QuasiIso` of the cochain map of a `DGAlgHom`. -/
theorem isGradedQuasiIso_iff_quasiIso_dgAlgHom {A : Type uA} {B : Type uB}
    [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
    {hA : TauCeti.IsDGAlgebra 𝒜 dA} {hB : TauCeti.IsDGAlgebra ℬ dB}
    (f : TauCeti.DGAlgHom hA hB) :
    IsGradedQuasiIso 𝒜 dA ℬ dB f.toLinearMap ↔ QuasiIso f.toCochainMap := by
  rw [quasiIso_iff]
  simp only [CochainComplex.moduleCat_quasiIsoAt_iff]
  let liftA (p : ℤ) (a : 𝒜 p) : hA.toCochainComplex.X p :=
    CategoryTheory.ConcreteCategory.hom
      (CategoryTheory.eqToHom (hA.toCochainComplex_X p).symm) { down := a }
  let valA (p : ℤ) (x : hA.toCochainComplex.X p) : 𝒜 p :=
    (CategoryTheory.ConcreteCategory.hom (CategoryTheory.eqToHom (hA.toCochainComplex_X p)) x).down
  let liftB (p : ℤ) (b : ℬ p) : hB.toCochainComplex.X p :=
    CategoryTheory.ConcreteCategory.hom
      (CategoryTheory.eqToHom (hB.toCochainComplex_X p).symm) { down := b }
  let valB (p : ℤ) (y : hB.toCochainComplex.X p) : ℬ p :=
    (CategoryTheory.ConcreteCategory.hom (CategoryTheory.eqToHom (hB.toCochainComplex_X p)) y).down
  have hvalA_liftA (p : ℤ) (a : 𝒜 p) : valA p (liftA p a) = a := by
    dsimp only [valA, liftA]
    rw [← CategoryTheory.ConcreteCategory.comp_apply, CategoryTheory.eqToHom_trans,
      CategoryTheory.eqToHom_refl]
    rfl
  have hliftA_valA (p : ℤ) (x : hA.toCochainComplex.X p) : liftA p (valA p x) = x := by
    dsimp only [valA, liftA]
    change (CategoryTheory.ConcreteCategory.hom
        (CategoryTheory.eqToHom (hA.toCochainComplex_X p).symm))
      ((CategoryTheory.ConcreteCategory.hom
        (CategoryTheory.eqToHom (hA.toCochainComplex_X p))) x) = x
    rw [← CategoryTheory.ConcreteCategory.comp_apply, CategoryTheory.eqToHom_trans,
      CategoryTheory.eqToHom_refl]
    rfl
  have hvalB_liftB (p : ℤ) (b : ℬ p) : valB p (liftB p b) = b := by
    dsimp only [valB, liftB]
    rw [← CategoryTheory.ConcreteCategory.comp_apply, CategoryTheory.eqToHom_trans,
      CategoryTheory.eqToHom_refl]
    rfl
  have hliftB_valB (p : ℤ) (y : hB.toCochainComplex.X p) : liftB p (valB p y) = y := by
    dsimp only [valB, liftB]
    change (CategoryTheory.ConcreteCategory.hom
        (CategoryTheory.eqToHom (hB.toCochainComplex_X p).symm))
      ((CategoryTheory.ConcreteCategory.hom
        (CategoryTheory.eqToHom (hB.toCochainComplex_X p))) y) = y
    rw [← CategoryTheory.ConcreteCategory.comp_apply, CategoryTheory.eqToHom_trans,
      CategoryTheory.eqToHom_refl]
    rfl
  have hdA_val (p : ℤ) (x : hA.toCochainComplex.X p) :
      (valA (p + 1) (hA.toCochainComplex.d p (p + 1) x) : A) = dA (valA p x : A) := by
    have h1 := hA.toCochainComplex_d_apply p (valA p x)
    change (valA (p + 1) (hA.toCochainComplex.d p (p + 1) (liftA p (valA p x))) : A) =
      dA (valA p x : A) at h1
    rwa [hliftA_valA p x] at h1
  have hdB_val (p : ℤ) (y : hB.toCochainComplex.X p) :
      (valB (p + 1) (hB.toCochainComplex.d p (p + 1) y) : B) = dB (valB p y : B) := by
    have h1 := hB.toCochainComplex_d_apply p (valB p y)
    change (valB (p + 1) (hB.toCochainComplex.d p (p + 1) (liftB p (valB p y))) : B) =
      dB (valB p y : B) at h1
    rwa [hliftB_valB p y] at h1
  have hf_val (p : ℤ) (x : hA.toCochainComplex.X p) :
      (valB p (f.toCochainMap.f p x) : B) = f (valA p x : A) := by
    have h1 := f.toCochainMap_f_apply p (valA p x)
    change (valB p (f.toCochainMap.f p (liftA p (valA p x))) : B) = f (valA p x : A) at h1
    rwa [hliftA_valA p x] at h1
  have hvalA_inj (p : ℤ) {x₁ x₂ : hA.toCochainComplex.X p}
      (h : (valA p x₁ : A) = (valA p x₂ : A)) : x₁ = x₂ := by
    rw [← hliftA_valA p x₁, ← hliftA_valA p x₂, Subtype.ext h]
  have hvalB_inj (p : ℤ) {y₁ y₂ : hB.toCochainComplex.X p}
      (h : (valB p y₁ : B) = (valB p y₂ : B)) : y₁ = y₂ := by
    rw [← hliftB_valB p y₁, ← hliftB_valB p y₂, Subtype.ext h]
  constructor
  · intro h n
    refine ⟨fun y hdy ↦ ?_, fun x hdx b hfx ↦ ?_⟩
    · have h0B : (valB (n + 1) 0 : B) = 0 := by simp [valB]
      have h0A : (valA (n + 1) 0 : A) = 0 := by simp [valA]
      have hdy' : dB (valB n y : B) = 0 := by
        rw [← hdB_val n y, hdy, h0B]
      obtain ⟨u, hu, v, hv, hdu, hfuv⟩ :=
        h n 0 (valB n y : B) (zero_mem _) (valB n y).2 (map_zero dA) (by rw [map_zero, hdy'])
      refine ⟨liftA n ⟨u, hu⟩, hvalA_inj (n + 1) ?_, liftB (n - 1) ⟨v, hv⟩, hvalB_inj n ?_⟩
      · rw [hdA_val, hvalA_liftA, h0A]; exact hdu
      · have hn1 : n - 1 + 1 = n := sub_add_cancel n 1
        have h_dB : (valB n (hB.toCochainComplex.d (n - 1) n (liftB (n - 1) ⟨v, hv⟩)) : B) =
            dB (valB (n - 1) (liftB (n - 1) ⟨v, hv⟩) : B) := by
          generalize hk : n - 1 = k at *
          subst hn1
          exact hdB_val k (liftB k ⟨v, hv⟩)
        have valB_sub (p : ℤ) (y₁ y₂ : hB.toCochainComplex.X p) :
            (valB p (y₁ - y₂) : B) = (valB p y₁ : B) - (valB p y₂ : B) := by simp [valB]
        rw [h_dB, valB_sub, hvalB_liftB, hf_val, hvalA_liftA, ← hfuv]
        have hf_eq : f.toLinearMap u = f u := rfl
        rw [hf_eq]
        abel
    · have hdx' : dA (valA n x : A) = 0 := by
        have h0 : (valA (n + 1) 0 : A) = 0 := by simp [valA]
        rw [← hdA_val n x, hdx, h0]
      have hfx' : f (valA n x : A) = dB (valB (n - 1) b : B) := by
        have h_d : (valB n (hB.toCochainComplex.d (n - 1) n b) : B) = dB (valB (n - 1) b : B) := by
          have hn1 : n - 1 + 1 = n := sub_add_cancel n 1
          generalize hk : n - 1 = k at *
          subst hn1
          exact hdB_val k b
        rw [← hf_val, ← hfx, h_d]
      obtain ⟨a, ha, _, _, hda, _⟩ :=
        h (n - 1) (valA n x : A) (valB (n - 1) b : B)
          (by simpa only [sub_add_cancel] using (valA n x).2) (valB (n - 1) b).2 hdx' hfx'
      refine ⟨liftA (n - 1) ⟨a, ha⟩, hvalA_inj n ?_⟩
      have hn1 : n - 1 + 1 = n := sub_add_cancel n 1
      have h_dA : (valA n (hA.toCochainComplex.d (n - 1) n (liftA (n - 1) ⟨a, ha⟩)) : A) =
          dA (valA (n - 1) (liftA (n - 1) ⟨a, ha⟩) : A) := by
        generalize hk : n - 1 = k at *
        subst hn1
        exact hdA_val k (liftA k ⟨a, ha⟩)
      rw [h_dA, hvalA_liftA]; exact hda
  · intro h n x y hx hy hdx hfx
    rcases h n with ⟨hsurj, _⟩
    rcases h (n + 1) with ⟨_, hinj⟩
    rw [add_sub_cancel_right] at hinj
    have valB_sub (p : ℤ) (y₁ y₂ : hB.toCochainComplex.X p) :
        (valB p (y₁ - y₂) : B) = (valB p y₁ : B) - (valB p y₂ : B) := by
      simp [valB]
    have hx' : hA.toCochainComplex.d (n + 1) (n + 1 + 1) (liftA (n + 1) ⟨x, hx⟩) = 0 := by
      refine hvalA_inj (n + 1 + 1) ?_
      have h0 : (valA (n + 1 + 1) 0 : A) = 0 := by simp [valA]
      rw [hdA_val, hvalA_liftA, h0]; exact hdx
    obtain ⟨a, hda⟩ := hinj (liftA (n + 1) ⟨x, hx⟩) hx' (liftB n ⟨y, hy⟩) (hvalB_inj (n + 1) (by
      rw [hdB_val, hf_val, hvalA_liftA, hvalB_liftB]; exact hfx.symm))
    have hda_val : dA (valA n a : A) = x := by
      have := congrArg (fun z ↦ (valA (n + 1) z : A)) hda
      rwa [hdA_val, hvalA_liftA] at this
    have hdiff_dy : hB.toCochainComplex.d n (n + 1)
        (liftB n ⟨y, hy⟩ - f.toCochainMap.f n a) = 0 := hvalB_inj (n + 1) (by
      have h0 : (valB (n + 1) 0 : B) = 0 := by simp [valB]
      rw [map_sub, valB_sub, hdB_val, hvalB_liftB, h0]
      have hd_f : (valB (n + 1) (hB.toCochainComplex.d n (n + 1) (f.toCochainMap.f n a)) : B) =
          f x := by
        rw [hdB_val, hf_val, f.map_d, hda_val]
      have hf_eq : f.toLinearMap x = f x := rfl
      rw [hd_f, ← hf_eq, hfx, sub_self])
    obtain ⟨c, hdc, b, hdb⟩ := hsurj (liftB n ⟨y, hy⟩ - f.toCochainMap.f n a) hdiff_dy
    have hdc_val : dA (valA n c : A) = 0 := by
      have := congrArg (fun z ↦ (valA (n + 1) z : A)) hdc
      have h0 : (valA (n + 1) 0 : A) = 0 := by simp [valA]
      rwa [hdA_val, h0] at this
    refine ⟨(valA n a : A) + (valA n c : A), add_mem (valA n a).2 (valA n c).2,
      (valB (n - 1) b : B), (valB (n - 1) b).2, ?_, ?_⟩
    · rw [map_add, hda_val, hdc_val, add_zero]
    · have hdb_val : dB (valB (n - 1) b : B) =
          y - f (valA n a : A) - f (valA n c : A) := by
        have h1 := congrArg (fun z ↦ (valB n z : B)) hdb
        have hn1 : n - 1 + 1 = n := sub_add_cancel n 1
        have h_d : (valB n (hB.toCochainComplex.d (n - 1) n b) : B) = dB (valB (n - 1) b : B) := by
          generalize hk : n - 1 = k at *
          subst hn1
          exact hdB_val k b
        rw [h_d, valB_sub, valB_sub, hvalB_liftB, hf_val, hf_val] at h1
        exact h1
      rw [map_add]
      change f (valA n a : A) + f (valA n c : A) + dB (valB (n - 1) b : B) = y
      rw [hdb_val]
      abel

end GradedQuasiIso

/-! ### 2. Right DG Comodules over a Coaugmented DG Coalgebra -/

section DGRightComodule

variable {R : Type uR} {C : Type uC} [CommRing R] [AddCommGroup C] [Module R C]
  [Coalgebra R C] [Coalgebra.Coaugmented R C]
  {G : TauCeti.InternalGrading R C ℤ} {dC : C →ₗ[R] C}

/-- A **right differential graded comodule** `(M, ℳ, ρ, dM)` over a coaugmented DG coalgebra
`(C, G, dC)` is a `ℤ`-graded `R`-module with a degree-zero coassociative counital coaction
`ρ : M →ₗ[R] M ⊗[R] C` and a square-zero degree-one differential `dM` satisfying the Koszul
co-Leibniz rule. -/
structure IsDGRightComodule (hC : IsCoaugDGCoalgebra G dC)
    {M : Type uM} [AddCommGroup M] [Module R M]
    (ℳ : ℤ → Submodule R M) [DirectSum.Decomposition ℳ]
    (ρ : M →ₗ[R] M ⊗[R] C) (dM : M →ₗ[R] M) : Prop where
  /-- Coassociativity of the right coaction `ρ`. -/
  coassoc :
    ↑(TensorProduct.assoc R M C C) ∘ₗ ρ.rTensor C ∘ₗ ρ =
      (Coalgebra.comul (R := R) (A := C)).lTensor M ∘ₗ ρ
  /-- Counitality of the right coaction `ρ`. -/
  counit_comp :
    (TensorProduct.rid R M).toLinearMap ∘ₗ
      (Coalgebra.counit (R := R) (A := C)).lTensor M ∘ₗ ρ = LinearMap.id
  /-- The coaction is homogeneous of degree zero. -/
  isHomogeneous_coaction :
    TauCeti.LinearMap.IsHomogeneous ρ ℳ
      ((TauCeti.InternalGrading.ofDecomposition ℳ).tensorProduct G).piece 0
  /-- The differential is homogeneous of degree one. -/
  isHomogeneous_diff : TauCeti.LinearMap.IsHomogeneous dM ℳ ℳ 1
  /-- The differential squares to zero. -/
  sq_zero (m : M) : dM (dM m) = 0
  /-- The Koszul-signed co-Leibniz rule for `ρ` and `dM`. -/
  coaction_diff :
    ρ ∘ₗ dM =
      (dM.rTensor C +
        TensorProduct.map ((TauCeti.InternalGrading.ofDecomposition ℳ).koszulTwist 1) dC) ∘ₗ ρ

namespace IsDGRightComodule

variable {hC : IsCoaugDGCoalgebra G dC} {M : Type uM} [AddCommGroup M] [Module R M]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  {ρ : M →ₗ[R] M ⊗[R] C} {dM : M →ₗ[R] M}

/-- The degree-1 Koszul twist anticommutes with the comodule differential. -/
theorem koszulTwist_diff (hM : IsDGRightComodule hC ℳ ρ dM) (m : M) :
    (TauCeti.InternalGrading.ofDecomposition ℳ).koszulTwist 1 (dM m) =
      -dM ((TauCeti.InternalGrading.ofDecomposition ℳ).koszulTwist 1 m) := by
  have hd : TauCeti.LinearMap.IsHomogeneous dM
      (TauCeti.InternalGrading.ofDecomposition ℳ).piece
      (TauCeti.InternalGrading.ofDecomposition ℳ).piece 1 := by
    simpa only [TauCeti.InternalGrading.ofDecomposition_piece] using hM.isHomogeneous_diff
  rw [hd.koszulTwist_apply 1 m, mul_one, Int.negOnePow_one, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one, neg_one_smul]

/-- The right coaction commutes with Koszul twists on `M` and `C`. -/
theorem coaction_koszulTwist (hM : IsDGRightComodule hC ℳ ρ dM) (q : ℤ) (m : M) :
    ρ ((TauCeti.InternalGrading.ofDecomposition ℳ).koszulTwist q m) =
      TensorProduct.map ((TauCeti.InternalGrading.ofDecomposition ℳ).koszulTwist q)
        (G.koszulTwist q) (ρ m) := by
  have hρ : TauCeti.LinearMap.IsHomogeneous ρ
      (TauCeti.InternalGrading.ofDecomposition ℳ).piece
      ((TauCeti.InternalGrading.ofDecomposition ℳ).tensorProduct G).piece 0 := by
    simpa only [TauCeti.InternalGrading.ofDecomposition_piece] using hM.isHomogeneous_coaction
  rw [← TauCeti.InternalGrading.koszulTwist_tensorProduct, hρ.koszulTwist_apply q m, mul_zero,
    Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul]

/-- Pointwise coassociativity of the right `C`-coaction. -/
theorem coassoc_apply (hM : IsDGRightComodule hC ℳ ρ dM) (m : M) :
    TensorProduct.assoc R M C C (ρ.rTensor C (ρ m)) =
      (Coalgebra.comul (R := R) (A := C)).lTensor M (ρ m) :=
  LinearMap.congr_fun hM.coassoc m

/-- Pointwise counitality of the right `C`-coaction. -/
theorem counit_comp_apply (hM : IsDGRightComodule hC ℳ ρ dM) (m : M) :
    TensorProduct.rid R M ((Coalgebra.counit (R := R) (A := C)).lTensor M (ρ m)) = m :=
  LinearMap.congr_fun hM.counit_comp m

/-- Pointwise graded coderivation identity for `ρ` and `dM`. -/
theorem coaction_diff_apply (hM : IsDGRightComodule hC ℳ ρ dM) (m : M) :
    ρ (dM m) =
      dM.rTensor C (ρ m) +
        TensorProduct.map ((TauCeti.InternalGrading.ofDecomposition ℳ).koszulTwist 1) dC (ρ m) :=
  LinearMap.congr_fun hM.coaction_diff m

end IsDGRightComodule

/-- Any coaugmented DG coalgebra `(C, G, dC)` is a right DG comodule over itself via `comul`. -/
theorem IsCoaugDGCoalgebra.isDGRightComodule (hC : IsCoaugDGCoalgebra G dC) :
    IsDGRightComodule hC G.piece (Coalgebra.comul (R := R) (A := C)) dC := by
  have hG : TauCeti.InternalGrading.ofDecomposition G.piece = G :=
    TauCeti.InternalGrading.ext fun p ↦
      congrFun (TauCeti.InternalGrading.ofDecomposition_piece G.piece) p
  refine
    { coassoc := Coalgebra.coassoc
      counit_comp := LinearMap.ext fun c ↦ by simp [Coalgebra.lTensor_counit_comul]
      isHomogeneous_coaction := by rw [hG]; exact hC.isHomogeneous_comul
      isHomogeneous_diff := hC.isHomogeneous_diff
      sq_zero := hC.sq_zero
      coaction_diff := by rw [hG]; exact hC.comul_differential }

/-- A morphism of right DG `C`-comodules: an `R`-linear map preserving the coaction, grading,
and differential. -/
structure DGRightComoduleHom {hC : IsCoaugDGCoalgebra G dC}
    {M : Type uM} {N : Type uN} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {ℳ : ℤ → Submodule R M} {𝒩 : ℤ → Submodule R N}
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
    {ρM : M →ₗ[R] M ⊗[R] C} {ρN : N →ₗ[R] N ⊗[R] C}
    {dM : M →ₗ[R] M} {dN : N →ₗ[R] N}
    (hM : IsDGRightComodule hC ℳ ρM dM) (hN : IsDGRightComodule hC 𝒩 ρN dN)
    extends M →ₗ[R] N where
  /-- Compatibility with the right `C`-coactions. -/
  map_coaction' : ρN ∘ₗ toLinearMap = toLinearMap.rTensor C ∘ₗ ρM
  /-- Degree-zero homogeneity. -/
  map_mem' : ∀ {p : ℤ} {m : M}, m ∈ ℳ p → toLinearMap m ∈ 𝒩 p
  /-- Compatibility with the differentials. -/
  map_d' : ∀ m : M, dN (toLinearMap m) = toLinearMap (dM m)

namespace DGRightComoduleHom

variable {hC : IsCoaugDGCoalgebra G dC}
  {M : Type uM} {N : Type uN} {Q : Type uK}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup Q] [Module R Q]
  {ℳ : ℤ → Submodule R M} {𝒩 : ℤ → Submodule R N} {𝒬 : ℤ → Submodule R Q}
  [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩] [DirectSum.Decomposition 𝒬]
  {ρM : M →ₗ[R] M ⊗[R] C} {ρN : N →ₗ[R] N ⊗[R] C} {ρQ : Q →ₗ[R] Q ⊗[R] C}
  {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {dQ : Q →ₗ[R] Q}
  {hM : IsDGRightComodule hC ℳ ρM dM} {hN : IsDGRightComodule hC 𝒩 ρN dN}
  {hQ : IsDGRightComodule hC 𝒬 ρQ dQ}

/-- Coercion from `DGRightComoduleHom` to `M →ₗ[R] N` is injective. -/
theorem toLinearMap_injective :
    Function.Injective (toLinearMap : DGRightComoduleHom hM hN → M →ₗ[R] N) := by
  rintro ⟨f, _, _, _⟩ ⟨g, _, _, _⟩ h
  cases h; rfl

instance : FunLike (DGRightComoduleHom hM hN) M N where
  coe f := f.toLinearMap
  coe_injective _ _ h := toLinearMap_injective (LinearMap.coe_injective h)

instance : LinearMapClass (DGRightComoduleHom hM hN) R M N where
  map_add f := map_add f.toLinearMap
  map_smulₛₗ f := map_smul f.toLinearMap

/-- Two morphisms of right DG `C`-comodules are equal if they agree pointwise. -/
@[ext] theorem ext {f g : DGRightComoduleHom hM hN} (h : ∀ m, f m = g m) : f = g :=
  DFunLike.ext f g h

@[simp] theorem coe_toLinearMap (f : DGRightComoduleHom hM hN) : ⇑f.toLinearMap = f := rfl

@[simp] theorem map_d (f : DGRightComoduleHom hM hN) (m : M) : dN (f m) = f (dM m) :=
  f.map_d' m

/-- A morphism of right DG `C`-comodules is homogeneous of degree zero. -/
theorem isHomogeneous (f : DGRightComoduleHom hM hN) :
    TauCeti.LinearMap.IsHomogeneous f.toLinearMap ℳ 𝒩 0 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hm ↦ by
    simpa only [add_zero] using f.map_mem' hm

/-- Pointwise compatibility of a morphism of right DG `C`-comodules with the coaction. -/
theorem map_coaction (f : DGRightComoduleHom hM hN) (m : M) :
    ρN (f m) = f.toLinearMap.rTensor C (ρM m) :=
  LinearMap.congr_fun f.map_coaction' m

/-- Identity morphism of right DG `C`-comodules. -/
@[expose] protected def id (hM : IsDGRightComodule hC ℳ ρM dM) : DGRightComoduleHom hM hM where
  toLinearMap := LinearMap.id
  map_coaction' := by simp
  map_mem' hm := hm
  map_d' _ := rfl

/-- Composition of morphisms of right DG `C`-comodules. -/
@[expose] def comp (g : DGRightComoduleHom hN hQ) (f : DGRightComoduleHom hM hN) :
    DGRightComoduleHom hM hQ where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_coaction' := by
    rw [← LinearMap.comp_assoc, g.map_coaction', LinearMap.comp_assoc, f.map_coaction',
      ← LinearMap.comp_assoc, LinearMap.rTensor_comp]
  map_mem' hm := g.map_mem' (f.map_mem' hm)
  map_d' m := by
    change dQ (g (f m)) = g (f (dM m))
    rw [g.map_d, f.map_d]

@[simp] theorem id_apply (m : M) : (DGRightComoduleHom.id hM) m = m := rfl

@[simp] theorem comp_apply (g : DGRightComoduleHom hN hQ) (f : DGRightComoduleHom hM hN) (m : M) :
    g.comp f m = g (f m) := rfl

/-- A morphism of right DG `C`-comodules is a **quasi-isomorphism** if its underlying homogeneous
chain map is a graded quasi-isomorphism. -/
def IsQuasiIso (f : DGRightComoduleHom hM hN) : Prop :=
  IsGradedQuasiIso ℳ dM 𝒩 dN f.toLinearMap

end DGRightComoduleHom

/-- Bundled category of right DG `C`-comodules with carriers in `Type uM`. -/
structure DGRightComoduleCat (hC : IsCoaugDGCoalgebra G dC) :
    Type (max uR uC (uM + 1)) where
  /-- Underlying `R`-module carrier. -/
  carrier : Type uM
  [addCommGroup : AddCommGroup carrier]
  [module : Module R carrier]
  /-- Internal `ℤ`-grading. -/
  grading : ℤ → Submodule R carrier
  [decomposition : DirectSum.Decomposition grading]
  /-- Right `C`-coaction. -/
  coaction : carrier →ₗ[R] carrier ⊗[R] C
  /-- Degree-one differential. -/
  differential : carrier →ₗ[R] carrier
  /-- Proof of right DG comodule axioms. -/
  isDGRightComodule : IsDGRightComodule hC grading coaction differential

namespace DGRightComoduleCat

open CategoryTheory

attribute [instance] addCommGroup module decomposition

/-- Construct an object of `DGRightComoduleCat hC`. -/
def of {hC : IsCoaugDGCoalgebra G dC} {M : Type uM} [AddCommGroup M] [Module R M]
    {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
    {ρ : M →ₗ[R] M ⊗[R] C} {dM : M →ₗ[R] M} (hM : IsDGRightComodule hC ℳ ρ dM) :
    DGRightComoduleCat.{uR, uC, uM} hC where
  carrier := M
  grading := ℳ
  coaction := ρ
  differential := dM
  isDGRightComodule := hM

instance (hC : IsCoaugDGCoalgebra G dC) :
    CategoryTheory.Category (DGRightComoduleCat.{uR, uC, uM} hC) where
  Hom M N := DGRightComoduleHom M.isDGRightComodule N.isDGRightComodule
  id M := DGRightComoduleHom.id M.isDGRightComodule
  comp f g := DGRightComoduleHom.comp g f
  id_comp _ := DGRightComoduleHom.ext fun _ ↦ rfl
  comp_id _ := DGRightComoduleHom.ext fun _ ↦ rfl
  assoc _ _ _ := DGRightComoduleHom.ext fun _ ↦ rfl

@[simp] theorem id_apply {hC : IsCoaugDGCoalgebra G dC} (M : DGRightComoduleCat hC)
    (m : M.carrier) : (𝟙 M : M ⟶ M).toLinearMap m = m := rfl

@[simp] theorem comp_apply {hC : IsCoaugDGCoalgebra G dC}
    {M N Q : DGRightComoduleCat hC} (f : M ⟶ N) (g : N ⟶ Q) (m : M.carrier) :
    (f ≫ g : M ⟶ Q).toLinearMap m = g.toLinearMap (f.toLinearMap m) := rfl

/-- Quasi-isomorphism morphism property on `DGRightComoduleCat hC`. -/
def quasiIsos (hC : IsCoaugDGCoalgebra G dC) :
    CategoryTheory.MorphismProperty (DGRightComoduleCat.{uR, uC, uM} hC) :=
  fun _ _ (f : DGRightComoduleHom _ _) ↦ f.IsQuasiIso

end DGRightComoduleCat

end DGRightComodule

end PaperLib.BarCobar

end
