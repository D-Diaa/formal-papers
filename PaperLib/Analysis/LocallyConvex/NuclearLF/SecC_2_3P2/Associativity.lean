/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
public import PaperLib.Analysis.LocallyConvex.NuclearKernel
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_3P2.Injective
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_3P2.Universal
public import PaperLib.Analysis.LocallyConvex.ProjectiveTensor
public import Mathlib.Topology.Algebra.Module.Equiv.Prod

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.Analysis.LocallyConvex.WithSeminorms

/-!
# Associativity and Product Commutation of Locally Convex Projective Tensor Products

This module establishes the monoidal associativity and arbitrary-product commutation isomorphisms
for locally convex projective tensor products `LocallyConvex.ProjectiveTensor` and their separated
uniform completions `LocallyConvex.CompletedProjectiveTensor`:

1. **Associativity**:
   - `Seminorm.projectiveTensor_assoc`: `TensorProduct.assoc 𝕜 E F G` preserves iterated projective
     cross-seminorms over any `[NormedField 𝕜]`.
   - `LocallyConvex.ProjectiveTensor.assocCLE`: topological linear equivalence
     `(E ⊗_π F) ⊗_π G ≃L[𝕜] E ⊗_π (F ⊗_π G)` for polynormable spaces over
     `[NontriviallyNormedField 𝕜]`.
   - `LocallyConvex.CompletedProjectiveTensor.assocCLE`: topological linear equivalence
     `(E ⊗̂_π F) ⊗̂_π G ≃L[𝕜] E ⊗̂_π (F ⊗̂_π G)` via `cleCompletion` and the one-sided completion
     compatibility equivalences `completionEquivLeft` / `completionEquivRight`.
2. **Commutation with arbitrary products (`[Jar, §15.4, Thm. 1, p. 332]`)**:
   - `LocallyConvex.ProjectiveTensor.toPiRight`: canonical continuous linear map
     `E ⊗_π (∀ i, F i) →L[𝕜] ∀ i, (E ⊗_π F i)` with injectivity (`injective_toPiRight`), dense
     range (`denseRange_toPiRight`), and topological embedding property
     (`isInjectiveTopologicalHomomorphism_toPiRight`).
   - `LocallyConvex.CompletedProjectiveTensor.piEquivRight`: continuous linear equivalence
     `E ⊗̂_π (∀ i, F i) ≃L[𝕜] ∀ i, (E ⊗̂_π F i)` constructed via unconditionally summable
     coordinate embeddings `u ↦ ∑' i, map id (single i) (u i)`.
   - Left-factor counterparts `LocallyConvex.ProjectiveTensor.toPiLeft`, `injective_toPiLeft`,
     `denseRange_toPiLeft`, `isInjectiveTopologicalHomomorphism_toPiLeft`, and
     `LocallyConvex.CompletedProjectiveTensor.piEquivLeft`.
   - Binary product specializations `LocallyConvex.ProjectiveTensor.prodEquivRight`,
     `prodEquivLeft`, `LocallyConvex.CompletedProjectiveTensor.prodEquivRight`, and
     `prodEquivLeft`.

## Main declarations

- `Seminorm.projectiveTensor_assoc`
- `LocallyConvex.ProjectiveTensor.assocCLE`, `assocCLE_tmul`, `assocCLE_symm_tmul`
- `LocallyConvex.CompletedProjectiveTensor.assocCLE`, `assocCLE_tmul`, `assocCLE_symm_tmul`
- `LocallyConvex.ProjectiveTensor.toPiRight`, `toPiRight_tmul`, `injective_toPiRight`,
  `denseRange_toPiRight`, `isInjectiveTopologicalHomomorphism_toPiRight`
- `LocallyConvex.CompletedProjectiveTensor.piEquivRight`, `piEquivRight_tmul`,
  `piEquivRight_symm_single`
- `LocallyConvex.ProjectiveTensor.toPiLeft`, `toPiLeft_tmul`, `injective_toPiLeft`,
  `denseRange_toPiLeft`, `isInjectiveTopologicalHomomorphism_toPiLeft`
- `LocallyConvex.CompletedProjectiveTensor.piEquivLeft`, `piEquivLeft_tmul`,
  `piEquivLeft_symm_single`
- `LocallyConvex.ProjectiveTensor.prodEquivRight`, `prodEquivRight_tmul`,
  `prodEquivLeft`, `prodEquivLeft_tmul`
- `LocallyConvex.CompletedProjectiveTensor.prodEquivRight`, `prodEquivRight_tmul`,
  `prodEquivLeft`, `prodEquivLeft_tmul`

## Source correspondence

- Jarchow, *Locally Convex Spaces*, §15.4, Theorem 1, p. 332 (commutation of projective tensor
  products with arbitrary products) and standard monoidal associativity of projective tensor
  products.
-/

public section

open Filter Function Set Topology UniformSpace
open scoped NNReal TensorProduct

/-! ### Part 1: Associativity of projective cross-seminorms and projective tensor products -/

namespace Seminorm

section ProjectiveAssoc

variable {𝕜 E F G : Type*} [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F] [AddCommGroup G] [Module 𝕜 G]

private lemma apply_lift_left_le_projectiveTensor {H : Type*} [AddCommGroup H] [Module 𝕜 H]
    (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (r : Seminorm 𝕜 G) (s : Seminorm 𝕜 H)
    (f : (E ⊗[𝕜] F) ⊗[𝕜] G →ₗ[𝕜] H)
    (h : ∀ x y z, s (f ((x ⊗ₜ[𝕜] y) ⊗ₜ[𝕜] z)) ≤ p x * q y * r z)
    (u : (E ⊗[𝕜] F) ⊗[𝕜] G) :
    s (f u) ≤ ((p.projectiveTensor q).projectiveTensor r) u := by
  let B : E ⊗[𝕜] F →ₗ[𝕜] G →ₗ[𝕜] H := (TensorProduct.mk 𝕜 (E ⊗[𝕜] F) G).compr₂ f
  have hlift : TensorProduct.lift B = f := by ext w z; simp [B]
  rw [← hlift]
  simpa only [one_mul] using
    apply_lift_le_mul_projectiveTensor (p.projectiveTensor q) r s B (C := 1) (fun w z ↦ by
      rw [one_mul]
      let Bz : E →ₗ[𝕜] F →ₗ[𝕜] H := (TensorProduct.mk 𝕜 E F).compr₂ (B.flip z)
      have hliftz : TensorProduct.lift Bz w = B w z := by
        induction w with
        | tmul x y => simp [Bz]
        | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
      rw [← hliftz, mul_comm ((p.projectiveTensor q) w) (r z)]
      exact apply_lift_le_mul_projectiveTensor p q s Bz (C := r z) (fun x y ↦ by
        change s (f ((x ⊗ₜ[𝕜] y) ⊗ₜ[𝕜] z)) ≤ r z * p x * q y
        linarith [h x y z]) w) u

private lemma apply_lift_right_le_projectiveTensor {H : Type*} [AddCommGroup H] [Module 𝕜 H]
    (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (r : Seminorm 𝕜 G) (s : Seminorm 𝕜 H)
    (f : E ⊗[𝕜] (F ⊗[𝕜] G) →ₗ[𝕜] H)
    (h : ∀ x y z, s (f (x ⊗ₜ[𝕜] (y ⊗ₜ[𝕜] z))) ≤ p x * q y * r z)
    (u : E ⊗[𝕜] (F ⊗[𝕜] G)) :
    s (f u) ≤ (p.projectiveTensor (q.projectiveTensor r)) u := by
  let B : E →ₗ[𝕜] F ⊗[𝕜] G →ₗ[𝕜] H := (TensorProduct.mk 𝕜 E (F ⊗[𝕜] G)).compr₂ f
  have hlift : TensorProduct.lift B = f := by ext x w; simp [B]
  rw [← hlift]
  simpa only [one_mul] using
    apply_lift_le_mul_projectiveTensor p (q.projectiveTensor r) s B (C := 1) (fun x w ↦ by
      rw [one_mul]
      let Bx : F →ₗ[𝕜] G →ₗ[𝕜] H := (TensorProduct.mk 𝕜 F G).compr₂ (B x)
      have hliftx : TensorProduct.lift Bx w = B x w := by
        induction w with
        | tmul y z => simp [Bx]
        | add a b ha hb => simp only [map_add, ha, hb]
      rw [← hliftx]
      exact apply_lift_le_mul_projectiveTensor q r s Bx (C := p x) (fun y z ↦ h x y z) w) u

/-- Associativity of projective cross-seminorms: the algebraic associator
`TensorProduct.assoc 𝕜 E F G` preserves iterated projective cross-seminorms over any normed field.
-/
theorem projectiveTensor_assoc (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (r : Seminorm 𝕜 G)
    (u : (E ⊗[𝕜] F) ⊗[𝕜] G) :
    ((p.projectiveTensor q).projectiveTensor r) u =
      (p.projectiveTensor (q.projectiveTensor r)) (TensorProduct.assoc 𝕜 E F G u) := by
  refine le_antisymm ?_ ?_
  · have h1 := apply_lift_right_le_projectiveTensor p q r
      ((p.projectiveTensor q).projectiveTensor r) (TensorProduct.assoc 𝕜 E F G).symm.toLinearMap
      (fun x y z ↦ by
        rw [LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul]
        calc ((p.projectiveTensor q).projectiveTensor r) ((x ⊗ₜ[𝕜] y) ⊗ₜ[𝕜] z)
            ≤ (p.projectiveTensor q) (x ⊗ₜ[𝕜] y) * r z := projectiveTensor_tmul_le _ _ _ _
          _ ≤ (p x * q y) * r z :=
              mul_le_mul_of_nonneg_right (projectiveTensor_tmul_le p q x y) (apply_nonneg r z))
      (TensorProduct.assoc 𝕜 E F G u)
    simpa only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using h1
  · exact apply_lift_left_le_projectiveTensor p q r
      (p.projectiveTensor (q.projectiveTensor r)) (TensorProduct.assoc 𝕜 E F G).toLinearMap
      (fun x y z ↦ by
        rw [LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
        calc (p.projectiveTensor (q.projectiveTensor r)) (x ⊗ₜ[𝕜] (y ⊗ₜ[𝕜] z))
            ≤ p x * (q.projectiveTensor r) (y ⊗ₜ[𝕜] z) := projectiveTensor_tmul_le _ _ _ _
          _ ≤ p x * (q y * r z) :=
              mul_le_mul_of_nonneg_left (projectiveTensor_tmul_le q r y z) (apply_nonneg p x)
          _ = p x * q y * r z := by ring) u

end ProjectiveAssoc

end Seminorm

namespace LocallyConvex

namespace ProjectiveTensor

section Associativity

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]

omit [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G] in
private lemma seminorm_assocLinearEquiv (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (r : Seminorm 𝕜 G)
    (u : ProjectiveTensor 𝕜 (ProjectiveTensor 𝕜 E F) G) :
    let e : ProjectiveTensor 𝕜 (ProjectiveTensor 𝕜 E F) G ≃ₗ[𝕜]
        ProjectiveTensor 𝕜 E (ProjectiveTensor 𝕜 F G) :=
      (equiv 𝕜 (ProjectiveTensor 𝕜 E F) G).trans <|
        (TensorProduct.congr (equiv 𝕜 E F) (LinearEquiv.refl 𝕜 G)).trans <|
          (TensorProduct.assoc 𝕜 E F G).trans <|
            (TensorProduct.congr (LinearEquiv.refl 𝕜 E) (equiv 𝕜 F G).symm).trans
              (equiv 𝕜 E (ProjectiveTensor 𝕜 F G)).symm
    seminorm p (seminorm q r) (e u) = seminorm (seminorm p q) r u := by
  intro e
  let L : ProjectiveTensor 𝕜 (ProjectiveTensor 𝕜 E F) G ≃ₗ[𝕜] (E ⊗[𝕜] F) ⊗[𝕜] G :=
    (equiv 𝕜 _ G).trans (TensorProduct.congr (equiv 𝕜 E F) (LinearEquiv.refl 𝕜 G))
  let R : ProjectiveTensor 𝕜 E (ProjectiveTensor 𝕜 F G) ≃ₗ[𝕜] E ⊗[𝕜] (F ⊗[𝕜] G) :=
    (equiv 𝕜 E _).trans (TensorProduct.congr (LinearEquiv.refl 𝕜 E) (equiv 𝕜 F G))
  have hR : R (e u) = TensorProduct.assoc 𝕜 E F G (L u) := by
    change (TensorProduct.congr (LinearEquiv.refl 𝕜 E) (equiv 𝕜 F G))
      ((TensorProduct.congr (LinearEquiv.refl 𝕜 E) (equiv 𝕜 F G)).symm
        (TensorProduct.assoc 𝕜 E F G (L u))) = _
    exact (TensorProduct.congr (LinearEquiv.refl 𝕜 E) (equiv 𝕜 F G)).apply_symm_apply _
  have hleft : seminorm (seminorm p q) r u =
      ((p.projectiveTensor q).projectiveTensor r) (L u) := by
    refine le_antisymm ?_ ?_
    · have h1 := Seminorm.projectiveTensor_map_le
        (p₁ := p.projectiveTensor q) (p₂ := seminorm p q) (q₁ := r) (q₂ := r)
        (f := (equiv 𝕜 E F).symm.toLinearMap) (g := LinearMap.id) (C₁ := 1) (C₂ := 1)
        (fun _ ↦ by simp) (fun _ ↦ by simp) (L u)
      have hmap : TensorProduct.map (equiv 𝕜 E F).symm.toLinearMap
          (LinearMap.id (R := 𝕜) (M := G)) (L u) = u.toTensorProduct := by
        change (TensorProduct.congr (equiv 𝕜 E F) (LinearEquiv.refl 𝕜 G)).symm
          (TensorProduct.congr (equiv 𝕜 E F) (LinearEquiv.refl 𝕜 G) u.toTensorProduct) = _
        exact (TensorProduct.congr (equiv 𝕜 E F) (LinearEquiv.refl 𝕜 G)).symm_apply_apply _
      rw [one_mul, one_mul, hmap] at h1
      exact h1
    · have h2 := Seminorm.projectiveTensor_map_le
        (p₁ := seminorm p q) (p₂ := p.projectiveTensor q) (q₁ := r) (q₂ := r)
        (f := (equiv 𝕜 E F).toLinearMap) (g := LinearMap.id) (C₁ := 1) (C₂ := 1)
        (fun _ ↦ by simp) (fun _ ↦ by simp) u.toTensorProduct
      rw [one_mul, one_mul] at h2
      exact h2
  have hright : seminorm p (seminorm q r) (e u) =
      (p.projectiveTensor (q.projectiveTensor r)) (R (e u)) := by
    set v := e u
    refine le_antisymm ?_ ?_
    · have h1 := Seminorm.projectiveTensor_map_le
        (p₁ := p) (p₂ := p) (q₁ := q.projectiveTensor r) (q₂ := seminorm q r)
        (f := LinearMap.id) (g := (equiv 𝕜 F G).symm.toLinearMap) (C₁ := 1) (C₂ := 1)
        (fun _ ↦ by simp) (fun _ ↦ by simp) (R v)
      have hmap : TensorProduct.map (LinearMap.id (R := 𝕜) (M := E))
          (equiv 𝕜 F G).symm.toLinearMap (R v) = v.toTensorProduct := by
        change (TensorProduct.congr (LinearEquiv.refl 𝕜 E) (equiv 𝕜 F G)).symm
          (TensorProduct.congr (LinearEquiv.refl 𝕜 E) (equiv 𝕜 F G) v.toTensorProduct) = _
        exact (TensorProduct.congr (LinearEquiv.refl 𝕜 E) (equiv 𝕜 F G)).symm_apply_apply _
      rw [one_mul, one_mul, hmap] at h1
      exact h1
    · have h2 := Seminorm.projectiveTensor_map_le
        (p₁ := p) (p₂ := p) (q₁ := seminorm q r) (q₂ := q.projectiveTensor r)
        (f := LinearMap.id) (g := (equiv 𝕜 F G).toLinearMap) (C₁ := 1) (C₂ := 1)
        (fun _ ↦ by simp) (fun _ ↦ by simp) v.toTensorProduct
      rw [one_mul, one_mul] at h2
      exact h2
  rw [hleft, hright, hR, Seminorm.projectiveTensor_assoc]

private lemma exists_seminorm_le_of_continuous_projectiveTensor {X Y : Type*}
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    (s : Seminorm 𝕜 (ProjectiveTensor 𝕜 X Y)) (hs : Continuous s) :
    ∃ (p : Seminorm 𝕜 X) (q : Seminorm 𝕜 Y) (C : ℝ≥0),
      Continuous p ∧ Continuous q ∧ s ≤ C • seminorm p q := by
  obtain ⟨t, C, -, hle⟩ := Seminorm.bound_of_continuous withSeminorms s hs
  let p : Seminorm 𝕜 X := t.sup fun pq ↦ pq.1.1
  let q : Seminorm 𝕜 Y := t.sup fun pq ↦ pq.2.1
  have hp : Continuous p := Seminorm.continuous_finsetSup fun pq _ ↦ pq.1.2
  have hq : Continuous q := Seminorm.continuous_finsetSup fun pq _ ↦ pq.2.2
  refine ⟨p, q, C, hp, hq, hle.trans (IsOrderedSMul.smul_le_smul_left _ _ ?_ C)⟩
  refine Finset.sup_le fun pq hpq u ↦ ?_
  exact Seminorm.projectiveTensor_mono
    (Finset.le_sup (f := fun a : {p : Seminorm 𝕜 X // Continuous p} ×
      {q : Seminorm 𝕜 Y // Continuous q} ↦ a.1.1) hpq)
    (Finset.le_sup (f := fun a : {p : Seminorm 𝕜 X // Continuous p} ×
      {q : Seminorm 𝕜 Y // Continuous q} ↦ a.2.1) hpq) u.toTensorProduct

variable (𝕜 E F G) in
/-- Associativity isomorphism
`ProjectiveTensor 𝕜 (ProjectiveTensor 𝕜 E F) G ≃L[𝕜] ProjectiveTensor 𝕜 E (ProjectiveTensor 𝕜 F G)`
for polynormable spaces over a nontrivially normed field. -/
noncomputable def assocCLE [PolynormableSpace 𝕜 E] [PolynormableSpace 𝕜 F]
    [PolynormableSpace 𝕜 G] :
    ProjectiveTensor 𝕜 (ProjectiveTensor 𝕜 E F) G ≃L[𝕜]
      ProjectiveTensor 𝕜 E (ProjectiveTensor 𝕜 F G) := by
  let e : ProjectiveTensor 𝕜 (ProjectiveTensor 𝕜 E F) G ≃ₗ[𝕜]
      ProjectiveTensor 𝕜 E (ProjectiveTensor 𝕜 F G) :=
    (equiv 𝕜 (ProjectiveTensor 𝕜 E F) G).trans <|
      (TensorProduct.congr (equiv 𝕜 E F) (LinearEquiv.refl 𝕜 G)).trans <|
        (TensorProduct.assoc 𝕜 E F G).trans <|
          (TensorProduct.congr (LinearEquiv.refl 𝕜 E) (equiv 𝕜 F G).symm).trans
            (equiv 𝕜 E (ProjectiveTensor 𝕜 F G)).symm
  refine
    { toLinearEquiv := e
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · have := PolynormableSpace.isTopologicalAddGroup 𝕜 F
    have := PolynormableSpace.isTopologicalAddGroup 𝕜 G
    refine WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms e.toLinearMap
      fun ⟨⟨p, hp⟩, ⟨s, hs⟩⟩ ↦ ?_
    obtain ⟨q, r, C, hq, hr, hs_le⟩ := exists_seminorm_le_of_continuous_projectiveTensor s hs
    refine ⟨{(⟨seminorm p q, continuous_seminorm hp hq⟩, ⟨r, hr⟩)}, C, fun u ↦ ?_⟩
    rw [Finset.sup_singleton]
    have h1 := Seminorm.projectiveTensor_le_of_le_smul (C₁ := 1) (C₂ := C) (p₁ := p) (p₂ := p)
      (q₁ := s) (q₂ := seminorm q r) (by simp) hs_le (e u).toTensorProduct
    rw [one_mul] at h1
    exact h1.trans_eq (congr_arg ((C : ℝ) * ·) (seminorm_assocLinearEquiv p q r u))
  · have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
    have := PolynormableSpace.isTopologicalAddGroup 𝕜 F
    refine WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms e.symm.toLinearMap
      fun ⟨⟨s, hs⟩, ⟨r, hr⟩⟩ ↦ ?_
    obtain ⟨p, q, C, hp, hq, hs_le⟩ := exists_seminorm_le_of_continuous_projectiveTensor s hs
    refine ⟨{(⟨p, hp⟩, ⟨seminorm q r, continuous_seminorm hq hr⟩)}, C, fun v ↦ ?_⟩
    rw [Finset.sup_singleton]
    have h1 := Seminorm.projectiveTensor_le_of_le_smul (C₁ := C) (C₂ := 1)
      (p₁ := s) (p₂ := seminorm p q) (q₁ := r) (q₂ := r) hs_le (by simp) (e.symm v).toTensorProduct
    rw [mul_one] at h1
    have h2 : seminorm (seminorm p q) r (e.symm v) = seminorm p (seminorm q r) v := by
      rw [← seminorm_assocLinearEquiv p q r (e.symm v), e.apply_symm_apply]
    exact h1.trans_eq (congr_arg ((C : ℝ) * ·) h2)

@[simp↓, grind =]
theorem assocCLE_tmul [PolynormableSpace 𝕜 E] [PolynormableSpace 𝕜 F] [PolynormableSpace 𝕜 G]
    (x : E) (y : F) (z : G) :
    assocCLE 𝕜 E F G (tmul 𝕜 (ProjectiveTensor 𝕜 E F) G (tmul 𝕜 E F x y) z) =
      tmul 𝕜 E (ProjectiveTensor 𝕜 F G) x (tmul 𝕜 F G y z) := by
  simp [assocCLE]

@[simp↓, grind =]
theorem assocCLE_symm_tmul [PolynormableSpace 𝕜 E] [PolynormableSpace 𝕜 F] [PolynormableSpace 𝕜 G]
    (x : E) (y : F) (z : G) :
    (assocCLE 𝕜 E F G).symm (tmul 𝕜 E (ProjectiveTensor 𝕜 F G) x (tmul 𝕜 F G y z)) =
      tmul 𝕜 (ProjectiveTensor 𝕜 E F) G (tmul 𝕜 E F x y) z := by
  rw [ContinuousLinearEquiv.symm_apply_eq, assocCLE_tmul]

end Associativity

end ProjectiveTensor

namespace CompletedProjectiveTensor

section Associativity

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [PolynormableSpace 𝕜 G]

variable (𝕜 E F G) in
/-- Associativity isomorphism for completed projective tensor products:
`CompletedProjectiveTensor 𝕜 (CompletedProjectiveTensor 𝕜 E F) G ≃L[𝕜]
  CompletedProjectiveTensor 𝕜 E (CompletedProjectiveTensor 𝕜 F G)`. -/
noncomputable def assocCLE :
    CompletedProjectiveTensor 𝕜 (CompletedProjectiveTensor 𝕜 E F) G ≃L[𝕜]
      CompletedProjectiveTensor 𝕜 E (CompletedProjectiveTensor 𝕜 F G) :=
  (completionEquivLeft 𝕜 (ProjectiveTensor 𝕜 E F) G).trans <|
    (cleCompletion (ProjectiveTensor.assocCLE 𝕜 E F G)).trans
      (completionEquivRight 𝕜 E (ProjectiveTensor 𝕜 F G)).symm

@[simp↓, grind =]
theorem assocCLE_tmul (x : E) (y : F) (z : G) :
    assocCLE 𝕜 E F G (tmul 𝕜 (CompletedProjectiveTensor 𝕜 E F) G (tmul 𝕜 E F x y) z) =
      tmul 𝕜 E (CompletedProjectiveTensor 𝕜 F G) x (tmul 𝕜 F G y z) := by
  change (completionEquivRight 𝕜 E (ProjectiveTensor 𝕜 F G)).symm
    ((cleCompletion (ProjectiveTensor.assocCLE 𝕜 E F G))
      (completionEquivLeft 𝕜 (ProjectiveTensor 𝕜 E F) G
        (tmul 𝕜 (CompletedProjectiveTensor 𝕜 E F) G
          ((ProjectiveTensor.tmul 𝕜 E F x y : ProjectiveTensor 𝕜 E F) :
            CompletedProjectiveTensor 𝕜 E F) z))) = _
  rw [completionEquivLeft_tmul]
  change (completionEquivRight 𝕜 E (ProjectiveTensor 𝕜 F G)).symm
    ((ProjectiveTensor.assocCLE 𝕜 E F G).toContinuousLinearMap.completion
      ((ProjectiveTensor.tmul 𝕜 (ProjectiveTensor 𝕜 E F) G (ProjectiveTensor.tmul 𝕜 E F x y) z :
        ProjectiveTensor 𝕜 (ProjectiveTensor 𝕜 E F) G) :
        CompletedProjectiveTensor 𝕜 (ProjectiveTensor 𝕜 E F) G)) = _
  rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearEquiv.coe_coe,
    ProjectiveTensor.assocCLE_tmul, ← tmul_apply, completionEquivRight_symm_tmul]
  rfl

@[simp↓, grind =]
theorem assocCLE_symm_tmul (x : E) (y : F) (z : G) :
    (assocCLE 𝕜 E F G).symm (tmul 𝕜 E (CompletedProjectiveTensor 𝕜 F G) x (tmul 𝕜 F G y z)) =
      tmul 𝕜 (CompletedProjectiveTensor 𝕜 E F) G (tmul 𝕜 E F x y) z := by
  rw [ContinuousLinearEquiv.symm_apply_eq, assocCLE_tmul]

end Associativity

end CompletedProjectiveTensor

/-! ### Part 2: Commutation of projective tensor products with arbitrary products -/

namespace ProjectiveTensor

section CommCLE

variable {𝕜 X Y : Type*} [NormedField 𝕜]
  [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]

variable (𝕜 X Y) in
/-- Canonical symmetric swap isomorphism
`ProjectiveTensor 𝕜 X Y ≃L[𝕜] ProjectiveTensor 𝕜 Y X`. -/
noncomputable def commCLE : ProjectiveTensor 𝕜 X Y ≃L[𝕜] ProjectiveTensor 𝕜 Y X :=
  ContinuousLinearEquiv.equivOfInverse (commCLM 𝕜 X Y) (commCLM 𝕜 Y X)
    (fun u ↦ DFunLike.congr_fun
      (continuousLinearMap_ext (f := (commCLM 𝕜 Y X).comp (commCLM 𝕜 X Y))
        (g := ContinuousLinearMap.id 𝕜 _) fun x y ↦ by
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, commCLM_tmul]) u)
    (fun v ↦ DFunLike.congr_fun
      (continuousLinearMap_ext (f := (commCLM 𝕜 X Y).comp (commCLM 𝕜 Y X))
        (g := ContinuousLinearMap.id 𝕜 _) fun y x ↦ by
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, commCLM_tmul]) v)

@[simp↓, grind =]
theorem commCLE_tmul (x : X) (y : Y) :
    commCLE 𝕜 X Y (tmul 𝕜 X Y x y) = tmul 𝕜 Y X y x := commCLM_tmul x y

end CommCLE

section PiRight

variable {𝕜 ι E : Type*} {F : ι → Type*} [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [∀ i, AddCommGroup (F i)] [∀ i, Module 𝕜 (F i)] [∀ i, TopologicalSpace (F i)]

variable (𝕜 E F) in
/-- Canonical continuous linear map
`ProjectiveTensor 𝕜 E (∀ i, F i) →L[𝕜] ∀ i, ProjectiveTensor 𝕜 E (F i)`
acting on pure tensors by `x ⊗ₜ y ↦ fun i ↦ x ⊗ₜ y i`. -/
noncomputable def toPiRight :
    ProjectiveTensor 𝕜 E (∀ i, F i) →L[𝕜] ∀ i, ProjectiveTensor 𝕜 E (F i) :=
  ContinuousLinearMap.pi fun i ↦
    map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.proj (R := 𝕜) (φ := F) i)

@[simp↓, grind =]
theorem toPiRight_tmul (x : E) (y : ∀ i, F i) (i : ι) :
    toPiRight 𝕜 E F (tmul 𝕜 E (∀ j, F j) x y) i = tmul 𝕜 E (F i) x (y i) := by
  change map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.proj (R := 𝕜) (φ := F) i)
    (tmul 𝕜 E (∀ j, F j) x y) = _
  rw [map_tmul]; rfl

/-- The canonical map
`toPiRight : ProjectiveTensor 𝕜 E (∀ i, F i) → ∀ i, ProjectiveTensor 𝕜 E (F i)`
is injective over any normed field `𝕜`. -/
theorem injective_toPiRight : Function.Injective (toPiRight 𝕜 E F) := by
  classical
  let b := Module.Basis.ofVectorSpace 𝕜 E
  let ePi := TensorProduct.equivFinsuppOfBasisLeft (N := ∀ i, F i) b
  let eCoord := fun i ↦ TensorProduct.equivFinsuppOfBasisLeft (N := F i) b
  have hcomm : ∀ (i : ι) (z : E ⊗[𝕜] (∀ j, F j)) (a : Module.Basis.ofVectorSpaceIndex 𝕜 E),
      eCoord i (TensorProduct.map (LinearMap.id (R := 𝕜) (M := E))
        (LinearMap.proj (R := 𝕜) (φ := F) i) z) a = ePi z a i := fun i z a ↦ by
    induction z with
    | tmul x y => simp [eCoord, ePi]
    | add u v hu hv => simp only [map_add, Finsupp.add_apply, Pi.add_apply, hu, hv]
  intro u v huv
  apply ext; apply ePi.injective; ext a i
  have hi := congr_arg ProjectiveTensor.toTensorProduct (congr_fun huv i)
  rw [← hcomm i u.toTensorProduct a, ← hcomm i v.toTensorProduct a]
  exact congr_arg (fun t ↦ eCoord i t a) hi

/-- The canonical map
`toPiRight : ProjectiveTensor 𝕜 E (∀ i, F i) → ∀ i, ProjectiveTensor 𝕜 E (F i)`
has dense range. -/
theorem denseRange_toPiRight : DenseRange (toPiRight 𝕜 E F) := by
  classical
  rw [denseRange_iff_closure_range, eq_univ_iff_forall]; intro u
  rw [mem_closure_iff_nhds]; intro U hU
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨s, t, ht, hst⟩ := hU
  let w : ProjectiveTensor 𝕜 E (∀ i, F i) :=
    ∑ i ∈ s, map (ContinuousLinearMap.id 𝕜 E)
      (ContinuousLinearMap.single (R := 𝕜) (φ := F) i) (u i)
  refine ⟨toPiRight 𝕜 E F w, hst fun i hi ↦ ?_, ⟨w, rfl⟩⟩
  have hval : toPiRight 𝕜 E F w i = u i := by
    change (toPiRight 𝕜 E F (∑ j ∈ s, map (ContinuousLinearMap.id 𝕜 E)
      (ContinuousLinearMap.single (R := 𝕜) (φ := F) j) (u j))) i = u i
    rw [map_sum, Finset.sum_apply]
    have hterm : ∀ j, toPiRight 𝕜 E F
        (map (ContinuousLinearMap.id 𝕜 E)
          (ContinuousLinearMap.single (R := 𝕜) (φ := F) j) (u j)) i =
        if j = i then u i else 0 := fun j ↦ by
      change ((map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.proj (R := 𝕜) (φ := F) i)).comp
        (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.single (R := 𝕜) (φ := F) j)))
        (u j) = _
      rw [← map_comp, ContinuousLinearMap.id_comp]
      by_cases hji : j = i
      · subst hji
        have hid : (ContinuousLinearMap.proj (R := 𝕜) (φ := F) j).comp
            (ContinuousLinearMap.single (R := 𝕜) (φ := F) j) = ContinuousLinearMap.id 𝕜 (F j) := by
          ext y; simp
        rw [hid, map_id, ContinuousLinearMap.id_apply]
        simp
      · have hzero : (ContinuousLinearMap.proj (R := 𝕜) (φ := F) i).comp
            (ContinuousLinearMap.single (R := 𝕜) (φ := F) j) = 0 := by
          ext y; simp [Pi.single_eq_of_ne (Ne.symm hji)]
        rw [hzero, map_zero_right, zero_apply]
        simp [hji]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' s i (fun _ ↦ u i)]
    simp [Finset.mem_coe.mp hi]
  rw [hval]; exact mem_of_mem_nhds (ht i)

end PiRight

section PiRightEmbedding

variable {𝕜 ι E : Type*} {F : ι → Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E]
  [∀ i, AddCommGroup (F i)] [∀ i, Module 𝕜 (F i)] [∀ i, TopologicalSpace (F i)]
  [∀ i, PolynormableSpace 𝕜 (F i)]

private lemma exists_finset_seminorm_bound_pi (q : Seminorm 𝕜 (∀ i, F i)) (hq : Continuous q) :
    ∃ (s : Finset ι) (C : ℝ≥0) (qi : ∀ i, Seminorm 𝕜 (F i)),
      (∀ i, Continuous (qi i)) ∧
        q ≤ C • s.sup (fun i ↦ (qi i).comp (LinearMap.proj (R := 𝕜) (φ := F) i)) := by
  classical
  have hpi := withSeminorms_pi (𝕜 := 𝕜) (E := F) fun i ↦ PolynormableSpace.withSeminorms 𝕜 (F i)
  obtain ⟨t, C, -, ht⟩ := Seminorm.bound_of_continuous hpi q hq
  let s : Finset ι := t.image Sigma.fst
  let qi : ∀ i, Seminorm 𝕜 (F i) := fun i ↦
    (t.filter fun x ↦ x.1 = i).sup fun x ↦ if h : x.1 = i then h ▸ x.2.1 else 0
  have hqi_cont : ∀ i, Continuous (qi i) := fun i ↦ by
    have := PolynormableSpace.isTopologicalAddGroup 𝕜 (F i)
    refine Seminorm.continuous_finsetSup fun x _ ↦ ?_
    split_ifs with h
    · subst h; exact x.2.2
    · exact continuous_const
  refine ⟨s, C, qi, hqi_cont, ht.trans (IsOrderedSMul.smul_le_smul_left _ _ ?_ C)⟩
  refine Finset.sup_le fun x hx y ↦ ?_
  have hmem_s : x.1 ∈ s := Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have hmem_f : x ∈ t.filter (fun y ↦ y.1 = x.1) := Finset.mem_filter.mpr ⟨hx, rfl⟩
  have h1 : x.2.1 (y x.1) ≤ qi x.1 (y x.1) := by
    have hle : (if h : x.1 = x.1 then h ▸ x.2.1 else 0) ≤ qi x.1 :=
      Finset.le_sup (f := fun z : (i : ι) × {r : Seminorm 𝕜 (F i) // Continuous r} ↦
        if h : z.1 = x.1 then h ▸ z.2.1 else 0) hmem_f
    have hle' : x.2.1 ≤ qi x.1 := by simpa using hle
    exact hle' (y x.1)
  exact h1.trans
    (Finset.le_sup (f := fun i ↦ (qi i).comp (LinearMap.proj (R := 𝕜) (φ := F) i)) hmem_s y)

omit [∀ i, TopologicalSpace (F i)] [∀ i, PolynormableSpace 𝕜 (F i)] in
private lemma pi_single_seminorm_le {q : Seminorm 𝕜 (∀ i, F i)} {s : Finset ι} {C : ℝ≥0}
    {qi : ∀ i, Seminorm 𝕜 (F i)}
    (hq_le : q ≤ C • s.sup (fun j ↦ (qi j).comp (LinearMap.proj (R := 𝕜) (φ := F) j)))
    [DecidableEq ι] (i : ι) (y : F i) :
    q (Pi.single i y) ≤ (C : ℝ) * qi i y := by
  refine (hq_le (Pi.single i y)).trans ?_
  change (C : ℝ) * (s.sup fun j ↦ (qi j).comp (LinearMap.proj (R := 𝕜) (φ := F) j))
    (Pi.single i y) ≤ (C : ℝ) * qi i y
  refine mul_le_mul_of_nonneg_left ?_ C.coe_nonneg
  refine Seminorm.finset_sup_apply_le (apply_nonneg (qi i) y) fun j _ ↦ ?_
  change qi j (Pi.single i y j) ≤ qi i y
  by_cases hji : j = i
  · subst hji; simp
  · rw [Pi.single_eq_of_ne hji, map_zero]; exact apply_nonneg (qi i) y

omit [∀ i, TopologicalSpace (F i)] [∀ i, PolynormableSpace 𝕜 (F i)] in
private lemma pi_single_seminorm_eq_zero_of_notMem {q : Seminorm 𝕜 (∀ i, F i)} {s : Finset ι}
    {C : ℝ≥0} {qi : ∀ i, Seminorm 𝕜 (F i)}
    (hq_le : q ≤ C • s.sup (fun j ↦ (qi j).comp (LinearMap.proj (R := 𝕜) (φ := F) j)))
    [DecidableEq ι] {i : ι} (hi : i ∉ s) (y : F i) :
    q (Pi.single i y) = 0 := by
  refine le_antisymm ((hq_le (Pi.single i y)).trans ?_) (apply_nonneg q _)
  have hsup0 : (s.sup fun j ↦ (qi j).comp (LinearMap.proj (R := 𝕜) (φ := F) j))
      (Pi.single i y) = 0 := by
    refine le_antisymm ?_ (apply_nonneg _ _)
    refine Seminorm.finset_sup_apply_le le_rfl fun j hj ↦ ?_
    have hne : j ≠ i := fun h ↦ hi (h ▸ hj)
    change qi j (Pi.single i y j) ≤ 0
    rw [Pi.single_eq_of_ne hne, map_zero]
  change (C : ℝ) * _ ≤ 0
  rw [hsup0, mul_zero]

omit [PolynormableSpace 𝕜 E] in
/-- **Product embedding for projective tensor products** (`[Jar, §15.4, Thm. 1]`): the canonical
map `toPiRight : ProjectiveTensor 𝕜 E (∀ i, F i) →L[𝕜] ∀ i, ProjectiveTensor 𝕜 E (F i)` is an
injective topological homomorphism (linear topological embedding) for polynormable spaces. -/
theorem isInjectiveTopologicalHomomorphism_toPiRight :
    (toPiRight 𝕜 E F).toLinearMap.IsInjectiveTopologicalHomomorphism := by
  classical
  have : ∀ i, IsTopologicalAddGroup (F i) := fun i ↦ PolynormableSpace.isTopologicalAddGroup 𝕜 (F i)
  refine ⟨(toPiRight 𝕜 E F).continuous, ⟨?_, injective_toPiRight⟩⟩
  rw [LinearMap.isInducing_iff_withSeminorms_comp
    (withSeminorms_pi fun i ↦ withSeminorms (𝕜 := 𝕜) (E := E) (F := F i))]
  refine withSeminorms.congr ?_ ?_
  · rintro ⟨i, ⟨p, hp⟩, ⟨q, hq⟩⟩
    refine ⟨{(⟨p, hp⟩, ⟨q.comp (LinearMap.proj (R := 𝕜) (φ := F) i),
      hq.comp (continuous_apply i)⟩)}, 1, fun u ↦ ?_⟩
    rw [Finset.sup_singleton, one_smul]
    change (p.projectiveTensor q) (TensorProduct.map (LinearMap.id (R := 𝕜) (M := E))
      (LinearMap.proj (R := 𝕜) (φ := F) i) u.toTensorProduct) ≤
      (p.projectiveTensor (q.comp (LinearMap.proj (R := 𝕜) (φ := F) i))) u.toTensorProduct
    simpa only [one_mul] using
      Seminorm.projectiveTensor_map_le (p₁ := p) (p₂ := p)
        (q₁ := q.comp (LinearMap.proj (R := 𝕜) (φ := F) i)) (q₂ := q)
        (f := LinearMap.id) (g := LinearMap.proj (R := 𝕜) (φ := F) i)
        (C₁ := 1) (C₂ := 1) (fun _ ↦ by simp) (fun _ ↦ by simp) u.toTensorProduct
  · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    obtain ⟨s, C, qi, hqi_cont, hq_le⟩ := exists_finset_seminorm_bound_pi q hq
    let S : Finset ((i : ι) ×
        ({p' : Seminorm 𝕜 E // Continuous p'} × {q' : Seminorm 𝕜 (F i) // Continuous q'})) :=
      s.image fun i ↦ ⟨i, (⟨p, hp⟩, ⟨qi i, hqi_cont i⟩)⟩
    refine ⟨S, (s.card : ℝ≥0) * C, fun u ↦ ?_⟩
    let Ps : (∀ i, F i) →L[𝕜] (∀ i, F i) :=
      ∑ i ∈ s, (ContinuousLinearMap.single (R := 𝕜) (φ := F) i).comp
        (ContinuousLinearMap.proj (R := 𝕜) (φ := F) i)
    have hq_sub : ∀ y : ∀ i, F i, q (y - Ps y) = 0 := fun y ↦ by
      refine le_antisymm ((hq_le (y - Ps y)).trans ?_) (apply_nonneg q _)
      have hsup0 : (s.sup fun i ↦ (qi i).comp (LinearMap.proj (R := 𝕜) (φ := F) i))
          (y - Ps y) = 0 := by
        refine le_antisymm ?_ (apply_nonneg _ _)
        refine Seminorm.finset_sup_apply_le le_rfl fun i hi ↦ ?_
        have hcoord : (y - Ps y) i = 0 := by
          simp only [Ps, Pi.sub_apply, FunLike.coe_sum, Finset.sum_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
            ContinuousLinearMap.single_apply]
          have hsum : (∑ c ∈ s, Pi.single (M := F) c (y c) i) = y i := by
            rw [Finset.sum_eq_single i (fun c _ hci ↦ Pi.single_eq_of_ne (Ne.symm hci) _)
              (fun h ↦ (h hi).elim), Pi.single_eq_same]
          rw [hsum, sub_self]
        change qi i ((y - Ps y) i) ≤ 0
        rw [hcoord, map_zero]
      change (C : ℝ) * _ ≤ 0
      rw [hsup0, mul_zero]
    have hdiff0 : seminorm p q (u - map (ContinuousLinearMap.id 𝕜 E) Ps u) = 0 := by
      have hmap_sub : u - map (ContinuousLinearMap.id 𝕜 E) Ps u =
          map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.id 𝕜 (∀ i, F i) - Ps) u := by
        have hlin : ContinuousLinearMap.id 𝕜 (ProjectiveTensor 𝕜 E (∀ i, F i)) -
            map (ContinuousLinearMap.id 𝕜 E) Ps =
            map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.id 𝕜 (∀ i, F i) - Ps) := by
          apply continuousLinearMap_ext; intro x y
          apply ext; simp [TensorProduct.tmul_sub]
        exact DFunLike.congr_fun hlin u
      rw [hmap_sub]
      refine le_antisymm ?_ (apply_nonneg _ _)
      have hle := Seminorm.projectiveTensor_map_le (p₁ := p) (p₂ := p) (q₁ := 0) (q₂ := q)
        (f := LinearMap.id) (g := (ContinuousLinearMap.id 𝕜 (∀ i, F i) - Ps).toLinearMap)
        (C₁ := 1) (C₂ := 1) (fun _ ↦ by simp) (fun y ↦ by
          change q (y - Ps y) ≤ 1 * 0; rw [hq_sub y, mul_zero]) u.toTensorProduct
      rw [Seminorm.projectiveTensor_zero_right, zero_apply, mul_zero] at hle
      exact hle
    have hEq : seminorm p q u = seminorm p q (map (ContinuousLinearMap.id 𝕜 E) Ps u) := by
      have h1 := map_add_le_add (seminorm p q) (u - map (ContinuousLinearMap.id 𝕜 E) Ps u)
        (map (ContinuousLinearMap.id 𝕜 E) Ps u)
      rw [sub_add_cancel, hdiff0, zero_add] at h1
      have h2 := map_sub_le_add (seminorm p q) u (u - map (ContinuousLinearMap.id 𝕜 E) Ps u)
      rw [sub_sub_cancel, hdiff0, add_zero] at h2
      exact le_antisymm h1 h2
    have hPs_sum : map (ContinuousLinearMap.id 𝕜 E) Ps u =
        ∑ i ∈ s, map (ContinuousLinearMap.id 𝕜 E)
          (ContinuousLinearMap.single (R := 𝕜) (φ := F) i) (toPiRight 𝕜 E F u i) := by
      have hlin : map (ContinuousLinearMap.id 𝕜 E) Ps =
          ∑ i ∈ s, (map (ContinuousLinearMap.id 𝕜 E)
            (ContinuousLinearMap.single (R := 𝕜) (φ := F) i)).comp
            (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.proj (R := 𝕜) (φ := F) i)) := by
        apply continuousLinearMap_ext; intro x y
        simp only [Ps, map_tmul, ContinuousLinearMap.id_apply, FunLike.coe_sum, Finset.sum_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          ContinuousLinearMap.single_apply, map_sum]
      exact (DFunLike.congr_fun hlin u).trans (by
        simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]; rfl)
    change seminorm p q u ≤ (((s.card : ℝ≥0) * C : ℝ≥0) • S.sup ((SeminormFamily.sigma fun j ↦
      (seminormFamily 𝕜 E (F j)).comp (LinearMap.proj (R := 𝕜) j)).comp
      (toPiRight 𝕜 E F).toLinearMap)) u
    rw [hEq, hPs_sum]
    calc seminorm p q (∑ i ∈ s, map (ContinuousLinearMap.id 𝕜 E)
            (ContinuousLinearMap.single (R := 𝕜) (φ := F) i) (toPiRight 𝕜 E F u i))
        ≤ ∑ i ∈ s, seminorm p q (map (ContinuousLinearMap.id 𝕜 E)
            (ContinuousLinearMap.single (R := 𝕜) (φ := F) i) (toPiRight 𝕜 E F u i)) :=
          Finset.le_sum_of_subadditive (seminorm p q) (map_zero _).le (map_add_le_add _) s _
      _ ≤ ∑ i ∈ s, (C : ℝ) * seminorm p (qi i) (toPiRight 𝕜 E F u i) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hle := Seminorm.projectiveTensor_map_le (p₁ := p) (p₂ := p) (q₁ := qi i) (q₂ := q)
            (f := LinearMap.id)
            (g := (ContinuousLinearMap.single (R := 𝕜) (φ := F) i).toLinearMap)
            (C₁ := 1) (C₂ := (C : ℝ)) (fun _ ↦ by simp) (pi_single_seminorm_le hq_le i)
            (toPiRight 𝕜 E F u i).toTensorProduct
          rw [one_mul] at hle
          exact hle
      _ ≤ ∑ _i ∈ s, (C : ℝ) * (S.sup ((SeminormFamily.sigma fun j ↦
            (seminormFamily 𝕜 E (F j)).comp (LinearMap.proj (R := 𝕜) j)).comp
            (toPiRight 𝕜 E F).toLinearMap)) u := by
          refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ C.coe_nonneg
          have hmem : (⟨i, (⟨p, hp⟩, ⟨qi i, hqi_cont i⟩)⟩ :
              (j : ι) × ({p' : Seminorm 𝕜 E // Continuous p'} ×
                {q' : Seminorm 𝕜 (F j) // Continuous q'})) ∈ S :=
            Finset.mem_image.mpr ⟨i, hi, rfl⟩
          exact Finset.le_sup (f := (SeminormFamily.sigma fun j ↦
            (seminormFamily 𝕜 E (F j)).comp (LinearMap.proj (R := 𝕜) j)).comp
            (toPiRight 𝕜 E F).toLinearMap) hmem u
      _ = (((s.card : ℝ≥0) * C : ℝ≥0) • S.sup ((SeminormFamily.sigma fun j ↦
            (seminormFamily 𝕜 E (F j)).comp (LinearMap.proj (R := 𝕜) j)).comp
            (toPiRight 𝕜 E F).toLinearMap)) u := by
          rw [Finset.sum_const, nsmul_eq_mul]
          change (s.card : ℝ) * ((C : ℝ) * _) = (((s.card : ℝ≥0) * C : ℝ≥0) : ℝ) * _
          push_cast; ring

end PiRightEmbedding

end ProjectiveTensor

namespace CompletedProjectiveTensor

section PiRight

variable {𝕜 ι E : Type*} {F : ι → Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [∀ i, AddCommGroup (F i)] [∀ i, Module 𝕜 (F i)] [∀ i, TopologicalSpace (F i)]
  [∀ i, PolynormableSpace 𝕜 (F i)]

omit [∀ i, PolynormableSpace 𝕜 (F i)] in
private lemma seminorm_map_single_eq_zero_of_notMem {p : Seminorm 𝕜 E} (hp : Continuous p)
    {q : Seminorm 𝕜 (∀ i, F i)} (hq : Continuous q) {s : Finset ι} {C : ℝ≥0}
    {qi : ∀ i, Seminorm 𝕜 (F i)}
    (hq_le : q ≤ C • s.sup (fun j ↦ (qi j).comp (LinearMap.proj (R := 𝕜) (φ := F) j)))
    [DecidableEq ι] {i : ι} (hi : i ∉ s) (u : CompletedProjectiveTensor 𝕜 E (F i)) :
    seminorm hp hq (map (ContinuousLinearMap.id 𝕜 E)
      (ContinuousLinearMap.single (R := 𝕜) (φ := F) i) u) = 0 := by
  have h0cont : Continuous ((0 : Seminorm 𝕜 (F i)) : F i → ℝ) := continuous_const
  have hle := seminorm_map_le hp hp h0cont hq
    (p₁ := p) (p₂ := p) (q₁ := (0 : Seminorm 𝕜 (F i))) (q₂ := q)
    (f := ContinuousLinearMap.id 𝕜 E) (g := ContinuousLinearMap.single (R := 𝕜) (φ := F) i)
    (C₁ := 1) (C₂ := 1) (fun _ ↦ by simp) (fun y ↦ by
      change q (Pi.single i y) ≤ 1 * 0
      rw [ProjectiveTensor.pi_single_seminorm_eq_zero_of_notMem hq_le hi y, mul_zero]) u
  have h0 : seminorm hp h0cont u = 0 := by
    have : seminorm hp h0cont = 0 := by
      ext w
      induction w using UniformSpace.Completion.induction_on with
      | hp => exact isClosed_eq (continuous_seminorm _ _) continuous_const
      | ih a => simp [Seminorm.projectiveTensor_zero_right]
    rw [this]; rfl
  rw [h0, mul_zero] at hle
  exact le_antisymm hle (apply_nonneg _ _)

private lemma summable_map_single_right [DecidableEq ι]
    (u : ∀ i, CompletedProjectiveTensor 𝕜 E (F i)) :
    Summable fun i ↦
      map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.single (R := 𝕜) (φ := F) i) (u i) := by
  have hws : WithSeminorms (fun pq :
      {p : Seminorm 𝕜 E // Continuous p} × {q : Seminorm 𝕜 (∀ i, F i) // Continuous q} ↦
      seminorm pq.1.2 pq.2.2) :=
    (ProjectiveTensor.withSeminorms (𝕜 := 𝕜) (E := E) (F := ∀ i, F i)).completion
  refine hws.summable_of_summable_seminorm fun ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ↦ ?_
  obtain ⟨s, C, qi, -, hq_le⟩ := ProjectiveTensor.exists_finset_seminorm_bound_pi q hq
  exact summable_of_ne_finset_zero (s := s) fun i hi ↦
    seminorm_map_single_eq_zero_of_notMem hp hq hq_le hi (u i)

private lemma continuous_fromPiRight [DecidableEq ι]
    (L : (∀ i, CompletedProjectiveTensor 𝕜 E (F i)) →ₗ[𝕜]
      CompletedProjectiveTensor 𝕜 E (∀ i, F i))
    (hL : ∀ u, L u = ∑' i, map (ContinuousLinearMap.id 𝕜 E)
      (ContinuousLinearMap.single (R := 𝕜) (φ := F) i) (u i)) :
    Continuous L := by
  classical
  let fam : ∀ j, SeminormFamily 𝕜 (CompletedProjectiveTensor 𝕜 E (F j))
      ({p' : Seminorm 𝕜 E // Continuous p'} × {q' : Seminorm 𝕜 (F j) // Continuous q'}) :=
    fun j pq ↦ seminorm pq.1.2 pq.2.2
  let σFam := SeminormFamily.sigma fun j ↦
    (fam j).comp (LinearMap.proj (R := 𝕜) (φ := fun k ↦ CompletedProjectiveTensor 𝕜 E (F k)) j)
  have hpi : WithSeminorms σFam :=
    withSeminorms_pi (𝕜 := 𝕜) (E := fun i ↦ CompletedProjectiveTensor 𝕜 E (F i)) fun i ↦
      (ProjectiveTensor.withSeminorms (𝕜 := 𝕜) (E := E) (F := F i)).completion
  have hcod : WithSeminorms (fun pq :
      {p : Seminorm 𝕜 E // Continuous p} × {q : Seminorm 𝕜 (∀ i, F i) // Continuous q} ↦
      seminorm pq.1.2 pq.2.2) :=
    (ProjectiveTensor.withSeminorms (𝕜 := 𝕜) (E := E) (F := ∀ i, F i)).completion
  refine WithSeminorms.continuous_of_isBounded hpi hcod L fun ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ↦ ?_
  obtain ⟨s, C, qi, hqi_cont, hq_le⟩ := ProjectiveTensor.exists_finset_seminorm_bound_pi q hq
  let S : Finset ((i : ι) ×
      ({p' : Seminorm 𝕜 E // Continuous p'} × {q' : Seminorm 𝕜 (F i) // Continuous q'})) :=
    s.image fun i ↦ ⟨i, (⟨p, hp⟩, ⟨qi i, hqi_cont i⟩)⟩
  refine ⟨S, (s.card : ℝ≥0) * C, fun u ↦ ?_⟩
  let f : ι → CompletedProjectiveTensor 𝕜 E (∀ i, F i) := fun i ↦
    map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.single (R := 𝕜) (φ := F) i) (u i)
  have hzero_off : ∀ i ∉ s, seminorm hp hq (f i) = 0 := fun i hi ↦
    seminorm_map_single_eq_zero_of_notMem hp hq hq_le hi (u i)
  have hsf : Summable fun i ↦ seminorm hp hq (f i) := summable_of_ne_finset_zero hzero_off
  change seminorm hp hq (L u) ≤ (((s.card : ℝ≥0) * C : ℝ≥0) • S.sup σFam) u
  rw [hL u]
  calc seminorm hp hq (∑' i, f i)
      ≤ ∑' i, seminorm hp hq (f i) :=
        Seminorm.map_tsum_le (continuous_seminorm hp hq) hsf
    _ = ∑ i ∈ s, seminorm hp hq (f i) := tsum_eq_sum hzero_off
    _ ≤ ∑ i ∈ s, (C : ℝ) * seminorm hp (hqi_cont i) (u i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hle := seminorm_map_le hp hp (hqi_cont i) hq
          (p₁ := p) (p₂ := p) (q₁ := qi i) (q₂ := q)
          (f := ContinuousLinearMap.id 𝕜 E)
          (g := ContinuousLinearMap.single (R := 𝕜) (φ := F) i)
          (C₁ := 1) (C₂ := (C : ℝ)) (fun _ ↦ by simp)
          (ProjectiveTensor.pi_single_seminorm_le hq_le i) (u i)
        rw [one_mul] at hle
        exact hle
    _ ≤ ∑ _i ∈ s, (C : ℝ) * (S.sup σFam) u := by
        refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ C.coe_nonneg
        have hmem : (⟨i, (⟨p, hp⟩, ⟨qi i, hqi_cont i⟩)⟩ :
            (j : ι) × ({p' : Seminorm 𝕜 E // Continuous p'} ×
              {q' : Seminorm 𝕜 (F j) // Continuous q'})) ∈ S :=
          Finset.mem_image.mpr ⟨i, hi, rfl⟩
        exact Finset.le_sup (f := σFam) hmem u
    _ = (((s.card : ℝ≥0) * C : ℝ≥0) • S.sup σFam) u := by
        rw [Finset.sum_const, nsmul_eq_mul]
        change (s.card : ℝ) * ((C : ℝ) * _) = (((s.card : ℝ≥0) * C : ℝ≥0) : ℝ) * _
        push_cast; ring

variable (𝕜 E F) in
/-- **Commutation of completed projective tensor products with arbitrary products**
(`[Jar, §15.4, Thm. 1, p. 332]`):
`CompletedProjectiveTensor 𝕜 E (∀ i, F i) ≃L[𝕜] ∀ i, CompletedProjectiveTensor 𝕜 E (F i)`. -/
noncomputable def piEquivRight :
    CompletedProjectiveTensor 𝕜 E (∀ i, F i) ≃L[𝕜] ∀ i, CompletedProjectiveTensor 𝕜 E (F i) := by
  classical
  let toCLM : CompletedProjectiveTensor 𝕜 E (∀ i, F i) →L[𝕜]
      ∀ i, CompletedProjectiveTensor 𝕜 E (F i) :=
    ContinuousLinearMap.pi fun i ↦
      map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.proj (R := 𝕜) (φ := F) i)
  let invLin : (∀ i, CompletedProjectiveTensor 𝕜 E (F i)) →ₗ[𝕜]
      CompletedProjectiveTensor 𝕜 E (∀ i, F i) :=
    { toFun := fun u ↦ ∑' i,
        map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.single (R := 𝕜) (φ := F) i) (u i)
      map_add' := fun u v ↦ by
        have hterm : (fun i ↦ map (ContinuousLinearMap.id 𝕜 E)
            (ContinuousLinearMap.single (R := 𝕜) (φ := F) i) ((u + v) i)) =
            fun i ↦ map (ContinuousLinearMap.id 𝕜 E)
              (ContinuousLinearMap.single (R := 𝕜) (φ := F) i) (u i) +
              map (ContinuousLinearMap.id 𝕜 E)
                (ContinuousLinearMap.single (R := 𝕜) (φ := F) i) (v i) := by
          ext i; simp [Pi.add_apply, map_add]
        rw [hterm]
        exact (summable_map_single_right u).tsum_add (summable_map_single_right v)
      map_smul' := fun c u ↦ by
        have hterm : (fun i ↦ map (ContinuousLinearMap.id 𝕜 E)
            (ContinuousLinearMap.single (R := 𝕜) (φ := F) i) ((c • u) i)) =
            fun i ↦ c • map (ContinuousLinearMap.id 𝕜 E)
              (ContinuousLinearMap.single (R := 𝕜) (φ := F) i) (u i) := by
          ext i; simp [Pi.smul_apply, map_smul]
        rw [hterm, RingHom.id_apply]
        exact (summable_map_single_right u).tsum_const_smul c }
  let invCLM : (∀ i, CompletedProjectiveTensor 𝕜 E (F i)) →L[𝕜]
      CompletedProjectiveTensor 𝕜 E (∀ i, F i) :=
    ⟨invLin, continuous_fromPiRight invLin fun _ ↦ rfl⟩
  have hright : ∀ u : ∀ i, CompletedProjectiveTensor 𝕜 E (F i), toCLM (invCLM u) = u := fun u ↦ by
    ext i
    change map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.proj (R := 𝕜) (φ := F) i)
      (∑' j, map (ContinuousLinearMap.id 𝕜 E)
        (ContinuousLinearMap.single (R := 𝕜) (φ := F) j) (u j)) = u i
    rw [(map (ContinuousLinearMap.id 𝕜 E)
      (ContinuousLinearMap.proj (R := 𝕜) (φ := F) i)).map_tsum (summable_map_single_right u)]
    have hterm : ∀ j, map (ContinuousLinearMap.id 𝕜 E)
        (ContinuousLinearMap.proj (R := 𝕜) (φ := F) i)
        (map (ContinuousLinearMap.id 𝕜 E)
          (ContinuousLinearMap.single (R := 𝕜) (φ := F) j) (u j)) =
        if j = i then u i else 0 := fun j ↦ by
      change ((map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.proj (R := 𝕜) (φ := F) i)).comp
        (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.single (R := 𝕜) (φ := F) j)))
        (u j) = _
      rw [← map_comp, ContinuousLinearMap.id_comp]
      by_cases hji : j = i
      · subst hji
        have hid : (ContinuousLinearMap.proj (R := 𝕜) (φ := F) j).comp
            (ContinuousLinearMap.single (R := 𝕜) (φ := F) j) = ContinuousLinearMap.id 𝕜 (F j) := by
          ext y; simp
        rw [hid, map_id, ContinuousLinearMap.id_apply]
        simp
      · have hzero : (ContinuousLinearMap.proj (R := 𝕜) (φ := F) i).comp
            (ContinuousLinearMap.single (R := 𝕜) (φ := F) j) = 0 := by
          ext y; simp [Pi.single_eq_of_ne (Ne.symm hji)]
        rw [hzero, map_zero_right, zero_apply]
        simp [hji]
    simp_rw [hterm]
    rw [tsum_ite_eq]
  have hleft : invCLM.comp toCLM = ContinuousLinearMap.id 𝕜 _ := by
    refine continuousLinearMap_ext fun x y ↦ ?_
    change ∑' i, map (ContinuousLinearMap.id 𝕜 E)
      (ContinuousLinearMap.single (R := 𝕜) (φ := F) i)
      (toCLM (tmul 𝕜 E (∀ j, F j) x y) i) = tmul 𝕜 E (∀ j, F j) x y
    have hterm : ∀ i, map (ContinuousLinearMap.id 𝕜 E)
        (ContinuousLinearMap.single (R := 𝕜) (φ := F) i)
        (toCLM (tmul 𝕜 E (∀ j, F j) x y) i) =
        tmul 𝕜 E (∀ j, F j) x (Pi.single i (y i)) := fun i ↦ by
      have h1 : toCLM (tmul 𝕜 E (∀ j, F j) x y) i = tmul 𝕜 E (F i) x (y i) := by
        change map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.proj (R := 𝕜) (φ := F) i)
          (tmul 𝕜 E (∀ j, F j) x y) = _
        rw [map_tmul]; rfl
      rw [h1, map_tmul]; rfl
    simp_rw [hterm]
    have hsum : HasSum (fun i ↦ Pi.single (M := F) i (y i)) y := by
      rw [HasSum, tendsto_pi_nhds]
      intro j
      refine tendsto_atTop_of_eventually_const (i₀ := {j}) fun s hs ↦ ?_
      rw [Finset.sum_apply, Finset.sum_eq_single j
        (fun k _ hkj ↦ Pi.single_eq_of_ne (Ne.symm hkj) _)
        (fun h ↦ (h (Finset.singleton_subset_iff.mp hs)).elim), Pi.single_eq_same]
    have hcont : Continuous (tmul 𝕜 E (∀ j, F j) x) := by
      have hcont_proj : Continuous (ProjectiveTensor.tmul 𝕜 E (∀ j, F j) x) := by
        refine WithSeminorms.continuous_of_isBounded
          (PolynormableSpace.withSeminorms 𝕜 (∀ j, F j))
          ProjectiveTensor.withSeminorms (ProjectiveTensor.tmul 𝕜 E (∀ j, F j) x)
          fun ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ↦ ?_
        refine ⟨{⟨q, hq⟩}, ⟨p x, apply_nonneg p x⟩, fun z ↦ ?_⟩
        rw [Finset.sup_singleton]
        exact Seminorm.projectiveTensor_tmul_le p q x z
      exact (Completion.continuous_coe (ProjectiveTensor 𝕜 E (∀ j, F j))).comp hcont_proj
    have hhas : HasSum (fun i ↦ tmul 𝕜 E (∀ j, F j) x (Pi.single i (y i)))
        (tmul 𝕜 E (∀ j, F j) x y) := by
      rw [HasSum]
      have hcomp := (hcont.tendsto y).comp hsum
      exact hcomp.congr fun s ↦ by
        simp only [Function.comp_def, map_sum]
    exact hhas.tsum_eq
  exact ContinuousLinearEquiv.equivOfInverse toCLM invCLM
    (fun w ↦ DFunLike.congr_fun hleft w) hright

@[simp↓, grind =]
theorem piEquivRight_tmul (x : E) (y : ∀ i, F i) (i : ι) :
    piEquivRight 𝕜 E F (tmul 𝕜 E (∀ j, F j) x y) i = tmul 𝕜 E (F i) x (y i) := by
  change map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.proj (R := 𝕜) (φ := F) i)
    (tmul 𝕜 E (∀ j, F j) x y) = _
  rw [map_tmul]; rfl

/-- Action of `(piEquivRight 𝕜 E F).symm` on a single-coordinate element `Pi.single i u`. -/
theorem piEquivRight_symm_single [DecidableEq ι] (i : ι)
    (u : CompletedProjectiveTensor 𝕜 E (F i)) :
    (piEquivRight 𝕜 E F).symm (Pi.single (M := fun j ↦ CompletedProjectiveTensor 𝕜 E (F j)) i u) =
      map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.single (R := 𝕜) (φ := F) i) u := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  ext j
  symm
  change ((map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.proj (R := 𝕜) (φ := F) j)).comp
    (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.single (R := 𝕜) (φ := F) i))) u =
    Pi.single (M := fun k ↦ CompletedProjectiveTensor 𝕜 E (F k)) i u j
  rw [← map_comp, ContinuousLinearMap.id_comp]
  by_cases hji : j = i
  · subst hji
    have hid : (ContinuousLinearMap.proj (R := 𝕜) (φ := F) j).comp
        (ContinuousLinearMap.single (R := 𝕜) (φ := F) j) = ContinuousLinearMap.id 𝕜 (F j) := by
      ext y; simp
    rw [hid, map_id, ContinuousLinearMap.id_apply, Pi.single_eq_same]
  · have hzero : (ContinuousLinearMap.proj (R := 𝕜) (φ := F) j).comp
        (ContinuousLinearMap.single (R := 𝕜) (φ := F) i) = 0 := by
      ext y; simp [Pi.single_eq_of_ne hji]
    rw [hzero, map_zero_right, zero_apply, Pi.single_eq_of_ne hji]

end PiRight

end CompletedProjectiveTensor

/-! ### Left-factor product commutation via symmetry -/

namespace ProjectiveTensor

section PiLeft

variable {𝕜 ι : Type*} {E : ι → Type*} {F : Type*} [NormedField 𝕜]
  [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

variable (𝕜 E F) in
/-- Canonical continuous linear map
`ProjectiveTensor 𝕜 (∀ i, E i) F →L[𝕜] ∀ i, ProjectiveTensor 𝕜 (E i) F`
acting on pure tensors by `x ⊗ₜ y ↦ fun i ↦ x i ⊗ₜ y`. -/
noncomputable def toPiLeft :
    ProjectiveTensor 𝕜 (∀ i, E i) F →L[𝕜] ∀ i, ProjectiveTensor 𝕜 (E i) F :=
  ContinuousLinearMap.pi fun i ↦
    map (ContinuousLinearMap.proj (R := 𝕜) (φ := E) i) (ContinuousLinearMap.id 𝕜 F)

@[simp↓, grind =]
theorem toPiLeft_tmul (x : ∀ i, E i) (y : F) (i : ι) :
    toPiLeft 𝕜 E F (tmul 𝕜 (∀ j, E j) F x y) i = tmul 𝕜 (E i) F (x i) y := by
  change map (ContinuousLinearMap.proj (R := 𝕜) (φ := E) i) (ContinuousLinearMap.id 𝕜 F)
    (tmul 𝕜 (∀ j, E j) F x y) = _
  rw [map_tmul]; rfl

private lemma toPiLeft_eq_piCongrRight_comp_toPiRight :
    toPiLeft 𝕜 E F =
      (ContinuousLinearEquiv.piCongrRight fun i ↦ commCLE 𝕜 F (E i)).toContinuousLinearMap.comp
        ((toPiRight 𝕜 F E).comp (commCLE 𝕜 (∀ i, E i) F).toContinuousLinearMap) := by
  refine continuousLinearMap_ext fun x y ↦ ?_
  refine funext fun i ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, toPiLeft_tmul,
    ContinuousLinearEquiv.piCongrRight_apply, commCLE_tmul, toPiRight_tmul]

/-- The canonical map `toPiLeft : ProjectiveTensor 𝕜 (∀ i, E i) F → ∀ i, ProjectiveTensor 𝕜 (E i) F`
is injective over any normed field `𝕜`. -/
theorem injective_toPiLeft : Function.Injective (toPiLeft 𝕜 E F) := by
  rw [toPiLeft_eq_piCongrRight_comp_toPiRight]
  exact (ContinuousLinearEquiv.piCongrRight fun i ↦ commCLE 𝕜 F (E i)).injective.comp
    (injective_toPiRight.comp (commCLE 𝕜 (∀ i, E i) F).injective)

/-- The canonical map `toPiLeft : ProjectiveTensor 𝕜 (∀ i, E i) F → ∀ i, ProjectiveTensor 𝕜 (E i) F`
has dense range. -/
theorem denseRange_toPiLeft : DenseRange (toPiLeft 𝕜 E F) := by
  rw [toPiLeft_eq_piCongrRight_comp_toPiRight]
  have h1 : DenseRange ((toPiRight 𝕜 F E).comp
      (commCLE 𝕜 (∀ i, E i) F).toContinuousLinearMap) := by
    rw [ContinuousLinearMap.coe_comp]
    exact denseRange_toPiRight.comp (commCLE 𝕜 (∀ i, E i) F).surjective.denseRange
      (toPiRight 𝕜 F E).continuous
  rw [ContinuousLinearMap.coe_comp]
  exact (ContinuousLinearEquiv.piCongrRight fun i ↦ commCLE 𝕜 F (E i)).surjective.denseRange.comp
    h1 (ContinuousLinearEquiv.piCongrRight fun i ↦ commCLE 𝕜 F (E i)).continuous

end PiLeft

section PiLeftEmbedding

variable {𝕜 ι : Type*} {E : ι → Type*} {F : Type*} [NontriviallyNormedField 𝕜]
  [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
  [∀ i, PolynormableSpace 𝕜 (E i)]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Left-factor product embedding: `toPiLeft` is an injective topological homomorphism for
polynormable spaces over a nontrivially normed field. -/
theorem isInjectiveTopologicalHomomorphism_toPiLeft :
    (toPiLeft 𝕜 E F).toLinearMap.IsInjectiveTopologicalHomomorphism := by
  rw [toPiLeft_eq_piCongrRight_comp_toPiRight]
  let e₁ := ContinuousLinearEquiv.piCongrRight fun i ↦ commCLE 𝕜 F (E i)
  let e₂ := commCLE 𝕜 (∀ i, E i) F
  have he₁ : e₁.toLinearMap.IsInjectiveTopologicalHomomorphism :=
    ⟨e₁.continuous, e₁.toHomeomorph.isEmbedding⟩
  have he₂ : e₂.toLinearMap.IsInjectiveTopologicalHomomorphism :=
    ⟨e₂.continuous, e₂.toHomeomorph.isEmbedding⟩
  exact he₁.comp (isInjectiveTopologicalHomomorphism_toPiRight.comp he₂)

end PiLeftEmbedding

end ProjectiveTensor

namespace CompletedProjectiveTensor

section PiLeft

variable {𝕜 ι : Type*} {E : ι → Type*} {F : Type*} [NontriviallyNormedField 𝕜]
  [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
  [∀ i, PolynormableSpace 𝕜 (E i)]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

variable (𝕜 E F) in
/-- Left-factor commutation of completed projective tensor products with arbitrary products:
`CompletedProjectiveTensor 𝕜 (∀ i, E i) F ≃L[𝕜] ∀ i, CompletedProjectiveTensor 𝕜 (E i) F`. -/
noncomputable def piEquivLeft :
    CompletedProjectiveTensor 𝕜 (∀ i, E i) F ≃L[𝕜] ∀ i, CompletedProjectiveTensor 𝕜 (E i) F :=
  (commCLE 𝕜 (∀ i, E i) F).trans <|
    (piEquivRight 𝕜 F E).trans
      (ContinuousLinearEquiv.piCongrRight fun i ↦ commCLE 𝕜 F (E i))

@[simp↓, grind =]
theorem piEquivLeft_tmul (x : ∀ i, E i) (y : F) (i : ι) :
    piEquivLeft 𝕜 E F (tmul 𝕜 (∀ j, E j) F x y) i = tmul 𝕜 (E i) F (x i) y := by
  change commCLE 𝕜 F (E i) (piEquivRight 𝕜 F E (commCLE 𝕜 (∀ j, E j) F
    (tmul 𝕜 (∀ j, E j) F x y)) i) = _
  rw [commCLE_tmul, piEquivRight_tmul, commCLE_tmul]

/-- Action of `(piEquivLeft 𝕜 E F).symm` on a single-coordinate element `Pi.single i u`. -/
theorem piEquivLeft_symm_single [DecidableEq ι] (i : ι)
    (u : CompletedProjectiveTensor 𝕜 (E i) F) :
    (piEquivLeft 𝕜 E F).symm (Pi.single (M := fun j ↦ CompletedProjectiveTensor 𝕜 (E j) F) i u) =
      map (ContinuousLinearMap.single (R := 𝕜) (φ := E) i) (ContinuousLinearMap.id 𝕜 F) u := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  symm
  change (ContinuousLinearEquiv.piCongrRight fun j ↦ commCLE 𝕜 F (E j))
    (piEquivRight 𝕜 F E (commCLE 𝕜 (∀ j, E j) F
      (map (ContinuousLinearMap.single (R := 𝕜) (φ := E) i) (ContinuousLinearMap.id 𝕜 F) u))) = _
  rw [commCLE_map, ← piEquivRight_symm_single, ContinuousLinearEquiv.apply_symm_apply]
  ext j
  simp only [ContinuousLinearEquiv.piCongrRight_apply]
  by_cases hji : j = i
  · subst hji
    simp only [Pi.single_eq_same]
    exact (commCLE 𝕜 (E j) F).symm_apply_apply u
  · simp [Pi.single_eq_of_ne hji]

end PiLeft

end CompletedProjectiveTensor

/-! ### Part 3: Binary product specializations -/

namespace ProjectiveTensor

section BinaryProd

variable {𝕜 E E₁ E₂ F F₁ F₂ : Type*} [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁]
  [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂]

variable (𝕜 E F₁ F₂) in
/-- Binary right-factor product isomorphism
`ProjectiveTensor 𝕜 E (F₁ × F₂) ≃L[𝕜] ProjectiveTensor 𝕜 E F₁ × ProjectiveTensor 𝕜 E F₂`. -/
noncomputable def prodEquivRight :
    ProjectiveTensor 𝕜 E (F₁ × F₂) ≃L[𝕜]
      ProjectiveTensor 𝕜 E F₁ × ProjectiveTensor 𝕜 E F₂ := by
  let toCLM : ProjectiveTensor 𝕜 E (F₁ × F₂) →L[𝕜]
      ProjectiveTensor 𝕜 E F₁ × ProjectiveTensor 𝕜 E F₂ :=
    (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.fst 𝕜 F₁ F₂)).prod
      (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.snd 𝕜 F₁ F₂))
  let invCLM : ProjectiveTensor 𝕜 E F₁ × ProjectiveTensor 𝕜 E F₂ →L[𝕜]
      ProjectiveTensor 𝕜 E (F₁ × F₂) :=
    (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inl 𝕜 F₁ F₂)).comp
        (ContinuousLinearMap.fst 𝕜 _ _) +
      (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inr 𝕜 F₁ F₂)).comp
        (ContinuousLinearMap.snd 𝕜 _ _)
  have hleft : invCLM.comp toCLM = ContinuousLinearMap.id 𝕜 _ := by
    refine continuousLinearMap_ext fun x y ↦ ?_
    change map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inl 𝕜 F₁ F₂)
        (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.fst 𝕜 F₁ F₂)
          (tmul 𝕜 E (F₁ × F₂) x y)) +
      map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inr 𝕜 F₁ F₂)
        (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.snd 𝕜 F₁ F₂)
          (tmul 𝕜 E (F₁ × F₂) x y)) = tmul 𝕜 E (F₁ × F₂) x y
    simp only [map_tmul, ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
    apply ext
    simp only [toTensorProduct_add, tmul_apply, ← TensorProduct.tmul_add, Prod.mk_add_mk,
      add_zero, zero_add]
  have hright : ∀ p : ProjectiveTensor 𝕜 E F₁ × ProjectiveTensor 𝕜 E F₂,
      toCLM (invCLM p) = p := fun ⟨u, v⟩ ↦ by
    apply Prod.ext
    · change map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.fst 𝕜 F₁ F₂)
        (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inl 𝕜 F₁ F₂) u +
          map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inr 𝕜 F₁ F₂) v) = u
      rw [map_add]
      have h1 : (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.fst 𝕜 F₁ F₂)).comp
          (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inl 𝕜 F₁ F₂)) =
          ContinuousLinearMap.id 𝕜 _ := by
        rw [← map_comp, ContinuousLinearMap.id_comp, ContinuousLinearMap.fst_comp_inl, map_id]
      have h2 : (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.fst 𝕜 F₁ F₂)).comp
          (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inr 𝕜 F₁ F₂)) = 0 := by
        rw [← map_comp, ContinuousLinearMap.id_comp, ContinuousLinearMap.fst_comp_inr,
          map_zero_right]
      change ((map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.fst 𝕜 F₁ F₂)).comp
          (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inl 𝕜 F₁ F₂))) u +
        ((map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.fst 𝕜 F₁ F₂)).comp
          (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inr 𝕜 F₁ F₂))) v = u
      rw [h1, h2, ContinuousLinearMap.id_apply, zero_apply, add_zero]
    · change map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.snd 𝕜 F₁ F₂)
        (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inl 𝕜 F₁ F₂) u +
          map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inr 𝕜 F₁ F₂) v) = v
      rw [map_add]
      have h1 : (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.snd 𝕜 F₁ F₂)).comp
          (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inl 𝕜 F₁ F₂)) = 0 := by
        rw [← map_comp, ContinuousLinearMap.id_comp, ContinuousLinearMap.snd_comp_inl,
          map_zero_right]
      have h2 : (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.snd 𝕜 F₁ F₂)).comp
          (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inr 𝕜 F₁ F₂)) =
          ContinuousLinearMap.id 𝕜 _ := by
        rw [← map_comp, ContinuousLinearMap.id_comp, ContinuousLinearMap.snd_comp_inr, map_id]
      change ((map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.snd 𝕜 F₁ F₂)).comp
          (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inl 𝕜 F₁ F₂))) u +
        ((map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.snd 𝕜 F₁ F₂)).comp
          (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inr 𝕜 F₁ F₂))) v = v
      rw [h1, h2, zero_apply, ContinuousLinearMap.id_apply, zero_add]
  exact ContinuousLinearEquiv.equivOfInverse toCLM invCLM
    (fun w ↦ DFunLike.congr_fun hleft w) hright

@[simp↓, grind =]
theorem prodEquivRight_tmul (x : E) (y : F₁ × F₂) :
    prodEquivRight 𝕜 E F₁ F₂ (tmul 𝕜 E (F₁ × F₂) x y) =
      (tmul 𝕜 E F₁ x y.1, tmul 𝕜 E F₂ x y.2) := by
  apply Prod.ext
  · change map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.fst 𝕜 F₁ F₂)
      (tmul 𝕜 E (F₁ × F₂) x y) = _
    rw [map_tmul]; rfl
  · change map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.snd 𝕜 F₁ F₂)
      (tmul 𝕜 E (F₁ × F₂) x y) = _
    rw [map_tmul]; rfl

variable (𝕜 E₁ E₂ F) in
/-- Binary left-factor product isomorphism
`ProjectiveTensor 𝕜 (E₁ × E₂) F ≃L[𝕜] ProjectiveTensor 𝕜 E₁ F × ProjectiveTensor 𝕜 E₂ F`. -/
noncomputable def prodEquivLeft :
    ProjectiveTensor 𝕜 (E₁ × E₂) F ≃L[𝕜]
      ProjectiveTensor 𝕜 E₁ F × ProjectiveTensor 𝕜 E₂ F :=
  (commCLE 𝕜 (E₁ × E₂) F).trans <|
    (prodEquivRight 𝕜 F E₁ E₂).trans
      (ContinuousLinearEquiv.prodCongr (commCLE 𝕜 F E₁) (commCLE 𝕜 F E₂))

@[simp↓, grind =]
theorem prodEquivLeft_tmul (x : E₁ × E₂) (y : F) :
    prodEquivLeft 𝕜 E₁ E₂ F (tmul 𝕜 (E₁ × E₂) F x y) =
      (tmul 𝕜 E₁ F x.1 y, tmul 𝕜 E₂ F x.2 y) := by
  change (commCLE 𝕜 F E₁ (prodEquivRight 𝕜 F E₁ E₂ (commCLE 𝕜 (E₁ × E₂) F
      (tmul 𝕜 (E₁ × E₂) F x y))).1,
    commCLE 𝕜 F E₂ (prodEquivRight 𝕜 F E₁ E₂ (commCLE 𝕜 (E₁ × E₂) F
      (tmul 𝕜 (E₁ × E₂) F x y))).2) = _
  rw [commCLE_tmul, prodEquivRight_tmul, commCLE_tmul, commCLE_tmul]

end BinaryProd

end ProjectiveTensor

namespace CompletedProjectiveTensor

section BinaryProd

variable {𝕜 E E₁ E₂ F F₁ F₂ : Type*} [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁]
  [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂]

variable (𝕜 E F₁ F₂) in
/-- Binary right-factor product isomorphism for completed projective tensor products:
`CompletedProjectiveTensor 𝕜 E (F₁ × F₂) ≃L[𝕜]
  CompletedProjectiveTensor 𝕜 E F₁ × CompletedProjectiveTensor 𝕜 E F₂`. -/
noncomputable def prodEquivRight :
    CompletedProjectiveTensor 𝕜 E (F₁ × F₂) ≃L[𝕜]
      CompletedProjectiveTensor 𝕜 E F₁ × CompletedProjectiveTensor 𝕜 E F₂ := by
  let toCLM : CompletedProjectiveTensor 𝕜 E (F₁ × F₂) →L[𝕜]
      CompletedProjectiveTensor 𝕜 E F₁ × CompletedProjectiveTensor 𝕜 E F₂ :=
    (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.fst 𝕜 F₁ F₂)).prod
      (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.snd 𝕜 F₁ F₂))
  let invCLM : CompletedProjectiveTensor 𝕜 E F₁ × CompletedProjectiveTensor 𝕜 E F₂ →L[𝕜]
      CompletedProjectiveTensor 𝕜 E (F₁ × F₂) :=
    (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inl 𝕜 F₁ F₂)).comp
        (ContinuousLinearMap.fst 𝕜 _ _) +
      (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inr 𝕜 F₁ F₂)).comp
        (ContinuousLinearMap.snd 𝕜 _ _)
  have hleft : invCLM.comp toCLM = ContinuousLinearMap.id 𝕜 _ := by
    refine continuousLinearMap_ext fun x y ↦ ?_
    change map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inl 𝕜 F₁ F₂)
        (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.fst 𝕜 F₁ F₂)
          (tmul 𝕜 E (F₁ × F₂) x y)) +
      map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inr 𝕜 F₁ F₂)
        (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.snd 𝕜 F₁ F₂)
          (tmul 𝕜 E (F₁ × F₂) x y)) = tmul 𝕜 E (F₁ × F₂) x y
    rw [map_tmul, map_tmul, map_tmul, map_tmul]
    simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
      tmul_apply, ← UniformSpace.Completion.coe_add]
    congr 1
    apply ProjectiveTensor.ext
    simp only [ProjectiveTensor.toTensorProduct_add, ProjectiveTensor.tmul_apply,
      ← TensorProduct.tmul_add, Prod.mk_add_mk, add_zero, zero_add]
  have hright : ∀ p : CompletedProjectiveTensor 𝕜 E F₁ × CompletedProjectiveTensor 𝕜 E F₂,
      toCLM (invCLM p) = p := fun ⟨u, v⟩ ↦ by
    apply Prod.ext
    · change map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.fst 𝕜 F₁ F₂)
        (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inl 𝕜 F₁ F₂) u +
          map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inr 𝕜 F₁ F₂) v) = u
      rw [map_add]
      have h1 : (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.fst 𝕜 F₁ F₂)).comp
          (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inl 𝕜 F₁ F₂)) =
          ContinuousLinearMap.id 𝕜 _ := by
        rw [← map_comp, ContinuousLinearMap.id_comp, ContinuousLinearMap.fst_comp_inl, map_id]
      have h2 : (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.fst 𝕜 F₁ F₂)).comp
          (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inr 𝕜 F₁ F₂)) = 0 := by
        rw [← map_comp, ContinuousLinearMap.id_comp, ContinuousLinearMap.fst_comp_inr,
          map_zero_right]
      change ((map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.fst 𝕜 F₁ F₂)).comp
          (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inl 𝕜 F₁ F₂))) u +
        ((map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.fst 𝕜 F₁ F₂)).comp
          (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inr 𝕜 F₁ F₂))) v = u
      rw [h1, h2, ContinuousLinearMap.id_apply, zero_apply, add_zero]
    · change map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.snd 𝕜 F₁ F₂)
        (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inl 𝕜 F₁ F₂) u +
          map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inr 𝕜 F₁ F₂) v) = v
      rw [map_add]
      have h1 : (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.snd 𝕜 F₁ F₂)).comp
          (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inl 𝕜 F₁ F₂)) = 0 := by
        rw [← map_comp, ContinuousLinearMap.id_comp, ContinuousLinearMap.snd_comp_inl,
          map_zero_right]
      have h2 : (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.snd 𝕜 F₁ F₂)).comp
          (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inr 𝕜 F₁ F₂)) =
          ContinuousLinearMap.id 𝕜 _ := by
        rw [← map_comp, ContinuousLinearMap.id_comp, ContinuousLinearMap.snd_comp_inr, map_id]
      change ((map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.snd 𝕜 F₁ F₂)).comp
          (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inl 𝕜 F₁ F₂))) u +
        ((map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.snd 𝕜 F₁ F₂)).comp
          (map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.inr 𝕜 F₁ F₂))) v = v
      rw [h1, h2, zero_apply, ContinuousLinearMap.id_apply, zero_add]
  exact ContinuousLinearEquiv.equivOfInverse toCLM invCLM
    (fun w ↦ DFunLike.congr_fun hleft w) hright

@[simp↓, grind =]
theorem prodEquivRight_tmul (x : E) (y : F₁ × F₂) :
    prodEquivRight 𝕜 E F₁ F₂ (tmul 𝕜 E (F₁ × F₂) x y) =
      (tmul 𝕜 E F₁ x y.1, tmul 𝕜 E F₂ x y.2) := by
  apply Prod.ext
  · change map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.fst 𝕜 F₁ F₂)
      (tmul 𝕜 E (F₁ × F₂) x y) = _
    rw [map_tmul]; rfl
  · change map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.snd 𝕜 F₁ F₂)
      (tmul 𝕜 E (F₁ × F₂) x y) = _
    rw [map_tmul]; rfl

variable (𝕜 E₁ E₂ F) in
/-- Binary left-factor product isomorphism for completed projective tensor products:
`CompletedProjectiveTensor 𝕜 (E₁ × E₂) F ≃L[𝕜]
  CompletedProjectiveTensor 𝕜 E₁ F × CompletedProjectiveTensor 𝕜 E₂ F`. -/
noncomputable def prodEquivLeft :
    CompletedProjectiveTensor 𝕜 (E₁ × E₂) F ≃L[𝕜]
      CompletedProjectiveTensor 𝕜 E₁ F × CompletedProjectiveTensor 𝕜 E₂ F :=
  (commCLE 𝕜 (E₁ × E₂) F).trans <|
    (prodEquivRight 𝕜 F E₁ E₂).trans
      (ContinuousLinearEquiv.prodCongr (commCLE 𝕜 F E₁) (commCLE 𝕜 F E₂))

@[simp↓, grind =]
theorem prodEquivLeft_tmul (x : E₁ × E₂) (y : F) :
    prodEquivLeft 𝕜 E₁ E₂ F (tmul 𝕜 (E₁ × E₂) F x y) =
      (tmul 𝕜 E₁ F x.1 y, tmul 𝕜 E₂ F x.2 y) := by
  change (commCLE 𝕜 F E₁ (prodEquivRight 𝕜 F E₁ E₂ (commCLE 𝕜 (E₁ × E₂) F
      (tmul 𝕜 (E₁ × E₂) F x y))).1,
    commCLE 𝕜 F E₂ (prodEquivRight 𝕜 F E₁ E₂ (commCLE 𝕜 (E₁ × E₂) F
      (tmul 𝕜 (E₁ × E₂) F x y))).2) = _
  rw [commCLE_tmul, prodEquivRight_tmul]
  exact Prod.ext (commCLE_tmul y x.1) (commCLE_tmul y x.2)

end BinaryProd

end CompletedProjectiveTensor

end LocallyConvex
