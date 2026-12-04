/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BruhatMonomial
public import PaperLib.RepresentationTheory.Padic.GelfandKazhdanWhittaker.BernsteinZelevinskyDistributions
public import PaperLib.RepresentationTheory.Padic.GelfandKazhdanWhittaker.BruhatCellStratification
public import PaperLib.RepresentationTheory.Padic.GelfandKazhdanWhittaker.EquivariantHaarDistributions
public import PaperLib.RepresentationTheory.Padic.GelfandKazhdanWhittaker.UnipotentUnimodularity
public import PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke.LinearHaarMeasure
public import PaperLib.RepresentationTheory.PadicGL.AntiDiagSymplectic
public import PaperLib.RepresentationTheory.PadicGL.Defs

import Mathlib.MeasureTheory.Group.Measure

/-!
# Gelfand–Kazhdan Involution on `GL_n(F)` and Unipotent Bi-Equivariant Distributions

This module establishes the Gelfand–Kazhdan anti-involution invariance theorem for
`(N_n × N_n, ψ_n⁻¹ ⊗ ψ_n)`-equivariant distributions on `GL_n(F)` over a non-Archimedean local
field `F`:

* The transpose anti-automorphism `gkTranspose` (`g ↦ gᵀ`), the Gelfand–Kazhdan anti-involution
  `gkInvolution` (`g ↦ w₀ gᵀ w₀`), and the normalizing unipotent character invariance under
  `gkBiUnipAut`.
* Bruhat cell stratification `bruhatCellSet`, local closedness, frontier inclusion, and continuous
  Tits–Bruhat diagonal coordinates on each Bruhat cell.
* Block-anti-diagonal structure of relevant monomials `IsRelevantMonomial w` and the main
  Gelfand–Kazhdan involution theorem `biEquivariant_gkInvolution_eq`.

## Main definitions

* `gkTranspose`, `gkInvolution`, `gkInvolutionHomeo`: matrix transpose and anti-diagonal transpose
  anti-involutions on `GL (Fin n) R`.
* `biUnipMulAction`, `biUnipChar`, `gkBiUnipAut`: `(N_n × N_n)`-action, generic unipotent
  bi-character, and normalizing involution.
* `bruhatCellSet`, `gkWeylInv`, `IsRelevantMonomial`, `ConstOnRelevantBlocks`: Bruhat cells and
  relevant monomial invariants.

## Main results

* `gkInvolution_biUnip_smul`, `biUnipChar_gkBiUnipAut`: intertwining of the Gelfand–Kazhdan
  involution with the `(N_n × N_n)`-action and preservation of the generic bi-character.
* `gkWeylInv_eq_self_of_isRelevantMonomial`: block-anti-diagonal characterization of relevant
  monomials.
* `biEquivariant_gkInvolution_eq`: every `(N_n × N_n, ψ_n⁻¹ ⊗ ψ_n)`-equivariant distribution on
  `GL_n(F)` is invariant under `gkInvolution`.

## References

* I. M. Gelfand and D. A. Kazhdan, *Representations of the group `GL(n, K)` where `K` is a local
  field*, in *Lie Groups and their Representations*, Halsted Press, New York, 1975, 95–118.
* I. N. Bernstein and A. V. Zelevinsky, *Representations of the group `GL(n, F)`, where `F` is a
  local non-Archimedean field*, Russian Math. Surveys **31** (1976), no. 3, 1–68, §§1, 6.
-/

public section

open Function Matrix Filter MeasureTheory
open scoped Pointwise Topology

namespace PaperLib.RepresentationTheory.Padic.GelfandKazhdanWhittaker

universe u

/-! ### 1. Gelfand–Kazhdan Involution and Unipotent Bi-Equivariance -/

section InvolutionAndBiUnip

variable {R : Type*} [CommRing R]

/-- Transpose anti-automorphism `g ↦ gᵀ` on `GL (Fin n) R`. -/
@[expose] def gkTranspose {n : ℕ} (g : GL (Fin n) R) : GL (Fin n) R where
  val := g.valᵀ; inv := g.invᵀ
  val_inv := by rw [← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, g.val_inv, Matrix.transpose_one]

@[simp] lemma coe_gkTranspose {n : ℕ} (g : GL (Fin n) R) :
    (gkTranspose g : Matrix (Fin n) (Fin n) R) = g.valᵀ := rfl

@[simp] lemma gkTranspose_inv {n : ℕ} (g : GL (Fin n) R) :
    gkTranspose (g⁻¹) = (gkTranspose g)⁻¹ := rfl

@[simp] theorem gkTranspose_one (n : ℕ) : gkTranspose (1 : GL (Fin n) R) = 1 :=
  Units.ext Matrix.transpose_one

@[simp] theorem gkTranspose_mul {n : ℕ} (g₁ g₂ : GL (Fin n) R) :
    gkTranspose (g₁ * g₂) = gkTranspose g₂ * gkTranspose g₁ :=
  Units.ext (Matrix.transpose_mul g₁.val g₂.val)

@[simp] theorem gkTranspose_involutive {n : ℕ} (g : GL (Fin n) R) :
    gkTranspose (gkTranspose g) = g :=
  Units.ext (Matrix.transpose_transpose g.val)

/-- The Gelfand–Kazhdan anti-involution `g ↦ w₀ * gᵀ * w₀` on `GL (Fin n) R`. -/
@[expose] def gkInvolution {n : ℕ} (g : GL (Fin n) R) : GL (Fin n) R :=
  PadicGL.antiDiagUnit R n * gkTranspose g * PadicGL.antiDiagUnit R n

lemma gkInvolution_def {n : ℕ} (g : GL (Fin n) R) :
    gkInvolution g = PadicGL.antiDiagUnit R n * gkTranspose g * PadicGL.antiDiagUnit R n := rfl

@[simp] lemma gkInvolution_apply {n : ℕ} (g : GL (Fin n) R) (i j : Fin n) :
    (gkInvolution g).val i j = g.val j.rev i.rev := by
  change (PadicGL.antiDiagMat R n * g.valᵀ * PadicGL.antiDiagMat R n) i j = _
  rw [PadicGL.mul_antiDiagMat_apply, PadicGL.antiDiagMat_mul_apply, Matrix.transpose_apply]

@[simp] theorem gkInvolution_one (n : ℕ) : gkInvolution (1 : GL (Fin n) R) = 1 :=
  (gkInvolution_def 1).trans <| by
    rw [gkTranspose_one, mul_one]; exact Units.ext (PadicGL.antiDiagMat_mul_self R n)

@[simp] theorem gkInvolution_mul {n : ℕ} (g₁ g₂ : GL (Fin n) R) :
    gkInvolution (g₁ * g₂) = gkInvolution g₂ * gkInvolution g₁ := by
  apply Units.ext
  change PadicGL.antiDiagMat R n * (g₁.val * g₂.val)ᵀ * PadicGL.antiDiagMat R n =
    (PadicGL.antiDiagMat R n * g₂.valᵀ * PadicGL.antiDiagMat R n) *
      (PadicGL.antiDiagMat R n * g₁.valᵀ * PadicGL.antiDiagMat R n)
  rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]; congr 2
  rw [← Matrix.mul_assoc (PadicGL.antiDiagMat R n), PadicGL.antiDiagMat_mul_self, Matrix.one_mul]

@[simp] theorem gkInvolution_involutive {n : ℕ} (g : GL (Fin n) R) :
    gkInvolution (gkInvolution g) = g := by apply Units.ext; ext i j; simp

@[simp] theorem gkInvolution_inv {n : ℕ} (g : GL (Fin n) R) :
    gkInvolution (g⁻¹) = PadicGL.antiDiagInvTranspose g := by
  apply Units.ext; change PadicGL.antiDiagMat R n * g.invᵀ * PadicGL.antiDiagMat R n = _
  rw [PadicGL.coe_antiDiagInvTranspose]

theorem gkInvolution_inv_eq_inv {n : ℕ} (g : GL (Fin n) R) :
    gkInvolution (g⁻¹) = (gkInvolution g)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← gkInvolution_mul, inv_mul_cancel, gkInvolution_one])

/-- The Gelfand–Kazhdan involution preserves `AutomorphicForm.maxUnipotentSubgroup R n`. -/
theorem gkInvolution_mem_maxUnipotent_iff {n : ℕ} {u : GL (Fin n) R} :
    gkInvolution u ∈ AutomorphicForm.maxUnipotentSubgroup R n ↔
      u ∈ AutomorphicForm.maxUnipotentSubgroup R n := by
  have hhalf : ∀ g : GL (Fin n) R, g ∈ AutomorphicForm.maxUnipotentSubgroup R n →
      gkInvolution g ∈ AutomorphicForm.maxUnipotentSubgroup R n := fun g hg ↦ by
    rw [← upperUnitriangularGroup_eq_maxUnipotentSubgroup,
      TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def] at hg ⊢
    exact ⟨fun i j hij ↦ by rw [gkInvolution_apply]; exact hg.1 (Fin.rev_lt_rev.mpr hij),
      fun i ↦ by rw [gkInvolution_apply]; exact hg.2 i.rev⟩
  exact ⟨fun h ↦ by have h' := hhalf _ h; rwa [gkInvolution_involutive] at h', hhalf u⟩

/-- The superdiagonal sum is invariant under `gkInvolution`. -/
theorem superdiagSum_gkInvolution {n : ℕ} (u : GL (Fin n) R) :
    AutomorphicForm.superdiagSum (gkInvolution u).val = AutomorphicForm.superdiagSum u.val := by
  rw [AutomorphicForm.superdiagSum_def, AutomorphicForm.superdiagSum_def]
  have hL : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 = i.1 + 1),
        (gkInvolution u).val i j) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 = i.1 + 1),
        u.val j.rev i.rev :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ gkInvolution_apply u i j
  rw [hL]
  let f : Fin n → Fin n → R := fun i j ↦ u.val i j
  change (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 = i.1 + 1),
      f j.rev i.rev) =
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 = i.1 + 1), f i j
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2.rev, p.1.rev⟩)
    (fun p hp ↦ by
      have hp2 : p.2.1 < n := p.2.isLt
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and,
        Fin.val_rev] at hp ⊢; omega)
    (fun _ _ _ _ heq ↦ Sigma.ext (Fin.rev_injective (congrArg Sigma.snd heq))
      (heq_of_eq (Fin.rev_injective (congrArg Sigma.fst heq))))
    (fun q hq ↦ by
      have hq2 : q.2.1 < n := q.2.isLt
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq
      exact ⟨⟨q.2.rev, q.1.rev⟩, by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and,
          Fin.val_rev]; omega,
        Sigma.ext (Fin.rev_rev q.1) (heq_of_eq (Fin.rev_rev q.2))⟩)
    (fun _ _ ↦ rfl)

end InvolutionAndBiUnip

section InvolutionExplicit

variable (R : Type*) [CommRing R]

/-- `gkTranspose` as a continuous involution on `GL (Fin n) R`. -/
@[expose] def gkTransposeHomeo [TopologicalSpace R]
    (n : ℕ) : GL (Fin n) R ≃ₜ GL (Fin n) R where
  toFun := gkTranspose; invFun := gkTranspose
  left_inv := gkTranspose_involutive; right_inv := gkTranspose_involutive
  continuous_toFun := Units.continuous_iff.mpr
    ⟨Units.continuous_val.matrix_transpose, Units.continuous_coe_inv.matrix_transpose⟩
  continuous_invFun := Units.continuous_iff.mpr
    ⟨Units.continuous_val.matrix_transpose, Units.continuous_coe_inv.matrix_transpose⟩

/-- `gkInvolution` as a continuous involution on `GL (Fin n) R`. -/
@[expose] def gkInvolutionHomeo [TopologicalSpace R]
    [IsTopologicalRing R] (n : ℕ) : GL (Fin n) R ≃ₜ GL (Fin n) R where
  toFun := gkInvolution; invFun := gkInvolution
  left_inv := gkInvolution_involutive; right_inv := gkInvolution_involutive
  continuous_toFun := (continuous_const.mul (gkTransposeHomeo R n).continuous).mul continuous_const
  continuous_invFun := (continuous_const.mul (gkTransposeHomeo R n).continuous).mul continuous_const

/-- Generic unipotent character into `ℂˣ` associated to `ψ : AddChar R ℂ`. -/
@[expose] def genericUnipotentCharUnit (n : ℕ) (ψ : AddChar R ℂ) :
    AutomorphicForm.maxUnipotentSubgroup R n →* ℂˣ where
  toFun u :=
    ⟨ψ (AutomorphicForm.superdiagSum u.1.val), ψ (-AutomorphicForm.superdiagSum u.1.val),
      by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one],
      by rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]⟩
  map_one' := Units.ext <| by
    change ψ (AutomorphicForm.superdiagSum (1 : Matrix (Fin n) (Fin n) R)) = 1
    rw [AutomorphicForm.superdiagSum_one, AddChar.map_zero_eq_one]
  map_mul' u v := Units.ext <| by
    change ψ (AutomorphicForm.superdiagSum (u * v).1.val) =
      ψ (AutomorphicForm.superdiagSum u.1.val) * ψ (AutomorphicForm.superdiagSum v.1.val)
    rw [AutomorphicForm.superdiagSum_mul, AddChar.map_add_eq_mul]

@[simp] lemma coe_genericUnipotentCharUnit (n : ℕ) (ψ : AddChar R ℂ)
    (u : AutomorphicForm.maxUnipotentSubgroup R n) :
    (genericUnipotentCharUnit R n ψ u : ℂ) = PadicGL.genericUnipotentChar R n ψ u := rfl

/-- Left-right action `(u₁, u₂) • g := u₁ * g * u₂⁻¹` of `N_n × N_n` on `GL (Fin n) R`. -/
@[instance_reducible, expose] def biUnipMulAction (n : ℕ) :
    MulAction (AutomorphicForm.maxUnipotentSubgroup R n ×
      AutomorphicForm.maxUnipotentSubgroup R n) (GL (Fin n) R) where
  smul h g := (h.1 : GL (Fin n) R) * g * (h.2 : GL (Fin n) R)⁻¹
  one_smul g := by
    change ((1 : AutomorphicForm.maxUnipotentSubgroup R n) : GL (Fin n) R) * g *
      ((1 : AutomorphicForm.maxUnipotentSubgroup R n) : GL (Fin n) R)⁻¹ = g; simp
  mul_smul h₁ h₂ g := by
    change ((h₁.1 * h₂.1 : AutomorphicForm.maxUnipotentSubgroup R n) : GL (Fin n) R) * g *
        ((h₁.2 * h₂.2 : AutomorphicForm.maxUnipotentSubgroup R n) : GL (Fin n) R)⁻¹ =
      (h₁.1 : GL (Fin n) R) * ((h₂.1 : GL (Fin n) R) * g * (h₂.2 : GL (Fin n) R)⁻¹) *
        (h₁.2 : GL (Fin n) R)⁻¹
    simp only [Subgroup.coe_mul, _root_.mul_inv_rev, mul_assoc]

lemma biUnipContinuousConstSMul [TopologicalSpace R]
    [IsTopologicalRing R] (n : ℕ) :
    @ContinuousConstSMul
      (AutomorphicForm.maxUnipotentSubgroup R n × AutomorphicForm.maxUnipotentSubgroup R n)
      (GL (Fin n) R) _ (biUnipMulAction R n).toSMul :=
  @ContinuousConstSMul.mk _ _ _ (biUnipMulAction R n).toSMul fun h ↦
    (continuous_const (y := (h.1 : GL (Fin n) R)).mul continuous_id).mul
      (continuous_const (y := (h.2 : GL (Fin n) R)⁻¹))

/-- The `#`-automorphism `u ↦ u^\#` restricted to `AutomorphicForm.maxUnipotentSubgroup R n`. -/
@[expose] def gkDualUnip (n : ℕ) :
    AutomorphicForm.maxUnipotentSubgroup R n ≃* AutomorphicForm.maxUnipotentSubgroup R n where
  toFun u :=
    ⟨PadicGL.antiDiagInvTranspose u.1, PadicGL.antiDiagInvTranspose_mem_maxUnipotentSubgroup u.2⟩
  invFun u :=
    ⟨PadicGL.antiDiagInvTranspose u.1, PadicGL.antiDiagInvTranspose_mem_maxUnipotentSubgroup u.2⟩
  left_inv u := Subtype.ext (PadicGL.antiDiagInvTranspose_involutive u.1)
  right_inv u := Subtype.ext (PadicGL.antiDiagInvTranspose_involutive u.1)
  map_mul' u₁ u₂ := Subtype.ext (map_mul PadicGL.antiDiagInvTranspose u₁.1 u₂.1)

@[simp] lemma coe_gkDualUnip (n : ℕ)
    (u : AutomorphicForm.maxUnipotentSubgroup R n) :
    (gkDualUnip R n u : GL (Fin n) R) = PadicGL.antiDiagInvTranspose u.1 := rfl

/-- Normalizing automorphism `α(u₁, u₂) = (u₂^\#, u₁^\#)` of `N_n × N_n` for `gkInvolution`. -/
@[expose] def gkBiUnipAut (n : ℕ) :
    (AutomorphicForm.maxUnipotentSubgroup R n × AutomorphicForm.maxUnipotentSubgroup R n) ≃*
      (AutomorphicForm.maxUnipotentSubgroup R n × AutomorphicForm.maxUnipotentSubgroup R n) where
  toFun h := (gkDualUnip R n h.2, gkDualUnip R n h.1)
  invFun h := (gkDualUnip R n h.2, gkDualUnip R n h.1)
  left_inv h := Prod.ext ((gkDualUnip R n).left_inv h.1) ((gkDualUnip R n).left_inv h.2)
  right_inv h := Prod.ext ((gkDualUnip R n).right_inv h.1) ((gkDualUnip R n).right_inv h.2)
  map_mul' h₁ h₂ := Prod.ext (map_mul (gkDualUnip R n) h₁.2 h₂.2)
    (map_mul (gkDualUnip R n) h₁.1 h₂.1)

@[simp] lemma gkBiUnipAut_apply (n : ℕ)
    (u₁ u₂ : AutomorphicForm.maxUnipotentSubgroup R n) :
    gkBiUnipAut R n (u₁, u₂) = (gkDualUnip R n u₂, gkDualUnip R n u₁) := rfl

end InvolutionExplicit

section InvolutionBiUnip

variable {R : Type*} [CommRing R]

/-- Generic unipotent bi-character `χ(u₁, u₂) = ψ_n(u₁) * ψ_n(u₂)⁻¹` on `N_n × N_n`. -/
@[expose] def biUnipChar (n : ℕ) (ψ : AddChar R ℂ) :
    (AutomorphicForm.maxUnipotentSubgroup R n ×
      AutomorphicForm.maxUnipotentSubgroup R n) →* ℂˣ where
  toFun h := genericUnipotentCharUnit R n ψ h.1 * (genericUnipotentCharUnit R n ψ h.2)⁻¹
  map_one' := by simp
  map_mul' h₁ h₂ := Units.ext <| by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Units.val_mul, Units.val_inv_eq_inv_val]; ring

@[simp] lemma biUnipChar_apply (n : ℕ) (ψ : AddChar R ℂ)
    (u₁ u₂ : AutomorphicForm.maxUnipotentSubgroup R n) :
    biUnipChar n ψ (u₁, u₂) =
      genericUnipotentCharUnit R n ψ u₁ * (genericUnipotentCharUnit R n ψ u₂)⁻¹ := rfl

/-- Intertwining identity `gkInvolution ((u₁, u₂) • g) = gkBiUnipAut (u₁, u₂) • gkInvolution g`.
-/
theorem gkInvolution_biUnip_smul (n : ℕ)
    (h : AutomorphicForm.maxUnipotentSubgroup R n × AutomorphicForm.maxUnipotentSubgroup R n)
    (g : GL (Fin n) R) :
    gkInvolution ((biUnipMulAction R n).smul h g) =
      (biUnipMulAction R n).smul (gkBiUnipAut R n h) (gkInvolution g) := by
  change gkInvolution ((h.1 : GL (Fin n) R) * g * (h.2 : GL (Fin n) R)⁻¹) =
    PadicGL.antiDiagInvTranspose h.2.1 * gkInvolution g * (PadicGL.antiDiagInvTranspose h.1.1)⁻¹
  rw [gkInvolution_mul, gkInvolution_mul, gkInvolution_inv,
    show (PadicGL.antiDiagInvTranspose h.1.1)⁻¹ = gkInvolution h.1.1 from by
      rw [← gkInvolution_inv, gkInvolution_inv_eq_inv, inv_inv], mul_assoc]

/-- The generic bi-character `biUnipChar n ψ` is invariant under `gkBiUnipAut`. -/
theorem biUnipChar_gkBiUnipAut (n : ℕ) (ψ : AddChar R ℂ)
    (h : AutomorphicForm.maxUnipotentSubgroup R n × AutomorphicForm.maxUnipotentSubgroup R n) :
    biUnipChar n ψ (gkBiUnipAut R n h) = biUnipChar n ψ h := by
  rcases h with ⟨u₁, u₂⟩
  apply Units.ext
  have h1 : (genericUnipotentCharUnit R n ψ (gkDualUnip R n u₂) : ℂ) =
      (genericUnipotentCharUnit R n ψ u₂ : ℂ)⁻¹ :=
    PadicGL.genericUnipotentChar_antiDiagInvTranspose ψ u₂.2
  have h2 : (genericUnipotentCharUnit R n ψ (gkDualUnip R n u₁) : ℂ) =
      (genericUnipotentCharUnit R n ψ u₁ : ℂ)⁻¹ :=
    PadicGL.genericUnipotentChar_antiDiagInvTranspose ψ u₁.2
  simp only [gkBiUnipAut_apply, biUnipChar_apply, Units.val_mul, Units.val_inv_eq_inv_val,
    h1, h2, inv_inv, mul_comm]

end InvolutionBiUnip

/-! ### 2. Bruhat Stratification and Gelfand–Kazhdan Involution Theorem -/

section BruhatStratificationAndGK

private lemma gkInvolution_diagGL {R : Type*} [CommRing R] {n : ℕ} (d : Fin n → Rˣ) :
    gkInvolution (TauCeti.diagGL d) = TauCeti.diagGL (fun i ↦ d i.rev) := by
  apply Units.ext; ext i j; rw [gkInvolution_apply, TauCeti.diagGL_apply, TauCeti.diagGL_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : j.rev ≠ i.rev := fun h ↦ hij (Fin.rev_injective h).symm; simp [hij, hne]

private lemma gkInvolution_titsWeyl_diagGL {F : Type*} [Field F] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (d : Fin n → Fˣ) :
    ∃ d' : Fin n → Fˣ,
      gkInvolution (Algebra.KTheory.titsWeyl F n w * TauCeti.diagGL d) =
        Algebra.KTheory.titsWeyl F n (gkWeylInv w) * TauCeti.diagGL d' ∧
      ∀ j : Fin n, d' j =
        Algebra.KTheory.titsSign F n w ((gkWeylInv w j).rev) *
          d ((gkWeylInv w j).rev) * (Algebra.KTheory.titsSign F n (gkWeylInv w) j)⁻¹ := by
  let d' : Fin n → Fˣ := fun j ↦
    Algebra.KTheory.titsSign F n w ((gkWeylInv w j).rev) *
      d ((gkWeylInv w j).rev) * (Algebra.KTheory.titsSign F n (gkWeylInv w) j)⁻¹
  refine ⟨d', Units.ext (Matrix.ext fun i j ↦ ?_), fun _ ↦ rfl⟩
  rw [gkInvolution_apply, Algebra.KTheory.titsWeyl_def, Algebra.KTheory.titsWeyl_def, mul_assoc,
    mul_assoc, ← TauCeti.diagGL.map_mul, ← TauCeti.diagGL.map_mul]
  change (TauCeti.permutationGL w * TauCeti.diagGL (Algebra.KTheory.titsSign F n w * d)).val
      j.rev i.rev =
    (TauCeti.permutationGL (gkWeylInv w) *
      TauCeti.diagGL (Algebra.KTheory.titsSign F n (gkWeylInv w) * d')).val i j
  rw [Units.val_mul, Units.val_mul, TauCeti.permutationGL_coe, TauCeti.permutationGL_coe,
    TauCeti.diagGL_coe, TauCeti.diagGL_coe, Matrix.mul_diagonal, Matrix.mul_diagonal]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
    Option.some.injEq]
  have heq : (w i.rev = j.rev) ↔ (gkWeylInv w j = i) := by
    rw [gkWeylInv_apply, Fin.rev_eq_iff, Equiv.symm_apply_eq, eq_comm]
  by_cases hij : gkWeylInv w j = i
  · have hwi : w i.rev = j.rev := heq.mpr hij
    have hirev : (gkWeylInv w j).rev = i.rev := congrArg Fin.rev hij
    have h1 : w⁻¹ j.rev = i.rev := w.symm_apply_eq.mpr hwi.symm
    have h2 : (gkWeylInv w)⁻¹ i = j := (gkWeylInv w).symm_apply_eq.mpr hij.symm
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
      one_mul, one_mul]
    simp only [Pi.mul_apply, Units.val_mul, d', hirev]; field_simp; simp
  · have h1 : w⁻¹ j.rev ≠ i.rev := fun h ↦ hij (heq.mp (w.symm_apply_eq.mp h).symm)
    have h2 : (gkWeylInv w)⁻¹ i ≠ j := fun h ↦ hij ((gkWeylInv w).symm_apply_eq.mp h).symm
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
      zero_mul, zero_mul]

private lemma gkInvolution_bruhatCellSet {F : Type*} [Field F] [Nontrivial Fˣ] {n : ℕ}
    (w : Equiv.Perm (Fin n)) :
    gkInvolution '' bruhatCellSet F n w = bruhatCellSet F n (gkWeylInv w) := by
  have hsub : ∀ v : Equiv.Perm (Fin n),
      gkInvolution '' bruhatCellSet F n v ⊆ bruhatCellSet F n (gkWeylInv v) := by
    rintro v _ ⟨g, hg, rfl⟩
    rw [mem_bruhatCellSet_iff] at hg ⊢
    obtain ⟨w', d, j, u, hfac⟩ := Algebra.KTheory.exists_titsBruhat g
    obtain ⟨hw, -, -, -⟩ := Algebra.KTheory.bruhatCoords_eq_of_eq hfac
    have hv : w' = v := hw.symm.trans hg; subst hv
    obtain ⟨d', hd', -⟩ := gkInvolution_titsWeyl_diagGL w' d
    have hdec : gkInvolution g = (gkInvolution (u : GL (Fin n) F)) *
        (Algebra.KTheory.titsWeyl F n (gkWeylInv w') * TauCeti.diagGL d') *
        (gkInvolution (j : GL (Fin n) F)) := by
      conv_lhs => rw [hfac]
      rw [gkInvolution_mul, gkInvolution_mul, gkInvolution_mul,
        ← mul_assoc (gkInvolution (TauCeti.diagGL d)), ← gkInvolution_mul, hd']; group
    have huN : gkInvolution (u : GL (Fin n) F) ∈ AutomorphicForm.maxUnipotentSubgroup F n :=
      gkInvolution_mem_maxUnipotent_iff.mpr
        ((upperUnitriangularGroup_eq_maxUnipotentSubgroup F n) ▸ u.2)
    have hjN : gkInvolution (j : GL (Fin n) F) ∈ AutomorphicForm.maxUnipotentSubgroup F n :=
      gkInvolution_mem_maxUnipotent_iff.mpr
        ((upperUnitriangularGroup_eq_maxUnipotentSubgroup F n) ▸
          (TauCeti.unitriangularInversionGroup_le_upperUnitriangularGroup _ j.2))
    let b₁ : TauCeti.upperTriangularGroup (Fin n) F :=
      ⟨gkInvolution (u : GL (Fin n) F), TauCeti.UpperTriangularGroup.mem_iff.mpr
        (TauCeti.UpperUnitriangularGroup.mem_iff.mp (SetLike.ext_iff.mp
          (upperUnitriangularGroup_eq_maxUnipotentSubgroup F n) _ |>.mpr huN)).isUpperTriangular⟩
    let b₂ : TauCeti.upperTriangularGroup (Fin n) F :=
      ⟨gkInvolution (j : GL (Fin n) F), TauCeti.UpperTriangularGroup.mem_iff.mpr
        (TauCeti.UpperUnitriangularGroup.mem_iff.mp (SetLike.ext_iff.mp
          (upperUnitriangularGroup_eq_maxUnipotentSubgroup F n) _ |>.mpr hjN)).isUpperTriangular⟩
    let bD : TauCeti.upperTriangularGroup (Fin n) F :=
      ⟨TauCeti.diagGL d', TauCeti.UpperTriangularGroup.mem_iff.mpr fun i j hij ↦ by
        rw [TauCeti.diagGL_apply, ite_eq_right_iff]; exact fun h ↦ absurd h hij.ne'⟩
    rw [hdec]
    rw [(bruhatCoords_mul_rightBorel _ b₂).1, (bruhatCoords_mul_leftBorel b₁ _).1,
      (bruhatCoords_mul_rightBorel (Algebra.KTheory.titsWeyl F n (gkWeylInv w')) bD).1]
    have h1 : Algebra.KTheory.titsWeyl F n (gkWeylInv w') =
        ((1 : TauCeti.unitriangularInversionGroup F (gkWeylInv w')) : GL (Fin n) F) *
          Algebra.KTheory.titsWeyl F n (gkWeylInv w') * TauCeti.diagGL (1 : Fin n → Fˣ) *
          ((1 : TauCeti.upperUnitriangularGroup (Fin n) F) : GL (Fin n) F) := by simp
    exact (Algebra.KTheory.bruhatCoords_eq_of_eq h1).1
  refine Set.Subset.antisymm (hsub w) fun g hg ↦ ?_
  refine ⟨gkInvolution g, ?_, gkInvolution_involutive g⟩
  have h1 := hsub (gkWeylInv w) ⟨g, hg, rfl⟩
  rwa [gkWeylInv_involutive] at h1

private lemma gkInvolution_fixed_of_relevant {F : Type*} [Field F] {n : ℕ}
    {w : Equiv.Perm (Fin n)} (hw : IsRelevantMonomial w)
    {d : Fin n → Fˣ} (hd : ConstOnRelevantBlocks w d) :
    gkInvolution (Algebra.KTheory.titsWeyl F n w * TauCeti.diagGL d) =
      Algebra.KTheory.titsWeyl F n w * TauCeti.diagGL d := by
  obtain ⟨hw_gk, hrun⟩ := gkWeylInv_eq_self_of_isRelevantMonomial hw
  obtain ⟨d', hd'_eq, hd'_val⟩ := gkInvolution_titsWeyl_diagGL w d
  rw [hd'_eq, hw_gk]
  have hd'_eq_d : d' = d := by
    ext j; rw [hd'_val j, hw_gk]; obtain ⟨a, b, hja, hjb, hra, hrb, hb, hinc⟩ := hrun j
    have hts : Algebra.KTheory.titsSign F n w ((w j).rev) = Algebra.KTheory.titsSign F n w j :=
      const_on_run (Algebra.KTheory.titsSign F n w)
        (fun k k' hkk' hlt ↦ Algebra.KTheory.titsSign_eq_of_apply_adj F hkk'
          (hw.1 k k' hkk' hlt).symm rfl rfl) hb hinc ⟨hra, hrb⟩ ⟨hja, hjb⟩
    have hds : d ((w j).rev) = d j := const_on_run d hd hb hinc ⟨hra, hrb⟩ ⟨hja, hjb⟩
    rw [hts, hds, mul_assoc, mul_comm (d j), ← mul_assoc, mul_inv_cancel, one_mul]
  rw [hd'_eq_d]

private lemma superdiagSum_upperTransvectionUnit {F : Type*} [Field F] {n : ℕ}
    {i j : Fin n} (hij : i < j) (c : F) :
    AutomorphicForm.superdiagSum
      ((GeneralLinearSatakeHecke.upperTransvectionUnit hij c : GL (Fin n) F).val) =
      if j.1 = i.1 + 1 then c else 0 := by
  rw [AutomorphicForm.superdiagSum_def, GeneralLinearSatakeHecke.upperTransvectionUnit_def,
    TauCeti.coe_transvectionUnit_eq_one_add_single]
  have hval : ∀ a b : Fin n, b.1 = a.1 + 1 →
      ((1 : Matrix (Fin n) (Fin n) F) + Matrix.single i j c) a b =
        if a = i ∧ b = j then c else 0 := fun a b _ ↦ by
    have hne : a ≠ b := Fin.ne_of_val_ne (by omega)
    rw [Matrix.add_apply, Matrix.one_apply_ne hne, zero_add, Matrix.single_apply]; simp [eq_comm]
  have hL : (∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ b.1 = a.1 + 1),
        ((1 : Matrix (Fin n) (Fin n) F) + Matrix.single i j c) a b) =
      ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ b.1 = a.1 + 1),
        if a = i ∧ b = j then c else 0 :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b hb ↦
      hval a b (Finset.mem_filter.mp hb).2
  rw [hL]; split_ifs with hstep
  · rw [Finset.sum_eq_single i (fun a _ hai ↦ Finset.sum_eq_zero fun b _ ↦ by simp [hai])
      (fun h ↦ absurd (Finset.mem_univ i) h),
      Finset.sum_eq_single j (fun b _ hbj ↦ by simp [hbj])
      (fun h ↦ False.elim (h (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hstep⟩)))]; simp
  · exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b hb ↦ by
      have hab := (Finset.mem_filter.mp hb).2
      split_ifs with heq
      · exact absurd (heq.1 ▸ heq.2 ▸ hab) hstep
      · rfl

private lemma continuous_biUnipChar {F : Type u} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] (n : ℕ) (ψ : AddChar F ℂ) (hψ : Continuous ψ) :
    Continuous (fun h : AutomorphicForm.maxUnipotentSubgroup F n ×
        AutomorphicForm.maxUnipotentSubgroup F n ↦ (biUnipChar n ψ h : ℂ)) := by
  have hcont_sum : ∀ (s : Finset (Fin n)) (g : Fin n → AutomorphicForm.maxUnipotentSubgroup F n →
    F),
      (∀ i ∈ s, Continuous (g i)) →
      Continuous (fun u : AutomorphicForm.maxUnipotentSubgroup F n ↦ ∑ i ∈ s, g i u) := by
    intro s g hg; induction s using Finset.induction with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
  have hcont_super : Continuous (fun u : AutomorphicForm.maxUnipotentSubgroup F n ↦
      AutomorphicForm.superdiagSum u.1.val) := by
    simp_rw [AutomorphicForm.superdiagSum_def]
    exact hcont_sum Finset.univ _ fun i _ ↦ hcont_sum _ _ fun j _ ↦
      (Units.continuous_val.matrix_elem i j).comp continuous_subtype_val
  have hcont_sd : Continuous (fun u : AutomorphicForm.maxUnipotentSubgroup F n ↦
      ψ (AutomorphicForm.superdiagSum u.1.val)) := hψ.comp hcont_super
  have hcont_inv : Continuous (fun u : AutomorphicForm.maxUnipotentSubgroup F n ↦
      ((genericUnipotentCharUnit F n ψ u : ℂˣ) : ℂ)⁻¹) := by
    have heq : (fun u : AutomorphicForm.maxUnipotentSubgroup F n ↦
        ((genericUnipotentCharUnit F n ψ u : ℂˣ) : ℂ)⁻¹) =
        fun u ↦ ψ (-AutomorphicForm.superdiagSum u.1.val) := by
      ext u; rw [← Units.val_inv_eq_inv_val]; rfl
    rw [heq]; exact hψ.comp hcont_super.neg
  have htot : (fun h : AutomorphicForm.maxUnipotentSubgroup F n ×
      AutomorphicForm.maxUnipotentSubgroup F n ↦ (biUnipChar n ψ h : ℂ)) =
      fun h ↦ ψ (AutomorphicForm.superdiagSum h.1.1.val) *
        ((genericUnipotentCharUnit F n ψ h.2 : ℂˣ) : ℂ)⁻¹ := by
    ext ⟨u₁, u₂⟩; rw [biUnipChar_apply, Units.val_mul, Units.val_inv_eq_inv_val]; rfl
  rw [htot]; exact (hcont_sd.comp continuous_fst).mul (hcont_inv.comp continuous_snd)

private lemma upperTransvection_conj_equivariant_witness {F : Type*} [Field F] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (d : Fin n → Fˣ) (ψ : AddChar F ℂ)
    {k k' : Fin n} (hkk' : k.1 + 1 = k'.1) (hw_lt : w k < w k') (c : F) :
    let hlt : k < k' := by change k.1 < k'.1; omega
    let u₂ : AutomorphicForm.maxUnipotentSubgroup F n :=
      ⟨(GeneralLinearSatakeHecke.upperTransvectionUnit hlt c : GL (Fin n) F),
        (upperUnitriangularGroup_eq_maxUnipotentSubgroup F n) ▸
          (GeneralLinearSatakeHecke.upperTransvectionUnit hlt c).2⟩
    let c₁ : F := (Algebra.KTheory.titsSign F n w k : F) *
        ((d k : F) * c * ((d k')⁻¹ : Fˣ)) * ((Algebra.KTheory.titsSign F n w k')⁻¹ : Fˣ)
    let u₁ : AutomorphicForm.maxUnipotentSubgroup F n :=
      ⟨(GeneralLinearSatakeHecke.upperTransvectionUnit hw_lt c₁ : GL (Fin n) F),
        (upperUnitriangularGroup_eq_maxUnipotentSubgroup F n) ▸
          (GeneralLinearSatakeHecke.upperTransvectionUnit hw_lt c₁).2⟩
    @Membership.mem _ _ _
      (@MulAction.stabilizer _ (GL (Fin n) F) _ (biUnipMulAction F n)
        (Algebra.KTheory.titsWeyl F n w * TauCeti.diagGL d)) (u₁, u₂) ∧
    (((w k').1 = (w k).1 + 1 → (biUnipChar n ψ (u₁, u₂) : ℂ) = ψ (c₁ - c)) ∧
     ((w k').1 ≠ (w k).1 + 1 → (biUnipChar n ψ (u₁, u₂) : ℂ) = ψ (-c))) := by
  have hlt : k < k' := by change k.1 < k'.1; omega
  let u₂ : AutomorphicForm.maxUnipotentSubgroup F n :=
    ⟨(GeneralLinearSatakeHecke.upperTransvectionUnit hlt c : GL (Fin n) F),
      (upperUnitriangularGroup_eq_maxUnipotentSubgroup F n) ▸
        (GeneralLinearSatakeHecke.upperTransvectionUnit hlt c).2⟩
  let c₁ : F := (Algebra.KTheory.titsSign F n w k : F) *
      ((d k : F) * c * ((d k')⁻¹ : Fˣ)) * ((Algebra.KTheory.titsSign F n w k')⁻¹ : Fˣ)
  let u₁ : AutomorphicForm.maxUnipotentSubgroup F n :=
    ⟨(GeneralLinearSatakeHecke.upperTransvectionUnit hw_lt c₁ : GL (Fin n) F),
      (upperUnitriangularGroup_eq_maxUnipotentSubgroup F n) ▸
        (GeneralLinearSatakeHecke.upperTransvectionUnit hw_lt c₁).2⟩
  have hconj : (Algebra.KTheory.titsWeyl F n w * TauCeti.diagGL d) *
      (u₂ : GL (Fin n) F) * (Algebra.KTheory.titsWeyl F n w * TauCeti.diagGL d)⁻¹ =
      (u₁ : GL (Fin n) F) := by
    have hu₂_eq : (u₂ : GL (Fin n) F) = TauCeti.transvectionUnit hlt.ne c :=
      GeneralLinearSatakeHecke.upperTransvectionUnit_def hlt c
    have hu₁_eq : (u₁ : GL (Fin n) F) = TauCeti.transvectionUnit hw_lt.ne c₁ :=
      GeneralLinearSatakeHecke.upperTransvectionUnit_def hw_lt c₁
    rw [hu₂_eq, hu₁_eq, _root_.mul_inv_rev]
    calc (Algebra.KTheory.titsWeyl F n w * TauCeti.diagGL d) *
          TauCeti.transvectionUnit hlt.ne c *
          ((TauCeti.diagGL d)⁻¹ * (Algebra.KTheory.titsWeyl F n w)⁻¹)
        = Algebra.KTheory.titsWeyl F n w *
            (TauCeti.diagGL d * TauCeti.transvectionUnit hlt.ne c * (TauCeti.diagGL d)⁻¹) *
            (Algebra.KTheory.titsWeyl F n w)⁻¹ := by group
      _ = Algebra.KTheory.titsWeyl F n w *
            TauCeti.transvectionUnit hlt.ne ((d k : F) * c * ((d k')⁻¹ : Fˣ)) *
            (Algebra.KTheory.titsWeyl F n w)⁻¹ := by
              rw [TauCeti.diagGL_mul_transvectionUnit_mul_inv]
      _ = TauCeti.transvectionUnit hw_lt.ne c₁ :=
        Algebra.KTheory.titsWeyl_conj_transvectionUnit F w hlt.ne _
  refine ⟨?_, ?_, ?_⟩
  · change (u₁ : GL (Fin n) F) * (Algebra.KTheory.titsWeyl F n w * TauCeti.diagGL d) *
      (u₂ : GL (Fin n) F)⁻¹ = Algebra.KTheory.titsWeyl F n w * TauCeti.diagGL d
    rw [← hconj]; group
  · intro hstep
    have hs1 : (genericUnipotentCharUnit F n ψ u₁ : ℂ) = ψ c₁ := by
      change ψ (AutomorphicForm.superdiagSum u₁.1.val) = ψ c₁
      rw [superdiagSum_upperTransvectionUnit hw_lt c₁, ite_eq_left_iff.mpr (fun h ↦ absurd hstep h)]
    have hs2 : ((genericUnipotentCharUnit F n ψ u₂ : ℂˣ) : ℂ)⁻¹ = ψ (-c) := by
      rw [← Units.val_inv_eq_inv_val]; change ψ (-AutomorphicForm.superdiagSum u₂.1.val) = ψ (-c)
      rw [superdiagSum_upperTransvectionUnit hlt c,
        ite_eq_left_iff.mpr (fun h ↦ absurd hkk'.symm h)]
    change ((biUnipChar n ψ (u₁, u₂) : ℂˣ) : ℂ) = ψ (c₁ - c)
    rw [biUnipChar_apply, Units.val_mul, Units.val_inv_eq_inv_val, hs1, hs2,
      ← AddChar.map_add_eq_mul, sub_eq_add_neg]
  · intro hstep
    have hs1 : (genericUnipotentCharUnit F n ψ u₁ : ℂ) = 1 := by
      change ψ (AutomorphicForm.superdiagSum u₁.1.val) = 1
      rw [superdiagSum_upperTransvectionUnit hw_lt c₁,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hstep), AddChar.map_zero_eq_one]
    have hs2 : ((genericUnipotentCharUnit F n ψ u₂ : ℂˣ) : ℂ)⁻¹ = ψ (-c) := by
      rw [← Units.val_inv_eq_inv_val]; change ψ (-AutomorphicForm.superdiagSum u₂.1.val) = ψ (-c)
      rw [superdiagSum_upperTransvectionUnit hlt c,
        ite_eq_left_iff.mpr (fun h ↦ absurd hkk'.symm h)]
    change ((biUnipChar n ψ (u₁, u₂) : ℂˣ) : ℂ) = ψ (-c)
    rw [biUnipChar_apply, Units.val_mul, Units.val_inv_eq_inv_val, hs1, hs2, one_mul]

private lemma upperTransvection_inv_conj_equivariant_witness {F : Type*} [Field F] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (d : Fin n → Fˣ) (ψ : AddChar F ℂ)
    {l l' : Fin n} (hll' : l.1 + 1 = l'.1) (hw_lt : w.symm l < w.symm l')
    (hne : (w.symm l').1 ≠ (w.symm l).1 + 1) (c : F) :
    let hlt : l < l' := by change l.1 < l'.1; omega
    let u₁ : AutomorphicForm.maxUnipotentSubgroup F n :=
      ⟨(GeneralLinearSatakeHecke.upperTransvectionUnit hlt c : GL (Fin n) F),
        (upperUnitriangularGroup_eq_maxUnipotentSubgroup F n) ▸
          (GeneralLinearSatakeHecke.upperTransvectionUnit hlt c).2⟩
    let c₂ : F := ((d (w.symm l))⁻¹ : Fˣ) *
      (((Algebra.KTheory.titsSign F n w (w.symm l))⁻¹ : Fˣ) * c *
        (Algebra.KTheory.titsSign F n w (w.symm l') : F)) * (d (w.symm l') : F)
    let u₂ : AutomorphicForm.maxUnipotentSubgroup F n :=
      ⟨(GeneralLinearSatakeHecke.upperTransvectionUnit hw_lt c₂ : GL (Fin n) F),
        (upperUnitriangularGroup_eq_maxUnipotentSubgroup F n) ▸
          (GeneralLinearSatakeHecke.upperTransvectionUnit hw_lt c₂).2⟩
    @Membership.mem _ _ _
      (@MulAction.stabilizer _ (GL (Fin n) F) _ (biUnipMulAction F n)
        (Algebra.KTheory.titsWeyl F n w * TauCeti.diagGL d)) (u₁, u₂) ∧
    (biUnipChar n ψ (u₁, u₂) : ℂ) = ψ c := by
  have hlt : l < l' := by change l.1 < l'.1; omega
  let u₁ : AutomorphicForm.maxUnipotentSubgroup F n :=
    ⟨(GeneralLinearSatakeHecke.upperTransvectionUnit hlt c : GL (Fin n) F),
      (upperUnitriangularGroup_eq_maxUnipotentSubgroup F n) ▸
        (GeneralLinearSatakeHecke.upperTransvectionUnit hlt c).2⟩
  let c₂ : F := ((d (w.symm l))⁻¹ : Fˣ) *
    (((Algebra.KTheory.titsSign F n w (w.symm l))⁻¹ : Fˣ) * c *
      (Algebra.KTheory.titsSign F n w (w.symm l') : F)) * (d (w.symm l') : F)
  let u₂ : AutomorphicForm.maxUnipotentSubgroup F n :=
    ⟨(GeneralLinearSatakeHecke.upperTransvectionUnit hw_lt c₂ : GL (Fin n) F),
      (upperUnitriangularGroup_eq_maxUnipotentSubgroup F n) ▸
        (GeneralLinearSatakeHecke.upperTransvectionUnit hw_lt c₂).2⟩
  have hconj : (Algebra.KTheory.titsWeyl F n w * TauCeti.diagGL d)⁻¹ *
      (u₁ : GL (Fin n) F) * (Algebra.KTheory.titsWeyl F n w * TauCeti.diagGL d) =
      (u₂ : GL (Fin n) F) := by
    have hu₁_eq : (u₁ : GL (Fin n) F) = TauCeti.transvectionUnit hlt.ne c :=
      GeneralLinearSatakeHecke.upperTransvectionUnit_def hlt c
    have hu₂_eq : (u₂ : GL (Fin n) F) = TauCeti.transvectionUnit hw_lt.ne c₂ :=
      GeneralLinearSatakeHecke.upperTransvectionUnit_def hw_lt c₂
    rw [hu₁_eq, hu₂_eq, _root_.mul_inv_rev]
    calc ((TauCeti.diagGL d)⁻¹ * (Algebra.KTheory.titsWeyl F n w)⁻¹) *
          TauCeti.transvectionUnit hlt.ne c * (Algebra.KTheory.titsWeyl F n w * TauCeti.diagGL d)
        = (TauCeti.diagGL d)⁻¹ *
            ((Algebra.KTheory.titsWeyl F n w)⁻¹ * TauCeti.transvectionUnit hlt.ne c *
              Algebra.KTheory.titsWeyl F n w) * TauCeti.diagGL d := by group
      _ = (TauCeti.diagGL d)⁻¹ *
            TauCeti.transvectionUnit hw_lt.ne
              (((Algebra.KTheory.titsSign F n w (w.symm l))⁻¹ : Fˣ) * c *
                (Algebra.KTheory.titsSign F n w (w.symm l') : F)) *
            TauCeti.diagGL d := by
              rw [Algebra.KTheory.titsWeyl_inv_conj_transvectionUnit F w hlt.ne c]
      _ = TauCeti.transvectionUnit hw_lt.ne c₂ := by
          have := TauCeti.diagGL_mul_transvectionUnit_mul_inv hw_lt.ne d⁻¹
            (((Algebra.KTheory.titsSign F n w (w.symm l))⁻¹ : Fˣ) * c *
              (Algebra.KTheory.titsSign F n w (w.symm l') : F))
          rw [map_inv, inv_inv] at this; simpa [c₂] using this
  refine ⟨?_, ?_⟩
  · change (u₁ : GL (Fin n) F) * (Algebra.KTheory.titsWeyl F n w * TauCeti.diagGL d) *
      (u₂ : GL (Fin n) F)⁻¹ = Algebra.KTheory.titsWeyl F n w * TauCeti.diagGL d
    rw [← hconj]; group
  · have hs1 : (genericUnipotentCharUnit F n ψ u₁ : ℂ) = ψ c := by
      change ψ (AutomorphicForm.superdiagSum u₁.1.val) = ψ c
      rw [superdiagSum_upperTransvectionUnit hlt c,
        ite_eq_left_iff.mpr (fun h ↦ absurd hll'.symm h)]
    have hs2 : ((genericUnipotentCharUnit F n ψ u₂ : ℂˣ) : ℂ)⁻¹ = 1 := by
      rw [← Units.val_inv_eq_inv_val]; change ψ (-AutomorphicForm.superdiagSum u₂.1.val) = 1
      rw [superdiagSum_upperTransvectionUnit hw_lt c₂,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne), neg_zero, AddChar.map_zero_eq_one]
    rw [biUnipChar_apply, Units.val_mul, Units.val_inv_eq_inv_val]
    dsimp only [u₁, u₂] at hs1 hs2; rw [hs1, hs2, mul_one]

private lemma exists_dual_apply_ne_zero_local {k M : Type*} [Field k] [AddCommGroup M]
    [Module k M] {x : M} (hx : x ≠ 0) : ∃ ℓ : Module.Dual k M, ℓ x ≠ 0 := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (k ∙ x)
  let e := (LinearEquiv.toSpanNonzeroSingleton k M x hx).symm
  let p := Submodule.projectionOnto (k ∙ x) q hq
  refine ⟨e.toLinearMap.comp p, ?_⟩
  have hp : p x = ⟨x, Submodule.mem_span_singleton_self x⟩ :=
    Submodule.projectionOnto_apply_left hq ⟨x, Submodule.mem_span_singleton_self x⟩
  have he : e ⟨x, Submodule.mem_span_singleton_self x⟩ = 1 := by
    apply (LinearEquiv.toSpanNonzeroSingleton k M x hx).injective; simp [e]
  simp [hp, he]

private lemma nontrivial_units_of_localField_gk (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] : Nontrivial Fˣ := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (K := F)
  let lam : Multiplicative (Fin 1 → ℤ) := Multiplicative.ofAdd fun _ ↦ 1
  have hval := GeneralLinearSatakeHecke.normalizedValuation_det_cartanDiag hπ lam
  refine ⟨⟨Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.cartanDiag π lam), 1, ?_⟩⟩
  intro heq; have h1 := congrArg (TauCeti.normalizedValuation F) heq
  rw [hval, map_one] at h1; have h2 := congrArg Multiplicative.toAdd h1; simp [lam] at h2

private def unitsGL1Homeo (F : Type u) [Field F] [TopologicalSpace F] :
    Fˣ ≃ₜ GL (Fin 1) F where
  toFun x := TauCeti.diagGL (fun _ ↦ x)
  invFun g := ⟨g.val 0 0, g.inv 0 0,
    by have h := congrFun (congrFun g.val_inv 0) 0; simpa [Matrix.mul_apply] using h,
    by have h := congrFun (congrFun g.inv_val 0) 0; simpa [Matrix.mul_apply] using h⟩
  left_inv x := Units.ext (by simp)
  right_inv g := Units.ext (Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; simp)
  continuous_toFun := Units.continuous_iff.mpr
    ⟨continuous_matrix fun i j ↦ by fin_cases i; fin_cases j; simpa using Units.continuous_val,
      continuous_matrix fun i j ↦ by
        fin_cases i; fin_cases j
        have heq : (fun x : Fˣ ↦ ((TauCeti.diagGL (fun _ : Fin 1 ↦ x))⁻¹).val 0 0) =
            fun x ↦ ((x⁻¹ : Fˣ) : F) := funext fun x ↦ by rw [← map_inv]; simp
        change Continuous (fun x : Fˣ ↦ ((TauCeti.diagGL (fun _ : Fin 1 ↦ x))⁻¹).val 0 0)
        rw [heq]; exact Units.continuous_coe_inv⟩
  continuous_invFun := Units.continuous_iff.mpr
    ⟨Units.continuous_val.matrix_elem 0 0, Units.continuous_coe_inv.matrix_elem 0 0⟩

private lemma t2Space_units_localField (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] : T2Space Fˣ :=
  have := PaperLib.ZelevinskyLanglands.instT2SpaceGL (F := F) 1
  (unitsGL1Homeo F).isEmbedding.t2Space

private lemma locallyCompactSpace_units_localField (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] : LocallyCompactSpace Fˣ :=
  have := PaperLib.ZelevinskyLanglands.instLocallyCompactSpaceGL (F := F) 1
  (unitsGL1Homeo F).isClosedEmbedding.locallyCompactSpace

private lemma zeroDimensionalSpace_torus (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) :
    ZeroDimensionalSpace (Fin n → Fˣ) := by
  have h1_zd : ZeroDimensionalSpace (GL (Fin 1) F) := zeroDimensionalSpace_gl F 1
  let e1 := unitsGL1Homeo F
  have hF_zd : ZeroDimensionalSpace Fˣ := by
    refine zeroDimensionalSpace_of_clopen_nhds fun x U hU ↦ ?_
    have hpre : e1.symm ⁻¹' U ∈ 𝓝 (e1 x) :=
      e1.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hU)
    obtain ⟨W, hWc, hxW, hWU⟩ :=
      (isTopologicalBasis_isClopen (X := GL (Fin 1) F)).mem_nhds_iff.mp hpre
    exact ⟨e1 ⁻¹' W, hWc.preimage e1.continuous, hxW, fun y hy ↦ by simpa using hWU hy⟩
  refine zeroDimensionalSpace_of_clopen_nhds fun f U hU ↦ ?_
  rw [nhds_pi, Filter.mem_pi'] at hU; obtain ⟨I, V₀, hV₀, hV₀U⟩ := hU
  have hcl : ∀ i : Fin n, ∃ V : Set Fˣ, IsClopen V ∧ f i ∈ V ∧ V ⊆ V₀ i := fun i ↦
    (isTopologicalBasis_isClopen (X := Fˣ)).mem_nhds_iff.mp (hV₀ i)
  choose V hVc hfV hVt using hcl
  refine ⟨Set.pi Set.univ V, ?_, fun i _ ↦ hfV i, fun g hg ↦ hV₀U fun i _ ↦ hVt i (hg i trivial)⟩
  exact ⟨isClosed_set_pi fun i _ ↦ (hVc i).isClosed,
    isOpen_set_pi Set.finite_univ fun i _ ↦ (hVc i).isOpen⟩

private lemma unimodular_prod_maxUnipotent {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    [MeasurableSpace (AutomorphicForm.maxUnipotentSubgroup F n ×
      AutomorphicForm.maxUnipotentSubgroup F n)]
    [BorelSpace (AutomorphicForm.maxUnipotentSubgroup F n ×
      AutomorphicForm.maxUnipotentSubgroup F n)]
    (μ : Measure (AutomorphicForm.maxUnipotentSubgroup F n ×
      AutomorphicForm.maxUnipotentSubgroup F n)) [μ.IsHaarMeasure]
    (h : AutomorphicForm.maxUnipotentSubgroup F n × AutomorphicForm.maxUnipotentSubgroup F n) :
    Measure.map (· * h) μ = μ := by
  let H := AutomorphicForm.maxUnipotentSubgroup F n × AutomorphicForm.maxUnipotentSubgroup F n
  have := PaperLib.ZelevinskyLanglands.instT2SpaceGL (F := F) n
  have := PaperLib.ZelevinskyLanglands.instLocallyCompactSpaceGL (F := F) n
  have hNc : IsClosed (AutomorphicForm.maxUnipotentSubgroup F n : Set (GL (Fin n) F)) :=
    isClosed_maxUnipotentSubgroup F n
  have : LocallyCompactSpace (AutomorphicForm.maxUnipotentSubgroup F n) := hNc.locallyCompactSpace
  have : LocallyCompactSpace (↥(⊤ : Subgroup H)) := isClosed_univ.locallyCompactSpace
  let e : H ≃* ↥(⊤ : Subgroup H) := Subgroup.topEquiv.symm
  have he_cont : Continuous e := continuous_id.subtype_mk _
  have he_inv_cont : Continuous e.symm := continuous_subtype_val
  have he_tendsto : Filter.Tendsto e (Filter.cocompact H) (Filter.cocompact ↥(⊤ : Subgroup H)) := by
    rw [Filter.hasBasis_cocompact.tendsto_iff Filter.hasBasis_cocompact]; intro K hK
    exact ⟨e.symm '' K, hK.image he_inv_cont, fun x hx hmem ↦ hx ⟨e x, hmem, e.symm_apply_apply x⟩⟩
  have haux : ∀ [MeasurableSpace ↥(⊤ : Subgroup H)] [BorelSpace ↥(⊤ : Subgroup H)],
      Measure.map (· * h) μ = μ := by
    intro _ _
    let μ' : Measure ↥(⊤ : Subgroup H) := Measure.map e μ
    have hμ'_haar : μ'.IsHaarMeasure :=
      Measure.isHaarMeasure_map μ e.toMonoidHom he_cont e.surjective he_tendsto
    have hunim := unimodular_closed_subgroup_prod_maxUnipotent (⊤ : Subgroup H)
      isClosed_univ μ' (e h)
    have hmul_cont : Continuous (fun x : ↥(⊤ : Subgroup H) ↦ x * e h) :=
      continuous_id.mul continuous_const
    have hstep1 : Measure.map ((fun x : ↥(⊤ : Subgroup H) ↦ x * e h) ∘ e) μ =
        Measure.map (fun x : ↥(⊤ : Subgroup H) ↦ x * e h) μ' :=
      (Measure.map_map hmul_cont.measurable he_cont.measurable).symm
    have hstep2 : Measure.map (e.symm ∘ ((fun x : ↥(⊤ : Subgroup H) ↦ x * e h) ∘ e)) μ =
        Measure.map e.symm (Measure.map (fun x : ↥(⊤ : Subgroup H) ↦ x * e h) μ') := by
      rw [← Measure.map_map he_inv_cont.measurable (hmul_cont.comp he_cont).measurable, hstep1]
    have heq_fn : (· * h : H → H) = e.symm ∘ ((fun x : ↥(⊤ : Subgroup H) ↦ x * e h) ∘ e) :=
      funext fun x ↦ by simp [map_mul, e.symm_apply_apply]
    calc Measure.map (· * h) μ
        = Measure.map (e.symm ∘ ((fun x : ↥(⊤ : Subgroup H) ↦ x * e h) ∘ e)) μ := by rw [heq_fn]
      _ = Measure.map e.symm (Measure.map (fun x : ↥(⊤ : Subgroup H) ↦ x * e h) μ') := hstep2
      _ = Measure.map e.symm μ' := by rw [hunim]
      _ = μ := by
          rw [Measure.map_map he_inv_cont.measurable he_cont.measurable]
          simp [Function.comp_def, e.symm_apply_apply]
  exact @haux (borel _) (@BorelSpace.mk _ _ (borel _) rfl)

private lemma vanish_of_forall_fiber_biUnip {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    (ψ : AddChar F ℂ) (hψ_cont : Continuous ψ)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [ZeroDimensionalSpace Y]
    (hY_act : MulAction (AutomorphicForm.maxUnipotentSubgroup F n ×
      AutomorphicForm.maxUnipotentSubgroup F n) Y)
    (hY_csmul : @ContinuousConstSMul _ Y _ hY_act.toSMul)
    (hact_cont : ∀ y : Y, Continuous fun h : AutomorphicForm.maxUnipotentSubgroup F n ×
      AutomorphicForm.maxUnipotentSubgroup F n ↦ hY_act.smul h y)
    (p : Y → (Fin n → Fˣ)) (hp : Continuous p)
    (hpH : ∀ (h : AutomorphicForm.maxUnipotentSubgroup F n ×
      AutomorphicForm.maxUnipotentSubgroup F n) (y : Y), p (hY_act.smul h y) = p y)
    (hfib : ∀ b : Fin n → Fˣ, (p ⁻¹' {b}).Nonempty →
      ∃ z₀ : p ⁻¹' {b},
        (∀ z : p ⁻¹' {b}, ∃ h : AutomorphicForm.maxUnipotentSubgroup F n ×
          AutomorphicForm.maxUnipotentSubgroup F n,
          (⟨hY_act.smul h z₀.1, by change p (hY_act.smul h z₀.1) = b; rw [hpH, z₀.2]⟩ :
            p ⁻¹' {b}) = z) ∧
        ∃ s₀ : AutomorphicForm.maxUnipotentSubgroup F n ×
          AutomorphicForm.maxUnipotentSubgroup F n,
          hY_act.smul s₀ z₀.1 = z₀.1 ∧ biUnipChar n ψ s₀ ≠ 1)
    (D : Distribution Y ℂ)
    (hD : @Distribution.IsEquivariant Y ℂ _ _ _ _ hY_act hY_csmul (biUnipChar n ψ) D) :
    D = 0 := by
  classical
  have hmainY : ∀ [MulAction (AutomorphicForm.maxUnipotentSubgroup F n ×
        AutomorphicForm.maxUnipotentSubgroup F n) Y]
      [ContinuousConstSMul (AutomorphicForm.maxUnipotentSubgroup F n ×
        AutomorphicForm.maxUnipotentSubgroup F n) Y],
      (∀ (h : AutomorphicForm.maxUnipotentSubgroup F n ×
        AutomorphicForm.maxUnipotentSubgroup F n) (y : Y), h • y = hY_act.smul h y) →
      Distribution.IsEquivariant (AutomorphicForm.maxUnipotentSubgroup F n ×
        AutomorphicForm.maxUnipotentSubgroup F n) (biUnipChar n ψ) D → D = 0 := by
    intro _ _ hsmulY hDY
    let H := AutomorphicForm.maxUnipotentSubgroup F n × AutomorphicForm.maxUnipotentSubgroup F n
    have := PaperLib.ZelevinskyLanglands.instT2SpaceGL (F := F) n
    have := PaperLib.ZelevinskyLanglands.instLocallyCompactSpaceGL (F := F) n
    have := PaperLib.ZelevinskyLanglands.instSecondCountableTopologyGL (F := F) n
    have hNc : IsClosed (AutomorphicForm.maxUnipotentSubgroup F n : Set (GL (Fin n) F)) :=
      isClosed_maxUnipotentSubgroup F n
    have : LocallyCompactSpace (AutomorphicForm.maxUnipotentSubgroup F n) := hNc.locallyCompactSpace
    have : SecondCountableTopology (AutomorphicForm.maxUnipotentSubgroup F n) :=
      inferInstanceAs (SecondCountableTopology
        {x : GL (Fin n) F // x ∈ (AutomorphicForm.maxUnipotentSubgroup F n : Set (GL (Fin n) F))})
    have : NonarchimedeanGroup H := by
      have := nonarchimedeanGroup_gl F n
      have := nonarchimedeanGroup_subgroup (AutomorphicForm.maxUnipotentSubgroup F n)
      exact nonarchimedeanGroup_prod
    have : ZeroDimensionalSpace H := zeroDimensionalSpace_of_nonarchimedeanGroup
    have : SigmaCompactSpace H := sigmaCompactSpace_of_locallyCompact_secondCountable
    let χ := biUnipChar n ψ
    have hχ : Continuous (fun h : H ↦ (χ h : ℂ)) := continuous_biUnipChar n ψ hψ_cont
    let R₀ : Submodule ℂ (SchwartzBruhat Y ℂ) := Submodule.span ℂ
      (Set.range fun q : H × SchwartzBruhat Y ℂ ↦
        Distribution.smulPullback q.1 q.2 - (χ q.1 : ℂ) • q.2)
    have hR₀_smul : ∀ (φ : SchwartzBruhat (Fin n → Fˣ) ℂ) {g : SchwartzBruhat Y ℂ},
        g ∈ R₀ → Distribution.fiberSmul p hp φ g ∈ R₀ := fun φ g hg ↦ by
      induction hg using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨⟨h, g₀⟩, rfl⟩
        have heq : Distribution.fiberSmul p hp φ
            (Distribution.smulPullback h g₀ - (χ h : ℂ) • g₀) =
            Distribution.smulPullback h (Distribution.fiberSmul p hp φ g₀) -
              (χ h : ℂ) • Distribution.fiberSmul p hp φ g₀ := DFunLike.ext _ _ fun x ↦ by
          have hp' : p (h⁻¹ • x) = p x := by rw [hsmulY]; exact hpH h⁻¹ x
          simp only [SchwartzBruhat.sub_apply, Distribution.smulPullback_apply,
            SchwartzBruhat.smul_apply, smul_eq_mul, Distribution.fiberSmul_apply, hp']; ring
        rw [heq]; exact Submodule.subset_span ⟨⟨h, Distribution.fiberSmul p hp φ g₀⟩, rfl⟩
      | zero =>
        have h0 : Distribution.fiberSmul p hp φ (0 : SchwartzBruhat Y ℂ) = 0 :=
          DFunLike.ext _ _ fun x ↦ by
            rw [Distribution.fiberSmul_apply, SchwartzBruhat.zero_apply, mul_zero]
        rw [h0]; exact R₀.zero_mem
      | add a b _ _ ih₁ ih₂ =>
        have hadd : Distribution.fiberSmul p hp φ (a + b) =
            Distribution.fiberSmul p hp φ a + Distribution.fiberSmul p hp φ b :=
          DFunLike.ext _ _ fun x ↦ by
            rw [SchwartzBruhat.add_apply, Distribution.fiberSmul_apply, SchwartzBruhat.add_apply,
              Distribution.fiberSmul_apply, Distribution.fiberSmul_apply, mul_add]
        rw [hadd]; exact R₀.add_mem ih₁ ih₂
      | smul c a _ ih =>
        have hsm : Distribution.fiberSmul p hp φ (c • a) = c • Distribution.fiberSmul p hp φ a :=
          DFunLike.ext _ _ fun x ↦ by
            rw [SchwartzBruhat.smul_apply, Distribution.fiberSmul_apply, SchwartzBruhat.smul_apply,
              Distribution.fiberSmul_apply, smul_eq_mul, smul_eq_mul]; ring
        rw [hsm]; exact R₀.smul_mem c ih
    have hB_t2 : T2Space (Fin n → Fˣ) := by have := t2Space_units_localField F; infer_instance
    have hB_lc : LocallyCompactSpace (Fin n → Fˣ) := by
      have := locallyCompactSpace_units_localField F; infer_instance
    have hB_zero : ZeroDimensionalSpace (Fin n → Fˣ) := zeroDimensionalSpace_torus F n
    have hR₀_top : ∀ f : SchwartzBruhat Y ℂ, f ∈ R₀ := fun f ↦ by
      refine Distribution.mem_submodule_of_forall_fiber p hp R₀ hR₀_smul fun b ↦ ?_
      let Z : Set Y := p ⁻¹' {b}
      have hZ : IsClosed Z := (isClosed_singleton (x := b)).preimage hp
      have hZH : ∀ (h : H) {z : Y}, z ∈ Z → h • z ∈ Z := fun h z hz ↦ by
        change p (h • z) = b; rw [hsmulY, hpH, hz]
      have hZ_step : ∀ [MulAction H Z] [ContinuousConstSMul H Z],
          (∀ (h : H) (z : Z), (h • z).1 = hY_act.smul h z.1) →
          ∃ g ∈ R₀, SchwartzBruhat.restrictClosed hZ g = SchwartzBruhat.restrictClosed hZ f := by
        intro _ _ hsmulZ
        let RZ : Submodule ℂ (SchwartzBruhat Z ℂ) := Submodule.span ℂ
          (Set.range fun q : H × SchwartzBruhat Z ℂ ↦
            Distribution.smulPullback q.1 q.2 - (χ q.1 : ℂ) • q.2)
        have hRZ_top : SchwartzBruhat.restrictClosed hZ f ∈ RZ := by
          by_cases hZne : Z.Nonempty
          · by_contra hnot
            have hq_ne : RZ.mkQ (SchwartzBruhat.restrictClosed hZ f) ≠ 0 := by
              rwa [ne_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            obtain ⟨ℓ, hℓ⟩ := exists_dual_apply_ne_zero_local (k := ℂ) hq_ne
            let DZ : Distribution Z ℂ := ℓ.comp RZ.mkQ
            have hDZ_eq : Distribution.IsEquivariant H χ DZ := fun h g ↦ by
              have hmk : RZ.mkQ (Distribution.smulPullback h g) = (χ h : ℂ) • RZ.mkQ g := by
                rw [← sub_eq_zero, ← map_smul, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
                exact Submodule.subset_span ⟨⟨h, g⟩, rfl⟩
              change ℓ (RZ.mkQ (Distribution.smulPullback h g)) = (χ h : ℂ) * ℓ (RZ.mkQ g)
              rw [hmk, map_smul, smul_eq_mul]
            obtain ⟨z₀, htrans, s₀, hs₀_stab, hs₀_ne⟩ := hfib b hZne
            have hZ_lc : LocallyCompactSpace Z := hZ.locallyCompactSpace
            have hactZ : ∀ z : Z, Continuous (fun h : H ↦ h • z) := fun z ↦ by
              have heq : (fun h : H ↦ h • z) = fun h ↦ ⟨hY_act.smul h z.1,
                  by change p (hY_act.smul h z.1) = b; rw [hpH, z.2]⟩ :=
                funext fun h ↦ Subtype.ext (hsmulZ h z)
              rw [heq]; exact (hact_cont z.1).subtype_mk _
            have hDZ_zero : DZ = 0 := by
              have hmain : ∀ [MeasurableSpace H] [BorelSpace H], DZ = 0 := by
                intro _ _
                have hS_closed : IsClosed ((MulAction.stabilizer H z₀ : Subgroup H) : Set H) :=
                  isClosed_eq (hactZ z₀) continuous_const
                have : LocallyCompactSpace (MulAction.stabilizer H z₀) :=
                  hS_closed.locallyCompactSpace
                exact vanish_equivariant_of_nontrivial_stab (Measure.haar : Measure H)
                  (fun h ↦ unimodular_prod_maxUnipotent (Measure.haar : Measure H) h)
                  (fun g ↦ continuous_const_smul g) hactZ z₀
                  (fun z ↦ by
                    obtain ⟨h, hh⟩ := htrans z
                    exact ⟨h, Subtype.ext (by rw [hsmulZ]; exact congrArg Subtype.val hh)⟩)
                  (Measure.haar : Measure (MulAction.stabilizer H z₀)) χ hχ
                  ⟨s₀, Subtype.ext ((hsmulZ s₀ z₀).trans hs₀_stab)⟩ hs₀_ne
                  (unimodular_closed_subgroup_prod_maxUnipotent (MulAction.stabilizer H z₀)
                    hS_closed Measure.haar ⟨s₀, Subtype.ext ((hsmulZ s₀ z₀).trans hs₀_stab)⟩)
                  DZ hDZ_eq
              exact @hmain (borel H) (@BorelSpace.mk H _ (borel H) rfl)
            exact hℓ (LinearMap.congr_fun hDZ_zero (SchwartzBruhat.restrictClosed hZ f))
          · have h0 : SchwartzBruhat.restrictClosed hZ f = 0 :=
              DFunLike.ext _ _ fun ⟨y, hy⟩ ↦ False.elim (hZne ⟨y, hy⟩)
            rw [h0]; exact RZ.zero_mem
        have hmap_sub : ∀ w ∈ RZ, ∃ g ∈ R₀, SchwartzBruhat.restrictClosed hZ g = w := fun w hw ↦ by
          induction hw using Submodule.span_induction with
          | mem x hx =>
            rcases hx with ⟨⟨h, w₀⟩, rfl⟩
            obtain ⟨g₀, rfl⟩ := SchwartzBruhat.restrictClosed_surjective (k := ℂ) hZ w₀
            refine ⟨Distribution.smulPullback h g₀ - (χ h : ℂ) • g₀,
              Submodule.subset_span ⟨⟨h, g₀⟩, rfl⟩, DFunLike.ext _ _ fun z ↦ ?_⟩
            simp only [SchwartzBruhat.restrictClosed_apply, SchwartzBruhat.sub_apply,
              Distribution.smulPullback_apply, SchwartzBruhat.smul_apply, smul_eq_mul]
            rw [hsmulY, hsmulZ]
          | zero => exact ⟨0, R₀.zero_mem, map_zero _⟩
          | add _ _ _ _ ih₁ ih₂ =>
            obtain ⟨g₁, hg₁, rfl⟩ := ih₁; obtain ⟨g₂, hg₂, rfl⟩ := ih₂
            exact ⟨g₁ + g₂, R₀.add_mem hg₁ hg₂, map_add _ _ _⟩
          | smul c _ _ ih =>
            obtain ⟨g₁, hg₁, rfl⟩ := ih; exact ⟨c • g₁, R₀.smul_mem c hg₁, map_smul _ _ _⟩
        exact hmap_sub _ hRZ_top
      obtain ⟨g, hgR₀, hgZ⟩ := @hZ_step (Distribution.subtypeMulAction hZH)
        (Distribution.subtypeContinuousConstSMul hZH) fun h z ↦ hsmulY h z.1
      have hdiffZ : ∀ z : Z, (f - g) z.1 = 0 := fun z ↦ by
        simpa [SchwartzBruhat.restrictClosed_apply, sub_eq_zero] using
          (congrArg (fun u : SchwartzBruhat Z ℂ ↦ u z) hgZ).symm
      have hsupp_disj : p '' Function.support ((f - g : SchwartzBruhat Y ℂ) : Y → ℂ) ⊆ {b}ᶜ := by
        rintro _ ⟨x, hx, rfl⟩ hxb; exact hx (hdiffZ ⟨x, Set.mem_singleton_iff.mp hxb⟩)
      obtain ⟨V, hVc, hVo, hKV, hVb⟩ := exists_isCompact_isOpen_superset_subset
        ((f - g).isCompact_support.image hp) isClosed_singleton.isOpen_compl hsupp_disj
      refine ⟨g, 1, fun _ ↦ SchwartzBruhat.compactOpenIndicator V hVc hVo (1 : ℂ),
        fun _ ↦ f - g, hgR₀, fun _ ↦ SchwartzBruhat.compactOpenIndicator_apply_of_notMem _ _ _
          fun hb ↦ hVb hb rfl, ?_⟩
      rw [Finset.univ_unique, Finset.sum_singleton]
      have hmul : Distribution.fiberSmul p hp
          (SchwartzBruhat.compactOpenIndicator V hVc hVo (1 : ℂ)) (f - g) = f - g :=
        DFunLike.ext _ _ fun x ↦ by
          rw [Distribution.fiberSmul_apply]
          by_cases hx : x ∈ Function.support ((f - g : SchwartzBruhat Y ℂ) : Y → ℂ)
          · rw [SchwartzBruhat.compactOpenIndicator_apply_of_mem _ _ _ (hKV ⟨x, hx, rfl⟩), one_mul]
          · simp [Function.notMem_support.mp hx]
      rw [hmul, add_sub_cancel]
    refine LinearMap.ext fun f ↦ ?_; rw [LinearMap.zero_apply]
    induction hR₀_top f using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨⟨h, g⟩, rfl⟩; rw [map_sub, map_smul, hDY h g, smul_eq_mul, sub_self]
    | zero => exact map_zero D
    | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
    | smul c _ _ ih => rw [map_smul, ih, smul_zero]
  exact @hmainY hY_act hY_csmul (fun _ _ ↦ rfl) hD

private lemma bruhatFiber_transitive {F : Type u} [Field F] [Nontrivial Fˣ] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (d : Fin n → Fˣ) (z : GL (Fin n) F)
    (hzw : z ∈ bruhatCellSet F n w) (hzd : Algebra.KTheory.bruhatDiag z = d) :
    ∃ h : AutomorphicForm.maxUnipotentSubgroup F n × AutomorphicForm.maxUnipotentSubgroup F n,
      (h.1 : GL (Fin n) F) * (Algebra.KTheory.titsWeyl F n w * TauCeti.diagGL d) *
        (h.2 : GL (Fin n) F)⁻¹ = z := by
  obtain ⟨w', d', j, u, hfac⟩ := Algebra.KTheory.exists_titsBruhat z
  obtain ⟨hw', hd', -, -⟩ := Algebra.KTheory.bruhatCoords_eq_of_eq hfac
  have hww : w' = w := hw'.symm.trans hzw
  have hdd : d' = d := hd'.symm.trans hzd; subst hww; subst hdd
  have hjN : (j : GL (Fin n) F) ∈ AutomorphicForm.maxUnipotentSubgroup F n :=
    (upperUnitriangularGroup_eq_maxUnipotentSubgroup F n) ▸
      TauCeti.unitriangularInversionGroup_le_upperUnitriangularGroup _ j.2
  have huN : (u : GL (Fin n) F)⁻¹ ∈ AutomorphicForm.maxUnipotentSubgroup F n :=
    inv_mem ((upperUnitriangularGroup_eq_maxUnipotentSubgroup F n) ▸ u.2)
  refine ⟨(⟨j.1, hjN⟩, ⟨u.1⁻¹, huN⟩), ?_⟩
  change (j : GL (Fin n) F) * (Algebra.KTheory.titsWeyl F n w' * TauCeti.diagGL d') * (u.1⁻¹)⁻¹ = z
  rw [inv_inv, ← mul_assoc, hfac]

private lemma titsWeyl_diagGL_coords {F : Type u} [Field F] [Nontrivial Fˣ] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (d : Fin n → Fˣ) :
    Algebra.KTheory.titsWeyl F n w * TauCeti.diagGL d ∈ bruhatCellSet F n w ∧
    Algebra.KTheory.bruhatDiag (Algebra.KTheory.titsWeyl F n w * TauCeti.diagGL d) = d := by
  have h1 : Algebra.KTheory.titsWeyl F n w * TauCeti.diagGL d =
      ((1 : TauCeti.unitriangularInversionGroup F w) : GL (Fin n) F) *
        Algebra.KTheory.titsWeyl F n w * TauCeti.diagGL d *
        ((1 : TauCeti.upperUnitriangularGroup (Fin n) F) : GL (Fin n) F) := by simp
  have h := Algebra.KTheory.bruhatCoords_eq_of_eq h1; exact ⟨h.1, h.2.1⟩

private lemma continuous_gkBiUnipAut {F : Type u} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] (n : ℕ) : Continuous (gkBiUnipAut F n) := by
  have hcont_dual : Continuous (gkDualUnip F n) := Continuous.subtype_mk (Units.continuous_iff.mpr
    ⟨((continuous_const.mul Units.continuous_coe_inv.matrix_transpose).mul
        continuous_const).comp continuous_subtype_val,
     ((continuous_const.mul Units.continuous_val.matrix_transpose).mul
        continuous_const).comp continuous_subtype_val⟩) _
  exact (hcont_dual.comp continuous_snd).prodMk (hcont_dual.comp continuous_fst)

private lemma gkInvolution_bruhatCell_relevant_eq {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    (ψ : AddChar F ℂ) (hψ_cont : Continuous ψ) (hψ_ne : ∃ a : F, ψ a ≠ 1)
    (w : Equiv.Perm (Fin n)) (hw : IsRelevantMonomial w)
    [MulAction (AutomorphicForm.maxUnipotentSubgroup F n ×
      AutomorphicForm.maxUnipotentSubgroup F n) (bruhatCellSet F n w)]
    [ContinuousConstSMul (AutomorphicForm.maxUnipotentSubgroup F n ×
      AutomorphicForm.maxUnipotentSubgroup F n) (bruhatCellSet F n w)]
    (hsmul_cell : ∀ (h : AutomorphicForm.maxUnipotentSubgroup F n ×
        AutomorphicForm.maxUnipotentSubgroup F n) (x : bruhatCellSet F n w),
      (h • x).1 = (h.1 : GL (Fin n) F) * x.1 * (h.2 : GL (Fin n) F)⁻¹)
    (hOH : ∀ (h : AutomorphicForm.maxUnipotentSubgroup F n ×
        AutomorphicForm.maxUnipotentSubgroup F n) {x : GL (Fin n) F},
      x ∈ bruhatCellSet F n w →
      (h.1 : GL (Fin n) F) * x * (h.2 : GL (Fin n) F)⁻¹ ∈ bruhatCellSet F n w)
    (D : Distribution (bruhatCellSet F n w) ℂ)
    (hD : Distribution.IsEquivariant (AutomorphicForm.maxUnipotentSubgroup F n ×
      AutomorphicForm.maxUnipotentSubgroup F n) (biUnipChar n ψ) D)
    (himg : gkInvolution '' bruhatCellSet F n w = bruhatCellSet F n w := by
      have := nontrivial_units_of_localField_gk F
      rw [gkInvolution_bruhatCellSet, (gkWeylInv_eq_self_of_isRelevantMonomial hw).1]) :
    Distribution.pushforward (Distribution.restrictSubtypeHomeo (gkInvolutionHomeo F n)
      gkInvolution_involutive himg) D = D := by
  classical
  let H := AutomorphicForm.maxUnipotentSubgroup F n × AutomorphicForm.maxUnipotentSubgroup F n
  have := nontrivial_units_of_localField_gk F; have := zeroDimensionalSpace_gl F n
  have := PaperLib.ZelevinskyLanglands.instT2SpaceGL (F := F) n
  have := PaperLib.ZelevinskyLanglands.instLocallyCompactSpaceGL (F := F) n
  have := PaperLib.ZelevinskyLanglands.instSecondCountableTopologyGL (F := F) n
  have hNc : IsClosed (AutomorphicForm.maxUnipotentSubgroup F n : Set (GL (Fin n) F)) :=
    isClosed_maxUnipotentSubgroup F n
  have : LocallyCompactSpace (AutomorphicForm.maxUnipotentSubgroup F n) := hNc.locallyCompactSpace
  have : SecondCountableTopology (AutomorphicForm.maxUnipotentSubgroup F n) :=
    inferInstanceAs (SecondCountableTopology
      {x : GL (Fin n) F // x ∈ (AutomorphicForm.maxUnipotentSubgroup F n : Set (GL (Fin n) F))})
  have : NonarchimedeanGroup (GL (Fin n) F) := nonarchimedeanGroup_gl F n
  have : NonarchimedeanGroup (AutomorphicForm.maxUnipotentSubgroup F n) :=
    nonarchimedeanGroup_subgroup _
  have : NonarchimedeanGroup H := nonarchimedeanGroup_prod
  have : ZeroDimensionalSpace H := zeroDimensionalSpace_of_nonarchimedeanGroup
  have : SigmaCompactSpace H := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hB_t2 : T2Space (Fin n → Fˣ) := by have := t2Space_units_localField F; infer_instance
  have hB_lc : LocallyCompactSpace (Fin n → Fˣ) := by
    have := locallyCompactSpace_units_localField F; infer_instance
  have hB_zero : ZeroDimensionalSpace (Fin n → Fˣ) := zeroDimensionalSpace_torus F n
  have : LocallyCompactSpace (bruhatCellSet F n w) :=
    (isLocallyClosed_bruhatCellSet n w).locallyCompactSpace
  have : ZeroDimensionalSpace (bruhatCellSet F n w) := zeroDimensionalSpace_subtype _
  let ιw : bruhatCellSet F n w ≃ₜ bruhatCellSet F n w :=
    Distribution.restrictSubtypeHomeo (gkInvolutionHomeo F n) gkInvolution_involutive himg
  have hdiag_gk : ∀ g : bruhatCellSet F n w,
      Algebra.KTheory.bruhatDiag (ιw g).1 = fun j ↦ Algebra.KTheory.bruhatDiag g.1 ((w j).rev) := by
    intro g
    obtain ⟨w', d, j, u, hfac⟩ := Algebra.KTheory.exists_titsBruhat g.1
    obtain ⟨hw', hd', -, -⟩ := Algebra.KTheory.bruhatCoords_eq_of_eq hfac
    have hww : w' = w := hw'.symm.trans g.2; subst hww
    obtain ⟨d', hd'_eq, hd'_val⟩ := gkInvolution_titsWeyl_diagGL w' d
    have hgk_w : gkWeylInv w' = w' := (gkWeylInv_eq_self_of_isRelevantMonomial hw).1
    have hrun := (gkWeylInv_eq_self_of_isRelevantMonomial hw).2
    have hd'_simp : ∀ i : Fin n, d' i = d ((w' i).rev) := fun i ↦ by
      rw [hd'_val i, hgk_w]; obtain ⟨a, b, hia, hib, hra, hrb, hb, hinc⟩ := hrun i
      have hts : Algebra.KTheory.titsSign F n w' ((w' i).rev) = Algebra.KTheory.titsSign F n w' i :=
        const_on_run (Algebra.KTheory.titsSign F n w') (fun k k' hkk' hlt ↦
          Algebra.KTheory.titsSign_eq_of_apply_adj F hkk' (hw.1 k k' hkk' hlt).symm rfl rfl)
          hb hinc ⟨hra, hrb⟩ ⟨hia, hib⟩
      rw [hts, mul_assoc, mul_comm (d _), ← mul_assoc, mul_inv_cancel, one_mul]
    have hdec : (ιw g).1 = gkInvolution (u : GL (Fin n) F) *
        (Algebra.KTheory.titsWeyl F n w' * TauCeti.diagGL d') *
        gkInvolution (j : GL (Fin n) F) := by
      change gkInvolution g.1 = _; conv_lhs => rw [hfac]
      rw [gkInvolution_mul, gkInvolution_mul, gkInvolution_mul,
        ← mul_assoc (gkInvolution (TauCeti.diagGL d)), ← gkInvolution_mul, hd'_eq, hgk_w]; group
    have huN : gkInvolution (u : GL (Fin n) F) ∈ AutomorphicForm.maxUnipotentSubgroup F n :=
      gkInvolution_mem_maxUnipotent_iff.mpr
        ((upperUnitriangularGroup_eq_maxUnipotentSubgroup F n) ▸ u.2)
    have hjN : gkInvolution (j : GL (Fin n) F) ∈ AutomorphicForm.maxUnipotentSubgroup F n :=
      gkInvolution_mem_maxUnipotent_iff.mpr ((upperUnitriangularGroup_eq_maxUnipotentSubgroup F n) ▸
        (TauCeti.unitriangularInversionGroup_le_upperUnitriangularGroup _ j.2))
    have h1 := bruhatCoords_biUnip_smul ⟨gkInvolution (u : GL (Fin n) F), huN⟩
      ⟨(gkInvolution (j : GL (Fin n) F))⁻¹, inv_mem hjN⟩
      (Algebra.KTheory.titsWeyl F n w' * TauCeti.diagGL d')
    have hdiag_eq : Algebra.KTheory.bruhatDiag (ιw g).1 = d' := by
      have heq_mul : (ιw g).1 = (gkInvolution (u : GL (Fin n) F) : GL (Fin n) F) *
          (Algebra.KTheory.titsWeyl F n w' * TauCeti.diagGL d') *
          ((gkInvolution (j : GL (Fin n) F))⁻¹)⁻¹ := by rw [inv_inv]; exact hdec
      rw [heq_mul, h1.2, (titsWeyl_diagGL_coords w' d').2]
    ext i; rw [congrFun hdiag_eq i, hd'_simp i, hd']
  have hconst_iff : ∀ g : bruhatCellSet F n w,
      ConstOnRelevantBlocks w (Algebra.KTheory.bruhatDiag (ιw g).1) ↔
        ConstOnRelevantBlocks w (Algebra.KTheory.bruhatDiag g.1) := fun g ↦ by
    have hgk_w := (gkWeylInv_eq_self_of_isRelevantMonomial hw).1
    have hwrev : ∀ j : Fin n, w ((w j).rev) = j.rev := fun j ↦ by
      have h := congrFun (congrArg DFunLike.coe hgk_w) j
      rw [gkWeylInv_apply, Fin.rev_eq_iff] at h; exact (w.symm_apply_eq.mp h).symm
    have hdg := hdiag_gk g
    have hpair : ConstOnRelevantBlocks w (fun j ↦ Algebra.KTheory.bruhatDiag g.1 (w j).rev) →
        ∀ (k k' : Fin n), k.1 + 1 = k'.1 → w k < w k' →
        Algebra.KTheory.bruhatDiag g.1 k = Algebra.KTheory.bruhatDiag g.1 k' := by
      intro h0 k k' hkk' hlt; let l : Fin n := (w k').rev; let l' : Fin n := (w k).rev
      have hwk' : (w k').1 = (w k).1 + 1 := hw.1 k k' hkk' hlt
      have heq := h0 l l' (by simp only [l, l', Fin.val_rev]; omega)
        (by simp only [l, l', hwrev]; exact Fin.rev_lt_rev.mpr (by change k.1 < k'.1; omega))
      dsimp only at heq
      have h1 : (w l).rev = k' := by simp [l, hwrev]
      have h2 : (w l').rev = k := by simp [l', hwrev]
      rw [h1, h2] at heq; exact heq.symm
    refine ⟨fun h' ↦ hpair (hdg ▸ h'), fun h k k' hkk' hlt ↦ ?_⟩
    rw [hdg]; let l : Fin n := (w k').rev; let l' : Fin n := (w k).rev
    have hwk' : (w k').1 = (w k).1 + 1 := hw.1 k k' hkk' hlt
    exact (h l l' (by simp only [l, l', Fin.val_rev]; omega)
      (by simp only [l, l', hwrev]; exact Fin.rev_lt_rev.mpr (by change k.1 < k'.1; omega))).symm
  let Zc : Set (bruhatCellSet F n w) :=
    {g : bruhatCellSet F n w | ConstOnRelevantBlocks w (Algebra.KTheory.bruhatDiag g.1)}
  have hZc_closed : IsClosed Zc := by
    have heq : Zc = ⋂ (k : Fin n) (k' : Fin n) (_ : k.1 + 1 = k'.1) (_ : w k < w k'),
        {g : bruhatCellSet F n w |
          Algebra.KTheory.bruhatDiag g.1 k = Algebra.KTheory.bruhatDiag g.1 k'} := by
      ext g; simp only [Set.mem_ofPred_eq, Set.mem_iInter]; exact Iff.rfl
    rw [heq]; have hcont_d := continuous_bruhatDiag_bruhatCellSet (F := F) n w
    exact isClosed_iInter fun k ↦ isClosed_iInter fun k' ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ isClosed_eq ((continuous_apply k).comp hcont_d)
        ((continuous_apply k').comp hcont_d)
  let Uw : Set (bruhatCellSet F n w) := Zcᶜ
  have hUw_open : IsOpen Uw := hZc_closed.isOpen_compl
  have hUw_H : ∀ (h : H) {g : bruhatCellSet F n w}, g ∈ Uw → h • g ∈ Uw := fun h g hg hmem ↦ by
    apply hg; intro k k' hkk' hlt
    have hb : Algebra.KTheory.bruhatDiag (h • g).1 = Algebra.KTheory.bruhatDiag g.1 := by
      rw [hsmul_cell]; exact (bruhatCoords_biUnip_smul h.1 h.2 g.1).2
    have h1 := hmem k k' hkk' hlt
    change Algebra.KTheory.bruhatDiag (h • g).1 k = Algebra.KTheory.bruhatDiag (h • g).1 k' at h1
    rwa [hb] at h1
  have : LocallyCompactSpace Uw := hUw_open.locallyCompactSpace
  have : ZeroDimensionalSpace Uw := zeroDimensionalSpace_subtype _
  let DU := Distribution.restrictOpen hUw_open D
  have hDU_zero : DU = 0 := by
    refine vanish_of_forall_fiber_biUnip ψ hψ_cont
      (Distribution.subtypeMulAction hUw_H) (Distribution.subtypeContinuousConstSMul hUw_H)
      (fun y ↦ by
        have heq : (fun h : H ↦ (Distribution.subtypeMulAction hUw_H).smul h y) =
            fun h ↦ ⟨⟨(h.1 : GL (Fin n) F) * y.1.1 * (h.2 : GL (Fin n) F)⁻¹, hOH h y.1.2⟩,
              by have h1 : (⟨_, hOH h y.1.2⟩ : bruhatCellSet F n w) = h • y.1 :=
                  Subtype.ext (hsmul_cell h y.1).symm
                 rw [h1]; exact hUw_H h y.2⟩ :=
          funext fun h ↦ Subtype.ext (Subtype.ext (hsmul_cell h y.1))
        rw [heq]
        exact (((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul
          ((continuous_subtype_val.comp continuous_snd).inv)).subtype_mk _ |>.subtype_mk _)
      (fun g ↦ Algebra.KTheory.bruhatDiag g.1.1)
      ((continuous_bruhatDiag_bruhatCellSet n w).comp continuous_subtype_val)
      (fun h y ↦ by
        change Algebra.KTheory.bruhatDiag ((h • y.1).1) = Algebra.KTheory.bruhatDiag y.1.1
        rw [hsmul_cell]; exact (bruhatCoords_biUnip_smul h.1 h.2 y.1.1).2)
      (fun d ⟨g₀, hg₀⟩ ↦ ?_) DU (hD.restrictOpen hUw_open hUw_H)
    have hnot : ¬ ∀ k k' : Fin n, k.1 + 1 = k'.1 → w k < w k' → d k = d k' := fun hc ↦ g₀.2 (by
      have hg' : Algebra.KTheory.bruhatDiag g₀.1.1 = d := hg₀
      change ConstOnRelevantBlocks w (Algebra.KTheory.bruhatDiag g₀.1.1)
      exact hg' ▸ hc)
    push Not at hnot
    obtain ⟨k, k', hkk', hw_lt, hdk⟩ := hnot
    have hw_step : (w k').1 = (w k).1 + 1 := hw.1 k k' hkk' hw_lt
    obtain ⟨a, ha_ne⟩ := hψ_ne
    have hden_ne : ((d k : F) / (d k' : F) - 1) ≠ 0 := sub_ne_zero.mpr fun h1 ↦
      hdk (Units.ext (div_eq_one_iff_eq (d k').ne_zero |>.mp h1))
    let c : F := a / ((d k : F) / (d k' : F) - 1)
    have hz₀_mem := (titsWeyl_diagGL_coords w d).1
    have hz₀_Uw : (⟨Algebra.KTheory.titsWeyl F n w * TauCeti.diagGL d, hz₀_mem⟩ :
        bruhatCellSet F n w) ∈ Uw := fun hc ↦ by
      have hc' : ConstOnRelevantBlocks w (Algebra.KTheory.bruhatDiag
          (Algebra.KTheory.titsWeyl F n w * TauCeti.diagGL d)) := hc
      rw [(titsWeyl_diagGL_coords w d).2] at hc'; exact hdk (hc' k k' hkk' hw_lt)
    let z₀ : (fun g : Uw ↦ Algebra.KTheory.bruhatDiag g.1.1) ⁻¹' {d} :=
      ⟨⟨⟨Algebra.KTheory.titsWeyl F n w * TauCeti.diagGL d, hz₀_mem⟩, hz₀_Uw⟩,
        (titsWeyl_diagGL_coords w d).2⟩
    refine ⟨z₀, fun z ↦ ?_, ?_⟩
    · obtain ⟨h, hh⟩ := bruhatFiber_transitive w d z.1.1.1 z.1.1.2 z.2
      exact ⟨h, Subtype.ext (Subtype.ext (Subtype.ext (by
        change (h • z₀.1.1).1 = z.1.1.1; rw [hsmul_cell]; exact hh)))⟩
    · obtain ⟨hstab, hchar, -⟩ := upperTransvection_conj_equivariant_witness w d ψ hkk' hw_lt c
      have hts : Algebra.KTheory.titsSign F n w k = Algebra.KTheory.titsSign F n w k' :=
        Algebra.KTheory.titsSign_eq_of_apply_adj F (l := w k) (l' := w k') hkk' hw_step.symm rfl rfl
      have hca : ((Algebra.KTheory.titsSign F n w k : F) *
          ((d k : F) * c * ((d k')⁻¹ : Fˣ)) *
          ((Algebra.KTheory.titsSign F n w k')⁻¹ : Fˣ)) - c = a := by
        rw [hts, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
        have h1 : (Algebra.KTheory.titsSign F n w k' : F) ≠ 0 :=
          (Algebra.KTheory.titsSign F n w k').ne_zero
        have hcomm : (Algebra.KTheory.titsSign F n w k' : F) * ((d k : F) * c * (d k' : F)⁻¹) *
            (Algebra.KTheory.titsSign F n w k' : F)⁻¹ = (d k : F) / (d k' : F) * c := by
          rw [div_eq_mul_inv, mul_assoc (Algebra.KTheory.titsSign F n w k' : F),
            mul_comm ((d k : F) * c * (d k' : F)⁻¹), ← mul_assoc,
            mul_inv_cancel₀ h1, one_mul]; ring
        rw [hcomm, ← sub_one_mul, show c = a / ((d k : F) / (d k' : F) - 1) from rfl,
          mul_div_cancel₀ a hden_ne]
      refine ⟨_, Subtype.ext (Subtype.ext (by
        change (_ • z₀.1.1).1 = z₀.1.1.1; rw [hsmul_cell]; exact hstab)), fun h1 ↦ ha_ne ?_⟩
      have hval := congrArg (fun x : ℂˣ ↦ (x : ℂ)) h1; rwa [hchar hw_step, hca] at hval
  obtain ⟨DZ, hDZ_eq, -⟩ := Distribution.existsUnique_of_vanish_open hUw_open D hDU_zero
  have hZ_H : ∀ (h : H) {z : bruhatCellSet F n w}, z ∈ Uwᶜ → h • z ∈ Uwᶜ := fun h z hz hmem ↦
    hz (by simpa only [inv_smul_smul] using hUw_H h⁻¹ hmem)
  have hDZ_eqv := Distribution.isEquivariant_of_extendClosed hUw_open.isClosed_compl hZ_H
    (hDZ_eq.symm ▸ hD)
  have hUw_ι : ιw '' Uw = Uw := by
    ext z; simp only [Set.mem_image, Uw, Zc, Set.mem_compl_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨y, hy, hyz⟩ ↦ hyz ▸ (mt (hconst_iff y).mp hy), fun hz ↦
      ⟨ιw z, fun hmem ↦ hz ((hconst_iff z).mp hmem), Subtype.ext (gkInvolution_involutive z.1)⟩⟩
  have hZc_ι : ιw '' Uwᶜ = Uwᶜ := by
    ext z; simp only [Set.mem_image, Set.mem_compl_iff]
    refine ⟨fun ⟨y, hy, hyz⟩ hzU ↦ hy (by
      have hinv : ιw z = y := by rw [← hyz]; exact Subtype.ext (gkInvolution_involutive y.1)
      rw [← hinv]; have hmem : ιw z ∈ ιw '' Uw := ⟨z, hzU, rfl⟩; rwa [hUw_ι] at hmem),
      fun hz ↦ ⟨ιw z, fun hmem ↦ hz (by
        have hmem' : ιw (ιw z) ∈ ιw '' Uw := ⟨ιw z, hmem, rfl⟩; rw [hUw_ι] at hmem'
        rwa [show ιw (ιw z) = z from Subtype.ext (gkInvolution_involutive z.1)] at hmem'),
        Subtype.ext (gkInvolution_involutive z.1)⟩⟩
  let ιZ : (↥Uwᶜ) ≃ₜ (↥Uwᶜ) :=
    Distribution.restrictSubtypeHomeo ιw (fun z ↦ Subtype.ext (gkInvolution_involutive z.1)) hZc_ι
  have hDZ_inv : Distribution.pushforward ιZ DZ = DZ := by
    have : LocallyCompactSpace (↥Uwᶜ) := hUw_open.isClosed_compl.locallyCompactSpace
    have : ZeroDimensionalSpace (↥Uwᶜ) := zeroDimensionalSpace_subtype _
    have hpZ_cont : Continuous (fun z : ↥Uwᶜ ↦ Algebra.KTheory.bruhatDiag z.1.1) :=
      (continuous_bruhatDiag_bruhatCellSet n w).comp continuous_subtype_val
    have hpZ_ι : ∀ z : ↥Uwᶜ,
        Algebra.KTheory.bruhatDiag (ιZ z).1.1 = Algebra.KTheory.bruhatDiag z.1.1 := fun z ↦ by
      have hconst : ConstOnRelevantBlocks w (Algebra.KTheory.bruhatDiag z.1.1) := not_not.mp z.2
      have hdg := hdiag_gk z.1; have hrun := (gkWeylInv_eq_self_of_isRelevantMonomial hw).2
      ext i; change (Algebra.KTheory.bruhatDiag (ιw z.1).1 i : F) = _; rw [hdg]
      obtain ⟨a, b, hia, hib, hra, hrb, hb, hinc⟩ := hrun i
      exact congrArg Units.val (const_on_run (Algebra.KTheory.bruhatDiag z.1.1) hconst hb hinc
        ⟨hra, hrb⟩ ⟨hia, hib⟩)
    have hstepZ : ∀ [MulAction H (↥Uwᶜ)] [ContinuousConstSMul H (↥Uwᶜ)],
        (∀ (h : H) (z : ↥Uwᶜ), (h • z).1 = h • z.1) →
        Distribution.IsEquivariant H (biUnipChar n ψ) DZ →
        Distribution.pushforward ιZ DZ = DZ := by
      intro _ _ hsmulZ hDZ'
      refine Distribution.pushforward_eq_self_of_fiber (B := Fin n → Fˣ) (F := ℂ)
        (biUnipChar n ψ) ιZ (fun z ↦ Subtype.ext (Subtype.ext (gkInvolution_involutive z.1.1)))
        (gkBiUnipAut F n) (fun h z ↦ Subtype.ext (Subtype.ext (by
          have h1 : (h • z).1.1 = (h.1 : GL (Fin n) F) * z.1.1 * (h.2 : GL (Fin n) F)⁻¹ := by
            rw [hsmulZ, hsmul_cell]
          have h2 : ((gkBiUnipAut F n h) • ιZ z).1.1 =
              ((gkBiUnipAut F n h).1 : GL (Fin n) F) * (ιZ z).1.1 *
                ((gkBiUnipAut F n h).2 : GL (Fin n) F)⁻¹ := by rw [hsmulZ, hsmul_cell]
          change gkInvolution (h • z).1.1 = ((gkBiUnipAut F n h) • ιZ z).1.1
          rw [h1, h2]; exact gkInvolution_biUnip_smul n h z.1.1)))
        (fun h ↦ biUnipChar_gkBiUnipAut n ψ h)
        (fun z : ↥Uwᶜ ↦ Algebra.KTheory.bruhatDiag z.1.1) hpZ_cont (fun h z ↦ by
          have h1 : (h • z).1.1 = (h.1 : GL (Fin n) F) * z.1.1 * (h.2 : GL (Fin n) F)⁻¹ := by
            rw [hsmulZ, hsmul_cell]
          rw [h1]; exact (bruhatCoords_biUnip_smul h.1 h.2 z.1.1).2)
        hpZ_ι (fun d Dfib hDfib_eq hDfib_anti ↦ ?_) DZ hDZ'
      by_cases hne : ((fun z : ↥Uwᶜ ↦ Algebra.KTheory.bruhatDiag z.1.1) ⁻¹' {d}).Nonempty
      · obtain ⟨z_sample, hz_eq⟩ := hne
        have hd_const : ConstOnRelevantBlocks w d := by rw [← hz_eq]; exact not_not.mp z_sample.2
        let w0 : bruhatCellSet F n w :=
          ⟨Algebra.KTheory.titsWeyl F n w * TauCeti.diagGL d, (titsWeyl_diagGL_coords w d).1⟩
        have hw0_mem : w0 ∈ Uwᶜ := fun hc ↦ hc (by
          change ConstOnRelevantBlocks w (Algebra.KTheory.bruhatDiag w0.1)
          simpa [w0, (titsWeyl_diagGL_coords w d).2] using hd_const)
        let z₀ : ((fun z : ↥Uwᶜ ↦ Algebra.KTheory.bruhatDiag z.1.1) ⁻¹' {d}) :=
          ⟨⟨w0, hw0_mem⟩, (titsWeyl_diagGL_coords w d).2⟩
        have hιz₀ : (⟨ιZ z₀.1, by
            change Algebra.KTheory.bruhatDiag (ιZ z₀.1).1.1 = d
            exact (hpZ_ι z₀.1).trans z₀.2⟩ : ((fun z : ↥Uwᶜ ↦
              Algebra.KTheory.bruhatDiag z.1.1) ⁻¹' {d})) = z₀ :=
          Subtype.ext (Subtype.ext (Subtype.ext (gkInvolution_fixed_of_relevant hw hd_const)))
        have hZ_closed := (isClosed_singleton (x := d)).preimage hpZ_cont
        have : LocallyCompactSpace ((fun z : ↥Uwᶜ ↦ Algebra.KTheory.bruhatDiag z.1.1) ⁻¹' {d}) :=
          hZ_closed.locallyCompactSpace
        have : ZeroDimensionalSpace ((fun z : ↥Uwᶜ ↦ Algebra.KTheory.bruhatDiag z.1.1) ⁻¹' {d}) :=
          zeroDimensionalSpace_subtype _
        let Fib := ((fun z : ↥Uwᶜ ↦ Algebra.KTheory.bruhatDiag z.1.1) ⁻¹' {d})
        have hact_fib : ∀ [m : MulAction H Fib]
            (_ : ∀ (h : H) (z : Fib), (h • z).1.1.1 = (h.1 : GL (Fin n) F) * z.1.1.1 *
              (h.2 : GL (Fin n) F)⁻¹) (z : Fib), Continuous (fun h : H ↦ h • z) :=
          fun {_} hsmulF z ↦ by
            have heq : (fun h : H ↦ h • z) = fun h ↦ ⟨⟨⟨(h.1 : GL (Fin n) F) * z.1.1.1 *
                (h.2 : GL (Fin n) F)⁻¹, hOH h z.1.1.2⟩, by
                  have h1 : (⟨_, hOH h z.1.1.2⟩ : bruhatCellSet F n w) = h • z.1.1 :=
                    Subtype.ext (hsmul_cell h z.1.1).symm
                  rw [h1]; exact hZ_H h z.1.2⟩, by
                  change Algebra.KTheory.bruhatDiag
                    ((h.1 : GL (Fin n) F) * z.1.1.1 * (h.2 : GL (Fin n) F)⁻¹) = d
                  have hz2 : Algebra.KTheory.bruhatDiag z.1.1.1 = d := z.2
                  rw [(bruhatCoords_biUnip_smul h.1 h.2 z.1.1.1).2, hz2]⟩ :=
              funext fun h ↦ Subtype.ext (Subtype.ext (Subtype.ext (hsmulF h z)))
            rw [heq]
            exact ((((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul
              ((continuous_subtype_val.comp continuous_snd).inv)).subtype_mk _ |>.subtype_mk _
              |>.subtype_mk _)
        have hmain : ∀ [m : MulAction H Fib] [ContinuousConstSMul H Fib]
            [MeasurableSpace H] [BorelSpace H]
            (_ : ∀ (h : H) (z : Fib), (h • z).1.1.1 = (h.1 : GL (Fin n) F) * z.1.1.1 *
              (h.2 : GL (Fin n) F)⁻¹),
            Distribution.IsEquivariant H (biUnipChar n ψ) Dfib → Dfib = 0 := by
          intro _ _ _ _ hsmulF hDF
          have hS_closed : IsClosed ((MulAction.stabilizer H z₀ : Subgroup H) : Set H) :=
            isClosed_eq (hact_fib hsmulF z₀) continuous_const
          have : LocallyCompactSpace (MulAction.stabilizer H z₀) := hS_closed.locallyCompactSpace
          let ιFib : Fib ≃ₜ Fib :=
            { toFun := fun z ↦ ⟨ιZ z.1, (hpZ_ι z.1).trans z.2⟩
              invFun := fun z ↦ ⟨ιZ z.1, (hpZ_ι z.1).trans z.2⟩
              left_inv := fun z ↦ Subtype.ext (Subtype.ext (Subtype.ext
                (gkInvolution_involutive z.1.1.1)))
              right_inv := fun z ↦ Subtype.ext (Subtype.ext (Subtype.ext
                (gkInvolution_involutive z.1.1.1)))
              continuous_toFun := (ιZ.continuous.comp continuous_subtype_val).subtype_mk _
              continuous_invFun := (ιZ.continuous.comp continuous_subtype_val).subtype_mk _ }
          exact vanish_antiInvariant_equivariant_of_fixed_point (Measure.haar : Measure H)
            (fun g ↦ continuous_const_smul g) (hact_fib hsmulF) z₀
            (fun z ↦ by
              obtain ⟨h, hh⟩ := bruhatFiber_transitive w d z.1.1.1 z.1.1.2 z.2
              exact ⟨h, Subtype.ext (Subtype.ext (Subtype.ext (by rw [hsmulF]; exact hh)))⟩)
            (Measure.haar : Measure (MulAction.stabilizer H z₀))
            (biUnipChar n ψ) (continuous_biUnipChar n ψ hψ_cont) ιFib hιz₀
            (gkBiUnipAut F n) (continuous_gkBiUnipAut n)
            (fun h ↦ Prod.ext (Subtype.ext (PadicGL.antiDiagInvTranspose_involutive _))
              (Subtype.ext (PadicGL.antiDiagInvTranspose_involutive _)))
            (fun h z ↦ Subtype.ext (Subtype.ext (Subtype.ext (by
              have hL : (h • z).1.1.1 = (h.1 : GL (Fin n) F) * z.1.1.1 * (h.2 : GL (Fin n) F)⁻¹ :=
                hsmulF h z
              have hR : (gkBiUnipAut F n h • ιFib z).1.1.1 =
                  ((gkBiUnipAut F n h).1 : GL (Fin n) F) * (ιZ z.1).1.1 *
                    ((gkBiUnipAut F n h).2 : GL (Fin n) F)⁻¹ := hsmulF _ _
              change gkInvolution (h • z).1.1.1 = (gkBiUnipAut F n h • ιFib z).1.1.1
              rw [hL, hR]; exact gkInvolution_biUnip_smul n h z.1.1.1))))
            (fun h ↦ biUnipChar_gkBiUnipAut n ψ h) Dfib hDF hDfib_anti
        have hFibH : ∀ (h : H) {z : ↥Uwᶜ}, z ∈ Fib → h • z ∈ Fib := fun h z hz ↦ by
          change Algebra.KTheory.bruhatDiag (h • z).1.1 = d
          have h1 : (h • z).1.1 = (h.1 : GL (Fin n) F) * z.1.1 * (h.2 : GL (Fin n) F)⁻¹ := by
            rw [hsmulZ, hsmul_cell]
          rw [h1, (bruhatCoords_biUnip_smul h.1 h.2 z.1.1).2]; exact hz
        let mFib := Distribution.subtypeMulAction hFibH
        exact @hmain mFib (Distribution.subtypeContinuousConstSMul hFibH) (borel H)
          (@BorelSpace.mk H _ (borel H) rfl) (fun h z ↦ by
            have hz1 : ((mFib.smul h z).1 : ↥Uwᶜ) = h • z.1 := rfl
            change ((mFib.smul h z).1.1.1 : GL (Fin n) F) = _
            rw [hz1, hsmulZ, hsmul_cell]) hDfib_eq
      · refine LinearMap.ext fun f ↦ ?_
        have h0 : f = 0 := DFunLike.ext _ _ fun z ↦ False.elim (hne ⟨z.1, z.2⟩)
        rw [h0, map_zero, LinearMap.zero_apply]
    exact @hstepZ (Distribution.subtypeMulAction hZ_H)
      (Distribution.subtypeContinuousConstSMul hZ_H) (fun _ _ ↦ rfl) hDZ_eqv
  have hpush_ext : Distribution.extendClosed hUw_open.isClosed_compl
      (Distribution.pushforward ιZ DZ) = Distribution.pushforward ιw D := LinearMap.ext fun f ↦ by
    have hcomm : SchwartzBruhat.restrictClosed hUw_open.isClosed_compl
        (SchwartzBruhat.compHomeomorph ιw f) = SchwartzBruhat.compHomeomorph ιZ
          (SchwartzBruhat.restrictClosed hUw_open.isClosed_compl f) := DFunLike.ext _ _ fun _ ↦ rfl
    rw [Distribution.extendClosed_apply, Distribution.pushforward_apply, ← hcomm,
      ← Distribution.extendClosed_apply (k := ℂ) hUw_open.isClosed_compl, hDZ_eq,
      Distribution.pushforward_apply]
  rw [hDZ_inv, hDZ_eq] at hpush_ext; exact hpush_ext.symm

private lemma gkInvolution_bruhatCell_irrelevant_eq {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    (ψ : AddChar F ℂ) (hψ_cont : Continuous ψ) (hψ_ne : ∃ a : F, ψ a ≠ 1)
    (w : Equiv.Perm (Fin n)) (hw : ¬ IsRelevantMonomial w)
    [MulAction (AutomorphicForm.maxUnipotentSubgroup F n ×
      AutomorphicForm.maxUnipotentSubgroup F n) (bruhatCellSet F n w)]
    [ContinuousConstSMul (AutomorphicForm.maxUnipotentSubgroup F n ×
      AutomorphicForm.maxUnipotentSubgroup F n) (bruhatCellSet F n w)]
    (hsmul_cell : ∀ (h : AutomorphicForm.maxUnipotentSubgroup F n ×
        AutomorphicForm.maxUnipotentSubgroup F n) (x : bruhatCellSet F n w),
      (h • x).1 = (h.1 : GL (Fin n) F) * x.1 * (h.2 : GL (Fin n) F)⁻¹)
    (hOH : ∀ (h : AutomorphicForm.maxUnipotentSubgroup F n ×
        AutomorphicForm.maxUnipotentSubgroup F n) {x : GL (Fin n) F},
      x ∈ bruhatCellSet F n w →
      (h.1 : GL (Fin n) F) * x * (h.2 : GL (Fin n) F)⁻¹ ∈ bruhatCellSet F n w)
    (D : Distribution (bruhatCellSet F n w) ℂ)
    (hD : Distribution.IsEquivariant (AutomorphicForm.maxUnipotentSubgroup F n ×
      AutomorphicForm.maxUnipotentSubgroup F n) (biUnipChar n ψ) D) : D = 0 := by
  let H := AutomorphicForm.maxUnipotentSubgroup F n × AutomorphicForm.maxUnipotentSubgroup F n
  have := nontrivial_units_of_localField_gk F; have := zeroDimensionalSpace_gl F n
  have := PaperLib.ZelevinskyLanglands.instT2SpaceGL (F := F) n
  have := PaperLib.ZelevinskyLanglands.instLocallyCompactSpaceGL (F := F) n
  have : LocallyCompactSpace (bruhatCellSet F n w) :=
    (isLocallyClosed_bruhatCellSet n w).locallyCompactSpace
  have : ZeroDimensionalSpace (bruhatCellSet F n w) := zeroDimensionalSpace_subtype _
  refine vanish_of_forall_fiber_biUnip ψ hψ_cont _ _ (fun y ↦ by
      have heq : (fun h : H ↦ SMul.smul h y) = fun h ↦
          ⟨(h.1 : GL (Fin n) F) * y.1 * (h.2 : GL (Fin n) F)⁻¹, hOH h y.2⟩ :=
        funext fun h ↦ Subtype.ext (hsmul_cell h y)
      change Continuous (fun h : H ↦ SMul.smul h y); rw [heq]
      exact (((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul
        ((continuous_subtype_val.comp continuous_snd).inv)).subtype_mk _)
    (fun g : bruhatCellSet F n w ↦ Algebra.KTheory.bruhatDiag g.1)
    (continuous_bruhatDiag_bruhatCellSet n w)
    (fun h y ↦ by
      change Algebra.KTheory.bruhatDiag (h • y).1 = Algebra.KTheory.bruhatDiag y.1
      rw [hsmul_cell]; exact (bruhatCoords_biUnip_smul h.1 h.2 y.1).2)
    (fun d _ ↦ ?_) D hD
  let z₀ : (fun g : bruhatCellSet F n w ↦ Algebra.KTheory.bruhatDiag g.1) ⁻¹' {d} :=
    ⟨⟨Algebra.KTheory.titsWeyl F n w * TauCeti.diagGL d, (titsWeyl_diagGL_coords w d).1⟩,
      (titsWeyl_diagGL_coords w d).2⟩
  refine ⟨z₀, fun z ↦ ?_, ?_⟩
  · obtain ⟨h, hh⟩ := bruhatFiber_transitive w d z.1.1 z.1.2 z.2
    exact ⟨h, Subtype.ext (Subtype.ext (by change (h • z₀.1).1 = z.1.1; rw [hsmul_cell]; exact hh))⟩
  · obtain ⟨a, ha_ne⟩ := hψ_ne
    have hw' : ¬ ((∀ k k' : Fin n, k.1 + 1 = k'.1 → w k < w k' → (w k').1 = (w k).1 + 1) ∧
        (∀ l l' : Fin n, l.1 + 1 = l'.1 → w.symm l < w.symm l' →
          (w.symm l').1 = (w.symm l).1 + 1)) := hw
    rw [not_and_or] at hw'; push Not at hw'
    rcases hw' with ⟨k, k', hkk', hw_lt, hne⟩ | ⟨l, l', hll', hw_lt, hne⟩
    · obtain ⟨hstab, -, hchar⟩ := upperTransvection_conj_equivariant_witness w d ψ hkk' hw_lt (-a)
      refine ⟨_, Subtype.ext (by
        change ((_ : H) • z₀.1).1 = z₀.1.1; rw [hsmul_cell]; exact hstab), fun h1 ↦ ha_ne ?_⟩
      have hval := congrArg (fun x : ℂˣ ↦ (x : ℂ)) h1
      rw [hchar hne, neg_neg] at hval; exact hval
    · obtain ⟨hstab, hchar⟩ :=
        upperTransvection_inv_conj_equivariant_witness w d ψ hll' hw_lt hne a
      refine ⟨_, Subtype.ext (by
        change ((_ : H) • z₀.1).1 = z₀.1.1; rw [hsmul_cell]; exact hstab), fun h1 ↦ ha_ne ?_⟩
      have hval := congrArg (fun x : ℂˣ ↦ (x : ℂ)) h1; rw [hchar] at hval; exact hval

/-- **Gelfand–Kazhdan Involution Theorem (1975)**: every `(N_n × N_n, ψ_n⁻¹ ⊗ ψ_n)`-equivariant
distribution on `GL (Fin n) F` over a non-Archimedean local field `F` (with nontrivial continuous
additive character `ψ`) is invariant under the Gelfand–Kazhdan anti-involution
`gkInvolutionHomeo F n`. -/
theorem biEquivariant_gkInvolution_eq {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ)
    (ψ : AddChar F ℂ) (hψ_cont : Continuous ψ) (hψ_ne : ∃ a : F, ψ a ≠ 1)
    (T : Distribution (GL (Fin n) F) ℂ)
    (hT : @Distribution.IsEquivariant (GL (Fin n) F) ℂ _ _
      (AutomorphicForm.maxUnipotentSubgroup F n × AutomorphicForm.maxUnipotentSubgroup F n) _
      (biUnipMulAction F n) (biUnipContinuousConstSMul F n) (biUnipChar n ψ) T) :
    Distribution.pushforward (gkInvolutionHomeo F n) T = T := by
  classical
  have := nontrivial_units_of_localField_gk F; have := zeroDimensionalSpace_gl F n
  have := PaperLib.ZelevinskyLanglands.instT2SpaceGL (F := F) n
  have := PaperLib.ZelevinskyLanglands.instLocallyCompactSpaceGL (F := F) n
  have hmain_act : ∀ [MulAction (AutomorphicForm.maxUnipotentSubgroup F n ×
        AutomorphicForm.maxUnipotentSubgroup F n) (GL (Fin n) F)]
      [ContinuousConstSMul (AutomorphicForm.maxUnipotentSubgroup F n ×
        AutomorphicForm.maxUnipotentSubgroup F n) (GL (Fin n) F)],
      (∀ (h : AutomorphicForm.maxUnipotentSubgroup F n ×
        AutomorphicForm.maxUnipotentSubgroup F n) (x : GL (Fin n) F),
        h • x = (h.1 : GL (Fin n) F) * x * (h.2 : GL (Fin n) F)⁻¹) →
      Distribution.IsEquivariant (AutomorphicForm.maxUnipotentSubgroup F n ×
        AutomorphicForm.maxUnipotentSubgroup F n) (biUnipChar n ψ) T →
      Distribution.pushforward (gkInvolutionHomeo F n) T = T := by
    intro _ _ hsmul_GL hT'
    let H := AutomorphicForm.maxUnipotentSubgroup F n × AutomorphicForm.maxUnipotentSubgroup F n
    have hOH : ∀ (w : Equiv.Perm (Fin n)) (h : H) {x : GL (Fin n) F},
        x ∈ bruhatCellSet F n w → h • x ∈ bruhatCellSet F n w := fun w h x hx ↦ by
      rw [hsmul_GL]; exact (bruhatCoords_biUnip_smul h.1 h.2 x).1.trans hx
    let σ : Equiv.Perm (Equiv.Perm (Fin n)) :=
      ⟨gkWeylInv, gkWeylInv, gkWeylInv_involutive, gkWeylInv_involutive⟩
    refine Distribution.pushforward_eq_self_of_stratification (F := ℂ) (by norm_num)
      (biUnipChar n ψ) (gkInvolutionHomeo F n) gkInvolution_involutive (gkBiUnipAut F n)
      (fun h x ↦ by rw [hsmul_GL, hsmul_GL]; exact gkInvolution_biUnip_smul n h x)
      (fun h ↦ biUnipChar_gkBiUnipAut n ψ h) (bruhatCellSet F n)
      (fun w₁ w₂ hne ↦ Set.disjoint_left.mpr fun x h₁ h₂ ↦ hne (h₁.symm.trans h₂))
      (by ext g; simp only [Set.mem_iUnion, Set.mem_univ, mem_bruhatCellSet_iff]
          exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨_, rfl⟩⟩)
      (fun w ↦ ⟨Algebra.KTheory.titsWeyl F n w, by
        have h := (titsWeyl_diagGL_coords (F := F) w 1).1
        rwa [TauCeti.diagGL.map_one, mul_one] at h⟩)
      (fun w ↦ isLocallyClosed_bruhatCellSet n w)
      (fun w₁ w₂ hne ↦ bruhatCellSet_frontier n w₁ w₂ hne)
      hOH σ (fun w ↦ gkInvolution_bruhatCellSet w) (fun w ↦ ?_) T hT'
    by_cases hw : IsRelevantMonomial w
    · refine Or.inr ⟨(gkWeylInv_eq_self_of_isRelevantMonomial hw).1, fun D hD ↦ ?_⟩
      exact @gkInvolution_bruhatCell_relevant_eq F _ _ _ _ _ ψ hψ_cont hψ_ne w hw
        (Distribution.subtypeMulAction (hOH w)) (Distribution.subtypeContinuousConstSMul (hOH w))
        (fun h x ↦ hsmul_GL h x.1) (fun h x hx ↦ by rw [← hsmul_GL]; exact hOH w h hx) D hD _
    · refine Or.inl fun D hD ↦ ?_
      exact @gkInvolution_bruhatCell_irrelevant_eq F _ _ _ _ _ ψ hψ_cont hψ_ne w hw
        (Distribution.subtypeMulAction (hOH w)) (Distribution.subtypeContinuousConstSMul (hOH w))
        (fun h x ↦ hsmul_GL h x.1) (fun h x hx ↦ by rw [← hsmul_GL]; exact hOH w h hx) D hD
  exact @hmain_act (biUnipMulAction F n) (biUnipContinuousConstSMul F n) (fun _ _ ↦ rfl) hT

private example {F : Type u} [Field F] (a b c : Fˣ) (hbc : b ≠ c) :
    let w : Equiv.Perm (Fin 3) := Equiv.mk ![2, 0, 1] ![1, 2, 0]
      (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
    IsRelevantMonomial w ∧ ¬ IsRelevantMonomial (Equiv.swap (1 : Fin 3) 2) ∧
      ConstOnRelevantBlocks w ![a, b, b] ∧ ¬ ConstOnRelevantBlocks w ![a, b, c] ∧
      gkInvolution (Algebra.KTheory.titsWeyl F 3 w * TauCeti.diagGL ![a, b, b]) =
        Algebra.KTheory.titsWeyl F 3 w * TauCeti.diagGL ![a, b, b] := by
  let w : Equiv.Perm (Fin 3) := Equiv.mk ![2, 0, 1] ![1, 2, 0]
    (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
  have hw : IsRelevantMonomial w :=
    ⟨fun k k' hkk' hlt ↦ by fin_cases k <;> fin_cases k' <;> simp_all [w],
     fun l l' hll' hlt ↦ by fin_cases l <;> fin_cases l' <;> simp_all [w]⟩
  have hnot_rel : ¬ IsRelevantMonomial (Equiv.swap (1 : Fin 3) 2) := by
    rintro ⟨h, _⟩
    have hlt : Equiv.swap (1 : Fin 3) 2 0 < Equiv.swap (1 : Fin 3) 2 1 := by decide
    have heq := h 0 1 rfl hlt; revert heq; decide
  exact ⟨hw, hnot_rel, fun k k' hkk' hlt ↦ by fin_cases k <;> fin_cases k' <;> simp_all [w],
    fun h ↦ hbc (h 1 2 rfl (by decide)), gkInvolution_fixed_of_relevant hw fun k k' hkk' hlt ↦ by
      fin_cases k <;> fin_cases k' <;> simp_all [w]⟩

end BruhatStratificationAndGK

end PaperLib.RepresentationTheory.Padic.GelfandKazhdanWhittaker
