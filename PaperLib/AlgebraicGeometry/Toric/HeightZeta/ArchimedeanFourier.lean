module

public import PaperLib.AlgebraicGeometry.Toric.HeightZeta.FanGeometry
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import PaperLib.Geometry.Toric.SimplicialCone
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Archimedean Fourier Transform and Wall-Pairing Cancellation

For a regular complete fan `Φ` in an integral lattice `i : N →+ V` equipped with a `ℤ`-basis
`b : Module.Basis (Fin m) ℤ N`, this module defines the shifted ray linear forms
`toricRayShift Φ b s t ρ = s + 2πi ⟨t, v_ρ⟩` and the explicit archimedean Fourier transform
`toricArchimedeanFourier Φ b s t = ∑_σ ∏_{ρ ≤ σ} (toricRayShift Φ b s t ρ)⁻¹`, proves their
holomorphy and continuity away from ray hyperplanes, and establishes the exact codimension-1
wall-pairing cancellation identity across adjacent maximal cones.

## Main declarations

- `PaperLib.AlgebraicGeometry.Toric.mem_support_of_isComplete`: support membership for complete
  fans.
- `PaperLib.AlgebraicGeometry.Toric.toricRayShift`, `toricRayShift_def`, `toricRayShift_re_ofReal`,
  `toricRayShift_im_ofReal`, `toricRayShift_re_add_im_smul`, `toricRayShift_im_add_im_smul`,
  `toricRayShift_sub_one`: shifted ray linear forms.
- `PaperLib.AlgebraicGeometry.Toric.toricArchimedeanFourier`, `toricArchimedeanFourier_def`,
  `differentiableOn_toricArchimedeanFourier_comp`,
  `continuous_toricArchimedeanFourier_of_ne_zero`: archimedean Fourier transform, holomorphy,
  and continuity.
- `PaperLib.AlgebraicGeometry.Toric.mul_toricArchimedeanFourier_eq_wall_pairing`: exact wall-pairing
  cancellation identity.

All results are proved under standard Lean axioms.
-/

public section

namespace PaperLib.AlgebraicGeometry.Toric

open TauCeti.Toric Complex Filter Topology
open scoped BigOperators Real

universe u v

variable {N : Type u} {V : Type v} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-! ### 1. Support Membership and Shifted Ray Linear Forms -/

/-- Every vector in `V` belongs to the support of a complete fan `Φ`. -/
theorem mem_support_of_isComplete {Φ : Fan i} (hcomp : Φ.IsComplete) (y : V) :
    y ∈ Φ.support := by
  obtain ⟨σ, hσ, hyσ⟩ := Φ.isComplete_iff.1 hcomp y
  exact Φ.subset_support hσ hyσ

/-- The complex shifted ray linear form `s + 2πi ∑ j, t j * (rayCoordVec Φ b ρ j)` attached to a
ray `ρ` of a fan `Φ` with respect to a `ℤ`-basis `b` of `N`. -/
noncomputable def toricRayShift (Φ : Fan i) {m : ℕ} (b : Module.Basis (Fin m) ℤ N)
    (s : ℂ) (t : Fin m → ℂ) (ρ : Φ.Ray) : ℂ :=
  s + 2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin m, t j * (rayCoordVec Φ b ρ j : ℂ)

/-- Definitional unfolding of `toricRayShift`. -/
theorem toricRayShift_def (Φ : Fan i) {m : ℕ} (b : Module.Basis (Fin m) ℤ N)
    (s : ℂ) (t : Fin m → ℂ) (ρ : Φ.Ray) :
    toricRayShift Φ b s t ρ =
      s + 2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin m, t j * (rayCoordVec Φ b ρ j : ℂ) := by rfl

/-- The real part of `toricRayShift` at a real frequency vector `x` equals `s.re`. -/
@[simp]
theorem toricRayShift_re_ofReal (Φ : Fan i) {m : ℕ} (b : Module.Basis (Fin m) ℤ N)
    (s : ℂ) (x : Fin m → ℝ) (ρ : Φ.Ray) :
    (toricRayShift Φ b s (fun j ↦ (x j : ℂ)) ρ).re = s.re := by
  rw [toricRayShift_def, show (∑ j : Fin m, (x j : ℂ) * (rayCoordVec Φ b ρ j : ℂ)) =
    ((∑ j : Fin m, x j * rayCoordVec Φ b ρ j : ℝ) : ℂ) by push_cast; rfl]
  simp [Complex.add_re, Complex.mul_re]

/-- The imaginary part of `toricRayShift` at a real frequency vector `x`. -/
@[simp]
theorem toricRayShift_im_ofReal (Φ : Fan i) {m : ℕ} (b : Module.Basis (Fin m) ℤ N)
    (s : ℂ) (x : Fin m → ℝ) (ρ : Φ.Ray) :
    (toricRayShift Φ b s (fun j ↦ (x j : ℂ)) ρ).im =
      s.im + 2 * Real.pi * ∑ j : Fin m, x j * rayCoordVec Φ b ρ j := by
  rw [toricRayShift_def, show (∑ j : Fin m, (x j : ℂ) * (rayCoordVec Φ b ρ j : ℂ)) =
    ((∑ j : Fin m, x j * rayCoordVec Φ b ρ j : ℝ) : ℂ) by push_cast; rfl]
  simp [Complex.add_im, Complex.mul_im]

/-- The real part of `toricRayShift` at a complex frequency vector `x + i y`. -/
@[simp]
theorem toricRayShift_re_add_im_smul (Φ : Fan i) {m : ℕ} (b : Module.Basis (Fin m) ℤ N)
    (s : ℂ) (x y : Fin m → ℝ) (ρ : Φ.Ray) :
    (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) ρ).re =
      s.re - 2 * Real.pi * ∑ j : Fin m, y j * rayCoordVec Φ b ρ j := by
  rw [toricRayShift_def]
  have hsum : (∑ j : Fin m, ((x j : ℂ) + (y j : ℂ) * Complex.I) * (rayCoordVec Φ b ρ j : ℂ)) =
      ((∑ j : Fin m, x j * rayCoordVec Φ b ρ j : ℝ) : ℂ) +
        ((∑ j : Fin m, y j * rayCoordVec Φ b ρ j : ℝ) : ℂ) * Complex.I := by
    simp only [add_mul, Finset.sum_add_distrib, mul_right_comm _ Complex.I, ← Finset.sum_mul]
    push_cast; rfl
  rw [hsum]; simp [Complex.add_re, Complex.mul_re]; ring

/-- The imaginary part of `toricRayShift` at a complex frequency vector `x + i y`. -/
@[simp]
theorem toricRayShift_im_add_im_smul (Φ : Fan i) {m : ℕ} (b : Module.Basis (Fin m) ℤ N)
    (s : ℂ) (x y : Fin m → ℝ) (ρ : Φ.Ray) :
    (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) ρ).im =
      s.im + 2 * Real.pi * ∑ j : Fin m, x j * rayCoordVec Φ b ρ j := by
  rw [toricRayShift_def]
  have hsum : (∑ j : Fin m, ((x j : ℂ) + (y j : ℂ) * Complex.I) * (rayCoordVec Φ b ρ j : ℂ)) =
      ((∑ j : Fin m, x j * rayCoordVec Φ b ρ j : ℝ) : ℂ) +
        ((∑ j : Fin m, y j * rayCoordVec Φ b ρ j : ℝ) : ℂ) * Complex.I := by
    simp only [add_mul, Finset.sum_add_distrib, mul_right_comm _ Complex.I, ← Finset.sum_mul]
    push_cast; rfl
  rw [hsum]; simp [Complex.add_im, Complex.mul_im]

/-- Subtracting `1` from `toricRayShift` shifts the spectral parameter `s` to `s - 1`. -/
theorem toricRayShift_sub_one (Φ : Fan i) {m : ℕ} (b : Module.Basis (Fin m) ℤ N)
    (s : ℂ) (t : Fin m → ℂ) (ρ : Φ.Ray) :
    toricRayShift Φ b s t ρ - 1 =
      (s - 1) + 2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin m, t j * (rayCoordVec Φ b ρ j : ℂ) := by
  rw [toricRayShift_def]; ring

/-! ### 2. Archimedean Fourier Transform: Definition, Holomorphy, and Continuity -/

/-- The explicit archimedean Fourier transform of `y ↦ exp (-s * ψ_{-K}(y))` for a fan `Φ` with
respect to a `ℤ`-basis `b` of `N`:
`∑_{σ maximal} ∏_{ρ ≤ σ} (toricRayShift Φ b s t ρ)⁻¹`. -/
noncomputable def toricArchimedeanFourier (Φ : Fan i) {m : ℕ} (b : Module.Basis (Fin m) ℤ N)
    (s : ℂ) (t : Fin m → ℂ) : ℂ :=
  ∑ᶠ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ},
    ∏ᶠ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1}, (toricRayShift Φ b s t ρ.1)⁻¹

/-- Definitional unfolding of `toricArchimedeanFourier`. -/
theorem toricArchimedeanFourier_def (Φ : Fan i) {m : ℕ} (b : Module.Basis (Fin m) ℤ N)
    (s : ℂ) (t : Fin m → ℂ) :
    toricArchimedeanFourier Φ b s t =
      ∑ᶠ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ},
        ∏ᶠ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1}, (toricRayShift Φ b s t ρ.1)⁻¹ := by rfl

private lemma finite_maximalFanCone (Φ : Fan i) :
    Finite {σ : PointedCone ℝ V // Φ.IsMaximalCone σ} :=
  Finite.of_injective (fun σ ↦ (⟨σ.1, (Φ.isMaximalCone_iff.mp σ.2).1⟩ : Φ.cones))
    fun _ _ h ↦ Subtype.ext (congrArg (fun x : Φ.cones ↦ x.1) h)

private lemma differentiableOn_finset_prod' {ι : Type*} {s : Finset ι} {Ω : Set ℂ}
    {g : ι → ℂ → ℂ} (hg : ∀ a ∈ s, DifferentiableOn ℂ (g a) Ω) :
    DifferentiableOn ℂ (fun w ↦ ∏ a ∈ s, g a w) Ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using differentiableOn_const (1 : ℂ)
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    {g : ι → α → ℂ} (hg : ∀ a ∈ s, Continuous (g a)) : Continuous (fun x ↦ ∑ a ∈ s, g a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma continuous_finset_prod' {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    {g : ι → α → ℂ} (hg : ∀ a ∈ s, Continuous (g a)) : Continuous (fun x ↦ ∏ a ∈ s, g a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

/-- Holomorphy of `toricArchimedeanFourier` composed with holomorphic functions `f` and `g` on any
set `Ω : Set ℂ` avoiding all ray hyperplanes `toricRayShift = 0`. -/
theorem differentiableOn_toricArchimedeanFourier_comp (Φ : Fan i) {m : ℕ}
    (b : Module.Basis (Fin m) ℤ N) {Ω : Set ℂ} {f : ℂ → ℂ} {g : ℂ → Fin m → ℂ}
    (hf : DifferentiableOn ℂ f Ω) (hg : ∀ j, DifferentiableOn ℂ (fun w ↦ g w j) Ω)
    (hzero : ∀ w ∈ Ω, ∀ ρ : Φ.Ray, toricRayShift Φ b (f w) (g w) ρ ≠ 0) :
    DifferentiableOn ℂ (fun w ↦ toricArchimedeanFourier Φ b (f w) (g w)) Ω := by
  have : Finite {σ : PointedCone ℝ V // Φ.IsMaximalCone σ} := finite_maximalFanCone Φ
  let _ : Fintype {σ : PointedCone ℝ V // Φ.IsMaximalCone σ} := Fintype.ofFinite _
  have heq : (fun w ↦ toricArchimedeanFourier Φ b (f w) (g w)) =
      fun w ↦ ∑ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ},
        ∏ᶠ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1}, (toricRayShift Φ b (f w) (g w) ρ.1)⁻¹ :=
    funext fun w ↦ by rw [toricArchimedeanFourier_def, finsum_eq_sum_of_fintype]
  rw [heq]
  refine DifferentiableOn.fun_sum fun σ _ ↦ ?_
  let _ : Fintype {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1} := Fintype.ofFinite _
  have hprod : (fun w ↦ ∏ᶠ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1},
        (toricRayShift Φ b (f w) (g w) ρ.1)⁻¹) =
      fun w ↦ ∏ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1}, (toricRayShift Φ b (f w) (g w) ρ.1)⁻¹ :=
    funext fun w ↦ finprod_eq_prod_of_fintype _
  rw [hprod]
  refine differentiableOn_finset_prod' fun ρ _ ↦ DifferentiableOn.inv ?_ fun w hw ↦ hzero w hw ρ.1
  exact hf.add ((differentiableOn_const _).mul
    (DifferentiableOn.fun_sum fun j _ ↦ (hg j).mul (differentiableOn_const _)))

/-- Continuity of `toricArchimedeanFourier` composed with continuous maps `f` and `g` avoiding all
ray hyperplanes `toricRayShift = 0`. -/
theorem continuous_toricArchimedeanFourier_of_ne_zero {α : Type*} [TopologicalSpace α]
    (Φ : Fan i) {m : ℕ} (b : Module.Basis (Fin m) ℤ N) {f : α → ℂ} {g : α → Fin m → ℂ}
    (hf : Continuous f) (hg : ∀ j, Continuous (fun a ↦ g a j))
    (hzero : ∀ a : α, ∀ ρ : Φ.Ray, toricRayShift Φ b (f a) (g a) ρ ≠ 0) :
    Continuous (fun a ↦ toricArchimedeanFourier Φ b (f a) (g a)) := by
  have : Finite {σ : PointedCone ℝ V // Φ.IsMaximalCone σ} := finite_maximalFanCone Φ
  let _ : Fintype {σ : PointedCone ℝ V // Φ.IsMaximalCone σ} := Fintype.ofFinite _
  have heq : (fun a ↦ toricArchimedeanFourier Φ b (f a) (g a)) =
      fun a ↦ ∑ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ},
        ∏ᶠ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1}, (toricRayShift Φ b (f a) (g a) ρ.1)⁻¹ :=
    funext fun a ↦ by rw [toricArchimedeanFourier_def, finsum_eq_sum_of_fintype]
  rw [heq]
  refine continuous_finset_sum' fun σ _ ↦ ?_
  let _ : Fintype {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1} := Fintype.ofFinite _
  have hprod : (fun a ↦ ∏ᶠ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1},
        (toricRayShift Φ b (f a) (g a) ρ.1)⁻¹) =
      fun a ↦ ∏ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1}, (toricRayShift Φ b (f a) (g a) ρ.1)⁻¹ :=
    funext fun a ↦ finprod_eq_prod_of_fintype _
  rw [hprod]
  refine continuous_finset_prod' fun ρ _ ↦ Continuous.inv₀ ?_ fun a ↦ hzero a ρ.1
  exact hf.add (continuous_const.mul (continuous_finset_sum' fun j _ ↦ (hg j).mul continuous_const))

/-! ### 3. Wall-Pairing Cancellation, Algebraic Decay, and Weighted `L¹` Dominator -/

private lemma exists_codimOne_wall_of_maximal_ray {Φ : Fan i} (hreg : Φ.IsRegular)
    {m : ℕ} (b : Module.Basis (Fin m) ℤ N) {σ : PointedCone ℝ V} (hσ : Φ.IsMaximalCone σ)
    (ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ}) :
    ∃ τ : PointedCone ℝ V, Φ.IsWall τ ∧ τ ≤ σ ∧
      ∀ ν : Φ.Ray, ν.toCone.1 ≤ τ ↔ ν.toCone.1 ≤ σ ∧ ν ≠ ρ.1 := by
  classical
  have hσm := (Φ.isMaximalCone_iff.mp hσ).1
  have hsim : σ.IsSimplicial :=
    ((Fan.isRegular_iff.mp hreg σ hσm).isSimplicialCone Φ.lattice).isSimplicial
  obtain ⟨τ, hτσ, hτrays⟩ := Φ.exists_cone_rays_eq (sigma := ⟨σ, hσm⟩) hsim
    (S := {ν : Φ.Ray | ν.toCone.1 ≤ σ ∧ ν ≠ ρ.1}) (fun _ hν ↦ hν.1)
  let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
  have hsτ_eq : Finset.univ.filter (fun ν : Φ.Ray ↦ ν.toCone.1 ≤ τ.1) =
      (Finset.univ.filter fun ν : Φ.Ray ↦ ν.toCone.1 ≤ σ).erase ρ.1 := by
    ext ν; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    have h := hτrays ν; change ν.toCone.1 ≤ τ.1 ↔ ν.toCone.1 ≤ σ ∧ ν ≠ ρ.1 at h; tauto
  have hcard_τ : Nat.card {ν : Φ.Ray // ν.toCone.1 ≤ τ.1} + 1 = m := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hsτ_eq,
      Finset.card_erase_add_one (by simpa using ρ.2), ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card]
    exact isMaximalCone_card_rays hreg b hσ
  have hdim_τ : Module.finrank ℝ (Submodule.span ℝ (τ.1 : Set V)) + 1 = Module.finrank ℤ N := by
    rw [((Fan.isRegular_iff.mp hreg τ.1 τ.2).isSimplicialCone Φ.lattice).finrank_span,
      ← Nat.card_congr ((Equiv.subtypeEquivRight fun _ ↦ Iff.rfl).trans (Φ.rayEquiv τ)),
      Module.finrank_eq_card_basis b, Fintype.card_fin]
    exact hcard_τ
  exact ⟨τ.1, Φ.isWall_iff.mpr ⟨τ.2, hdim_τ⟩, hτσ, fun ν ↦ hτrays ν⟩

private lemma equivFun_sum_smul_eq (Φ : Fan i) {m : ℕ} (b : Module.Basis (Fin m) ℤ N)
    (w : Fin m → ℝ) :
    (Φ.lattice.isBaseChange.basis b).equivFun (∑ k : Fin m, w k • i (b k)) = w := by
  have hsymm : (Φ.lattice.isBaseChange.basis b).equivFun.symm w = ∑ k : Fin m, w k • i (b k) := by
    rw [Module.Basis.equivFun_symm_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Φ.lattice.isBaseChange.basis_apply b k, AddMonoidHom.coe_toIntLinearMap]
  rw [← hsymm, LinearEquiv.apply_symm_apply]

private lemma coord_eq_sum_maxConeCoord_mul_rayCoordVec {Φ : Fan i} (hreg : Φ.IsRegular)
    {m : ℕ} (b : Module.Basis (Fin m) ℤ N)
    {σ : PointedCone ℝ V} (hσ : Φ.IsMaximalCone σ)
    [Fintype {ρ : Φ.Ray // ρ.toCone.1 ≤ σ}] (w : Fin m → ℝ) (j : Fin m) :
    w j = ∑ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ},
      maxConeCoord Φ hreg hσ ρ (∑ k : Fin m, w k • i (b k)) * rayCoordVec Φ b ρ.1 j := by
  let E : V ≃ₗ[ℝ] (Fin m → ℝ) := (Φ.lattice.isBaseChange.basis b).equivFun
  have hEray : ∀ ρ : Φ.Ray, E (i (Φ.rayGenerator ρ)) = rayCoordVec Φ b ρ := fun ρ ↦ by
    rw [← sum_rayCoordVec_smul Φ b ρ]; exact equivFun_sum_smul_eq Φ b (rayCoordVec Φ b ρ)
  have hsum := congrArg (fun v ↦ E v j)
    (sum_maxConeCoord_smul Φ hreg hσ (∑ k : Fin m, w k • i (b k)))
  rw [equivFun_sum_smul_eq Φ b w, map_sum] at hsum
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, hEray] at hsum
  exact hsum.symm

/-- Exact wall-pairing cancellation identity for `toricArchimedeanFourier`: multiplying by
`2πi ⟨t, w⟩` cancels all codimension-1 wall residues across pairs of adjacent maximal cones,
leaving `-s` times a weighted sum of the maximal-cone products. -/
theorem mul_toricArchimedeanFourier_eq_wall_pairing
    (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {m : ℕ} (b : Module.Basis (Fin m) ℤ N)
    (s : ℂ) (t : Fin m → ℂ) (w : Fin m → ℝ)
    (hzero : ∀ ρ : Φ.Ray, toricRayShift Φ b s t ρ ≠ 0) :
    (2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin m, t j * (w j : ℂ)) *
        toricArchimedeanFourier Φ b s t =
      -s * ∑ᶠ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ},
        (∑ᶠ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1},
          (maxConeCoord Φ hreg σ.2 ρ (∑ j : Fin m, w j • i (b j)) : ℂ)) *
          ∏ᶠ ν : {ν : Φ.Ray // ν.toCone.1 ≤ σ.1}, (toricRayShift Φ b s t ν.1)⁻¹ := by
  classical
  have : Finite {σ : PointedCone ℝ V // Φ.IsMaximalCone σ} := finite_maximalFanCone Φ
  let _ : Fintype {σ : PointedCone ℝ V // Φ.IsMaximalCone σ} := Fintype.ofFinite _
  let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
  let v_w : V := ∑ j : Fin m, w j • i (b j)
  let L : Φ.Ray → ℂ := toricRayShift Φ b s t
  let α : ℂ := 2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin m, t j * (w j : ℂ)
  have hα_cone : ∀ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ},
      let _ : Fintype {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1} := Fintype.ofFinite _
      α = ∑ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1},
        (maxConeCoord Φ hreg σ.2 ρ v_w : ℂ) * (L ρ.1 - s) := fun σ ↦ by
    let _ : Fintype {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1} := Fintype.ofFinite _
    have hw_sum : ∑ j : Fin m, t j * (w j : ℂ) =
        ∑ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1}, (maxConeCoord Φ hreg σ.2 ρ v_w : ℂ) *
          ∑ j : Fin m, t j * (rayCoordVec Φ b ρ.1 j : ℂ) := by
      calc
        _ = ∑ j, ∑ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1},
              (maxConeCoord Φ hreg σ.2 ρ v_w : ℂ) * (t j * (rayCoordVec Φ b ρ.1 j : ℂ)) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [coord_eq_sum_maxConeCoord_mul_rayCoordVec hreg b σ.2 w j]
              push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1}, ∑ j : Fin m,
              (maxConeCoord Φ hreg σ.2 ρ v_w : ℂ) * (t j * (rayCoordVec Φ b ρ.1 j : ℂ)) :=
            Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    dsimp only [α]; rw [hw_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [L]; rw [toricRayShift_def]; ring
  have hsplit : α * toricArchimedeanFourier Φ b s t =
      (∑ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ},
        ∑ᶠ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1}, (maxConeCoord Φ hreg σ.2 ρ v_w : ℂ) *
          (L ρ.1 * ∏ᶠ ν : {ν : Φ.Ray // ν.toCone.1 ≤ σ.1}, (L ν.1)⁻¹)) +
      (-s * ∑ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ},
        (∑ᶠ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1}, (maxConeCoord Φ hreg σ.2 ρ v_w : ℂ)) *
          ∏ᶠ ν : {ν : Φ.Ray // ν.toCone.1 ≤ σ.1}, (L ν.1)⁻¹) := by
    rw [toricArchimedeanFourier_def, finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    let _ : Fintype {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1} := Fintype.ofFinite _
    rw [hα_cone σ, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_mul,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit]
  suffices hwall : (∑ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ},
      ∑ᶠ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1}, (maxConeCoord Φ hreg σ.2 ρ v_w : ℂ) *
        (L ρ.1 * ∏ᶠ ν : {ν : Φ.Ray // ν.toCone.1 ≤ σ.1}, (L ν.1)⁻¹)) = 0 by
    rw [hwall, zero_add, finsum_eq_sum_of_fintype]
  let Wall := {τ : PointedCone ℝ V // Φ.IsWall τ}
  have : Finite Wall := Finite.of_injective
    (fun τ : Wall ↦ (⟨τ.1, (Φ.isWall_iff.mp τ.2).1⟩ : Φ.cones))
    fun _ _ h ↦ Subtype.ext (congrArg (fun x : Φ.cones ↦ x.1) h)
  let _ : Fintype Wall := Fintype.ofFinite Wall
  let Pair := Σ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ}, {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1}
  let _ : ∀ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ},
      Fintype {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1} := fun _ ↦ Fintype.ofFinite _
  let wallOf : Pair → Wall := fun p ↦
    let h := exists_codimOne_wall_of_maximal_ray hreg b p.1.2 p.2
    ⟨h.choose, h.choose_spec.1⟩
  have hwallOf_le : ∀ p : Pair, (wallOf p).1 ≤ p.1.1 := fun p ↦
    (exists_codimOne_wall_of_maximal_ray hreg b p.1.2 p.2).choose_spec.2.1
  have hwallOf_rays : ∀ (p : Pair) (ν : Φ.Ray),
      ν.toCone.1 ≤ (wallOf p).1 ↔ ν.toCone.1 ≤ p.1.1 ∧ ν ≠ p.2.1 := fun p ν ↦
    (exists_codimOne_wall_of_maximal_ray hreg b p.1.2 p.2).choose_spec.2.2 ν
  have hprod_wall : ∀ p : Pair,
      L p.2.1 * ∏ᶠ ν : {ν : Φ.Ray // ν.toCone.1 ≤ p.1.1}, (L ν.1)⁻¹ =
        ∏ᶠ ν : {ν : Φ.Ray // ν.toCone.1 ≤ (wallOf p).1}, (L ν.1)⁻¹ := fun p ↦ by
    let _ : Fintype {ν : Φ.Ray // ν.toCone.1 ≤ (wallOf p).1} := Fintype.ofFinite _
    rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p.2), ← mul_assoc,
      mul_inv_cancel₀ (hzero p.2.1), one_mul]
    refine Finset.prod_bij
      (fun ν hν ↦ ⟨ν.1, (hwallOf_rays p ν.1).mpr ⟨ν.2, fun h ↦
        (Finset.mem_erase.mp hν).1 (Subtype.ext h)⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg
        (fun x : {ν : Φ.Ray // ν.toCone.1 ≤ (wallOf p).1} ↦ x.1) h))
      (fun ν _ ↦ ⟨⟨ν.1, ((hwallOf_rays p ν.1).mp ν.2).1⟩, Finset.mem_erase.mpr
        ⟨fun h ↦ ((hwallOf_rays p ν.1).mp ν.2).2 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  let term : Pair → ℂ := fun p ↦ (maxConeCoord Φ hreg p.1.2 p.2 v_w : ℂ) *
    (L p.2.1 * ∏ᶠ ν : {ν : Φ.Ray // ν.toCone.1 ≤ p.1.1}, (L ν.1)⁻¹)
  have hsig : (∑ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ},
        ∑ᶠ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1}, (maxConeCoord Φ hreg σ.2 ρ v_w : ℂ) *
          (L ρ.1 * ∏ᶠ ν : {ν : Φ.Ray // ν.toCone.1 ≤ σ.1}, (L ν.1)⁻¹)) =
      ∑ p : Pair, (maxConeCoord Φ hreg p.1.2 p.2 v_w : ℂ) *
        ∏ᶠ ν : {ν : Φ.Ray // ν.toCone.1 ≤ (wallOf p).1}, (L ν.1)⁻¹ :=
    (Finset.sum_congr rfl fun _ _ ↦ finsum_eq_sum_of_fintype _).trans <|
      (Fintype.sum_sigma term).symm.trans <|
        Finset.sum_congr rfl fun p _ ↦ by dsimp only [term]; rw [hprod_wall p]
  rw [hsig, ← Finset.sum_fiberwise_of_maps_to (g := wallOf) (t := (Finset.univ : Finset Wall))
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_eq_zero fun τ _ ↦ ?_
  obtain ⟨σ₁, σ₂, hσ₁, hσ₂, hne, hτ₁, hτ₂, hunique, ρ₁, ρ₂, hρ₁, hρ₂, hcancel⟩ :=
    isWall_existsUnique_pair hreg hcomp τ.2
  let p₁ : Pair := ⟨⟨σ₁, hσ₁⟩, ρ₁⟩
  let p₂ : Pair := ⟨⟨σ₂, hσ₂⟩, ρ₂⟩
  have hwall_eq_iff : ∀ p : Pair, wallOf p = τ ↔ τ.1 ≤ p.1.1 ∧ ¬ p.2.1.toCone.1 ≤ τ.1 := fun p ↦ by
    refine ⟨fun heq ↦ ⟨heq ▸ hwallOf_le p, fun hle ↦
      ((hwallOf_rays p p.2.1).mp (heq ▸ hle)).2 rfl⟩, fun ⟨hle, hnot⟩ ↦ ?_⟩
    have huniq_ray := hreg.existsUnique_oppositeRay_of_isWall τ.2 p.1.2 hle
    have hrays_eq : ∀ ν : Φ.Ray, ν.toCone.1 ≤ (wallOf p).1 ↔ ν.toCone.1 ≤ τ.1 := fun ν ↦ by
      rw [hwallOf_rays p ν]
      exact ⟨fun ⟨hνσ, hνne⟩ ↦ by_contra fun hνnot ↦
        hνne (huniq_ray.unique ⟨hνσ, hνnot⟩ ⟨p.2.2, hnot⟩),
        fun hντ ↦ ⟨hντ.trans hle, fun heq ↦ hnot (heq ▸ hντ)⟩⟩
    apply Subtype.ext
    have hw_mem := (Φ.isWall_iff.mp (wallOf p).2).1
    have hτ_mem := (Φ.isWall_iff.mp τ.2).1
    have hle1 : (⟨(wallOf p).1, hw_mem⟩ : Φ.cones) ≤ ⟨τ.1, hτ_mem⟩ :=
      Φ.le_iff_forall_ray_le.mpr fun ν hν ↦ (hrays_eq ν).mp hν
    have hle2 : (⟨τ.1, hτ_mem⟩ : Φ.cones) ≤ ⟨(wallOf p).1, hw_mem⟩ :=
      Φ.le_iff_forall_ray_le.mpr fun ν hν ↦ (hrays_eq ν).mpr hν
    exact le_antisymm hle1 hle2
  have hfiber : Finset.univ.filter (fun p : Pair ↦ wallOf p = τ) = {p₁, p₂} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, hwall_eq_iff p]
    refine ⟨fun ⟨hle, hnot⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ ⟨hτ₁, hρ₁⟩) (fun h ↦ h ▸ ⟨hτ₂, hρ₂⟩)⟩
    rcases hunique p.1.1 p.1.2 hle with hσeq | hσeq
    · left; cases p with | mk σp ρp =>
      have hp1 : σp = ⟨σ₁, hσ₁⟩ := Subtype.ext hσeq; subst hp1
      have hu := hreg.existsUnique_oppositeRay_of_isWall τ.2 hσ₁ hτ₁
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (hu.unique ⟨ρp.2, hnot⟩ ⟨ρ₁.2, hρ₁⟩)))
    · right; cases p with | mk σp ρp =>
      have hp2 : σp = ⟨σ₂, hσ₂⟩ := Subtype.ext hσeq; subst hp2
      have hu := hreg.existsUnique_oppositeRay_of_isWall τ.2 hσ₂ hτ₂
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (hu.unique ⟨ρp.2, hnot⟩ ⟨ρ₂.2, hρ₂⟩)))
  rw [hfiber, Finset.sum_pair (fun h ↦ hne (congrArg (fun p : Pair ↦ p.1.1) h)),
    (hwall_eq_iff p₁).mpr ⟨hτ₁, hρ₁⟩, (hwall_eq_iff p₂).mpr ⟨hτ₂, hρ₂⟩, ← add_mul,
    show (maxConeCoord Φ hreg p₁.1.2 p₁.2 v_w : ℂ) +
      (maxConeCoord Φ hreg p₂.1.2 p₂.2 v_w : ℂ) = 0 by exact_mod_cast hcancel v_w, zero_mul]

end PaperLib.AlgebraicGeometry.Toric
