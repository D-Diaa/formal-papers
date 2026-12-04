/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.SchubertNormalityProof.HighestWeightBraid
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# Base-Changed Highest-Weight Module, Grading, and Kostant-Form Action

For a field `k : Type u`, an index type `B : Type` with `[DecidableEq B]`, and an integer matrix
`A : Matrix B B ℤ` satisfying `A i i = 2`, `A i j ≤ 0` (`i ≠ j`), and `A i j = 0 ↔ A j i = 0`,
this module constructs the base-changed highest-weight representation
`hwtBaseChange k A hdiag hoff hsymm := k ⊗[ℤ] hwtLattice A hdiag hoff hsymm`, its internal
multidegree grading `hwtBaseDeg`, the degree-zero functional `hwtBaseProj0`, and the
`TauCeti.serreKostantForm A`-action `hwtBaseEnd`.

## Main declarations

* `AlgebraicGeometry.Parahoric.hwtBaseChange`, `AlgebraicGeometry.Parahoric.hwtBaseGen`,
  `AlgebraicGeometry.Parahoric.hwtBaseDeg`, `AlgebraicGeometry.Parahoric.isInternal_hwtBaseDeg`,
  `AlgebraicGeometry.Parahoric.hwtBaseProj0`, `AlgebraicGeometry.Parahoric.hwtBaseGen_ne_zero`,
  `AlgebraicGeometry.Parahoric.notMem_span_hwtBaseGen_of_mem_hwtBaseDeg_ne_zero`: base-changed
  module, internal multidegree grading, and degree-zero functional.
* `AlgebraicGeometry.Parahoric.hwtLatticeEnd`, `AlgebraicGeometry.Parahoric.hwtBaseEnd`,
  `AlgebraicGeometry.Parahoric.hwtBaseEnd_apply_mem_hwtBaseDeg`,
  `AlgebraicGeometry.Parahoric.hwtBaseEnd_apply_eq_zero_of_mem_hwtBaseDeg`: Kostant-form
  endomorphisms and degree-shift compatibility.
-/

public section

namespace AlgebraicGeometry.Parahoric

open TauCeti PaperLib.LieModule TensorProduct

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Base-Changed Module, Grading, and Degree-Zero Projection -/

section BaseChangeGrading

variable (k : Type u) [Field k] {B : Type} [DecidableEq B] (A : Matrix B B ℤ)
  (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
  (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0)

/-- The base change `k ⊗[ℤ] hwtLattice A hdiag hoff hsymm` of the integrable highest-weight
integral lattice to an arbitrary field `k`. -/
abbrev hwtBaseChange : Type u :=
  TensorProduct ℤ k (hwtLattice A hdiag hoff hsymm)

/-- The base-changed highest-weight generator `1 ⊗ₜ v_ρ` in `hwtBaseChange`. -/
noncomputable def hwtBaseGen : hwtBaseChange k A hdiag hoff hsymm :=
  (1 : k) ⊗ₜ[ℤ] ⟨hwtGen A (fun _ ↦ 1), hwtGen_mem_hwtLattice A hdiag hoff hsymm⟩

/-- Definitional unfolding of `hwtBaseGen`. -/
theorem hwtBaseGen_def :
    hwtBaseGen k A hdiag hoff hsymm =
      (1 : k) ⊗ₜ[ℤ] ⟨hwtGen A (fun _ ↦ 1), hwtGen_mem_hwtLattice A hdiag hoff hsymm⟩ := by
  rw [hwtBaseGen]

/-- The `β`-multidegree graded component of `hwtBaseChange`, defined as the image of
`k ⊗[ℤ] hwtLatticeDeg ... β`. -/
noncomputable def hwtBaseDeg (β : B →₀ ℕ) : Submodule k (hwtBaseChange k A hdiag hoff hsymm) :=
  LinearMap.range ((hwtLatticeDeg A hdiag hoff hsymm β).subtype.baseChange k)

/-- Definitional unfolding of `hwtBaseDeg`. -/
theorem hwtBaseDeg_def (β : B →₀ ℕ) :
    hwtBaseDeg k A hdiag hoff hsymm β =
      LinearMap.range ((hwtLatticeDeg A hdiag hoff hsymm β).subtype.baseChange k) := by
  rw [hwtBaseDeg]

/-- A pure tensor `c ⊗ₜ x` with `x ∈ hwtLatticeDeg ... β` belongs to `hwtBaseDeg ... β`. -/
theorem tmul_mem_hwtBaseDeg {β : B →₀ ℕ} (c : k) {x : hwtLattice A hdiag hoff hsymm}
    (hx : x ∈ hwtLatticeDeg A hdiag hoff hsymm β) :
    c ⊗ₜ[ℤ] x ∈ hwtBaseDeg k A hdiag hoff hsymm β := by
  rw [hwtBaseDeg_def]
  exact ⟨c ⊗ₜ[ℤ] ⟨x, hx⟩, by simp⟩

/-- The highest-weight generator `hwtBaseGen` lies in the degree-`0` component
`hwtBaseDeg ... 0`. -/
theorem hwtBaseGen_mem_hwtBaseDeg_zero :
    hwtBaseGen k A hdiag hoff hsymm ∈ hwtBaseDeg k A hdiag hoff hsymm 0 := by
  rw [hwtBaseGen_def]
  exact tmul_mem_hwtBaseDeg k A hdiag hoff hsymm 1
    (hwtGen_mem_hwtLatticeDeg_zero A hdiag hoff hsymm)

/-- Induction principle for elements of the multidegree component `hwtBaseDeg ... β`. -/
theorem hwtBaseDeg_induction {β : B →₀ ℕ}
    {P : hwtBaseChange k A hdiag hoff hsymm → Prop}
    (htmul : ∀ (c : k) (x : hwtLattice A hdiag hoff hsymm),
      x ∈ hwtLatticeDeg A hdiag hoff hsymm β → P (c ⊗ₜ[ℤ] x))
    (hadd : ∀ v w, P v → P w → P (v + w))
    {v : hwtBaseChange k A hdiag hoff hsymm}
    (hv : v ∈ hwtBaseDeg k A hdiag hoff hsymm β) : P v := by
  rw [hwtBaseDeg_def] at hv
  obtain ⟨z, rfl⟩ := hv
  induction z using TensorProduct.inductionOn with
  | tmul c x =>
    simpa only [LinearMap.baseChange_tmul, Submodule.coe_subtype] using htmul c x.1 x.2
  | add z₁ z₂ ih₁ ih₂ =>
    rw [map_add]
    exact hadd _ _ ih₁ ih₂

/-- Extensionality for `k`-linear maps out of `hwtBaseChange` on homogeneous pure tensors
`1 ⊗ₜ x`. -/
theorem hwtBaseChange_linearMap_ext {N : Type*} [AddCommGroup N] [Module k N]
    {f g : hwtBaseChange k A hdiag hoff hsymm →ₗ[k] N}
    (h : ∀ (β : B →₀ ℕ) (x : hwtLattice A hdiag hoff hsymm),
      x ∈ hwtLatticeDeg A hdiag hoff hsymm β → f ((1 : k) ⊗ₜ[ℤ] x) = g ((1 : k) ⊗ₜ[ℤ] x)) :
    f = g := by
  classical
  refine LinearMap.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | tmul c x =>
    have hsmul : c ⊗ₜ[ℤ] x = c • ((1 : k) ⊗ₜ[ℤ] x) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [hsmul, map_smul, map_smul]
    congr 1
    have _ := (isInternal_hwtLatticeDeg A hdiag hoff hsymm).chooseDecomposition
    rw [← DirectSum.sum_support_decompose (hwtLatticeDeg A hdiag hoff hsymm) x,
      TensorProduct.tmul_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun β _ ↦
      h β _ (DirectSum.decompose (hwtLatticeDeg A hdiag hoff hsymm) x β).2

private noncomputable def hwtLatticeProj (β : B →₀ ℕ) :
    Module.End ℤ (hwtLattice A hdiag hoff hsymm) :=
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (hwtLatticeDeg A hdiag hoff hsymm))
    (isInternal_hwtLatticeDeg A hdiag hoff hsymm)
  (hwtLatticeDeg A hdiag hoff hsymm β).subtype.comp
    ((DirectSum.component ℤ (B →₀ ℕ) (fun γ ↦ hwtLatticeDeg A hdiag hoff hsymm γ) β).comp
      e.symm.toLinearMap)

private theorem hwtLatticeProj_apply_of_mem {β : B →₀ ℕ} {x : hwtLattice A hdiag hoff hsymm}
    (hx : x ∈ hwtLatticeDeg A hdiag hoff hsymm β) :
    hwtLatticeProj A hdiag hoff hsymm β x = x := by
  classical
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (hwtLatticeDeg A hdiag hoff hsymm))
    (isInternal_hwtLatticeDeg A hdiag hoff hsymm)
  have hof : e (DirectSum.lof ℤ (B →₀ ℕ) (fun γ ↦ hwtLatticeDeg A hdiag hoff hsymm γ) β ⟨x, hx⟩) =
      x := by
    change DirectSum.coeLinearMap (hwtLatticeDeg A hdiag hoff hsymm)
      (DirectSum.lof ℤ (B →₀ ℕ) (fun γ ↦ hwtLatticeDeg A hdiag hoff hsymm γ) β ⟨x, hx⟩) = x
    rw [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
  change ((DirectSum.component ℤ (B →₀ ℕ) (fun γ ↦ hwtLatticeDeg A hdiag hoff hsymm γ) β
    (e.symm x) : hwtLatticeDeg A hdiag hoff hsymm β) : hwtLattice A hdiag hoff hsymm) = x
  conv_lhs => rw [← hof, e.symm_apply_apply]
  simp

private theorem hwtLatticeProj_apply_of_mem_ne {β γ : B →₀ ℕ} (h : γ ≠ β)
    {x : hwtLattice A hdiag hoff hsymm} (hx : x ∈ hwtLatticeDeg A hdiag hoff hsymm γ) :
    hwtLatticeProj A hdiag hoff hsymm β x = 0 := by
  classical
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (hwtLatticeDeg A hdiag hoff hsymm))
    (isInternal_hwtLatticeDeg A hdiag hoff hsymm)
  have hof : e (DirectSum.lof ℤ (B →₀ ℕ) (fun δ ↦ hwtLatticeDeg A hdiag hoff hsymm δ) γ ⟨x, hx⟩) =
      x := by
    change DirectSum.coeLinearMap (hwtLatticeDeg A hdiag hoff hsymm)
      (DirectSum.lof ℤ (B →₀ ℕ) (fun δ ↦ hwtLatticeDeg A hdiag hoff hsymm δ) γ ⟨x, hx⟩) = x
    rw [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
  change ((DirectSum.component ℤ (B →₀ ℕ) (fun δ ↦ hwtLatticeDeg A hdiag hoff hsymm δ) β
    (e.symm x) : hwtLatticeDeg A hdiag hoff hsymm β) : hwtLattice A hdiag hoff hsymm) = 0
  rw [← hof, e.symm_apply_apply, DirectSum.component.of]
  simp [h]

/-- `hwtBaseChange` decomposes internally as the direct sum of its multidegree components
`hwtBaseDeg`. -/
theorem isInternal_hwtBaseDeg :
    DirectSum.IsInternal (hwtBaseDeg k A hdiag hoff hsymm) := by
  classical
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]
    intro β
    rw [Submodule.disjoint_def]
    intro v hv1 hv2
    let P : Module.End k (hwtBaseChange k A hdiag hoff hsymm) :=
      (hwtLatticeProj A hdiag hoff hsymm β).baseChange k
    have hP1 : P v = v := by
      refine hwtBaseDeg_induction k A hdiag hoff hsymm (P := fun y ↦ P y = y)
        (fun c x hx ↦ ?_) (fun _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂]) hv1
      simp only [P, LinearMap.baseChange_tmul, hwtLatticeProj_apply_of_mem A hdiag hoff hsymm hx]
    have hP2 : P v = 0 := by
      have hle : (⨆ (γ : B →₀ ℕ) (_ : γ ≠ β), hwtBaseDeg k A hdiag hoff hsymm γ) ≤
          LinearMap.ker P := by
        refine iSup₂_le fun γ hγ w hw ↦ ?_
        rw [LinearMap.mem_ker]
        refine hwtBaseDeg_induction k A hdiag hoff hsymm (P := fun y ↦ P y = 0)
          (fun c x hx ↦ ?_) (fun _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero]) hw
        simp only [P, LinearMap.baseChange_tmul,
          hwtLatticeProj_apply_of_mem_ne A hdiag hoff hsymm hγ hx, TensorProduct.tmul_zero]
      exact hle hv2
    exact hP1.symm.trans hP2
  · rw [eq_top_iff]
    intro v hv
    clear hv
    induction v using TensorProduct.inductionOn with
    | tmul c x =>
      have _ := (isInternal_hwtLatticeDeg A hdiag hoff hsymm).chooseDecomposition
      rw [← DirectSum.sum_support_decompose (hwtLatticeDeg A hdiag hoff hsymm) x,
        TensorProduct.tmul_sum]
      exact Submodule.sum_mem _ fun β _ ↦
        Submodule.mem_iSup_of_mem β (tmul_mem_hwtBaseDeg k A hdiag hoff hsymm c
          (DirectSum.decompose (hwtLatticeDeg A hdiag hoff hsymm) x β).2)
    | add _ _ hx hy => exact add_mem hx hy

/-- Graded universal-property lift of `ℤ`-linear maps on `hwtLatticeDeg ... β` to a `k`-linear map
out of `hwtBaseChange`. -/
noncomputable def hwtBaseDegLift {N : Type*} [AddCommGroup N] [Module k N]
    (f : ∀ β : B →₀ ℕ, hwtLatticeDeg A hdiag hoff hsymm β →ₗ[ℤ] N) :
    hwtBaseChange k A hdiag hoff hsymm →ₗ[k] N :=
  LinearMap.liftBaseChange k
    ((DirectSum.toModule ℤ (B →₀ ℕ) N f).comp
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap (hwtLatticeDeg A hdiag hoff hsymm))
        (isInternal_hwtLatticeDeg A hdiag hoff hsymm)).symm.toLinearMap)

/-- Evaluation of `hwtBaseDegLift` on a homogeneous pure tensor `c ⊗ₜ x`. -/
theorem hwtBaseDegLift_tmul {N : Type*} [AddCommGroup N] [Module k N]
    (f : ∀ β : B →₀ ℕ, hwtLatticeDeg A hdiag hoff hsymm β →ₗ[ℤ] N)
    {β : B →₀ ℕ} (c : k) {x : hwtLattice A hdiag hoff hsymm}
    (hx : x ∈ hwtLatticeDeg A hdiag hoff hsymm β) :
    hwtBaseDegLift k A hdiag hoff hsymm f (c ⊗ₜ[ℤ] x) = c • f β ⟨x, hx⟩ := by
  rw [hwtBaseDegLift, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply]
  congr 1
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (hwtLatticeDeg A hdiag hoff hsymm))
    (isInternal_hwtLatticeDeg A hdiag hoff hsymm)
  have hof : e (DirectSum.lof ℤ (B →₀ ℕ) (fun γ ↦ hwtLatticeDeg A hdiag hoff hsymm γ) β ⟨x, hx⟩) =
      x := by
    change DirectSum.coeLinearMap (hwtLatticeDeg A hdiag hoff hsymm)
      (DirectSum.lof ℤ (B →₀ ℕ) (fun γ ↦ hwtLatticeDeg A hdiag hoff hsymm γ) β ⟨x, hx⟩) = x
    rw [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
  change DirectSum.toModule ℤ (B →₀ ℕ) N f (e.symm x) = f β ⟨x, hx⟩
  conv_lhs => rw [← hof, e.symm_apply_apply]
  rw [DirectSum.toModule_lof]

/-- The `k`-linear degree-`0` coordinate functional on `hwtBaseChange`, sending `hwtBaseGen ↦ 1`
and killing every `hwtBaseDeg ... β` with `β ≠ 0`. -/
noncomputable def hwtBaseProj0 : hwtBaseChange k A hdiag hoff hsymm →ₗ[k] k :=
  hwtBaseDegLift k A hdiag hoff hsymm fun β ↦
    if h : β = 0 then
      h ▸ ((Int.castAddHom k).toIntLinearMap.comp
        (hwtLatticeDegZeroEquiv A hdiag hoff hsymm).toLinearMap)
    else 0

/-- `hwtBaseProj0` evaluates to `1` on `hwtBaseGen`. -/
@[simp]
theorem hwtBaseProj0_hwtBaseGen :
    hwtBaseProj0 k A hdiag hoff hsymm (hwtBaseGen k A hdiag hoff hsymm) = 1 := by
  rw [hwtBaseGen_def, hwtBaseProj0,
    hwtBaseDegLift_tmul k A hdiag hoff hsymm _ 1
      (hwtGen_mem_hwtLatticeDeg_zero A hdiag hoff hsymm)]
  simp

/-- `hwtBaseProj0` vanishes on every nonzero multidegree component `hwtBaseDeg ... β`. -/
theorem hwtBaseProj0_eq_zero_of_mem_hwtBaseDeg {β : B →₀ ℕ} (hβ : β ≠ 0)
    {v : hwtBaseChange k A hdiag hoff hsymm} (hv : v ∈ hwtBaseDeg k A hdiag hoff hsymm β) :
    hwtBaseProj0 k A hdiag hoff hsymm v = 0 := by
  refine hwtBaseDeg_induction k A hdiag hoff hsymm
    (P := fun y ↦ hwtBaseProj0 k A hdiag hoff hsymm y = 0)
    (fun c x hx ↦ ?_) (fun _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero]) hv
  rw [hwtBaseProj0, hwtBaseDegLift_tmul k A hdiag hoff hsymm _ c hx]
  simp [hβ]

/-- The base-changed highest-weight generator `hwtBaseGen` is nonzero over every field `k`. -/
theorem hwtBaseGen_ne_zero : hwtBaseGen k A hdiag hoff hsymm ≠ 0 := fun h0 ↦ by
  have h1 := congrArg (hwtBaseProj0 k A hdiag hoff hsymm) h0
  rw [hwtBaseProj0_hwtBaseGen, map_zero] at h1
  exact one_ne_zero h1

/-- Any nonzero homogeneous vector of nonzero multidegree lies outside the line spanned by
`hwtBaseGen`. -/
theorem notMem_span_hwtBaseGen_of_mem_hwtBaseDeg_ne_zero {β : B →₀ ℕ} (hβ : β ≠ 0)
    {v : hwtBaseChange k A hdiag hoff hsymm} (hv : v ∈ hwtBaseDeg k A hdiag hoff hsymm β)
    (hv0 : v ≠ 0) :
    v ∉ Submodule.span k {hwtBaseGen k A hdiag hoff hsymm} := by
  intro hmem
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨c, rfl⟩ := hmem
  have h0 := hwtBaseProj0_eq_zero_of_mem_hwtBaseDeg k A hdiag hoff hsymm hβ hv
  rw [map_smul, hwtBaseProj0_hwtBaseGen, smul_eq_mul, mul_one] at h0
  exact hv0 (by simp [h0])

end BaseChangeGrading

/-! ### 2. Kostant-Form Endomorphisms and Degree-Shift Compatibility -/

section KostantEnd

variable (k : Type u) [Field k] {B : Type} [DecidableEq B] (A : Matrix B B ℤ)
  (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
  (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0)

/-- The ring homomorphism giving the integral action of `TauCeti.serreKostantForm A` on
`hwtLattice`. -/
noncomputable def hwtLatticeEnd :
    TauCeti.serreKostantForm A →+* Module.End ℤ (hwtLattice A hdiag hoff hsymm) where
  toFun u :=
    { toFun := fun x ↦ ⟨hwtRep A hdiag hoff hsymm u.1 x.1,
        serreKostantForm_apply_mem_hwtLattice A hdiag hoff hsymm u.2 x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun z x ↦ Subtype.ext (map_zsmul _ z x.1) }
  map_one' := LinearMap.ext fun x ↦ Subtype.ext (by simp)
  map_mul' u v := LinearMap.ext fun x ↦ Subtype.ext (by
    change hwtRep A hdiag hoff hsymm (u.1 * v.1) x.1 =
      hwtRep A hdiag hoff hsymm u.1 (hwtRep A hdiag hoff hsymm v.1 x.1)
    rw [map_mul, mul_apply_eq_comp])
  map_zero' := LinearMap.ext fun x ↦ Subtype.ext (by simp)
  map_add' u v := LinearMap.ext fun x ↦ Subtype.ext (by
    change hwtRep A hdiag hoff hsymm (u.1 + v.1) x.1 =
      hwtRep A hdiag hoff hsymm u.1 x.1 + hwtRep A hdiag hoff hsymm v.1 x.1
    rw [map_add, LinearMap.add_apply])

/-- Coercion of `hwtLatticeEnd` to `hwtSpace A`. -/
@[simp]
theorem coe_hwtLatticeEnd_apply (u : TauCeti.serreKostantForm A)
    (x : hwtLattice A hdiag hoff hsymm) :
    ((hwtLatticeEnd A hdiag hoff hsymm u x : hwtLattice A hdiag hoff hsymm) :
        hwtSpace A (fun _ ↦ 1)) =
      hwtRep A hdiag hoff hsymm u.1 x.1 := by
  rw [hwtLatticeEnd]; rfl

/-- The ring homomorphism giving the base-changed action of `TauCeti.serreKostantForm A` on
`hwtBaseChange`. -/
noncomputable def hwtBaseEnd :
    TauCeti.serreKostantForm A →+* Module.End k (hwtBaseChange k A hdiag hoff hsymm) :=
  (Module.End.baseChangeHom ℤ k (hwtLattice A hdiag hoff hsymm)).toRingHom.comp
    (hwtLatticeEnd A hdiag hoff hsymm)

/-- Definitional unfolding of `hwtBaseEnd`. -/
theorem hwtBaseEnd_def (u : TauCeti.serreKostantForm A) :
    hwtBaseEnd k A hdiag hoff hsymm u =
      (hwtLatticeEnd A hdiag hoff hsymm u).baseChange k := by
  rw [hwtBaseEnd]; rfl

/-- Evaluation of `hwtBaseEnd` on a pure tensor. -/
@[simp]
theorem hwtBaseEnd_tmul (u : TauCeti.serreKostantForm A) (c : k)
    (x : hwtLattice A hdiag hoff hsymm) :
    hwtBaseEnd k A hdiag hoff hsymm u (c ⊗ₜ[ℤ] x) =
      c ⊗ₜ[ℤ] hwtLatticeEnd A hdiag hoff hsymm u x := by
  rw [hwtBaseEnd_def, LinearMap.baseChange_tmul]

/-- An element `u ∈ TauCeti.serreKostantForm A` of nonnegative root degree `natToIntRootDeg β`
maps `hwtBaseDeg ... γ` into `hwtBaseDeg ... (γ - β)`. -/
theorem hwtBaseEnd_apply_mem_hwtBaseDeg {β γ : B →₀ ℕ} (u : TauCeti.serreKostantForm A)
    (hu : (u : UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A)) ∈
      serreUEADeg A (natToIntRootDeg β))
    {v : hwtBaseChange k A hdiag hoff hsymm} (hv : v ∈ hwtBaseDeg k A hdiag hoff hsymm γ) :
    hwtBaseEnd k A hdiag hoff hsymm u v ∈ hwtBaseDeg k A hdiag hoff hsymm (γ - β) := by
  refine hwtBaseDeg_induction k A hdiag hoff hsymm
    (P := fun y ↦ hwtBaseEnd k A hdiag hoff hsymm u y ∈ hwtBaseDeg k A hdiag hoff hsymm (γ - β))
    (fun c x hx ↦ ?_) (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂) hv
  rw [hwtBaseEnd_tmul]
  refine tmul_mem_hwtBaseDeg k A hdiag hoff hsymm c ?_
  rw [mem_hwtLatticeDeg_iff, coe_hwtLatticeEnd_apply]
  have hx' : (x : hwtSpace A (fun _ ↦ 1)) ∈ hwtDeg A (fun _ ↦ 1) γ :=
    (mem_hwtLatticeDeg_iff A hdiag hoff hsymm).mp hx
  by_cases hle : β ≤ γ
  · exact hwtRep_apply_mem_hwtDeg_of_mem_serreUEADeg_nat A hdiag hoff hsymm hu hle hx'
  · rw [hwtRep_apply_eq_zero_of_mem_serreUEADeg_nat A hdiag hoff hsymm hu hle hx']
    exact zero_mem _

/-- An element `u ∈ TauCeti.serreKostantForm A` of nonnegative root degree `natToIntRootDeg β`
annihilates `hwtBaseDeg ... γ` whenever some coordinate satisfies `γ r < β r`. -/
theorem hwtBaseEnd_apply_eq_zero_of_mem_hwtBaseDeg {β γ : B →₀ ℕ} (u : TauCeti.serreKostantForm A)
    (hu : (u : UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A)) ∈
      serreUEADeg A (natToIntRootDeg β))
    (hlt : ∃ r : B, γ r < β r) {v : hwtBaseChange k A hdiag hoff hsymm}
    (hv : v ∈ hwtBaseDeg k A hdiag hoff hsymm γ) :
    hwtBaseEnd k A hdiag hoff hsymm u v = 0 := by
  have hnot : ¬β ≤ γ := by
    intro hle
    obtain ⟨r, hr⟩ := hlt
    exact not_le_of_gt hr (hle r)
  refine hwtBaseDeg_induction k A hdiag hoff hsymm
    (P := fun y ↦ hwtBaseEnd k A hdiag hoff hsymm u y = 0)
    (fun c x hx ↦ ?_) (fun _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero]) hv
  rw [hwtBaseEnd_tmul]
  have h0 : hwtLatticeEnd A hdiag hoff hsymm u x = 0 := by
    apply Subtype.ext
    rw [coe_hwtLatticeEnd_apply, ZeroMemClass.coe_zero]
    exact hwtRep_apply_eq_zero_of_mem_serreUEADeg_nat A hdiag hoff hsymm hu hnot
      ((mem_hwtLatticeDeg_iff A hdiag hoff hsymm).mp hx)
  rw [h0, TensorProduct.tmul_zero]

end KostantEnd

end AlgebraicGeometry.Parahoric
