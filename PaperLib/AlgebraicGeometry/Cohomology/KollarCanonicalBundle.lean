/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarCanonicalForm
public import PaperLib.AlgebraicGeometry.Cohomology.KollarDolbeault
public import PaperLib.AlgebraicGeometry.Cohomology.KollarLineBridge

public import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Canonical Line Bundle and `(0, q) ≃ (d, q)` Dolbeault Isomorphism

This module defines `CanonicalFormTrivialization` on a `d`-dimensional complex manifold `M`
(including the canonical chart trivialization `CanonicalFormTrivialization.ofCharts`), constructs
the canonical holomorphic line bundle `canonicalLineBundle`,
and proves the natural Dolbeault complex isomorphism
`dolbeaultBundleComplex (K_M ⊗ L) 0 ≅ dolbeaultBundleComplex L d`, induced Dolbeault cohomology
isomorphism `H^{0, q}(M, K_M ⊗ L) ≅ H^{d, q}(M, L)`, and holomorphic sheaf isomorphism
`holomorphicBundleFormSheaf (K_M ⊗ L) 0 ≅ holomorphicBundleFormSheaf L d`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Topology Opposite TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace AlgebraicGeometry.Kollar

private abbrev mulℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ

private lemma mulℂ_smul_left (c a b : ℂ) : mulℂ (c • a) b = c • mulℂ a b :=
  mul_assoc c a b

private lemma mulℂ_smul_right (c a b : ℂ) : mulℂ a (c • b) = c • mulℂ a b :=
  mul_left_comm a c b

private abbrev J₀ (d : ℕ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Fin d → ℂ)

private lemma pairedWedge_smul_left {d k q : ℕ} (c : ℂ)
    (η : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ)
    (α : (Fin d → ℂ) [⋀^Fin q]→L[ℝ] ℂ) :
    ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ (c • η) α =
      c • ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η α :=
  ContinuousAlternatingMap.pairedWedge_smul_left_of_map_smul mulℂ mulℂ.continuous₂
    (mulℂ_smul_left c) η α

private lemma pairedWedge_smul_right {d k q : ℕ} (c : ℂ)
    (η : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ)
    (α : (Fin d → ℂ) [⋀^Fin q]→L[ℝ] ℂ) :
    ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η (c • α) =
      c • ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η α :=
  ContinuousAlternatingMap.pairedWedge_smul_right_of_map_smul mulℂ mulℂ.continuous₂
    (mulℂ_smul_right c) η α

private lemma pairedWedge_cocycle_swap {d q : ℕ} (c s : ℂ)
    (η₀ η₁ : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ)
    (α₀ α₁ : (Fin d → ℂ) [⋀^Fin (0 + q)]→L[ℝ] ℂ)
    (hη : η₁ = c • η₀) (hα : α₀ = c • α₁) :
    s • ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η₀
        (altCast (Nat.zero_add q) α₀) =
      s • ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η₁
        (altCast (Nat.zero_add q) α₁) := by
  rw [hα, hη, map_smul, pairedWedge_smul_right, pairedWedge_smul_left]

private lemma pairedWedge_add_cast {d q : ℕ} (s : ℂ)
    (η : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ)
    (α₁ α₂ : (Fin d → ℂ) [⋀^Fin (0 + q)]→L[ℝ] ℂ)
    (v : Fin (d + q) → Fin d → ℂ) :
    (s • ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η
        (altCast (Nat.zero_add q) (α₁ + α₂))) v =
      (s • ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η
          (altCast (Nat.zero_add q) α₁)) v +
        (s • ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η
          (altCast (Nat.zero_add q) α₂)) v := by
  rw [map_add, ContinuousAlternatingMap.pairedWedge_add_right]
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply, smul_eq_mul]
  ring

private lemma pairedWedge_smul_cast {d q : ℕ} (s c : ℂ)
    (η : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ)
    (α : (Fin d → ℂ) [⋀^Fin (0 + q)]→L[ℝ] ℂ) (v : Fin (d + q) → Fin d → ℂ) :
    (s • ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η
        (altCast (Nat.zero_add q) (c • α))) v =
      c * (s • ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η
        (altCast (Nat.zero_add q) α)) v := by
  rw [map_smul, pairedWedge_smul_right]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

section CanonicalBundle

/-- A covering of a `d`-dimensional complex manifold `M` equipped with nowhere-vanishing
holomorphic `(d, 0)`-forms `form i` on each open `cover i`. -/
structure CanonicalFormTrivialization (d : ℕ) (M : Type)
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M] where
  /-- Index type of the trivializing open cover. -/
  ι : Type
  /-- Open cover of `M`. -/
  cover : ι → Opens M
  /-- The opens cover `M`. -/
  iSup_cover : ⨆ i, cover i = ⊤
  /-- Nowhere-vanishing local holomorphic `(d, 0)`-form on `cover i`. -/
  form : ∀ i, (ofComplexManifold (Fin d → ℂ) (cover i)).typeForms (F := ℂ) d 0
  /-- Each local top form is `∂bar`-closed (holomorphic). -/
  delBar_form : ∀ i, (ofComplexManifold (Fin d → ℂ) (cover i)).delBarType d 0 (form i) = 0
  /-- Each local top form is nowhere vanishing. -/
  form_ne_zero : ∀ i (x : cover i), (form i).1.1 x ≠ 0

namespace CanonicalFormTrivialization

/-- The canonical atlas trivialization of `K_M` on any `d`-dimensional complex manifold `M`,
obtained by pulling back `dz₀ ∧ ⋯ ∧ dz_{d-1}` along each chart. -/
def ofCharts (d : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M] : CanonicalFormTrivialization d M := by
  let constSmooth : SmoothForm 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) ℂ (d + 0) :=
    SmoothForm.const (stdTopHolAlt d)
  let constForm : (ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).typeForms (F := ℂ) d 0 :=
    ⟨constSmooth,
      ((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).mem_typeForms d 0 _).mpr <|
        SmoothForm.isOfType_iff_forall.mpr ⟨by omega, fun x ↦ by
          rw [toEndomorphism_ofComplexManifold]
          have hconst : (constSmooth.1 x : (Fin d → ℂ) [⋀^Fin (d + 0)]→L[ℝ] ℂ) =
              stdTopHolAlt d := by
            ext v; exact SmoothForm.const_apply (stdTopHolAlt d) x v
          rw [hconst]
          exact stdTopHolAlt_isOfType d⟩⟩
  have hdel_const : (ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).delBar constForm.1 = 0 := by
    have hT : constForm.1.IsOfType (ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)) d 0 :=
      ((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).mem_typeForms d 0 _).mp constForm.2
    rw [hT.delBar_eq]
    have hd0 : mextDerivₗ 𝓘(ℝ, Fin d → ℂ) (d + 0) constForm.1 = 0 :=
      (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero constSmooth).mp
        (SmoothForm.isClosed_const (stdTopHolAlt d))
    rw [hd0, map_zero]
  let coverOf (x₀ : M) : Opens M :=
    ⟨(chartAt (Fin d → ℂ) x₀).source, (chartAt (Fin d → ℂ) x₀).open_source⟩
  let φOf (x₀ : M) : coverOf x₀ → Fin d → ℂ := fun y ↦ chartAt (Fin d → ℂ) x₀ y.1
  have hφC (x₀ : M) :
      ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ (φOf x₀) := fun y ↦
    ((contMDiffOn_chart (I := 𝓘(ℂ, Fin d → ℂ)) (x := x₀) (n := ∞) y.1 y.2).contMDiffAt
      ((chartAt (Fin d → ℂ) x₀).open_source.mem_nhds y.2)).comp y
      ((contMDiff_subtype_val (U := coverOf x₀)).contMDiffAt)
  have hφR (x₀ : M) :
      ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (φOf x₀) := by
    simpa only [modelWithCornersSelf_restrictScalars] using (hφC x₀).restrictScalars ℝ
  refine
    { ι := M
      cover := coverOf
      iSup_cover := le_antisymm le_top fun x _ ↦
        Opens.mem_iSup.mpr ⟨x, mem_chart_source (Fin d → ℂ) x⟩
      form := fun x₀ ↦
        ⟨SmoothForm.mpullback (φOf x₀) (hφR x₀) constForm.1,
          ((ofComplexManifold (Fin d → ℂ) (coverOf x₀)).mem_typeForms d 0 _).mpr <|
            (((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).mem_typeForms d 0 _).mp
              constForm.2).mpullback (hφR x₀)
              (isPseudoholomorphic_ofComplexManifold_iff.mpr
                ((hφC x₀).mdifferentiable (by simp)))⟩
      delBar_form := fun x₀ ↦ by
        apply Subtype.ext
        rw [coe_delBarType]
        change (ofComplexManifold (Fin d → ℂ) (coverOf x₀)).delBar
          (SmoothForm.mpullback (φOf x₀) (hφR x₀) constForm.1) = 0
        rw [← (ofComplexManifold (Fin d → ℂ) (coverOf x₀)).mpullback_delBar (hφR x₀)
          (isPseudoholomorphic_ofComplexManifold_iff.mpr ((hφC x₀).mdifferentiable (by simp)))
          constForm.1, hdel_const, map_zero]
      form_ne_zero := fun x₀ y h0 ↦ by
        let ψ : (Fin d → ℂ) → M := (chartAt (Fin d → ℂ) x₀).symm
        have hψ :
            MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ψ (φOf x₀ y) :=
          ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Fin d → ℂ)) (x := x₀) (n := ∞)
            (φOf x₀ y) ((chartAt (Fin d → ℂ) x₀).map_source y.2)).contMDiffAt
            ((chartAt (Fin d → ℂ) x₀).open_target.mem_nhds
              ((chartAt (Fin d → ℂ) x₀).map_source y.2))).mdifferentiableAt (by simp)
        have hφ_m : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
            (chartAt (Fin d → ℂ) x₀) y.1 :=
          ((contMDiffOn_chart (I := 𝓘(ℝ, Fin d → ℂ)) (x := x₀) (n := ∞)
            y.1 y.2).contMDiffAt
            ((chartAt (Fin d → ℂ) x₀).open_source.mem_nhds y.2)).mdifferentiableAt (by simp)
        have hcomp : (chartAt (Fin d → ℂ) x₀ ∘ ψ) =ᶠ[𝓝 (φOf x₀ y)] id := by
          filter_upwards [(chartAt (Fin d → ℂ) x₀).open_target.mem_nhds
            ((chartAt (Fin d → ℂ) x₀).map_source y.2)] with z hz
          exact (chartAt (Fin d → ℂ) x₀).right_inv hz
        have hsurj : Function.Surjective
            (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (φOf x₀) y) := by
          intro w
          let u : TangentSpace 𝓘(ℝ, Fin d → ℂ) y :=
            mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ψ (φOf x₀ y) w
          refine ⟨u, ?_⟩
          have hφ_eq : mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (φOf x₀) y u =
              mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
                (chartAt (Fin d → ℂ) x₀) y.1 u :=
            TauCeti.Manifold.mfderiv_comp_subtype_val_apply
              (U := coverOf x₀) (f := chartAt (Fin d → ℂ) x₀) u
          rw [hφ_eq]
          have hder :
              (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
                (chartAt (Fin d → ℂ) x₀) y.1).comp
              (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ψ (φOf x₀ y)) =
              ContinuousLinearMap.id ℝ (Fin d → ℂ) := by
            have hleft : ψ (φOf x₀ y) = y.1 := (chartAt (Fin d → ℂ) x₀).left_inv y.2
            have h1 := mfderiv_comp (g := (chartAt (Fin d → ℂ) x₀ : M → Fin d → ℂ))
              (f := ψ) (φOf x₀ y) (hleft.symm ▸ hφ_m) hψ
            rw [hleft] at h1
            rw [← h1, hcomp.mfderiv_eq, mfderiv_id]
            ext z; rfl
          exact congrFun (congrArg DFunLike.coe hder) w
        have h0' : TauCeti.mpullback 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
            (φOf x₀) constForm.1.1 y = 0 := by
          have hc := congrFun (SmoothForm.coe_mpullback (φOf x₀) (hφR x₀) constForm.1) y
          exact hc.symm.trans h0
        have hstd0 : stdTopHolAlt d = 0 := by
          ext v
          obtain ⟨u, hu⟩ : ∃ u : Fin (d + 0) → TangentSpace 𝓘(ℝ, Fin d → ℂ) y,
              ∀ r, mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
                (φOf x₀) y (u r) = v r := by
            choose u hu using fun r : Fin (d + 0) ↦ hsurj (v r)
            exact ⟨u, hu⟩
          have hv : (TauCeti.mpullback 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
              (φOf x₀) constForm.1.1 y) u = 0 :=
            congrFun (congrArg DFunLike.coe h0') u
          rw [TauCeti.mpullback_apply] at hv
          have hca := SmoothForm.const_apply (stdTopHolAlt d) (φOf x₀ y)
            (fun r ↦ mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
              (φOf x₀) y (u r))
          have hca' : (constForm.1.1 (φOf x₀ y))
              (fun r ↦ mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
                (φOf x₀) y (u r)) =
              stdTopHolAlt d v := by
            refine hca.trans (congrArg (stdTopHolAlt d) (funext fun r ↦ ?_))
            exact (NormedSpace.fromTangentSpace_apply _ _).trans (hu r)
          exact hca'.symm.trans hv
        exact stdTopHolAlt_ne_zero d hstd0 }

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M]
variable (T : CanonicalFormTrivialization d M)

/-- Every point of `M` lies in some open of `T.cover`. -/
theorem exists_mem_cover (x : M) : ∃ i, x ∈ T.cover i :=
  Opens.mem_iSup.mp (by rw [T.iSup_cover]; trivial)

/-- Transition cocycle `g_{ij}(x)` satisfying `form_j(x) = g_{ij}(x) • form_i(x)` on
`cover i ∩ cover j`. -/
def cocycle (i j : T.ι) (x : M) : ℂ := by
  classical
  exact if h : x ∈ T.cover i ∧ x ∈ T.cover j then
    unwedgeAlt d 0 ((T.form i).1.1 ⟨x, h.1⟩) ((T.form j).1.1 ⟨x, h.2⟩) 0
  else 0

/-- On `cover i ∩ cover j`, `form_j(x) = T.cocycle i j x • form_i(x)`. -/
theorem form_eq_cocycle_smul (i j : T.ι) {x : M} (hi : x ∈ T.cover i) (hj : x ∈ T.cover j) :
    ((T.form j).1.1 ⟨x, hj⟩ : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ) =
      T.cocycle i j x •
        ((T.form i).1.1 ⟨x, hi⟩ : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ) := by
  classical
  let ηi : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ := (T.form i).1.1 ⟨x, hi⟩
  let ηj : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ := (T.form j).1.1 ⟨x, hj⟩
  have hci : T.cocycle i j x = unwedgeAlt d 0 ηi ηj 0 := by simp [cocycle, hi, hj, ηi, ηj]
  rw [hci]
  have hTi : ηi.IsOfType (J₀ d) d 0 := by
    have h := (((ofComplexManifold (Fin d → ℂ) (T.cover i)).mem_typeForms d 0 _).mp
      (T.form i).2).apply ⟨x, hi⟩
    rwa [toEndomorphism_ofComplexManifold] at h
  have hTj : ηj.IsOfType (J₀ d) d 0 := by
    have h := (((ofComplexManifold (Fin d → ℂ) (T.cover j)).mem_typeForms d 0 _).mp
      (T.form j).2).apply ⟨x, hj⟩
    rwa [toEndomorphism_ofComplexManifold] at h
  exact topHolAlt_eq_unwedge_smul hTi (T.form_ne_zero i ⟨x, hi⟩) hTj

/-- The canonical holomorphic line bundle `K_M` associated to `T`. -/
def canonicalLineBundle : HolomorphicLineBundle (Fin d → ℂ) M where
  ι := T.ι
  cover := T.cover
  iSup_cover := T.iSup_cover
  cocycle := T.cocycle
  holomorphic_cocycle i j := by
    let U : Opens M := T.cover i ⊓ T.cover j
    let ηi := restrictTypeForm (inf_le_left : U ≤ T.cover i) (T.form i)
    let ηj := restrictTypeForm (inf_le_right : U ≤ T.cover j) (T.form j)
    have hηi : (ofComplexManifold (Fin d → ℂ) U).delBarType d 0 ηi = 0 := by
      rw [delBar_restrictTypeForm, T.delBar_form i]
      apply Subtype.ext; apply Subtype.ext; funext x; ext (v : Fin (d + 1) → Fin d → ℂ)
      exact restrictTypeForm_apply inf_le_left (0 : _) x v
    have hηj : (ofComplexManifold (Fin d → ℂ) U).delBarType d 0 ηj = 0 := by
      rw [delBar_restrictTypeForm, T.delBar_form j]
      apply Subtype.ext; apply Subtype.ext; funext x; ext (v : Fin (d + 1) → Fin d → ℂ)
      exact restrictTypeForm_apply inf_le_right (0 : _) x v
    have hηi0 : ∀ x : U, ηi.1.1 x ≠ 0 := fun x h0 ↦ T.form_ne_zero i ⟨x.1, x.2.1⟩ <| by
      ext (v : Fin (d + 0) → Fin d → ℂ)
      have hv := congrFun (congrArg DFunLike.coe h0) v
      have hr := restrictTypeForm_apply (inf_le_left : U ≤ T.cover i) (T.form i) x v
      exact hr.symm.trans hv
    have hhol := holomorphic_unwedge_zero ηi hηi hηi0 ηj hηj
    have hfun : (fun x : U ↦ T.cocycle i j x.1) =
        fun x : U ↦ unwedgeAlt d 0 (ηi.1.1 x) (ηj.1.1 x) 0 := funext fun x ↦ by
      classical
      have hi : (ηi.1.1 x : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ) =
          (T.form i).1.1 ⟨x.1, x.2.1⟩ := by
        ext v; exact restrictTypeForm_apply inf_le_left (T.form i) x v
      have hj : (ηj.1.1 x : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ) =
          (T.form j).1.1 ⟨x.1, x.2.2⟩ := by
        ext v; exact restrictTypeForm_apply inf_le_right (T.form j) x v
      have hx : x.1 ∈ T.cover i ∧ x.1 ∈ T.cover j := x.2
      simp only [cocycle, hx, hi, hj]
      exact congrArg
        (unwedgeAlt d 0 ((T.form i).1.1 ⟨x.1, x.2.1⟩) ((T.form j).1.1 ⟨x.1, x.2.2⟩))
        (Subsingleton.elim _ _)
    rw [hfun]; exact hhol
  cocycle_ne_zero i j x hi hj h0 := by
    have h := T.form_eq_cocycle_smul i j hi hj
    rw [h0, zero_smul] at h
    exact T.form_ne_zero j ⟨x, hj⟩ h
  cocycle_self i x hi := by
    let fi : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ := (T.form i).1.1 ⟨x, hi⟩
    have h : fi = T.cocycle i i x • fi := T.form_eq_cocycle_smul i i hi hi
    by_contra hne
    apply T.form_ne_zero i ⟨x, hi⟩
    ext v
    have hv : fi v = T.cocycle i i x * fi v := congrFun (congrArg DFunLike.coe h) v
    have h0 : (T.cocycle i i x - 1) * fi v = 0 := by linear_combination -hv
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne)
  cocycle_mul i j k x hi hj hk := by
    let fi : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ := (T.form i).1.1 ⟨x, hi⟩
    let fj : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ := (T.form j).1.1 ⟨x, hj⟩
    let fk : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ := (T.form k).1.1 ⟨x, hk⟩
    have h1 : fj = T.cocycle i j x • fi := T.form_eq_cocycle_smul i j hi hj
    have h2 : fk = T.cocycle j k x • fj := T.form_eq_cocycle_smul j k hj hk
    have h3 : fk = T.cocycle i k x • fi := T.form_eq_cocycle_smul i k hi hk
    by_contra hne
    apply T.form_ne_zero i ⟨x, hi⟩
    ext v
    have hv1 : fj v = T.cocycle i j x * fi v := congrFun (congrArg DFunLike.coe h1) v
    have hv2 : fk v = T.cocycle j k x * fj v := congrFun (congrArg DFunLike.coe h2) v
    have hv3 : fk v = T.cocycle i k x * fi v := congrFun (congrArg DFunLike.coe h3) v
    have h0 : (T.cocycle i j x * T.cocycle j k x - T.cocycle i k x) * fi v = 0 := by
      linear_combination -hv2 - T.cocycle j k x * hv1 + hv3
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne)

/-- The trivializing cover of `T.canonicalLineBundle` is `T.cover`. -/
@[simp]
theorem canonicalLineBundle_cover (i : T.ι) : T.canonicalLineBundle.cover i = T.cover i := rfl

/-- The transition cocycle of `T.canonicalLineBundle` is `T.cocycle`. -/
@[simp]
theorem canonicalLineBundle_cocycle (i j : T.ι) (x : M) :
    T.canonicalLineBundle.cocycle i j x = T.cocycle i j x := rfl

end CanonicalFormTrivialization

end CanonicalBundle

end AlgebraicGeometry.Kollar

end

end

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Topology Opposite TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace AlgebraicGeometry.Kollar

section GenericBundleEquiv

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private def mkDolbeaultComplexIso {L₁ L₂ : HolomorphicLineBundle E M} {p₁ p₂ : ℕ}
    (e : ∀ q : ℕ,
      BundleDolbeaultForm L₁ ⊤ p₁ q ≃ₗ[ℂ] BundleDolbeaultForm L₂ ⊤ p₂ q)
    (hdel : ∀ (q : ℕ) (α : BundleDolbeaultForm L₁ ⊤ p₁ q),
      BundleDolbeaultForm.delBarBundle L₂ ⊤ p₂ q (e q α) =
        e (q + 1) (BundleDolbeaultForm.delBarBundle L₁ ⊤ p₁ q α)) :
    dolbeaultBundleComplex L₁ p₁ ≅ dolbeaultBundleComplex L₂ p₂ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q ↦ (e q).toModuleIso)
    fun q r hqr ↦ by
      rcases hqr with rfl
      rw [dolbeaultBundleComplex_d_succ, dolbeaultBundleComplex_d_succ]
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro α
      exact hdel q α

private def mkHolomorphicBundleFormEquiv {L₁ L₂ : HolomorphicLineBundle E M} {p₁ p₂ : ℕ}
    (W : Opens M)
    (e0 : BundleDolbeaultForm L₁ W p₁ 0 ≃ₗ[ℂ] BundleDolbeaultForm L₂ W p₂ 0)
    (e1 : BundleDolbeaultForm L₁ W p₁ 1 ≃ₗ[ℂ] BundleDolbeaultForm L₂ W p₂ 1)
    (hdel : ∀ α : BundleDolbeaultForm L₁ W p₁ 0,
      BundleDolbeaultForm.delBarBundle L₂ W p₂ 0 (e0 α) =
        e1 (BundleDolbeaultForm.delBarBundle L₁ W p₁ 0 α)) :
    HolomorphicBundleForm L₁ W p₁ ≃ₗ[ℂ] HolomorphicBundleForm L₂ W p₂ where
  toFun α := ⟨e0 α.1, by
    rw [LinearMap.mem_ker, hdel α.1, LinearMap.mem_ker.mp α.2, LinearEquiv.map_zero]⟩
  map_add' α₁ α₂ := Subtype.ext (e0.map_add α₁.1 α₂.1)
  map_smul' c α := Subtype.ext (e0.map_smul c α.1)
  invFun β := ⟨e0.symm β.1, by
    rw [LinearMap.mem_ker]
    have h0 := (hdel (e0.symm β.1)).symm
    rw [LinearEquiv.apply_symm_apply] at h0
    exact e1.injective (h0.trans ((LinearMap.mem_ker.mp β.2).trans e1.map_zero.symm))⟩
  left_inv α := Subtype.ext (e0.symm_apply_apply α.1)
  right_inv β := Subtype.ext (e0.apply_symm_apply β.1)

private def mkHolomorphicBundleFormIso {L₁ L₂ : HolomorphicLineBundle E M} {p₁ p₂ : ℕ}
    (W : Opens M)
    (e0 : BundleDolbeaultForm L₁ W p₁ 0 ≃ₗ[ℂ] BundleDolbeaultForm L₂ W p₂ 0)
    (e1 : BundleDolbeaultForm L₁ W p₁ 1 ≃ₗ[ℂ] BundleDolbeaultForm L₂ W p₂ 1)
    (hdel : ∀ α : BundleDolbeaultForm L₁ W p₁ 0,
      BundleDolbeaultForm.delBarBundle L₂ W p₂ 0 (e0 α) =
        e1 (BundleDolbeaultForm.delBarBundle L₁ W p₁ 0 α)) :
    ModuleCat.of ℂ (HolomorphicBundleForm L₁ W p₁) ≅
      ModuleCat.of ℂ (HolomorphicBundleForm L₂ W p₂) :=
  let eqv := mkHolomorphicBundleFormEquiv W e0 e1 hdel
  { hom := ModuleCat.ofHom eqv.toLinearMap
    inv := ModuleCat.ofHom eqv.symm.toLinearMap
    hom_inv_id := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro α; exact eqv.symm_apply_apply α
    inv_hom_id := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro β; exact eqv.apply_symm_apply β }

private def mkHolomorphicBundleFormSheafIso
    {L₁ L₂ : HolomorphicLineBundle E M} {p₁ p₂ : ℕ}
    (e : ∀ (W : Opens M) (q : ℕ),
      BundleDolbeaultForm L₁ W p₁ q ≃ₗ[ℂ] BundleDolbeaultForm L₂ W p₂ q)
    (hdel : ∀ (W : Opens M) (α : BundleDolbeaultForm L₁ W p₁ 0),
      BundleDolbeaultForm.delBarBundle L₂ W p₂ 0 (e W 0 α) =
        e W 1 (BundleDolbeaultForm.delBarBundle L₁ W p₁ 0 α))
    (hres : ∀ {V W : Opens M} (h : V ≤ W) (α : BundleDolbeaultForm L₁ W p₁ 0),
      BundleDolbeaultForm.restrict h p₂ 0 (e W 0 α) =
        e V 0 (BundleDolbeaultForm.restrict h p₁ 0 α)) :
    holomorphicBundleFormSheaf L₁ p₁ ≅ holomorphicBundleFormSheaf L₂ p₂ :=
  let eNat :
      (holomorphicBundleFormSheaf L₁ p₁).obj ≅ (holomorphicBundleFormSheaf L₂ p₂).obj :=
    NatIso.ofComponents (fun W ↦
      mkHolomorphicBundleFormIso W.unop (e W.unop 0) (e W.unop 1) (hdel W.unop))
      fun f ↦ by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro α
        exact Subtype.ext (hres f.unop.le α.1).symm
  { hom := ⟨eNat.hom⟩, inv := ⟨eNat.inv⟩,
    hom_inv_id := Sheaf.hom_ext eNat.hom_inv_id,
    inv_hom_id := Sheaf.hom_ext eNat.inv_hom_id }

end GenericBundleEquiv

namespace CanonicalFormTrivialization

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M]
variable (T : CanonicalFormTrivialization d M)

private def wedgeFormRough (L : HolomorphicLineBundle (Fin d → ℂ) M) (W : Opens M) (q : ℕ)
    (α : BundleDolbeaultForm (T.canonicalLineBundle.tensor L) W 0 q) (k : L.ι) :
    RoughForm 𝓘(ℝ, Fin d → ℂ) (W ⊓ L.cover k : Opens M) ℂ (d + q) := fun x ↦
  let i := (T.exists_mem_cover x.1).choose
  have hi : x.1 ∈ T.cover i := (T.exists_mem_cover x.1).choose_spec
  ((-1 : ℂ) ^ (d * q)) • ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
    ((T.form i).1.1 ⟨x.1, hi⟩ : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ)
    (altCast (Nat.zero_add q)
      ((α.localForm (i, k)).1.1 ⟨x.1, x.2.1, hi, x.2.2⟩ :
        (Fin d → ℂ) [⋀^Fin (0 + q)]→L[ℝ] ℂ))

private lemma wedgeFormRough_eq (L : HolomorphicLineBundle (Fin d → ℂ) M) (W : Opens M)
    (q : ℕ) (α : BundleDolbeaultForm (T.canonicalLineBundle.tensor L) W 0 q) (k : L.ι)
    (i : T.ι) (x : (W ⊓ L.cover k : Opens M)) (hi : x.1 ∈ T.cover i) :
    (T.wedgeFormRough L W q α k x : (Fin d → ℂ) [⋀^Fin (d + q)]→L[ℝ] ℂ) =
      ((-1 : ℂ) ^ (d * q)) • ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
        ((T.form i).1.1 ⟨x.1, hi⟩ : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ)
        (altCast (Nat.zero_add q)
          ((α.localForm (i, k)).1.1 ⟨x.1, x.2.1, hi, x.2.2⟩ :
            (Fin d → ℂ) [⋀^Fin (0 + q)]→L[ℝ] ℂ)) := by
  let i₀ := (T.exists_mem_cover x.1).choose
  have hi₀ : x.1 ∈ T.cover i₀ := (T.exists_mem_cover x.1).choose_spec
  have hcomp := α.compat (i₀, k) (i, k) x.1 x.2.1 ⟨hi₀, x.2.2⟩ ⟨hi, x.2.2⟩
  have hαeq : ((α.localForm (i₀, k)).1.1 ⟨x.1, x.2.1, hi₀, x.2.2⟩ :
        (Fin d → ℂ) [⋀^Fin (0 + q)]→L[ℝ] ℂ) =
      T.cocycle i₀ i x.1 • ((α.localForm (i, k)).1.1 ⟨x.1, x.2.1, hi, x.2.2⟩ :
        (Fin d → ℂ) [⋀^Fin (0 + q)]→L[ℝ] ℂ) := by
    ext v
    have hv := hcomp v
    change ((α.localForm (i₀, k)).1.1 ⟨x.1, x.2.1, hi₀, x.2.2⟩ :
        (Fin d → ℂ) [⋀^Fin (0 + q)]→L[ℝ] ℂ) v =
      T.cocycle i₀ i x.1 * L.cocycle k k x.1 *
        ((α.localForm (i, k)).1.1 ⟨x.1, x.2.1, hi, x.2.2⟩ :
          (Fin d → ℂ) [⋀^Fin (0 + q)]→L[ℝ] ℂ) v at hv
    rw [L.cocycle_self k x.1 x.2.2, mul_one] at hv
    exact hv
  exact pairedWedge_cocycle_swap (T.cocycle i₀ i x.1) ((-1 : ℂ) ^ (d * q))
    ((T.form i₀).1.1 ⟨x.1, hi₀⟩) ((T.form i).1.1 ⟨x.1, hi⟩)
    ((α.localForm (i₀, k)).1.1 ⟨x.1, x.2.1, hi₀, x.2.2⟩)
    ((α.localForm (i, k)).1.1 ⟨x.1, x.2.1, hi, x.2.2⟩)
    (T.form_eq_cocycle_smul i₀ i hi₀ hi) hαeq

private lemma wedgeFormRough_smooth (L : HolomorphicLineBundle (Fin d → ℂ) M) (W : Opens M)
    (q : ℕ) (α : BundleDolbeaultForm (T.canonicalLineBundle.tensor L) W 0 q) (k : L.ι) :
    IsSmoothForm 𝓘(ℝ, Fin d → ℂ) ∞ (T.wedgeFormRough L W q α k) := by
  refine IsSmoothForm.of_mpullback_inclusion
    (W := W ⊓ L.cover k)
    (U := fun i : T.ι ↦ W ⊓ (T.cover i ⊓ L.cover k))
    (hU := fun _ _ hz ↦ ⟨hz.1, hz.2.2⟩)
    (hcover := fun x ↦ by
      obtain ⟨i, hi⟩ := T.exists_mem_cover x.1
      exact ⟨i, ⟨x.2.1, hi, x.2.2⟩⟩)
    fun i ↦ ?_
  let hinc : W ⊓ (T.cover i ⊓ L.cover k) ≤ W ⊓ L.cover k := fun _ hz ↦ ⟨hz.1, hz.2.2⟩
  let hti : W ⊓ (T.cover i ⊓ L.cover k) ≤ T.cover i := fun _ hz ↦ hz.2.1
  let ηV := restrictTypeForm hti (T.form i)
  let wV := ((-1 : ℂ) ^ (d * q)) • wedgeTopTypeForm ηV (α.localForm (i, k))
  have hEq : TauCeti.mpullback 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (Opens.inclusion hinc) (T.wedgeFormRough L W q α k) = wV.1.1 := by
    funext y; ext (v : Fin (d + q) → Fin d → ℂ)
    rw [TauCeti.mpullback_inclusion_apply (h := hinc)]
    have h1 := congrFun (congrArg DFunLike.coe
      (T.wedgeFormRough_eq L W q α k i ⟨y.1, y.2.1, y.2.2.2⟩ y.2.2.1)) v
    have hηy : (ηV.1.1 y : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ) =
        (T.form i).1.1 ⟨y.1, y.2.2.1⟩ := by
      ext u; exact restrictTypeForm_apply hti (T.form i) y u
    have hw := wedgeTopTypeForm_apply ηV (α.localForm (i, k)) y v
    refine h1.trans ?_
    change (-1 : ℂ) ^ (d * q) * ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
      ((T.form i).1.1 ⟨y.1, y.2.2.1⟩)
      (altCast (Nat.zero_add q) ((α.localForm (i, k)).1.1 y)) v =
      (-1 : ℂ) ^ (d * q) * (wedgeTopTypeForm ηV (α.localForm (i, k))).1.1 y v
    exact congrArg ((-1 : ℂ) ^ (d * q) * ·) (by rw [hw, hηy]; rfl)
  rw [hEq]; exact wV.1.isSmoothForm

private lemma wedgeFormRough_type (L : HolomorphicLineBundle (Fin d → ℂ) M) (W : Opens M)
    (q : ℕ) (α : BundleDolbeaultForm (T.canonicalLineBundle.tensor L) W 0 q) (k : L.ι) :
    SmoothForm.IsOfType
      (⟨T.wedgeFormRough L W q α k,
        (T.wedgeFormRough_smooth L W q α k).mem_smoothBundleForms⟩ :
        SmoothForm 𝓘(ℝ, Fin d → ℂ) (W ⊓ L.cover k : Opens M) ℂ (d + q))
      (ofComplexManifold (Fin d → ℂ) (W ⊓ L.cover k : Opens M)) d q := by
  refine SmoothForm.isOfType_iff_forall.mpr ⟨rfl, fun x ↦ ?_⟩
  rw [toEndomorphism_ofComplexManifold]
  obtain ⟨i, hi⟩ := T.exists_mem_cover x.1
  change (T.wedgeFormRough L W q α k x :
    (Fin d → ℂ) [⋀^Fin (d + q)]→L[ℝ] ℂ).IsOfType (J₀ d) d q
  rw [T.wedgeFormRough_eq L W q α k i x hi]
  have hTi : ((T.form i).1.1 ⟨x.1, hi⟩ :
      (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ).IsOfType (J₀ d) d 0 := by
    have h := (((ofComplexManifold (Fin d → ℂ) (T.cover i)).mem_typeForms d 0 _).mp
      (T.form i).2).apply ⟨x.1, hi⟩
    rwa [toEndomorphism_ofComplexManifold] at h
  have hTα : (altCast (Nat.zero_add q) ((α.localForm (i, k)).1.1 ⟨x.1, x.2.1, hi, x.2.2⟩ :
      (Fin d → ℂ) [⋀^Fin (0 + q)]→L[ℝ] ℂ)).IsOfType (J₀ d) 0 q := by
    have h := (((ofComplexManifold (Fin d → ℂ)
        (W ⊓ (T.cover i ⊓ L.cover k) : Opens M)).mem_typeForms 0 q _).mp
      (α.localForm (i, k)).2).apply ⟨x.1, x.2.1, hi, x.2.2⟩
    rw [toEndomorphism_ofComplexManifold] at h
    exact altCast_isOfType (Nat.zero_add q) h
  have hpair : (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
      ((T.form i).1.1 ⟨x.1, hi⟩ : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ)
      (altCast (Nat.zero_add q) ((α.localForm (i, k)).1.1 ⟨x.1, x.2.1, hi, x.2.2⟩ :
        (Fin d → ℂ) [⋀^Fin (0 + q)]→L[ℝ] ℂ))).IsOfType (J₀ d) d q := by
    simpa [Nat.add_zero, Nat.zero_add] using
      hTi.pairedWedge mulℂ_smul_left mulℂ_smul_right hTα
  exact hpair.smul ((-1 : ℂ) ^ (d * q))

private lemma wedgeFormRough_compat (L : HolomorphicLineBundle (Fin d → ℂ) M) (W : Opens M)
    (q : ℕ) (α : BundleDolbeaultForm (T.canonicalLineBundle.tensor L) W 0 q)
    (k l : L.ι) (x : M) (hxW : x ∈ W) (hk : x ∈ L.cover k) (hl : x ∈ L.cover l)
    (v : Fin (d + q) → Fin d → ℂ) :
    (T.wedgeFormRough L W q α k ⟨x, hxW, hk⟩ :
      (Fin d → ℂ) [⋀^Fin (d + q)]→L[ℝ] ℂ) v =
      L.cocycle k l x *
        (T.wedgeFormRough L W q α l ⟨x, hxW, hl⟩ :
          (Fin d → ℂ) [⋀^Fin (d + q)]→L[ℝ] ℂ) v := by
  obtain ⟨i, hi⟩ := T.exists_mem_cover x
  have hcomp := α.compat (i, k) (i, l) x hxW ⟨hi, hk⟩ ⟨hi, hl⟩
  have hαeq : ((α.localForm (i, k)).1.1 ⟨x, hxW, hi, hk⟩ :
        (Fin d → ℂ) [⋀^Fin (0 + q)]→L[ℝ] ℂ) =
      L.cocycle k l x • ((α.localForm (i, l)).1.1 ⟨x, hxW, hi, hl⟩ :
        (Fin d → ℂ) [⋀^Fin (0 + q)]→L[ℝ] ℂ) := by
    ext u
    have hu := hcomp u
    change ((α.localForm (i, k)).1.1 ⟨x, hxW, hi, hk⟩ :
        (Fin d → ℂ) [⋀^Fin (0 + q)]→L[ℝ] ℂ) u =
      T.canonicalLineBundle.cocycle i i x * L.cocycle k l x *
        ((α.localForm (i, l)).1.1 ⟨x, hxW, hi, hl⟩ :
          (Fin d → ℂ) [⋀^Fin (0 + q)]→L[ℝ] ℂ) u at hu
    rw [T.canonicalLineBundle.cocycle_self i x hi, one_mul] at hu
    exact hu
  have hL := congrFun (congrArg DFunLike.coe
    (T.wedgeFormRough_eq L W q α k i ⟨x, hxW, hk⟩ hi)) v
  have hR := congrFun (congrArg DFunLike.coe
    (T.wedgeFormRough_eq L W q α l i ⟨x, hxW, hl⟩ hi)) v
  let ηi : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ := (T.form i).1.1 ⟨x, hi⟩
  let αl : (Fin d → ℂ) [⋀^Fin (0 + q)]→L[ℝ] ℂ :=
    (α.localForm (i, l)).1.1 ⟨x, hxW, hi, hl⟩
  have hmid : (((-1 : ℂ) ^ (d * q)) •
      ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ ηi
        (altCast (Nat.zero_add q) ((α.localForm (i, k)).1.1 ⟨x, hxW, hi, hk⟩))) v =
      L.cocycle k l x * (((-1 : ℂ) ^ (d * q)) •
        ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ ηi
          (altCast (Nat.zero_add q) αl)) v := by
    have heq : (α.localForm (i, k)).1.1 ⟨x, hxW, hi, hk⟩ = L.cocycle k l x • αl := hαeq
    rw [heq, map_smul, pairedWedge_smul_right]
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]; ring
  exact hL.trans (hmid.trans (congrArg (L.cocycle k l x * ·) hR.symm))

private def wedgeFormToFun (L : HolomorphicLineBundle (Fin d → ℂ) M) (W : Opens M) (q : ℕ)
    (α : BundleDolbeaultForm (T.canonicalLineBundle.tensor L) W 0 q) :
    BundleDolbeaultForm L W d q :=
  ⟨fun k ↦ ⟨⟨T.wedgeFormRough L W q α k,
      (T.wedgeFormRough_smooth L W q α k).mem_smoothBundleForms⟩,
    ((ofComplexManifold (Fin d → ℂ) (W ⊓ L.cover k : Opens M)).mem_typeForms d q _).mpr
      (T.wedgeFormRough_type L W q α k)⟩,
   T.wedgeFormRough_compat L W q α⟩

private lemma restrict_form_ne_zero (L : HolomorphicLineBundle (Fin d → ℂ) M) (W : Opens M)
    (i : T.ι) (k : L.ι) (x : (W ⊓ (T.cover i ⊓ L.cover k) : Opens M)) :
    (restrictTypeForm
      (fun _ hz ↦ hz.2.1 : W ⊓ (T.cover i ⊓ L.cover k) ≤ T.cover i)
      (T.form i)).1.1 x ≠ 0 :=
  fun h0 ↦ T.form_ne_zero i ⟨x.1, x.2.2.1⟩ <| by
    ext (v : Fin (d + 0) → Fin d → ℂ)
    have hv := congrFun (congrArg DFunLike.coe h0) v
    have hr := restrictTypeForm_apply
      (fun _ hz ↦ hz.2.1 : W ⊓ (T.cover i ⊓ L.cover k) ≤ T.cover i) (T.form i) x v
    exact hr.symm.trans hv

private def wedgeFormInvLoc (L : HolomorphicLineBundle (Fin d → ℂ) M) (W : Opens M) (q : ℕ)
    (β : BundleDolbeaultForm L W d q) (p : T.ι × L.ι) :
    (ofComplexManifold (Fin d → ℂ) (W ⊓ (T.cover p.1 ⊓ L.cover p.2) : Opens M)).typeForms
      (F := ℂ) 0 q :=
  ((-1 : ℂ) ^ (d * q)) • unwedgeSmoothTypeForm
    (restrictTypeForm
      (fun _ hz ↦ hz.2.1 : W ⊓ (T.cover p.1 ⊓ L.cover p.2) ≤ T.cover p.1) (T.form p.1))
    (T.restrict_form_ne_zero L W p.1 p.2)
    (restrictTypeForm
      (fun _ hz ↦ ⟨hz.1, hz.2.2⟩ : W ⊓ (T.cover p.1 ⊓ L.cover p.2) ≤ W ⊓ L.cover p.2)
      (β.localForm p.2))

private lemma wedgeFormInvLoc_apply (L : HolomorphicLineBundle (Fin d → ℂ) M) (W : Opens M)
    (q : ℕ) (β : BundleDolbeaultForm L W d q) (i : T.ι) (k : L.ι)
    (x : (W ⊓ (T.cover i ⊓ L.cover k) : Opens M)) (v : Fin (0 + q) → Fin d → ℂ) :
    ((T.wedgeFormInvLoc L W q β (i, k)).1.1 x : (Fin d → ℂ) [⋀^Fin (0 + q)]→L[ℝ] ℂ) v =
      ((-1 : ℂ) ^ (d * q)) * unwedgeAlt d q
        ((T.form i).1.1 ⟨x.1, x.2.2.1⟩ : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ)
        ((β.localForm k).1.1 ⟨x.1, x.2.1, x.2.2.2⟩ :
          (Fin d → ℂ) [⋀^Fin (d + q)]→L[ℝ] ℂ)
        (v ∘ finCongr (Nat.zero_add q).symm) := by
  have hη : ((restrictTypeForm
      (fun _ hz ↦ hz.2.1 : W ⊓ (T.cover i ⊓ L.cover k) ≤ T.cover i) (T.form i)).1.1 x :
      (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ) = (T.form i).1.1 ⟨x.1, x.2.2.1⟩ := by
    ext u; exact restrictTypeForm_apply
      (fun _ hz ↦ hz.2.1 : W ⊓ (T.cover i ⊓ L.cover k) ≤ T.cover i) (T.form i) x u
  have hβ : ((restrictTypeForm
      (fun _ hz ↦ ⟨hz.1, hz.2.2⟩ : W ⊓ (T.cover i ⊓ L.cover k) ≤ W ⊓ L.cover k)
      (β.localForm k)).1.1 x : (Fin d → ℂ) [⋀^Fin (d + q)]→L[ℝ] ℂ) =
      (β.localForm k).1.1 ⟨x.1, x.2.1, x.2.2.2⟩ := by
    ext u; exact restrictTypeForm_apply
      (fun _ hz ↦ ⟨hz.1, hz.2.2⟩ : W ⊓ (T.cover i ⊓ L.cover k) ≤ W ⊓ L.cover k)
      (β.localForm k) x u
  have hu := unwedgeSmoothTypeForm_apply
    (restrictTypeForm
      (fun _ hz ↦ hz.2.1 : W ⊓ (T.cover i ⊓ L.cover k) ≤ T.cover i) (T.form i))
    (T.restrict_form_ne_zero L W i k)
    (restrictTypeForm
      (fun _ hz ↦ ⟨hz.1, hz.2.2⟩ : W ⊓ (T.cover i ⊓ L.cover k) ≤ W ⊓ L.cover k)
      (β.localForm k)) x v
  rw [hη, hβ] at hu
  exact congrArg (((-1 : ℂ) ^ (d * q)) * ·) hu

private lemma wedgeFormInvLoc_compat (L : HolomorphicLineBundle (Fin d → ℂ) M) (W : Opens M)
    (q : ℕ) (β : BundleDolbeaultForm L W d q)
    (p r : (T.canonicalLineBundle.tensor L).ι) (x : M) (hxW : x ∈ W)
    (hp : x ∈ (T.canonicalLineBundle.tensor L).cover p)
    (hr : x ∈ (T.canonicalLineBundle.tensor L).cover r)
    (v : Fin (0 + q) → Fin d → ℂ) :
    ((T.wedgeFormInvLoc L W q β p).1.1 ⟨x, hxW, hp⟩ :
      (Fin d → ℂ) [⋀^Fin (0 + q)]→L[ℝ] ℂ) v =
      (T.canonicalLineBundle.tensor L).cocycle p r x *
        ((T.wedgeFormInvLoc L W q β r).1.1 ⟨x, hxW, hr⟩ :
          (Fin d → ℂ) [⋀^Fin (0 + q)]→L[ℝ] ℂ) v := by
  rcases p with ⟨i, k⟩
  rcases r with ⟨j, l⟩
  have hpi : x ∈ T.cover i := hp.1
  have hpk : x ∈ L.cover k := hp.2
  have hrj : x ∈ T.cover j := hr.1
  have hrl : x ∈ L.cover l := hr.2
  let ηp : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ := (T.form i).1.1 ⟨x, hpi⟩
  let ηr : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ := (T.form j).1.1 ⟨x, hrj⟩
  let βp : (Fin d → ℂ) [⋀^Fin (d + q)]→L[ℝ] ℂ := (β.localForm k).1.1 ⟨x, hxW, hpk⟩
  let βr : (Fin d → ℂ) [⋀^Fin (d + q)]→L[ℝ] ℂ := (β.localForm l).1.1 ⟨x, hxW, hrl⟩
  have hβrel : βp = L.cocycle k l x • βr := by
    ext u; exact β.compat k l x hxW hpk hrl u
  have hηrel : ηr = T.cocycle i j x • ηp := T.form_eq_cocycle_smul i j hpi hrj
  have hTp : ηp.IsOfType (J₀ d) d 0 := by
    have h := (((ofComplexManifold (Fin d → ℂ) (T.cover i)).mem_typeForms d 0 _).mp
      (T.form i).2).apply ⟨x, hpi⟩
    rwa [toEndomorphism_ofComplexManifold] at h
  have hTr : ηr.IsOfType (J₀ d) d 0 := by
    have h := (((ofComplexManifold (Fin d → ℂ) (T.cover j)).mem_typeForms d 0 _).mp
      (T.form j).2).apply ⟨x, hrj⟩
    rwa [toEndomorphism_ofComplexManifold] at h
  have hTβr : βr.IsOfType (J₀ d) d q := by
    have h := (((ofComplexManifold (Fin d → ℂ)
      (W ⊓ L.cover l : Opens M)).mem_typeForms d q _).mp
      (β.localForm l).2).apply ⟨x, hxW, hrl⟩
    rwa [toEndomorphism_ofComplexManifold] at h
  have hunw_scale : unwedgeAlt d q ηp βr = T.cocycle i j x • unwedgeAlt d q ηr βr := by
    have hpw : ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ ηp
        (T.cocycle i j x • unwedgeAlt d q ηr βr) = βr := by
      rw [pairedWedge_smul_right, ← pairedWedge_smul_left, ← hηrel]
      exact pairedWedge_unwedgeAlt hTr (T.form_ne_zero j ⟨x, hrj⟩) hTβr
    exact (congrArg (unwedgeAlt d q ηp) hpw.symm).trans
      (unwedgeAlt_pairedWedge hTp (T.form_ne_zero i ⟨x, hpi⟩)
        ((unwedgeAlt_isOfType hTβr).smul _))
  have hl1 := T.wedgeFormInvLoc_apply L W q β i k ⟨x, hxW, hpi, hpk⟩ v
  have hr1 := T.wedgeFormInvLoc_apply L W q β j l ⟨x, hxW, hrj, hrl⟩ v
  have hmid :
      ((-1 : ℂ) ^ (d * q)) * unwedgeAlt d q ηp βp (v ∘ finCongr (Nat.zero_add q).symm) =
      T.cocycle i j x * L.cocycle k l x *
        (((-1 : ℂ) ^ (d * q)) *
          unwedgeAlt d q ηr βr (v ∘ finCongr (Nat.zero_add q).symm)) := by
    rw [hβrel, unwedgeAlt_smul, hunw_scale]
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring
  exact hl1.trans (hmid.trans (congrArg (T.cocycle i j x * L.cocycle k l x * ·) hr1.symm))

private def wedgeFormInvFun (L : HolomorphicLineBundle (Fin d → ℂ) M) (W : Opens M) (q : ℕ)
    (β : BundleDolbeaultForm L W d q) :
    BundleDolbeaultForm (T.canonicalLineBundle.tensor L) W 0 q :=
  ⟨T.wedgeFormInvLoc L W q β, T.wedgeFormInvLoc_compat L W q β⟩

private lemma wedgeFormEquiv_sign_sq (q : ℕ) :
    ((-1 : ℂ) ^ (d * q)) * ((-1 : ℂ) ^ (d * q)) = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

private lemma wedgeFormEquiv_left_inv (L : HolomorphicLineBundle (Fin d → ℂ) M) (W : Opens M)
    (q : ℕ) (α : BundleDolbeaultForm (T.canonicalLineBundle.tensor L) W 0 q) :
    T.wedgeFormInvFun L W q (T.wedgeFormToFun L W q α) = α := by
  apply BundleDolbeaultForm.ext; intro p x v
  rcases p with ⟨i, k⟩
  rcases x with ⟨x, hxW, hxi, hxk⟩
  let ηp : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ := (T.form i).1.1 ⟨x, hxi⟩
  let αp : (Fin d → ℂ) [⋀^Fin (0 + q)]→L[ℝ] ℂ :=
    (α.localForm (i, k)).1.1 ⟨x, hxW, hxi, hxk⟩
  have hTp : ηp.IsOfType (J₀ d) d 0 := by
    have h := (((ofComplexManifold (Fin d → ℂ) (T.cover i)).mem_typeForms d 0 _).mp
      (T.form i).2).apply ⟨x, hxi⟩
    rwa [toEndomorphism_ofComplexManifold] at h
  have hTα : (altCast (Nat.zero_add q) αp).IsOfType (J₀ d) 0 q := by
    let xV : (W ⊓ (T.cover i ⊓ L.cover k) : Opens M) := ⟨x, hxW, hxi, hxk⟩
    have h : αp.IsOfType
        ((ofComplexManifold (Fin d → ℂ)
          (W ⊓ (T.cover i ⊓ L.cover k) : Opens M)).toEndomorphism xV) 0 q :=
      (((ofComplexManifold (Fin d → ℂ)
        (W ⊓ (T.cover i ⊓ L.cover k) : Opens M)).mem_typeForms 0 q _).mp
        (α.localForm (i, k)).2).apply xV
    rw [toEndomorphism_ofComplexManifold] at h
    exact altCast_isOfType (Nat.zero_add q) h
  have hinv :=
    T.wedgeFormInvLoc_apply L W q (T.wedgeFormToFun L W q α) i k ⟨x, hxW, hxi, hxk⟩ v
  have hto : (((T.wedgeFormToFun L W q α).localForm k).1.1 ⟨x, hxW, hxk⟩ :
      (Fin d → ℂ) [⋀^Fin (d + q)]→L[ℝ] ℂ) =
      ((-1 : ℂ) ^ (d * q)) •
        ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ ηp
          (altCast (Nat.zero_add q) αp) :=
    T.wedgeFormRough_eq L W q α k i ⟨x, hxW, hxk⟩ hxi
  have hstep : ((-1 : ℂ) ^ (d * q)) * unwedgeAlt d q ηp
      (((T.wedgeFormToFun L W q α).localForm k).1.1 ⟨x, hxW, hxk⟩ :
        (Fin d → ℂ) [⋀^Fin (d + q)]→L[ℝ] ℂ)
      (v ∘ finCongr (Nat.zero_add q).symm) = αp v := by
    rw [hto, unwedgeAlt_smul,
      unwedgeAlt_pairedWedge hTp (T.form_ne_zero i ⟨x, hxi⟩) hTα,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, altCast_apply, ← mul_assoc,
      wedgeFormEquiv_sign_sq (d := d) q, one_mul]
    exact congrArg αp (funext fun r ↦ by simp)
  exact hinv.trans hstep

private lemma wedgeFormEquiv_right_inv (L : HolomorphicLineBundle (Fin d → ℂ) M) (W : Opens M)
    (q : ℕ) (β : BundleDolbeaultForm L W d q) :
    T.wedgeFormToFun L W q (T.wedgeFormInvFun L W q β) = β := by
  apply BundleDolbeaultForm.ext; intro k x v
  rcases x with ⟨x, hxW, hxk⟩
  let i₀ := (T.exists_mem_cover x).choose
  have hi₀ : x ∈ T.cover i₀ := (T.exists_mem_cover x).choose_spec
  let ηi₀ : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ := (T.form i₀).1.1 ⟨x, hi₀⟩
  let βx : (Fin d → ℂ) [⋀^Fin (d + q)]→L[ℝ] ℂ := (β.localForm k).1.1 ⟨x, hxW, hxk⟩
  have hTi₀ : ηi₀.IsOfType (J₀ d) d 0 := by
    have h := (((ofComplexManifold (Fin d → ℂ) (T.cover i₀)).mem_typeForms d 0 _).mp
      (T.form i₀).2).apply ⟨x, hi₀⟩
    rwa [toEndomorphism_ofComplexManifold] at h
  have hTβ : βx.IsOfType (J₀ d) d q := by
    have h := (((ofComplexManifold (Fin d → ℂ)
      (W ⊓ L.cover k : Opens M)).mem_typeForms d q _).mp
      (β.localForm k).2).apply ⟨x, hxW, hxk⟩
    rwa [toEndomorphism_ofComplexManifold] at h
  let γ : (Fin d → ℂ) [⋀^Fin (0 + q)]→L[ℝ] ℂ :=
    ((T.wedgeFormInvFun L W q β).localForm (i₀, k)).1.1 ⟨x, hxW, hi₀, hxk⟩
  have hunw :
      altCast (Nat.zero_add q) γ = ((-1 : ℂ) ^ (d * q)) • unwedgeAlt d q ηi₀ βx := by
    ext (w : Fin q → Fin d → ℂ)
    rw [altCast_apply]
    have hinv := T.wedgeFormInvLoc_apply L W q β i₀ k ⟨x, hxW, hi₀, hxk⟩
      (w ∘ finCongr (Nat.zero_add q))
    refine hinv.trans ?_
    change ((-1 : ℂ) ^ (d * q)) * unwedgeAlt d q ηi₀ βx _ =
      ((-1 : ℂ) ^ (d * q)) * unwedgeAlt d q ηi₀ βx w
    congr 1
  change ((-1 : ℂ) ^ (d * q)) *
    ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ ηi₀
      (altCast (Nat.zero_add q) γ) v = βx v
  rw [hunw, pairedWedge_smul_right,
    pairedWedge_unwedgeAlt hTi₀ (T.form_ne_zero i₀ ⟨x, hi₀⟩) hTβ,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← mul_assoc,
    wedgeFormEquiv_sign_sq (d := d) q, one_mul]

/-- Linear equivalence
`BundleDolbeaultForm (K_M ⊗ L) W 0 q ≃ₗ[ℂ] BundleDolbeaultForm L W d q`,
sending `α` to `(-1)^(d*q) • form_i ∧ α_{(i, k)}` on `W ⊓ cover i ⊓ L.cover k`. -/
def wedgeFormEquiv (L : HolomorphicLineBundle (Fin d → ℂ) M) (W : Opens M) (q : ℕ) :
    BundleDolbeaultForm (T.canonicalLineBundle.tensor L) W 0 q ≃ₗ[ℂ]
      BundleDolbeaultForm L W d q where
  toFun := T.wedgeFormToFun L W q
  map_add' α₁ α₂ := by
    apply BundleDolbeaultForm.ext; intro k x v
    rcases x with ⟨x, hxW, hxk⟩
    let i₀ := (T.exists_mem_cover x).choose
    have hi₀ : x ∈ T.cover i₀ := (T.exists_mem_cover x).choose_spec
    exact pairedWedge_add_cast ((-1 : ℂ) ^ (d * q)) ((T.form i₀).1.1 ⟨x, hi₀⟩)
      ((α₁.localForm (i₀, k)).1.1 ⟨x, hxW, hi₀, hxk⟩)
      ((α₂.localForm (i₀, k)).1.1 ⟨x, hxW, hi₀, hxk⟩) v
  map_smul' c α := by
    apply BundleDolbeaultForm.ext; intro k x v
    rcases x with ⟨x, hxW, hxk⟩
    let i₀ := (T.exists_mem_cover x).choose
    have hi₀ : x ∈ T.cover i₀ := (T.exists_mem_cover x).choose_spec
    exact pairedWedge_smul_cast ((-1 : ℂ) ^ (d * q)) c ((T.form i₀).1.1 ⟨x, hi₀⟩)
      ((α.localForm (i₀, k)).1.1 ⟨x, hxW, hi₀, hxk⟩) v
  invFun := T.wedgeFormInvFun L W q
  left_inv := T.wedgeFormEquiv_left_inv L W q
  right_inv := T.wedgeFormEquiv_right_inv L W q

/-- Explicit pointwise formula for `T.wedgeFormEquiv L W q` on `T.cover i ⊓ L.cover k`. -/
theorem wedgeFormEquiv_apply (L : HolomorphicLineBundle (Fin d → ℂ) M) (W : Opens M) (q : ℕ)
    (α : BundleDolbeaultForm (T.canonicalLineBundle.tensor L) W 0 q)
    (i : T.ι) (k : L.ι) (x : M) (hxW : x ∈ W) (hi : x ∈ T.cover i) (hk : x ∈ L.cover k) :
    (((T.wedgeFormEquiv L W q α).localForm k).1.1 ⟨x, hxW, hk⟩ :
        (Fin d → ℂ) [⋀^Fin (d + q)]→L[ℝ] ℂ) =
      ((-1 : ℂ) ^ (d * q)) • ContinuousAlternatingMap.pairedWedge
        ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
        ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ).continuous₂
        ((T.form i).1.1 ⟨x, hi⟩ : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ)
        (altCast (Nat.zero_add q) ((α.localForm (i, k)).1.1 ⟨x, hxW, hi, hk⟩ :
          (Fin d → ℂ) [⋀^Fin (0 + q)]→L[ℝ] ℂ)) :=
  T.wedgeFormRough_eq L W q α k i ⟨x, hxW, hk⟩ hi

private lemma wedgeFormToFun_restrict (L : HolomorphicLineBundle (Fin d → ℂ) M) {V W : Opens M}
    (h : V ≤ W) (q : ℕ) (α : BundleDolbeaultForm (T.canonicalLineBundle.tensor L) W 0 q) :
    BundleDolbeaultForm.restrict h d q (T.wedgeFormToFun L W q α) =
      T.wedgeFormToFun L V q (BundleDolbeaultForm.restrict h 0 q α) := by
  apply BundleDolbeaultForm.ext; intro k x v
  rcases x with ⟨x, hxV, hxk⟩
  obtain ⟨i, hi⟩ := T.exists_mem_cover x
  have hres0 :=
    BundleDolbeaultForm.restrict_apply h (T.wedgeFormToFun L W q α) k ⟨x, hxV, hxk⟩ v
  have hL := congrFun (congrArg DFunLike.coe
    (T.wedgeFormRough_eq L W q α k i ⟨x, h hxV, hxk⟩ hi)) v
  have hR := congrFun (congrArg DFunLike.coe
    (T.wedgeFormRough_eq L V q (BundleDolbeaultForm.restrict h 0 q α) k i ⟨x, hxV, hxk⟩ hi)) v
  have hres : (((BundleDolbeaultForm.restrict h 0 q α).localForm (i, k)).1.1
        ⟨x, hxV, hi, hxk⟩ : (Fin d → ℂ) [⋀^Fin (0 + q)]→L[ℝ] ℂ) =
      ((α.localForm (i, k)).1.1 ⟨x, h hxV, hi, hxk⟩ :
        (Fin d → ℂ) [⋀^Fin (0 + q)]→L[ℝ] ℂ) := by
    ext u; exact BundleDolbeaultForm.restrict_apply h α (i, k) ⟨x, hxV, hi, hxk⟩ u
  let ηi : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ := (T.form i).1.1 ⟨x, hi⟩
  refine hres0.trans (hL.trans ?_)
  exact (congrFun (congrArg DFunLike.coe
    (congrArg (fun a ↦ ((-1 : ℂ) ^ (d * q)) • ContinuousAlternatingMap.pairedWedge
      mulℂ mulℂ.continuous₂ ηi (altCast (Nat.zero_add q) a)) hres.symm)) v).trans hR.symm

/-- `wedgeFormEquiv` commutes with restriction along `V ≤ W`. -/
theorem wedgeFormEquiv_restrict (L : HolomorphicLineBundle (Fin d → ℂ) M) {V W : Opens M}
    (h : V ≤ W) (q : ℕ) (α : BundleDolbeaultForm (T.canonicalLineBundle.tensor L) W 0 q) :
    BundleDolbeaultForm.restrict h d q (T.wedgeFormEquiv L W q α) =
      T.wedgeFormEquiv L V q (BundleDolbeaultForm.restrict h 0 q α) :=
  T.wedgeFormToFun_restrict L h q α

private lemma wedgeFormToFun_delBar (L : HolomorphicLineBundle (Fin d → ℂ) M) (W : Opens M)
    (q : ℕ) (α : BundleDolbeaultForm (T.canonicalLineBundle.tensor L) W 0 q) :
    BundleDolbeaultForm.delBarBundle L W d q (T.wedgeFormToFun L W q α) =
      T.wedgeFormToFun L W (q + 1)
        (BundleDolbeaultForm.delBarBundle (T.canonicalLineBundle.tensor L) W 0 q α) := by
  apply BundleDolbeaultForm.ext; intro k x v
  rcases x with ⟨x, hxW, hxk⟩
  obtain ⟨i, hi⟩ := T.exists_mem_cover x
  let hV : W ⊓ (T.cover i ⊓ L.cover k) ≤ W ⊓ L.cover k := fun _ hz ↦ ⟨hz.1, hz.2.2⟩
  let hti : W ⊓ (T.cover i ⊓ L.cover k) ≤ T.cover i := fun _ hz ↦ hz.2.1
  let xV : (W ⊓ (T.cover i ⊓ L.cover k) : Opens M) := ⟨x, hxW, hi, hxk⟩
  let ηV := restrictTypeForm hti (T.form i)
  let ωk := (T.wedgeFormToFun L W q α).localForm k
  have hηV :
      (ofComplexManifold (Fin d → ℂ) (W ⊓ (T.cover i ⊓ L.cover k) : Opens M)).delBarType
        d 0 ηV = 0 := by
    rw [delBar_restrictTypeForm, T.delBar_form i]
    apply Subtype.ext; apply Subtype.ext; funext y; ext (u : Fin (d + 1) → Fin d → ℂ)
    exact restrictTypeForm_apply hti (0 : _) y u
  have hres_eq : restrictTypeForm hV ωk =
      ((-1 : ℂ) ^ (d * q)) • wedgeTopTypeForm ηV (α.localForm (i, k)) := by
    apply Subtype.ext; apply Subtype.ext; funext y; ext (u : Fin (d + q) → Fin d → ℂ)
    rw [restrictTypeForm_apply]
    have hW := congrFun (congrArg DFunLike.coe
      (T.wedgeFormRough_eq L W q α k i ⟨y.1, y.2.1, y.2.2.2⟩ y.2.2.1)) u
    have hηy : (ηV.1.1 y : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ) =
        (T.form i).1.1 ⟨y.1, y.2.2.1⟩ := by
      ext w; exact restrictTypeForm_apply hti (T.form i) y w
    have hw := wedgeTopTypeForm_apply ηV (α.localForm (i, k)) y u
    refine hW.trans ?_
    change (-1 : ℂ) ^ (d * q) * ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
      ((T.form i).1.1 ⟨y.1, y.2.2.1⟩)
      (altCast (Nat.zero_add q) ((α.localForm (i, k)).1.1 y)) u =
      (-1 : ℂ) ^ (d * q) * (wedgeTopTypeForm ηV (α.localForm (i, k))).1.1 y u
    exact congrArg ((-1 : ℂ) ^ (d * q) * ·) (by rw [hw, hηy]; rfl)
  have hdel_res : ((ofComplexManifold (Fin d → ℂ) (W ⊓ L.cover k : Opens M)).delBarType d q
      ωk).1.1 ⟨x, hxW, hxk⟩ v =
      ((ofComplexManifold (Fin d → ℂ)
        (W ⊓ (T.cover i ⊓ L.cover k) : Opens M)).delBarType d q
        (restrictTypeForm hV ωk)).1.1 xV v := by
    have hr := restrictTypeForm_apply hV
      ((ofComplexManifold (Fin d → ℂ) (W ⊓ L.cover k : Opens M)).delBarType d q ωk) xV v
    rw [← delBar_restrictTypeForm hV ωk] at hr
    exact hr.symm
  have hstep1 : ((BundleDolbeaultForm.delBarBundle L W d q
        (T.wedgeFormToFun L W q α)).localForm k).1.1 ⟨x, hxW, hxk⟩ v =
      ((ofComplexManifold (Fin d → ℂ)
        (W ⊓ (T.cover i ⊓ L.cover k) : Opens M)).delBarType d q
        (((-1 : ℂ) ^ (d * q)) • wedgeTopTypeForm ηV (α.localForm (i, k)))).1.1 xV v := by
    have hloc := BundleDolbeaultForm.delBarBundle_localForm L W d q (T.wedgeFormToFun L W q α) k
    have hloc' := congrFun (congrArg (fun θ ↦ DFunLike.coe (θ.1.1 ⟨x, hxW, hxk⟩)) hloc) v
    exact hloc'.trans (hdel_res.trans (congrArg (fun θ ↦
      ((ofComplexManifold (Fin d → ℂ)
        (W ⊓ (T.cover i ⊓ L.cover k) : Opens M)).delBarType d q
        θ).1.1 xV v) hres_eq))
  have hstep2 :
      ((ofComplexManifold (Fin d → ℂ)
        (W ⊓ (T.cover i ⊓ L.cover k) : Opens M)).delBarType d q
        (((-1 : ℂ) ^ (d * q)) • wedgeTopTypeForm ηV (α.localForm (i, k)))).1.1 xV v =
      (-1 : ℂ) ^ (d * q) * ((-1 : ℂ) ^ d *
        (wedgeTopTypeForm ηV ((ofComplexManifold (Fin d → ℂ)
          (W ⊓ (T.cover i ⊓ L.cover k) : Opens M)).delBarType 0 q
          (α.localForm (i, k)))).1.1 xV v) := by
    rw [map_smul, delBar_wedgeTopTypeForm ηV hηV (α.localForm (i, k))]; rfl
  have hR := congrFun (congrArg DFunLike.coe
    (T.wedgeFormRough_eq L W (q + 1)
      (BundleDolbeaultForm.delBarBundle (T.canonicalLineBundle.tensor L) W 0 q α)
      k i ⟨x, hxW, hxk⟩ hi)) v
  have hηx : (ηV.1.1 xV : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ) =
      (T.form i).1.1 ⟨x, hi⟩ := by
    ext u; exact restrictTypeForm_apply hti (T.form i) xV u
  have hpow : (-1 : ℂ) ^ (d * q) * (-1 : ℂ) ^ d = (-1 : ℂ) ^ (d * (q + 1)) := by
    rw [← pow_add, mul_add, mul_one]
  refine hstep1.trans (hstep2.trans ?_)
  have hw := wedgeTopTypeForm_apply ηV
    ((ofComplexManifold (Fin d → ℂ) (W ⊓ (T.cover i ⊓ L.cover k) : Opens M)).delBarType 0 q
      (α.localForm (i, k))) xV v
  have hstep3 : (-1 : ℂ) ^ (d * q) * ((-1 : ℂ) ^ d *
        (wedgeTopTypeForm ηV ((ofComplexManifold (Fin d → ℂ)
          (W ⊓ (T.cover i ⊓ L.cover k) : Opens M)).delBarType 0 q
          (α.localForm (i, k)))).1.1 xV v) =
      ((-1 : ℂ) ^ (d * (q + 1)) •
        ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
          ((T.form i).1.1 ⟨x, hi⟩)
          (altCast (Nat.zero_add (q + 1))
            (((BundleDolbeaultForm.delBarBundle (T.canonicalLineBundle.tensor L) W 0 q α).localForm
              (i, k)).1.1 xV))) v := by
    have hlocα := BundleDolbeaultForm.delBarBundle_localForm
      (T.canonicalLineBundle.tensor L) W 0 q α (i, k)
    have hlocα' : (((BundleDolbeaultForm.delBarBundle (T.canonicalLineBundle.tensor L) W 0 q
        α).localForm (i, k)).1.1 xV : (Fin d → ℂ) [⋀^Fin (0 + (q + 1))]→L[ℝ] ℂ) =
        (((ofComplexManifold (Fin d → ℂ)
          (W ⊓ (T.cover i ⊓ L.cover k) : Opens M)).delBarType 0 q
          (α.localForm (i, k))).1.1 xV : (Fin d → ℂ) [⋀^Fin (0 + (q + 1))]→L[ℝ] ℂ) :=
      ContinuousAlternatingMap.ext (M := Fin d → ℂ) (N := ℂ) fun u ↦
        congrFun (congrArg (fun θ ↦ DFunLike.coe (θ.1.1 xV)) hlocα) u
    have hpw : ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
        (ηV.1.1 xV : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ)
        (altCast (Nat.zero_add (q + 1))
          (((ofComplexManifold (Fin d → ℂ)
            (W ⊓ (T.cover i ⊓ L.cover k) : Opens M)).delBarType 0 q
            (α.localForm (i, k))).1.1 xV :
            (Fin d → ℂ) [⋀^Fin (0 + (q + 1))]→L[ℝ] ℂ)) v =
      ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
        ((T.form i).1.1 ⟨x, hi⟩ : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ)
        (altCast (Nat.zero_add (q + 1))
          (((BundleDolbeaultForm.delBarBundle (T.canonicalLineBundle.tensor L) W 0 q α).localForm
            (i, k)).1.1 xV : (Fin d → ℂ) [⋀^Fin (0 + (q + 1))]→L[ℝ] ℂ)) v :=
      congrFun (congrArg DFunLike.coe (congrArg₂
        (fun a b ↦ ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ a
          (altCast (Nat.zero_add (q + 1)) b)) hηx hlocα'.symm)) v
    exact (congrArg (fun z ↦ (-1 : ℂ) ^ (d * q) * ((-1 : ℂ) ^ d * z)) hw).trans
      ((mul_assoc _ _ _).symm.trans (congrArg₂ (· * ·) hpow hpw))
  exact hstep3.trans hR.symm

/-- `wedgeFormEquiv` commutes with the twisted Dolbeault differential `∂bar_L`. -/
theorem wedgeFormEquiv_delBar (L : HolomorphicLineBundle (Fin d → ℂ) M) (W : Opens M) (q : ℕ)
    (α : BundleDolbeaultForm (T.canonicalLineBundle.tensor L) W 0 q) :
    BundleDolbeaultForm.delBarBundle L W d q (T.wedgeFormEquiv L W q α) =
      T.wedgeFormEquiv L W (q + 1)
        (BundleDolbeaultForm.delBarBundle (T.canonicalLineBundle.tensor L) W 0 q α) :=
  T.wedgeFormToFun_delBar L W q α

private lemma wedgeFormToFun_mapHom {L₁ L₂ : HolomorphicLineBundle (Fin d → ℂ) M}
    (φ : HolomorphicLineBundleHom L₁ L₂) (W : Opens M) (q : ℕ)
    (α : BundleDolbeaultForm (T.canonicalLineBundle.tensor L₁) W 0 q) :
    BundleDolbeaultForm.mapHom φ W d q (T.wedgeFormToFun L₁ W q α) =
      T.wedgeFormToFun L₂ W q
        (BundleDolbeaultForm.mapHom (HolomorphicLineBundleHom.tensorIdLeft
          T.canonicalLineBundle φ) W 0 q α) := by
  apply BundleDolbeaultForm.ext; intro k₂ x v
  rcases x with ⟨x, hxW, hxk₂⟩
  obtain ⟨i, hi⟩ := T.exists_mem_cover x
  obtain ⟨k₁, hk₁⟩ := L₁.exists_mem_cover x
  have hL := BundleDolbeaultForm.mapHom_apply_of_mem φ W d q (T.wedgeFormToFun L₁ W q α)
    k₂ k₁ ⟨x, hxW, hxk₂⟩ hk₁ v
  have hR := congrFun (congrArg DFunLike.coe
    (T.wedgeFormRough_eq L₂ W q
      (BundleDolbeaultForm.mapHom (HolomorphicLineBundleHom.tensorIdLeft
        T.canonicalLineBundle φ) W 0 q α) k₂ i ⟨x, hxW, hxk₂⟩ hi)) v
  have hα : (((BundleDolbeaultForm.mapHom (HolomorphicLineBundleHom.tensorIdLeft
        T.canonicalLineBundle φ) W 0 q α).localForm (i, k₂)).1.1 ⟨x, hxW, hi, hxk₂⟩ :
        (Fin d → ℂ) [⋀^Fin (0 + q)]→L[ℝ] ℂ) =
      φ.map k₂ k₁ x • ((α.localForm (i, k₁)).1.1 ⟨x, hxW, hi, hk₁⟩ :
        (Fin d → ℂ) [⋀^Fin (0 + q)]→L[ℝ] ℂ) := by
    ext u
    have hm := BundleDolbeaultForm.mapHom_apply_of_mem
      (HolomorphicLineBundleHom.tensorIdLeft T.canonicalLineBundle φ) W 0 q α
      (i, k₂) (i, k₁) ⟨x, hxW, hi, hxk₂⟩ ⟨hi, hk₁⟩ u
    have hc1 : T.canonicalLineBundle.cocycle i i x = 1 :=
      T.canonicalLineBundle.cocycle_self i x hi
    have hmul : (HolomorphicLineBundleHom.tensorIdLeft T.canonicalLineBundle φ).map
        (i, k₂) (i, k₁) x = φ.map k₂ k₁ x := by
      rw [HolomorphicLineBundleHom.tensorIdLeft_map, hc1, one_mul]
    rw [hmul] at hm
    exact hm
  have hW₁ := congrFun (congrArg DFunLike.coe
    (T.wedgeFormRough_eq L₁ W q α k₁ i ⟨x, hxW, hk₁⟩ hi)) v
  let ηi : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ := (T.form i).1.1 ⟨x, hi⟩
  let α₁ : (Fin d → ℂ) [⋀^Fin (0 + q)]→L[ℝ] ℂ :=
    (α.localForm (i, k₁)).1.1 ⟨x, hxW, hi, hk₁⟩
  have hmid : φ.map k₂ k₁ x * (((-1 : ℂ) ^ (d * q)) •
        ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ ηi
          (altCast (Nat.zero_add q) α₁)) v =
      (((-1 : ℂ) ^ (d * q)) •
        ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ ηi
          (altCast (Nat.zero_add q) (φ.map k₂ k₁ x • α₁))) v := by
    rw [map_smul, pairedWedge_smul_right]
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]; ring
  exact hL.trans ((congrArg (φ.map k₂ k₁ x * ·) hW₁).trans
    (hmid.trans ((congrFun (congrArg DFunLike.coe
      (congrArg (fun a ↦ ((-1 : ℂ) ^ (d * q)) • ContinuousAlternatingMap.pairedWedge
        mulℂ mulℂ.continuous₂ ηi (altCast (Nat.zero_add q) a)) hα.symm)) v).trans hR.symm)))

/-- Naturality of `wedgeFormEquiv` under every morphism `φ : L₁ ⟶ L₂` of holomorphic
line bundles (tensored on the left with `id_{K_M}`). -/
theorem wedgeFormEquiv_mapHom {L₁ L₂ : HolomorphicLineBundle (Fin d → ℂ) M}
    (φ : HolomorphicLineBundleHom L₁ L₂) (W : Opens M) (q : ℕ)
    (α : BundleDolbeaultForm (T.canonicalLineBundle.tensor L₁) W 0 q) :
    BundleDolbeaultForm.mapHom φ W d q (T.wedgeFormEquiv L₁ W q α) =
      T.wedgeFormEquiv L₂ W q
        (BundleDolbeaultForm.mapHom (HolomorphicLineBundleHom.tensorIdLeft
          T.canonicalLineBundle φ) W 0 q α) :=
  T.wedgeFormToFun_mapHom φ W q α

/-- Isomorphism of twisted Dolbeault cochain complexes
`dolbeaultBundleComplex (K_M ⊗ L) 0 ≅ dolbeaultBundleComplex L d`. -/
def dolbeaultComplexIso (L : HolomorphicLineBundle (Fin d → ℂ) M) :
    dolbeaultBundleComplex (T.canonicalLineBundle.tensor L) 0 ≅
      dolbeaultBundleComplex L d :=
  mkDolbeaultComplexIso (fun q ↦ T.wedgeFormEquiv L ⊤ q)
    (fun q α ↦ T.wedgeFormEquiv_delBar L ⊤ q α)

/-- Naturality of `T.dolbeaultComplexIso` with respect to every holomorphic line bundle morphism
`φ : L₁ ⟶ L₂`. -/
theorem dolbeaultComplexIso_naturality {L₁ L₂ : HolomorphicLineBundle (Fin d → ℂ) M}
    (φ : HolomorphicLineBundleHom L₁ L₂) :
    dolbeaultBundleComplexMap (HolomorphicLineBundleHom.tensorIdLeft T.canonicalLineBundle φ) 0 ≫
        (T.dolbeaultComplexIso L₂).hom =
      (T.dolbeaultComplexIso L₁).hom ≫ dolbeaultBundleComplexMap φ d := by
  ext q α
  exact (T.wedgeFormEquiv_mapHom φ ⊤ q α).symm

/-- Induced `ℂ`-linear isomorphism on twisted Dolbeault cohomology
`H^{0, q}(M, K_M ⊗ L) ≅ H^{d, q}(M, L)`. -/
def dolbeaultCohomologyIso (L : HolomorphicLineBundle (Fin d → ℂ) M) (q : ℕ) :
    (dolbeaultBundleComplex (T.canonicalLineBundle.tensor L) 0).homology q ≅
      (dolbeaultBundleComplex L d).homology q :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) _ q).mapIso (T.dolbeaultComplexIso L)

/-- Naturality of `T.dolbeaultCohomologyIso` with respect to every morphism `φ : L₁ ⟶ L₂`. -/
theorem dolbeaultCohomologyIso_naturality {L₁ L₂ : HolomorphicLineBundle (Fin d → ℂ) M}
    (φ : HolomorphicLineBundleHom L₁ L₂) (q : ℕ) :
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) _ q).map
        (dolbeaultBundleComplexMap
          (HolomorphicLineBundleHom.tensorIdLeft T.canonicalLineBundle φ) 0) ≫
        (T.dolbeaultCohomologyIso L₂ q).hom =
      (T.dolbeaultCohomologyIso L₁ q).hom ≫
        (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) _ q).map
          (dolbeaultBundleComplexMap φ d) := by
  change (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) _ q).map _ ≫
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) _ q).map _ =
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) _ q).map _ ≫
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) _ q).map _
  rw [← Functor.map_comp, ← Functor.map_comp, T.dolbeaultComplexIso_naturality φ]

/-- Isomorphism of sheaves of holomorphic bundle-valued forms `𝒪(K_M ⊗ L) ≅ Ω^d(L)`. -/
def holomorphicBundleFormSheafIso (L : HolomorphicLineBundle (Fin d → ℂ) M) :
    holomorphicBundleFormSheaf (T.canonicalLineBundle.tensor L) 0 ≅
      holomorphicBundleFormSheaf L d :=
  mkHolomorphicBundleFormSheafIso
    (fun W q ↦ T.wedgeFormEquiv L W q)
    (fun W α ↦ T.wedgeFormEquiv_delBar L W 0 α)
    (fun h α ↦ T.wedgeFormEquiv_restrict L h 0 α)

/-- Naturality of `T.holomorphicBundleFormSheafIso` under `φ : L₁ ⟶ L₂`. -/
theorem holomorphicBundleFormSheafIso_naturality
    {L₁ L₂ : HolomorphicLineBundle (Fin d → ℂ) M}
    (φ : HolomorphicLineBundleHom L₁ L₂) :
    holomorphicBundleFormSheafMap
        (HolomorphicLineBundleHom.tensorIdLeft T.canonicalLineBundle φ) 0 ≫
        (T.holomorphicBundleFormSheafIso L₂).hom =
      (T.holomorphicBundleFormSheafIso L₁).hom ≫ holomorphicBundleFormSheafMap φ d := by
  apply Sheaf.hom_ext; ext W α
  exact Subtype.ext (T.wedgeFormEquiv_mapHom φ W.unop 0 α.1).symm

end CanonicalFormTrivialization

end AlgebraicGeometry.Kollar

end


