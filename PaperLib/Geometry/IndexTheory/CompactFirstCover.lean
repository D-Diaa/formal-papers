/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.CompactFirst
public import PaperLib.Geometry.IndexTheory.BoxPoincare
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Compact-First Extension by Zero and Mayer–Vietoris Sequence

This module constructs extension by zero in the first factor (`compactFirstForms.extendByZero`,
`compactFirstDeRhamCohomology.extendByZero`) and proves exactness of the compact-first
Mayer–Vietoris short exact sequence on `Ω^•_{c,1}((U ⊔ V) × M₂)`, together with compatibility of
its connecting homomorphism `compactFirstMayerVietorisδ` with exterior wedge products.

## Main declarations

* `TauCeti.compactFirstForms.extendByZero`, `TauCeti.compactFirstDeRhamCohomology.extendByZero`:
  extension by zero along open inclusions `U ≤ W` in the first factor.
* `TauCeti.compactFirstMayerVietorisShortComplex`,
  `TauCeti.compactFirstMayerVietorisShortComplex_shortExact`,
  `TauCeti.compactFirstMayerVietorisδ`, `TauCeti.compactFirstMayerVietorisδ_extWedge`.
-/

open CategoryTheory Limits TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

public section

noncomputable section

/-! ### 1. Extension by Zero in the First Factor -/

section ExtendByZeroFirst

variable {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]

variable (M₂) in
/-- The open subset `U ×ˢ Set.univ` of `M₁ × M₂` associated to an open subset `U` of `M₁`. -/
def opensProdUniv (U : Opens M₁) : Opens (M₁ × M₂) :=
  ⟨(U : Set M₁) ×ˢ Set.univ, U.isOpen.prod isOpen_univ⟩

/-- `opensProdUniv M₂` is monotone with respect to inclusion of open sets. -/
theorem opensProdUniv_mono {U W : Opens M₁} (h : U ≤ W) :
    opensProdUniv M₂ U ≤ opensProdUniv M₂ W :=
  fun _ hp ↦ ⟨h hp.1, trivial⟩

/-- Canonical diffeomorphism `U × M₂ ≃ₘ opensProdUniv M₂ U`. -/
def opensProdEquiv (U : Opens M₁) :
    (U × M₂) ≃ₘ⟮I₁.prod I₂, I₁.prod I₂⟯ (opensProdUniv M₂ U) where
  toFun p := ⟨(p.1.1, p.2), ⟨p.1.2, trivial⟩⟩
  invFun q := (⟨q.1.1, q.2.1⟩, q.1.2)
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
  contMDiff_toFun :=
    (ContMDiff.subtypeVal_comp_iff (opensProdUniv M₂ U) _).mp
      (contMDiff_subtype_val.prodMap (contMDiff_id (I := I₂)))
  contMDiff_invFun :=
    ((ContMDiff.subtypeVal_comp_iff U _).mp
        (contMDiff_fst.comp contMDiff_subtype_val)).prodMk
      (contMDiff_snd.comp contMDiff_subtype_val)

private theorem mfderiv_opensProdEquiv_apply
    (U : Opens M₁) (p : U × M₂) (v : TangentSpace (I₁.prod I₂) p) :
    mfderiv (I₁.prod I₂) (I₁.prod I₂) (opensProdEquiv (I₁ := I₁) (I₂ := I₂) U) p v = v := by
  rw [← Manifold.mfderiv_subtype_val_comp_apply (I := I₁.prod I₂) (J := I₁.prod I₂)]
  change mfderiv (I₁.prod I₂) (I₁.prod I₂) (Prod.map (Subtype.val : U → M₁) (id : M₂ → M₂)) p v = v
  rw [mfderiv_prodMap
    (contMDiff_subtype_val (n := ∞) (U := U).mdifferentiable (by simp) p.1)
    (mdifferentiable_id p.2)]
  rcases v with ⟨v₁, v₂⟩
  change (mfderiv I₁ I₁ (Subtype.val : U → M₁) p.1 v₁, mfderiv I₂ I₂ id p.2 v₂) = (v₁, v₂)
  rw [Manifold.mfderiv_subtype_val, mfderiv_id]
  exact Prod.ext (Manifold.tangentSpaceOpenEquiv_apply _ _) rfl

private theorem mfderiv_opensProdEquiv_symm_apply
    (U : Opens M₁) (q : opensProdUniv M₂ U) (v : TangentSpace (I₁.prod I₂) q) :
    mfderiv (I₁.prod I₂) (I₁.prod I₂) (opensProdEquiv (I₁ := I₁) (I₂ := I₂) (M₂ := M₂) U).symm q v =
      v := by
  have h1 := congrArg (fun L ↦ L v) (mfderiv_comp q
    (I := I₁.prod I₂) (I' := I₁.prod I₂) (I'' := I₁.prod I₂)
    (g := Prod.map (Subtype.val : U → M₁) (id : M₂ → M₂))
    (f := (opensProdEquiv (I₁ := I₁) (I₂ := I₂) (M₂ := M₂) U).symm)
    (((contMDiff_subtype_val (n := ∞) (U := U)).prodMap
      (contMDiff_id (I := I₂))).mdifferentiable (by simp) _)
    ((opensProdEquiv (I₁ := I₁) (I₂ := I₂) (M₂ := M₂) U).symm.contMDiff.mdifferentiable
      (by simp) q))
  have hL : mfderiv (I₁.prod I₂) (I₁.prod I₂)
      (Prod.map (Subtype.val : U → M₁) (id : M₂ → M₂) ∘
        (opensProdEquiv (I₁ := I₁) (I₂ := I₂) (M₂ := M₂) U).symm) q v = v := by
    change mfderiv (I₁.prod I₂) (I₁.prod I₂) (Subtype.val : opensProdUniv M₂ U → M₁ × M₂) q v = v
    rw [Manifold.mfderiv_subtype_val]
    exact Manifold.tangentSpaceOpenEquiv_apply _ _
  have hR : ∀ (p : U × M₂) (w : TangentSpace (I₁.prod I₂) p),
      mfderiv (I₁.prod I₂) (I₁.prod I₂)
        (Prod.map (Subtype.val : U → M₁) (id : M₂ → M₂)) p w = w := by
    intro p ⟨w₁, w₂⟩
    rw [mfderiv_prodMap
      (contMDiff_subtype_val (n := ∞) (U := U).mdifferentiable (by simp) p.1)
      (mdifferentiable_id p.2)]
    change (mfderiv I₁ I₁ (Subtype.val : U → M₁) p.1 w₁, mfderiv I₂ I₂ id p.2 w₂) = (w₁, w₂)
    rw [Manifold.mfderiv_subtype_val, mfderiv_id]
    exact Prod.ext (Manifold.tangentSpaceOpenEquiv_apply _ _) rfl
  rw [hL, ContinuousLinearMap.comp_apply, hR] at h1
  exact h1.symm

private theorem mpullback_opensProdEquiv_apply
    (U : Opens M₁) {k : ℕ} (η : RoughForm (I₁.prod I₂) (opensProdUniv M₂ U) ℝ k) (p : U × M₂) :
    TauCeti.mpullback (I₁.prod I₂) (I₁.prod I₂)
        (opensProdEquiv (I₁ := I₁) (I₂ := I₂) U) η p =
      η (opensProdEquiv (I₁ := I₁) (I₂ := I₂) U p) := by
  ext v
  rw [mpullback_apply]
  congr 1; funext i
  exact mfderiv_opensProdEquiv_apply U p (v i)

private theorem mpullback_opensProdEquiv_symm_apply
    (U : Opens M₁) {k : ℕ} (η : RoughForm (I₁.prod I₂) (U × M₂) ℝ k) (q : opensProdUniv M₂ U) :
    TauCeti.mpullback (I₁.prod I₂) (I₁.prod I₂)
        (opensProdEquiv (I₁ := I₁) (I₂ := I₂) U).symm η q =
      η ((opensProdEquiv (I₁ := I₁) (I₂ := I₂) U).symm q) := by
  ext v
  rw [mpullback_apply]
  congr 1; funext i
  exact mfderiv_opensProdEquiv_symm_apply U q (v i)

/-- Raw rough-form extension by zero in the first factor along `U ≤ W`. -/
def roughExtendByZeroFirst
    {U W : Opens M₁} {k : ℕ} (η : RoughForm (I₁.prod I₂) (U × M₂) ℝ k) :
    RoughForm (I₁.prod I₂) (W × M₂) ℝ k :=
  TauCeti.mpullback (I₁.prod I₂) (I₁.prod I₂) (opensProdEquiv (I₁ := I₁) (I₂ := I₂) W)
    (RoughForm.extendByZero (opensProdUniv M₂ W)
      (TauCeti.mpullback (I₁.prod I₂) (I₁.prod I₂)
        (opensProdEquiv (I₁ := I₁) (I₂ := I₂) U).symm η))

@[simp]
theorem roughExtendByZeroFirst_apply_of_mem
    {U W : Opens M₁} {k : ℕ} (η : RoughForm (I₁.prod I₂) (U × M₂) ℝ k) {p : W × M₂}
    (hx : (p.1 : M₁) ∈ U) :
    roughExtendByZeroFirst (I₁ := I₁) (I₂ := I₂) (W := W) η p = η (⟨p.1.1, hx⟩, p.2) := by
  rw [roughExtendByZeroFirst, mpullback_opensProdEquiv_apply]
  have hmem : ((opensProdEquiv (I₁ := I₁) (I₂ := I₂) W p : M₁ × M₂)) ∈ opensProdUniv M₂ U :=
    ⟨hx, trivial⟩
  rw [RoughForm.extendByZero_apply_of_mem _ hmem, mpullback_opensProdEquiv_symm_apply]
  rfl

@[simp]
theorem roughExtendByZeroFirst_apply_of_notMem
    {U W : Opens M₁} {k : ℕ} (η : RoughForm (I₁.prod I₂) (U × M₂) ℝ k) {p : W × M₂}
    (hx : (p.1 : M₁) ∉ U) :
    roughExtendByZeroFirst (I₁ := I₁) (I₂ := I₂) (W := W) η p = 0 := by
  rw [roughExtendByZeroFirst, mpullback_opensProdEquiv_apply]
  have hnot : ((opensProdEquiv (I₁ := I₁) (I₂ := I₂) W p : M₁ × M₂)) ∉ opensProdUniv M₂ U :=
    fun h ↦ hx h.1
  exact RoughForm.extendByZero_apply_of_notMem _ hnot

private theorem eventually_extendByZero_opensProdUniv_eq_zero [T2Space M₁]
    [IsManifold I₁ 1 M₁] [IsManifold I₂ 1 M₂] {U W : Opens M₁} {k : ℕ}
    {φ : SmoothForm (I₁.prod I₂) (U × M₂) ℝ k}
    (hφ : φ ∈ compactFirstForms I₁ I₂ U M₂ k) :
    ∀ q : opensProdUniv M₂ W, (q : M₁ × M₂) ∉ opensProdUniv M₂ U →
      ∀ᶠ r in nhds q,
        RoughForm.extendByZero (opensProdUniv M₂ W)
          (TauCeti.mpullback (I₁.prod I₂) (I₁.prod I₂)
            (opensProdEquiv (I₁ := I₁) (I₂ := I₂) U).symm φ.1) r = 0 := by
  obtain ⟨K, hK, hsub⟩ := (mem_compactFirstForms I₁ I₂).mp hφ
  have hKcl : IsClosed ((Subtype.val : U → M₁) '' K) :=
    (hK.image continuous_subtype_val).isClosed
  intro q hq
  have hqK : q.1.1 ∉ (Subtype.val : U → M₁) '' K := by
    rintro ⟨x, -, hx⟩
    exact hq ⟨hx ▸ x.2, trivial⟩
  have hopen : IsOpen {r : opensProdUniv M₂ W | r.1.1 ∉ (Subtype.val : U → M₁) '' K} :=
    hKcl.isOpen_compl.preimage (continuous_fst.comp continuous_subtype_val)
  filter_upwards [hopen.mem_nhds hqK] with r hr
  by_cases hrU : (r : M₁ × M₂) ∈ opensProdUniv M₂ U
  · rw [RoughForm.extendByZero_apply_of_mem _ hrU, mpullback_opensProdEquiv_symm_apply]
    refine _root_.image_eq_zero_of_notMem_tsupport (α := (E₁ × E₂) [⋀^Fin k]→L[ℝ] ℝ) fun hmem ↦ ?_
    exact hr ⟨⟨r.1.1, hrU.1⟩, (hsub hmem).1, rfl⟩
  · exact RoughForm.extendByZero_apply_of_notMem _ hrU

private theorem roughExtendByZeroFirst_mem_compactFirst [T2Space M₁]
    [IsManifold I₁ 1 M₁] [IsManifold I₂ 1 M₂] {U W : Opens M₁} (h : U ≤ W) {k : ℕ}
    (φ : compactFirstForms I₁ I₂ U M₂ k) :
    IsSmoothForm (I₁.prod I₂) ∞ (roughExtendByZeroFirst (I₁ := I₁) (I₂ := I₂) (W := W) φ.1.1) ∧
      ∃ K : Set W, IsCompact K ∧
        _root_.tsupport (α := (E₁ × E₂) [⋀^Fin k]→L[ℝ] ℝ)
          (roughExtendByZeroFirst (I₁ := I₁) (I₂ := I₂) (W := W) φ.1.1) ⊆ K ×ˢ Set.univ := by
  have hsm_inner : IsSmoothForm (I₁.prod I₂) ∞
      (TauCeti.mpullback (I₁.prod I₂) (I₁.prod I₂)
        (opensProdEquiv (I₁ := I₁) (I₂ := I₂) U).symm φ.1.1) :=
    φ.1.isSmoothForm.mpullback (opensProdEquiv (I₁ := I₁) (I₂ := I₂) U).symm.contMDiff
  have hsm_ext : IsSmoothForm (I₁.prod I₂) ∞
      (RoughForm.extendByZero (opensProdUniv M₂ W)
        (TauCeti.mpullback (I₁.prod I₂) (I₁.prod I₂)
          (opensProdEquiv (I₁ := I₁) (I₂ := I₂) U).symm φ.1.1)) :=
    hsm_inner.extendByZero (opensProdUniv_mono h)
      (eventually_extendByZero_opensProdUniv_eq_zero φ.2)
  have hsm : IsSmoothForm (I₁.prod I₂) ∞
      (roughExtendByZeroFirst (I₁ := I₁) (I₂ := I₂) (W := W) φ.1.1) :=
    hsm_ext.mpullback (opensProdEquiv (I₁ := I₁) (I₂ := I₂) W).contMDiff
  obtain ⟨K, hK, hsub⟩ := (mem_compactFirstForms I₁ I₂).mp φ.2
  have hKW : IsCompact (Opens.inclusion h '' K) := hK.image (continuous_inclusion h)
  have hcl : IsClosed ((Opens.inclusion h '' K) ×ˢ (Set.univ : Set M₂)) :=
    hKW.isClosed.prod isClosed_univ
  refine ⟨hsm, Opens.inclusion h '' K, hKW, closure_minimal (fun p hp ↦ ?_) hcl⟩
  have hp' : roughExtendByZeroFirst (I₁ := I₁) (I₂ := I₂) (W := W) φ.1.1 p ≠ 0 := hp
  by_cases hx : (p.1 : M₁) ∈ U
  · rw [roughExtendByZeroFirst_apply_of_mem _ hx] at hp'
    have hmem : (⟨p.1.1, hx⟩, p.2) ∈
        _root_.tsupport (α := (E₁ × E₂) [⋀^Fin k]→L[ℝ] ℝ) φ.1.1 :=
      subset_tsupport _ hp'
    exact ⟨⟨⟨p.1.1, hx⟩, (hsub hmem).1, Subtype.ext rfl⟩, trivial⟩
  · rw [roughExtendByZeroFirst_apply_of_notMem _ hx] at hp'
    exact False.elim (hp' rfl)

namespace compactFirstForms

/-- Extension by zero in the first factor along an open inclusion `U ≤ W`:
`Ω^k_{c,1}(U × M₂) →ₗ Ω^k_{c,1}(W × M₂)`. -/
def extendByZero [T2Space M₁] [IsManifold I₁ 1 M₁] [IsManifold I₂ 1 M₂]
    {U W : Opens M₁} (h : U ≤ W) (k : ℕ) :
    compactFirstForms I₁ I₂ U M₂ k →ₗ[ℝ] compactFirstForms I₁ I₂ W M₂ k where
  toFun φ :=
    ⟨⟨roughExtendByZeroFirst (I₁ := I₁) (I₂ := I₂) (W := W) φ.1.1,
        (roughExtendByZeroFirst_mem_compactFirst h φ).1.mem_smoothBundleForms⟩,
      (mem_compactFirstForms I₁ I₂).mpr (roughExtendByZeroFirst_mem_compactFirst h φ).2⟩
  map_add' φ ψ := Subtype.ext <| Subtype.ext <| funext fun p ↦ by
    change roughExtendByZeroFirst (I₁ := I₁) (I₂ := I₂) (W := W) (φ.1.1 + ψ.1.1) p =
      roughExtendByZeroFirst (I₁ := I₁) (I₂ := I₂) (W := W) φ.1.1 p +
        roughExtendByZeroFirst (I₁ := I₁) (I₂ := I₂) (W := W) ψ.1.1 p
    by_cases hx : (p.1 : M₁) ∈ U
    · rw [roughExtendByZeroFirst_apply_of_mem _ hx, roughExtendByZeroFirst_apply_of_mem _ hx,
        roughExtendByZeroFirst_apply_of_mem _ hx]
      rfl
    · rw [roughExtendByZeroFirst_apply_of_notMem _ hx, roughExtendByZeroFirst_apply_of_notMem _ hx,
        roughExtendByZeroFirst_apply_of_notMem _ hx, add_zero]
  map_smul' c φ := Subtype.ext <| Subtype.ext <| funext fun p ↦ by
    change roughExtendByZeroFirst (I₁ := I₁) (I₂ := I₂) (W := W) (c • φ.1.1) p =
      c • roughExtendByZeroFirst (I₁ := I₁) (I₂ := I₂) (W := W) φ.1.1 p
    by_cases hx : (p.1 : M₁) ∈ U
    · rw [roughExtendByZeroFirst_apply_of_mem _ hx, roughExtendByZeroFirst_apply_of_mem _ hx]
      rfl
    · rw [roughExtendByZeroFirst_apply_of_notMem _ hx, roughExtendByZeroFirst_apply_of_notMem _ hx,
        smul_zero]

@[simp]
theorem coe_extendByZero_apply_of_mem [T2Space M₁] [IsManifold I₁ 1 M₁] [IsManifold I₂ 1 M₂]
    {U W : Opens M₁} (h : U ≤ W) (k : ℕ) (φ : compactFirstForms I₁ I₂ U M₂ k) {p : W × M₂}
    (hx : (p.1 : M₁) ∈ U) :
    ((extendByZero (I₁ := I₁) (I₂ := I₂) h k φ : SmoothForm (I₁.prod I₂) (W × M₂) ℝ k).1) p =
      φ.1.1 (⟨p.1.1, hx⟩, p.2) :=
  roughExtendByZeroFirst_apply_of_mem φ.1.1 hx

@[simp]
theorem coe_extendByZero_apply_of_notMem [T2Space M₁] [IsManifold I₁ 1 M₁] [IsManifold I₂ 1 M₂]
    {U W : Opens M₁} (h : U ≤ W) (k : ℕ) (φ : compactFirstForms I₁ I₂ U M₂ k) {p : W × M₂}
    (hx : (p.1 : M₁) ∉ U) :
    ((extendByZero (I₁ := I₁) (I₂ := I₂) h k φ : SmoothForm (I₁.prod I₂) (W × M₂) ℝ k).1) p = 0 :=
  roughExtendByZeroFirst_apply_of_notMem φ.1.1 hx

@[simp]
theorem extendByZero_self [T2Space M₁] [IsManifold I₁ 1 M₁] [IsManifold I₂ 1 M₂]
    (U : Opens M₁) (k : ℕ) :
    extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂) (le_refl U) k = LinearMap.id := by
  ext φ p v
  change (extendByZero (I₁ := I₁) (I₂ := I₂) (le_refl U) k φ).1.1 p v = φ.1.1 p v
  rw [coe_extendByZero_apply_of_mem _ _ _ p.1.2]

@[simp]
theorem extendByZero_extendByZero [T2Space M₁] [IsManifold I₁ 1 M₁] [IsManifold I₂ 1 M₂]
    {U V W : Opens M₁} (h₁ : U ≤ V) (h₂ : V ≤ W) (k : ℕ)
    (φ : compactFirstForms I₁ I₂ U M₂ k) :
    extendByZero (I₁ := I₁) (I₂ := I₂) h₂ k (extendByZero (I₁ := I₁) (I₂ := I₂) h₁ k φ) =
      extendByZero (I₁ := I₁) (I₂ := I₂) (h₁.trans h₂) k φ := by
  apply Subtype.ext; apply Subtype.ext; funext p
  by_cases hxU : (p.1 : M₁) ∈ U
  · rw [coe_extendByZero_apply_of_mem h₂ k _ (h₁ hxU),
      coe_extendByZero_apply_of_mem (h₁.trans h₂) k _ hxU]
    exact coe_extendByZero_apply_of_mem h₁ k φ (p := (⟨p.1.1, h₁ hxU⟩, p.2)) hxU
  · rw [coe_extendByZero_apply_of_notMem (h₁.trans h₂) k _ hxU]
    by_cases hxV : (p.1 : M₁) ∈ V
    · rw [coe_extendByZero_apply_of_mem h₂ k _ hxV]
      exact coe_extendByZero_apply_of_notMem h₁ k φ (p := (⟨p.1.1, hxV⟩, p.2)) hxU
    · exact coe_extendByZero_apply_of_notMem h₂ k _ hxV

/-- Extension by zero in the first factor is injective on `compactFirstForms`. -/
theorem extendByZero_injective [T2Space M₁] [IsManifold I₁ 1 M₁] [IsManifold I₂ 1 M₂]
    {U W : Opens M₁} (h : U ≤ W) (k : ℕ) :
    Function.Injective (extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂) h k) := by
  intro φ ψ hφψ
  apply Subtype.ext; apply Subtype.ext; funext ⟨x, y⟩
  have hpt := congrFun (congrArg (fun χ : compactFirstForms I₁ I₂ W M₂ k ↦ χ.1.1) hφψ)
    (Opens.inclusion h x, y)
  have hL : (extendByZero (I₁ := I₁) (I₂ := I₂) h k φ).1.1 (Opens.inclusion h x, y) =
      φ.1.1 (x, y) :=
    coe_extendByZero_apply_of_mem h k φ (p := (Opens.inclusion h x, y)) x.2
  have hR : (extendByZero (I₁ := I₁) (I₂ := I₂) h k ψ).1.1 (Opens.inclusion h x, y) =
      ψ.1.1 (x, y) :=
    coe_extendByZero_apply_of_mem h k ψ (p := (Opens.inclusion h x, y)) x.2
  exact hL.symm.trans (hpt.trans hR)

/-- Characterization of the range of `extendByZero`: a form on `W × M₂` extends from `U × M₂` iff
its topological support lies in `(Opens.inclusion h '' K) ×ˢ Set.univ` for some compact `K ⊆ U`. -/
theorem mem_range_extendByZero_iff [T2Space M₁] [IsManifold I₁ 1 M₁] [IsManifold I₂ 1 M₂]
    {U W : Opens M₁} (h : U ≤ W) {k : ℕ} {φ : compactFirstForms I₁ I₂ W M₂ k} :
    φ ∈ LinearMap.range (extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂) h k) ↔
      ∃ K : Set U, IsCompact K ∧
        _root_.tsupport (α := (E₁ × E₂) [⋀^Fin k]→L[ℝ] ℝ) φ.1.1 ⊆
          (Opens.inclusion h '' K) ×ˢ Set.univ := by
  constructor
  · rintro ⟨ψ, rfl⟩
    obtain ⟨K, hK, hsub⟩ := (mem_compactFirstForms I₁ I₂).mp ψ.2
    have hcl : IsClosed ((Opens.inclusion h '' K) ×ˢ (Set.univ : Set M₂)) :=
      (hK.image (continuous_inclusion h)).isClosed.prod isClosed_univ
    refine ⟨K, hK, closure_minimal (fun p hp ↦ ?_) hcl⟩
    have hp' : (extendByZero (I₁ := I₁) (I₂ := I₂) h k ψ).1.1 p ≠ 0 := hp
    by_cases hx : (p.1 : M₁) ∈ U
    · rw [coe_extendByZero_apply_of_mem _ _ _ hx] at hp'
      exact ⟨⟨⟨p.1.1, hx⟩, (hsub (subset_tsupport _ hp')).1, Subtype.ext rfl⟩, trivial⟩
    · rw [coe_extendByZero_apply_of_notMem _ _ _ hx] at hp'
      exact False.elim (hp' rfl)
  · rintro ⟨K, hK, hsub⟩
    let ψ_raw : SmoothForm (I₁.prod I₂) (U × M₂) ℝ k :=
      SmoothForm.mpullback (Prod.map (Opens.inclusion h) (id : M₂ → M₂))
        ((contMDiff_inclusion (n := ∞) h).prodMap (contMDiff_id (I := I₂))) φ.1
    have hψ_apply : ∀ p : U × M₂, ψ_raw.1 p = φ.1.1 (Opens.inclusion h p.1, p.2) := by
      intro p
      ext v
      rw [SmoothForm.coe_mpullback, mpullback_apply, mfderiv_prodMap
        ((contMDiff_inclusion (n := ∞) h).mdifferentiable (by simp) p.1) (mdifferentiable_id p.2)]
      congr 1; funext i
      have hw : ∀ w : TangentSpace (I₁.prod I₂) p,
          (ContinuousLinearMap.prodMap (mfderiv I₁ I₁ (Opens.inclusion h) p.1)
            (mfderiv I₂ I₂ id p.2)) w = w := fun w ↦ by
        let w₁ : TangentSpace I₁ p.1 := w.1
        let w₂ : TangentSpace I₂ p.2 := w.2
        change (mfderiv I₁ I₁ (Opens.inclusion h) p.1 w₁, mfderiv I₂ I₂ id p.2 w₂) = (w₁, w₂)
        rw [Manifold.mfderiv_inclusion_apply, mfderiv_id]
        rfl
      exact hw (v i)
    have hψ_cf : ψ_raw ∈ compactFirstForms I₁ I₂ U M₂ k := by
      refine (mem_compactFirstForms I₁ I₂).mpr ⟨K, hK, ?_⟩
      refine closure_minimal (fun p hp ↦ ?_) (hK.isClosed.prod isClosed_univ)
      have hp' : ψ_raw.1 p ≠ 0 := hp
      rw [hψ_apply] at hp'
      obtain ⟨⟨x, hxK, hx⟩, -⟩ := hsub (subset_tsupport _ hp')
      have hxe : x = p.1 := Subtype.ext (congrArg (fun z : W ↦ (z : M₁)) hx)
      exact ⟨hxe ▸ hxK, trivial⟩
    refine ⟨⟨ψ_raw, hψ_cf⟩, Subtype.ext <| Subtype.ext <| funext fun p ↦ ?_⟩
    by_cases hx : (p.1 : M₁) ∈ U
    · rw [coe_extendByZero_apply_of_mem _ _ _ hx, hψ_apply]
      rfl
    · rw [coe_extendByZero_apply_of_notMem _ _ _ hx]
      refine (_root_.image_eq_zero_of_notMem_tsupport
        (α := (E₁ × E₂) [⋀^Fin k]→L[ℝ] ℝ) fun hmem ↦ ?_).symm
      obtain ⟨⟨x, -, hxe⟩, -⟩ := hsub hmem
      have : (p.1 : M₁) = (x : M₁) := (congrArg Subtype.val hxe).symm
      exact hx (this ▸ x.2)

/-- Extension by zero in the first factor commutes with the exterior derivative. -/
theorem mextDerivₗ_extendByZero [T2Space M₁] [IsManifold I₁ 2 M₁] [IsManifold I₂ 2 M₂]
    {U W : Opens M₁} (h : U ≤ W) (k : ℕ) (φ : compactFirstForms I₁ I₂ U M₂ k) :
    compactFirstForms.mextDerivₗ I₁ I₂ W M₂ k
        (extendByZero (I₁ := I₁) (I₂ := I₂) h k φ) =
      extendByZero (I₁ := I₁) (I₂ := I₂) h (k + 1)
        (compactFirstForms.mextDerivₗ I₁ I₂ U M₂ k φ) := by
  apply Subtype.ext
  rw [compactFirstForms.coe_mextDerivₗ]
  apply Subtype.ext
  rw [mextDerivₗ_apply]
  have h1 : IsSmoothForm (I₁.prod I₂) ∞
      (TauCeti.mpullback (I₁.prod I₂) (I₁.prod I₂)
        (opensProdEquiv (I₁ := I₁) (I₂ := I₂) U).symm φ.1.1) :=
    φ.1.isSmoothForm.mpullback (opensProdEquiv (I₁ := I₁) (I₂ := I₂) U).symm.contMDiff
  have h2 : IsSmoothForm (I₁.prod I₂) ∞
      (RoughForm.extendByZero (opensProdUniv M₂ W)
        (TauCeti.mpullback (I₁.prod I₂) (I₁.prod I₂)
          (opensProdEquiv (I₁ := I₁) (I₂ := I₂) U).symm φ.1.1)) :=
    h1.extendByZero (opensProdUniv_mono h)
      (eventually_extendByZero_opensProdUniv_eq_zero φ.2)
  let η : SmoothForm (I₁.prod I₂) (opensProdUniv M₂ W) ℝ k := ⟨_, h2.mem_smoothBundleForms⟩
  have hL : mextDeriv (roughExtendByZeroFirst (I₁ := I₁) (I₂ := I₂) (W := W) φ.1.1) =
      TauCeti.mpullback (I₁.prod I₂) (I₁.prod I₂) (opensProdEquiv (I₁ := I₁) (I₂ := I₂) W)
        (mextDeriv η.1) := by
    have h := congrArg Subtype.val
      (SmoothForm.mextDerivₗ_mpullback (opensProdEquiv (I₁ := I₁) (I₂ := I₂) W)
        (opensProdEquiv (I₁ := I₁) (I₂ := I₂) W).contMDiff k η)
    simp only [mextDerivₗ_apply, SmoothForm.coe_mpullback] at h
    exact h
  have hR : mextDeriv
      (TauCeti.mpullback (I₁.prod I₂) (I₁.prod I₂)
        (opensProdEquiv (I₁ := I₁) (I₂ := I₂) U).symm φ.1.1) =
      TauCeti.mpullback (I₁.prod I₂) (I₁.prod I₂)
        (opensProdEquiv (I₁ := I₁) (I₂ := I₂) U).symm (mextDeriv φ.1.1) := by
    have := congrArg Subtype.val
      (SmoothForm.mextDerivₗ_mpullback (opensProdEquiv (I₁ := I₁) (I₂ := I₂) U).symm
        (opensProdEquiv (I₁ := I₁) (I₂ := I₂) U).symm.contMDiff k φ.1)
    simpa only [mextDerivₗ_apply, SmoothForm.coe_mpullback] using this
  have hRcoe : (compactFirstForms.mextDerivₗ I₁ I₂ U M₂ k φ).1.1 = mextDeriv φ.1.1 := by
    rw [compactFirstForms.coe_mextDerivₗ, mextDerivₗ_apply]
  change mextDeriv (roughExtendByZeroFirst (I₁ := I₁) (I₂ := I₂) (W := W) φ.1.1) =
    roughExtendByZeroFirst (I₁ := I₁) (I₂ := I₂) (W := W)
      (compactFirstForms.mextDerivₗ I₁ I₂ U M₂ k φ).1.1
  rw [hRcoe, hL, RoughForm.mextDeriv_extendByZero (opensProdUniv_mono h)
    (eventually_extendByZero_opensProdUniv_eq_zero φ.2), hR]
  rfl

/-- Exactness at the middle term of the compact-first Mayer–Vietoris sequence on forms. -/
theorem extendByZero_add_extendByZero_eq_zero_iff [T2Space M₁]
    [IsManifold I₁ 1 M₁] [IsManifold I₂ 1 M₂] {U V : Opens M₁} {k : ℕ}
    {α : compactFirstForms I₁ I₂ U M₂ k} {β : compactFirstForms I₁ I₂ V M₂ k} :
    extendByZero (I₁ := I₁) (I₂ := I₂) (le_sup_left : U ≤ U ⊔ V) k α +
        extendByZero (I₁ := I₁) (I₂ := I₂) (le_sup_right : V ≤ U ⊔ V) k β = 0 ↔
      ∃ θ : compactFirstForms I₁ I₂ (U ⊓ V : Opens M₁) M₂ k,
        extendByZero (I₁ := I₁) (I₂ := I₂) inf_le_left k θ = α ∧
          extendByZero (I₁ := I₁) (I₂ := I₂) inf_le_right k θ = -β := by
  constructor
  · intro hαβ
    have hω : extendByZero (I₁ := I₁) (I₂ := I₂) (le_sup_left : U ≤ U ⊔ V) k α =
        extendByZero (I₁ := I₁) (I₂ := I₂) (le_sup_right : V ≤ U ⊔ V) k (-β) :=
      (eq_neg_of_add_eq_zero_left hαβ).trans
        (map_neg (extendByZero (I₁ := I₁) (I₂ := I₂) (le_sup_right : V ≤ U ⊔ V) k) β).symm
    obtain ⟨KU, hKU, hsubU⟩ := (mem_range_extendByZero_iff (le_sup_left : U ≤ U ⊔ V)).mp ⟨α, rfl⟩
    obtain ⟨KV, hKV, hsubV⟩ :=
      (mem_range_extendByZero_iff (le_sup_right : V ≤ U ⊔ V)).mp ⟨-β, hω.symm⟩
    let KUV : Set (U ⊓ V : Opens M₁) :=
      {x : (U ⊓ V : Opens M₁) | Opens.inclusion inf_le_left x ∈ KU ∧
        Opens.inclusion inf_le_right x ∈ KV}
    have hKUV_comp : IsCompact KUV := by
      have himg : (Opens.inclusion (inf_le_left.trans le_sup_left : U ⊓ V ≤ U ⊔ V)) '' KUV =
          (Opens.inclusion (le_sup_left : U ≤ U ⊔ V) '' KU) ∩
            (Opens.inclusion (le_sup_right : V ≤ U ⊔ V) '' KV) := by
        ext z
        constructor
        · rintro ⟨x, ⟨hxU, hxV⟩, rfl⟩
          exact ⟨⟨Opens.inclusion inf_le_left x, hxU, rfl⟩,
            ⟨Opens.inclusion inf_le_right x, hxV, rfl⟩⟩
        · rintro ⟨⟨xU, hxU, rfl⟩, ⟨xV, hxV, hUV⟩⟩
          have heq : (xU : M₁) = (xV : M₁) := (congrArg Subtype.val hUV).symm
          refine ⟨⟨xU.1, xU.2, heq ▸ xV.2⟩, ⟨hxU, ?_⟩, rfl⟩
          convert hxV using 1
          exact Subtype.ext heq
      have hcomp_img : IsCompact
          ((Opens.inclusion (le_sup_left : U ≤ U ⊔ V) '' KU) ∩
            (Opens.inclusion (le_sup_right : V ≤ U ⊔ V) '' KV)) :=
        (hKU.image (continuous_inclusion _)).inter (hKV.image (continuous_inclusion _))
      have hemb := Topology.IsEmbedding.inclusion (inf_le_left.trans le_sup_left : U ⊓ V ≤ U ⊔ V)
      rw [← himg] at hcomp_img
      exact hemb.isInducing.isCompact_iff.mpr hcomp_img
    have hsubUV : _root_.tsupport (α := (E₁ × E₂) [⋀^Fin k]→L[ℝ] ℝ)
        (extendByZero (I₁ := I₁) (I₂ := I₂) (le_sup_left : U ≤ U ⊔ V) k α).1.1 ⊆
        (Opens.inclusion (inf_le_left.trans le_sup_left : U ⊓ V ≤ U ⊔ V) '' KUV) ×ˢ Set.univ := by
      intro p hp
      obtain ⟨⟨xU, hxU, hxeU⟩, -⟩ := hsubU hp
      obtain ⟨⟨xV, hxV, hxeV⟩, -⟩ := hsubV hp
      have heq : (xU : M₁) = (xV : M₁) :=
        (congrArg Subtype.val hxeU).trans (congrArg Subtype.val hxeV).symm
      refine ⟨⟨⟨xU.1, xU.2, heq ▸ xV.2⟩, ⟨hxU, ?_⟩, Subtype.ext (congrArg Subtype.val hxeU)⟩,
        trivial⟩
      convert hxV using 1
      exact Subtype.ext heq
    obtain ⟨θ, hθ⟩ :=
      (mem_range_extendByZero_iff (inf_le_left.trans le_sup_left : U ⊓ V ≤ U ⊔ V)).mpr
        ⟨KUV, hKUV_comp, hsubUV⟩
    refine ⟨θ, extendByZero_injective (le_sup_left : U ≤ U ⊔ V) k ?_,
      extendByZero_injective (le_sup_right : V ≤ U ⊔ V) k ?_⟩
    · rw [extendByZero_extendByZero, hθ]
    · rw [extendByZero_extendByZero, hθ, hω]
  · rintro ⟨θ, rfl, hθ⟩
    have h : extendByZero (I₁ := I₁) (I₂ := I₂)
          (inf_le_left.trans le_sup_left : U ⊓ V ≤ U ⊔ V) k θ =
        -extendByZero (I₁ := I₁) (I₂ := I₂) (le_sup_right : V ≤ U ⊔ V) k β :=
      ((extendByZero_extendByZero inf_le_right le_sup_right k θ).symm.trans
        (congrArg _ hθ)).trans
        (map_neg (extendByZero (I₁ := I₁) (I₂ := I₂) (le_sup_right : V ≤ U ⊔ V) k) β)
    rw [extendByZero_extendByZero, h]
    exact neg_add_cancel _

/-- Surjectivity of the sum of extensions by zero from `U` and `V` onto `U ⊔ V`. -/
theorem surjective_coprod_extendByZero [FiniteDimensional ℝ E₁] [T2Space M₁]
    [IsManifold I₁ ∞ M₁] [SigmaCompactSpace M₁] [IsManifold I₂ ∞ M₂]
    (U V : Opens M₁) (k : ℕ) :
    Function.Surjective
      ((extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂) (le_sup_left : U ≤ U ⊔ V) k).coprod
        (extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂) (le_sup_right : V ≤ U ⊔ V) k)) := by
  intro φ
  have : LocallyCompactSpace H₁ := I₁.locallyCompactSpace
  have : SecondCountableTopology H₁ := I₁.secondCountableTopology
  have : LocallyCompactSpace M₁ := ChartedSpace.locallyCompactSpace H₁ M₁
  have : SecondCountableTopology M₁ := ChartedSpace.secondCountable_of_sigmaCompact H₁ M₁
  have : LocallyCompactSpace (U ⊔ V : Opens M₁) := ChartedSpace.locallyCompactSpace H₁ _
  let W : Bool → Opens M₁ := fun b ↦ cond b V U
  have hW (b : Bool) : W b ≤ U ⊔ V := by cases b <;> [exact le_sup_left; exact le_sup_right]
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I₁
    (M := (U ⊔ V : Opens M₁)) isClosed_univ
    (fun b : Bool ↦ {x : (U ⊔ V : Opens M₁) | (x : M₁) ∈ W b})
    (fun b ↦ (W b).isOpen.preimage continuous_subtype_val) (fun x _ ↦ by
      rcases Opens.mem_sup.mp x.2 with hxU | hxV
      · exact Set.mem_iUnion.mpr ⟨false, hxU⟩
      · exact Set.mem_iUnion.mpr ⟨true, hxV⟩)
  obtain ⟨K, hK, hsubK⟩ := (mem_compactFirstForms I₁ I₂).mp φ.2
  let θ (b : Bool) : compactFirstForms I₁ I₂ (U ⊔ V : Opens M₁) M₂ k :=
    ⟨⟨fun p ↦ ρ b p.1 • φ.1.1 p,
        (φ.1.isSmoothForm.fun_smul ((ρ b).contMDiff.comp contMDiff_fst)).mem_smoothBundleForms⟩,
      (mem_compactFirstForms I₁ I₂).mpr ⟨K, hK,
        closure_minimal (fun p hp ↦ by
          have hp' : ρ b p.1 • φ.1.1 p ≠ 0 := hp
          have hφp : φ.1.1 p ≠ 0 := fun h0 ↦ hp' (by rw [h0, smul_zero])
          exact hsubK (subset_tsupport _ hφp)) (hK.isClosed.prod isClosed_univ)⟩⟩
  have hθ_range (b : Bool) :
      θ b ∈ LinearMap.range (extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂) (hW b) k) := by
    let Kb : Set (W b) :=
      {x : W b | Opens.inclusion (hW b) x ∈ K ∩ _root_.tsupport (ρ b)}
    have hKb_img : Opens.inclusion (hW b) '' Kb = K ∩ _root_.tsupport (ρ b) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · rintro ⟨hzK, hzρ⟩
        have hzW : (z : M₁) ∈ W b := hρ b hzρ
        exact ⟨⟨z.1, hzW⟩, ⟨hzK, hzρ⟩, Subtype.ext rfl⟩
    have hKb_comp : IsCompact Kb :=
      (Topology.IsEmbedding.inclusion (hW b)).isInducing.isCompact_iff.mpr <| by
        rw [hKb_img]
        exact hK.inter_right (isClosed_tsupport _)
    refine (mem_range_extendByZero_iff (hW b)).mpr ⟨Kb, hKb_comp, ?_⟩
    rw [hKb_img]
    refine closure_minimal (fun p hp ↦ ?_)
      ((hK.inter_right (isClosed_tsupport _)).isClosed.prod isClosed_univ)
    have hp' : ρ b p.1 • φ.1.1 p ≠ 0 := hp
    have hρp : ρ b p.1 ≠ 0 := fun h0 ↦ hp' (by rw [h0, zero_smul])
    have hφp : φ.1.1 p ≠ 0 := fun h0 ↦ hp' (by rw [h0, smul_zero])
    exact ⟨⟨(hsubK (subset_tsupport _ hφp)).1, subset_tsupport _ hρp⟩, trivial⟩
  obtain ⟨ψ₀, hψ₀⟩ := hθ_range false
  obtain ⟨ψ₁, hψ₁⟩ := hθ_range true
  refine ⟨(ψ₀, ψ₁), ?_⟩
  rw [LinearMap.coprod_apply, hψ₀, hψ₁]
  apply Subtype.ext; apply Subtype.ext; funext p
  have hsum : ρ false p.1 + ρ true p.1 = 1 := by
    have := ρ.sum_eq_one (x := p.1) (Set.mem_univ _)
    rw [finsum_eq_sum_of_fintype, Fintype.sum_bool, add_comm] at this
    exact this
  change ρ false p.1 • φ.1.1 p + ρ true p.1 • φ.1.1 p = φ.1.1 p
  rw [← add_smul, hsum, one_smul]

end compactFirstForms

end ExtendByZeroFirst

/-! ### 2. Compact-First Mayer–Vietoris Sequence -/

section CompactFirstMayerVietoris

variable {E₁ H₁ M₁ E₂ H₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [T2Space M₁] [IsManifold I₁ 2 M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂}

section ExtendByZeroComplex

variable {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂]

/-- Extension by zero on `compactFirstClosedForms`. -/
def compactFirstClosedForms.extendByZero {U W : Opens M₁} (h : U ≤ W) (k : ℕ) :
    compactFirstClosedForms I₁ I₂ U M₂ k →ₗ[ℝ] compactFirstClosedForms I₁ I₂ W M₂ k :=
  LinearMap.codRestrict _
    (((compactFirstForms I₁ I₂ W M₂ k).subtype.comp
        (compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) h k)).comp
      (Submodule.inclusion (compactFirstClosedForms_le_compactFirstForms I₁ I₂ k)))
    fun φ ↦ by
      refine (mem_compactFirstClosedForms I₁ I₂).mpr ⟨(compactFirstForms.extendByZero h k _).2, ?_⟩
      rw [mem_closedForms_iff_mextDerivₗ_eq_zero]
      have hd := congrArg Subtype.val
        (compactFirstForms.mextDerivₗ_extendByZero (I₁ := I₁) (I₂ := I₂) h k
          ⟨φ.1, compactFirstClosedForms_le_compactFirstForms I₁ I₂ k φ.2⟩)
      have hφ0 : compactFirstForms.mextDerivₗ I₁ I₂ U M₂ k
          ⟨φ.1, compactFirstClosedForms_le_compactFirstForms I₁ I₂ k φ.2⟩ = 0 := by
        apply Subtype.ext
        rw [compactFirstForms.coe_mextDerivₗ, Submodule.coe_zero]
        exact (mem_closedForms_iff_mextDerivₗ_eq_zero (I₁.prod I₂) φ.1).mp
          ((mem_compactFirstClosedForms I₁ I₂).mp φ.2).2
      rw [hφ0, map_zero, compactFirstForms.coe_mextDerivₗ, Submodule.coe_zero] at hd
      exact hd

@[simp]
theorem compactFirstClosedForms.coe_extendByZero {U W : Opens M₁} (h : U ≤ W) (k : ℕ)
    (φ : compactFirstClosedForms I₁ I₂ U M₂ k) :
    (compactFirstClosedForms.extendByZero (I₁ := I₁) (I₂ := I₂) h k φ :
        SmoothForm (I₁.prod I₂) (W × M₂) ℝ k) =
      (compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) h k
        ⟨φ.1, compactFirstClosedForms_le_compactFirstForms I₁ I₂ k φ.2⟩).1 := by
  rfl

/-- Extension by zero on the compact-first de Rham cochain complex. -/
def compactFirstDeRhamComplex.extendByZero {U W : Opens M₁} (h : U ≤ W) :
    compactFirstDeRhamComplex I₁ I₂ U M₂ ⟶ compactFirstDeRhamComplex I₁ I₂ W M₂ :=
  CochainComplex.ofHom
    (fun k ↦ (compactFirstDeRhamComplexXIso I₁ I₂ k).hom ≫
      ModuleCat.ofHom (compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) h k) ≫
      (compactFirstDeRhamComplexXIso I₁ I₂ k).inv)
    fun k ↦ by
      rw [← cancel_mono (compactFirstDeRhamComplexXIso I₁ I₂ (M₁ := W) (M₂ := M₂) (k + 1)).hom]
      simp only [Category.assoc, compactFirstDeRhamComplex_d, Iso.inv_hom_id_assoc,
        Iso.inv_hom_id, Category.comp_id, compactFirstDeRhamComplex_d_assoc]
      ext φ : 2
      simpa using compactFirstForms.mextDerivₗ_extendByZero (I₁ := I₁) (I₂ := I₂) h k
        ((compactFirstDeRhamComplexXIso I₁ I₂ k).hom φ)

/-- Degree-`k` component of `compactFirstDeRhamComplex.extendByZero` under
`compactFirstDeRhamComplexXIso`. -/
@[reassoc]
theorem compactFirstDeRhamComplex.extendByZero_f {U W : Opens M₁} (h : U ≤ W) (k : ℕ) :
    (compactFirstDeRhamComplex.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂) h).f k ≫
        (compactFirstDeRhamComplexXIso I₁ I₂ k).hom =
      (compactFirstDeRhamComplexXIso I₁ I₂ k).hom ≫
        ModuleCat.ofHom (compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) h k) := by
  simp [compactFirstDeRhamComplex.extendByZero]

/-- Functoriality of `compactFirstDeRhamComplex.extendByZero` for nested open inclusions. -/
theorem compactFirstDeRhamComplex.extendByZero_comp_extendByZero {U V W : Opens M₁}
    (h₁ : U ≤ V) (h₂ : V ≤ W) :
    compactFirstDeRhamComplex.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂) h₁ ≫
        compactFirstDeRhamComplex.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂) h₂ =
      compactFirstDeRhamComplex.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂) (h₁.trans h₂) := by
  ext k : 1
  rw [← cancel_mono (compactFirstDeRhamComplexXIso I₁ I₂ (M₁ := W) (M₂ := M₂) k).hom,
    HomologicalComplex.comp_f, Category.assoc, compactFirstDeRhamComplex.extendByZero_f,
    compactFirstDeRhamComplex.extendByZero_f_assoc, compactFirstDeRhamComplex.extendByZero_f]
  ext φ : 2
  simp

/-- Extension by zero on compact-first de Rham cohomology:
`H^k_{c,1}(U × M₂) →ₗ H^k_{c,1}(W × M₂)`. -/
def compactFirstDeRhamCohomology.extendByZero {U W : Opens M₁} (h : U ≤ W) (k : ℕ) :
    compactFirstDeRhamCohomology I₁ I₂ U M₂ k →ₗ[ℝ]
      compactFirstDeRhamCohomology I₁ I₂ W M₂ k :=
  (HomologicalComplex.homologyMap
    (compactFirstDeRhamComplex.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂) h) k).hom

/-- Identification of `HomologicalComplex.homologyMap` on `extendByZero` with
`ModuleCat.ofHom (compactFirstDeRhamCohomology.extendByZero h k)`. -/
theorem compactFirstDeRhamComplex.homologyMap_extendByZero {U W : Opens M₁} (h : U ≤ W) (k : ℕ) :
    HomologicalComplex.homologyMap
        (compactFirstDeRhamComplex.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂) h) k =
      ModuleCat.ofHom (compactFirstDeRhamCohomology.extendByZero (I₁ := I₁) (I₂ := I₂) h k) := by
  rfl

@[simp]
theorem compactFirstDeRhamCohomology.extendByZero_mk {U W : Opens M₁} (h : U ≤ W) (k : ℕ)
    (φ : compactFirstClosedForms I₁ I₂ U M₂ k) :
    compactFirstDeRhamCohomology.extendByZero (I₁ := I₁) (I₂ := I₂) h k
        (compactFirstDeRhamCohomology.mk I₁ I₂ k φ) =
      compactFirstDeRhamCohomology.mk I₁ I₂ k
        (compactFirstClosedForms.extendByZero (I₁ := I₁) (I₂ := I₂) h k φ) := by
  rw [compactFirstDeRhamCohomology.extendByZero,
    compactFirstDeRhamCohomology.mk_eq_moduleCatHomologyClass,
    compactFirstDeRhamCohomology.mk_eq_moduleCatHomologyClass]
  refine HomologicalComplex.homologyMap_moduleCatHomologyClass
    (Z' := compactFirstClosedForms I₁ I₂ W M₂ k) _ _ _
    (compactFirstDeRhamComplex.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂) h) _ _
    (compactFirstClosedForms.extendByZero (I₁ := I₁) (I₂ := I₂) h k) (fun ψ ↦ ?_) φ
  have h' := ConcreteCategory.congr_hom
    ((Iso.eq_comp_inv _).mpr
      (compactFirstDeRhamComplex.extendByZero_f (I₁ := I₁) (I₂ := I₂) (M₂ := M₂) h k))
    ((compactFirstDeRhamComplexXIso I₁ I₂ k).inv (Submodule.inclusion
      (compactFirstClosedForms_le_compactFirstForms I₁ I₂ k) ψ))
  simp only [Category.assoc, ModuleCat.hom_comp, ConcreteCategory.hom_ofHom, LinearMap.coe_comp,
    Function.comp_apply, Iso.inv_hom_id_apply] at h'
  exact h'.trans (congrArg (compactFirstDeRhamComplexXIso I₁ I₂ k).inv.hom (Subtype.ext rfl))

private theorem compactFirstForms_extendByZero_extWedge {U W : Opens M₁} (h : U ≤ W) {p q : ℕ}
    (α : compactlySupportedForms I₁ U p) (β : SmoothForm I₂ M₂ ℝ q) :
    compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) h (p + q)
        ⟨SmoothForm.extWedge α.1 β, SmoothForm.extWedge_mem_compactFirstForms α.2 β⟩ =
      ⟨SmoothForm.extWedge (compactlySupportedForms.extendByZero (I := I₁) h p α).1 β,
        SmoothForm.extWedge_mem_compactFirstForms
          (compactlySupportedForms.extendByZero (I := I₁) h p α).2 β⟩ := by
  apply Subtype.ext; apply Subtype.ext; funext ⟨x, y⟩
  by_cases hx : (x : M₁) ∈ U
  · rw [compactFirstForms.coe_extendByZero_apply_of_mem _ _ _ hx]
    ext v
    let vU : Fin (p + q) → TangentSpace (I₁.prod I₂) ((⟨x.1, hx⟩ : U), y) := v
    let vW : Fin (p + q) → TangentSpace (I₁.prod I₂) (x, y) := v
    change ((α.1.extWedge β).1 (⟨x.1, hx⟩, y)) vU =
      (((compactlySupportedForms.extendByZero (I := I₁) h p α).1.extWedge β).1 (x, y)) vW
    rw [SmoothForm.extWedge_def, SmoothForm.extWedge_def, SmoothForm.coe_wedge,
      SmoothForm.coe_wedge, RoughForm.wedge_apply, RoughForm.wedge_apply]
    congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1; congr 1
    · simp only [SmoothForm.coe_mpullback, mpullback_apply, mfderiv_fst,
        compactlySupportedForms.coe_extendByZero]
      rw [RoughForm.extendByZero_apply_of_mem _ hx]
      rfl
    · simp only [SmoothForm.coe_mpullback, mpullback_apply, mfderiv_snd]
      rfl
  · rw [compactFirstForms.coe_extendByZero_apply_of_notMem _ _ _ hx]
    ext v
    let vW : Fin (p + q) → TangentSpace (I₁.prod I₂) (x, y) := v
    change (0 : ℝ) =
      (((compactlySupportedForms.extendByZero (I := I₁) h p α).1.extWedge β).1 (x, y)) vW
    rw [SmoothForm.extWedge_def, SmoothForm.coe_wedge, RoughForm.wedge_apply]
    symm
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ ↦ ?_)
    refine smul_eq_zero_of_right _ (mul_eq_zero_of_left ?_ _)
    simp only [SmoothForm.coe_mpullback, mpullback_apply, mfderiv_fst,
      compactlySupportedForms.coe_extendByZero]
    rw [RoughForm.extendByZero_apply_of_notMem _ hx]
    rfl

/-- Extension by zero in the first factor commutes with the exterior wedge product on cohomology. -/
theorem compactFirstDeRhamCohomology.extendByZero_extWedge {U W : Opens M₁} (h : U ≤ W)
    (p q : ℕ) (c : compactlySupportedDeRhamCohomology I₁ U p) (d : deRhamCohomology I₂ M₂ q) :
    compactFirstDeRhamCohomology.extendByZero (I₁ := I₁) (I₂ := I₂) h (p + q)
        (compactFirstDeRhamCohomology.extWedge (I₁ := I₁) (I₂ := I₂) p q c d) =
      compactFirstDeRhamCohomology.extWedge (I₁ := I₁) (I₂ := I₂) p q
        (compactlySupportedDeRhamCohomology.extendByZero (I := I₁) h p c) d := by
  obtain ⟨α, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective I₁ p c
  obtain ⟨β, rfl⟩ := deRhamCohomology.mk_surjective I₂ q d
  rw [compactFirstDeRhamCohomology.extWedge_mk,
    compactFirstDeRhamCohomology.extendByZero_mk,
    compactlySupportedDeRhamCohomology.extendByZero_mk,
    compactFirstDeRhamCohomology.extWedge_mk]
  refine congrArg (compactFirstDeRhamCohomology.mk I₁ I₂ (p + q)) (Subtype.ext ?_)
  rw [compactFirstClosedForms.coe_extendByZero]
  have hα : (compactlySupportedClosedForms.extendByZero (I := I₁) h p α).1 =
      (compactlySupportedForms.extendByZero (I := I₁) h p
        ⟨α.1, compactlySupportedClosedForms_le_compactlySupportedForms I₁ p α.2⟩).1 :=
    Subtype.ext ((compactlySupportedClosedForms.coe_extendByZero h p α).trans
      (compactlySupportedForms.coe_extendByZero h p
        ⟨α.1, compactlySupportedClosedForms_le_compactlySupportedForms I₁ p α.2⟩).symm)
  have h1 : (compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) h (p + q)
      ⟨SmoothForm.extWedge α.1 β.1, SmoothForm.extWedge_mem_compactFirstForms
        (compactlySupportedClosedForms_le_compactlySupportedForms I₁ p α.2) β.1⟩).1 =
      SmoothForm.extWedge (compactlySupportedForms.extendByZero (I := I₁) h p
        ⟨α.1, compactlySupportedClosedForms_le_compactlySupportedForms I₁ p α.2⟩).1 β.1 :=
    congrArg Subtype.val (compactFirstForms_extendByZero_extWedge h
      ⟨α.1, compactlySupportedClosedForms_le_compactlySupportedForms I₁ p α.2⟩ β.1)
  change (compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) h (p + q)
      ⟨SmoothForm.extWedge α.1 β.1, _⟩).1 =
    SmoothForm.extWedge (compactlySupportedClosedForms.extendByZero (I := I₁) h p α).1 β.1
  rw [hα]
  exact h1

omit [T2Space M₁] in
private theorem smoothForm_mextDerivₗ_extWedge_of_closed {U : Opens M₁} {p q : ℕ}
    (α : SmoothForm I₁ U ℝ p) (β : closedForms I₂ M₂ q) :
    mextDerivₗ (I₁.prod I₂) (p + q) (SmoothForm.extWedge α β.1) =
      LinearEquiv.cast (R := ℝ)
        (M := fun r ↦ SmoothForm (I₁.prod I₂) (U × M₂) ℝ r)
        (by omega : (p + 1) + q = (p + q) + 1)
        (SmoothForm.extWedge (mextDerivₗ I₁ p α) β.1) := by
  rw [SmoothForm.extWedge_def, SmoothForm.mextDerivₗ_wedge, SmoothForm.mextDerivₗ_mpullback,
    SmoothForm.mextDerivₗ_mpullback,
    (mem_closedForms_iff_mextDerivₗ_eq_zero I₂ β.1).mp β.2, map_zero, map_zero, map_zero,
    smul_zero, add_zero, ← SmoothForm.extWedge_def]

end ExtendByZeroComplex

variable (I₁ I₂) in
/-- The compact-first Mayer–Vietoris short complex
`Ω^•_{c,1}((U ⊓ V) × M₂) ⟶ Ω^•_{c,1}(U × M₂) ⊞ Ω^•_{c,1}(V × M₂) ⟶ Ω^•_{c,1}((U ⊔ V) × M₂)`. -/
@[expose] def compactFirstMayerVietorisShortComplex (U V : Opens M₁) (M₂ : Type*)
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂] :
    ShortComplex (CochainComplex (ModuleCat ℝ) ℕ) :=
  ShortComplex.mk
    (biprod.lift
      (compactFirstDeRhamComplex.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
        (inf_le_left : U ⊓ V ≤ U))
      (-compactFirstDeRhamComplex.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
        (inf_le_right : U ⊓ V ≤ V)))
    (biprod.desc
      (compactFirstDeRhamComplex.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
        (le_sup_left : U ≤ U ⊔ V))
      (compactFirstDeRhamComplex.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
        (le_sup_right : V ≤ U ⊔ V)))
    (by
      rw [biprod.lift_desc, Preadditive.neg_comp,
        compactFirstDeRhamComplex.extendByZero_comp_extendByZero,
        compactFirstDeRhamComplex.extendByZero_comp_extendByZero]
      exact add_neg_cancel _)

private theorem compactFirstMayerVietorisShortComplex_def (U V : Opens M₁) (M₂ : Type*)
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂] :
    compactFirstMayerVietorisShortComplex I₁ I₂ U V M₂ =
      ShortComplex.mk
        (biprod.lift
          (compactFirstDeRhamComplex.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
            (inf_le_left : U ⊓ V ≤ U))
          (-compactFirstDeRhamComplex.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
            (inf_le_right : U ⊓ V ≤ V)))
        (biprod.desc
          (compactFirstDeRhamComplex.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
            (le_sup_left : U ≤ U ⊔ V))
          (compactFirstDeRhamComplex.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
            (le_sup_right : V ≤ U ⊔ V)))
        (by
          rw [biprod.lift_desc, Preadditive.neg_comp,
            compactFirstDeRhamComplex.extendByZero_comp_extendByZero,
            compactFirstDeRhamComplex.extendByZero_comp_extendByZero]
          exact add_neg_cancel _) :=
  rfl

end CompactFirstMayerVietoris

section CompactFirstMayerVietorisSmooth

variable {E₁ H₁ M₁ E₂ H₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [T2Space M₁] [IsManifold I₁ ∞ M₁] [SigmaCompactSpace M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂}

/-- The compact-first Mayer–Vietoris short complex of cochain complexes is short exact. -/
theorem compactFirstMayerVietorisShortComplex_shortExact
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
    (U V : Opens M₁) :
    (compactFirstMayerVietorisShortComplex I₁ I₂ U V M₂).ShortExact := by
  rw [compactFirstMayerVietorisShortComplex_def]
  let f (k : ℕ) :=
    (compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
        (inf_le_left : U ⊓ V ≤ U) k).prod
      ((-1 : ℝ) • compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
        (inf_le_right : U ⊓ V ≤ V) k)
  let g (k : ℕ) :=
    (compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
        (le_sup_left : U ≤ U ⊔ V) k).coprod
      (compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
        (le_sup_right : V ≤ U ⊔ V) k)
  have hexact (k : ℕ) : Function.Exact (f k) (g k) := by
    rintro ⟨α, β⟩
    simp only [f, g, LinearMap.coprod_apply, Set.mem_range, LinearMap.prod_apply,
      Function.prod_apply, LinearMap.smul_apply, Prod.mk.injEq,
      compactFirstForms.extendByZero_add_extendByZero_eq_zero_iff]
    refine exists_congr fun θ ↦ and_congr_right' ?_
    rw [neg_one_smul ℝ
      (compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) (inf_le_right : U ⊓ V ≤ V) k θ)]
    exact (neg_eq_iff_eq_neg (G := compactFirstForms I₁ I₂ V M₂ k)).symm
  have hinj (k : ℕ) : Function.Injective (f k) := fun _ _ h ↦
    compactFirstForms.extendByZero_injective (I₁ := I₁) (I₂ := I₂) (inf_le_left : U ⊓ V ≤ U) k
      (congrArg Prod.fst h)
  exact HomologicalComplex.moduleCat_shortExact_biprod _
    (fun k ↦ compactFirstDeRhamComplexXIso I₁ I₂ k)
    (fun k ↦ compactFirstDeRhamComplexXIso I₁ I₂ k)
    (fun k ↦ compactFirstDeRhamComplexXIso I₁ I₂ k)
    (fun k ↦ compactFirstDeRhamComplexXIso I₁ I₂ k) _
    (fun k ↦ (-1 : ℝ) • compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
      (inf_le_right : U ⊓ V ≤ V) k)
    _ _ (fun k ↦ compactFirstDeRhamComplex.extendByZero_f _ k)
    (fun k ↦ by
      rw [HomologicalComplex.neg_f_apply, Preadditive.neg_comp,
        compactFirstDeRhamComplex.extendByZero_f, ← Preadditive.comp_neg]
      congr 1; ext : 1
      rw [ModuleCat.hom_neg, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
      exact (neg_one_smul ℝ _).symm)
    (fun k ↦ compactFirstDeRhamComplex.extendByZero_f _ k)
    (fun k ↦ compactFirstDeRhamComplex.extendByZero_f _ k)
    hexact hinj (fun k ↦ compactFirstForms.surjective_coprod_extendByZero U V k)

variable (I₁ I₂) in
/-- Connecting homomorphism `H^k_{c,1}((U ⊔ V) × M₂) →ₗ H^{k+1}_{c,1}((U ⊓ V) × M₂)` of the
compact-first Mayer–Vietoris long exact sequence. -/
def compactFirstMayerVietorisδ (U V : Opens M₁) (M₂ : Type*)
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] (k : ℕ) :
    compactFirstDeRhamCohomology I₁ I₂ (U ⊔ V : Opens M₁) M₂ k →ₗ[ℝ]
      compactFirstDeRhamCohomology I₁ I₂ (U ⊓ V : Opens M₁) M₂ (k + 1) :=
  ((compactFirstMayerVietorisShortComplex_shortExact (I₁ := I₁) (I₂ := I₂)
    (M₂ := M₂) U V).δ k (k + 1) rfl).hom

section MayerVietorisProps

variable {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]

omit [FiniteDimensional ℝ E₁] [SigmaCompactSpace M₁] in
private theorem compactFirstDeRhamComplex_extendByZero_f_inv {A B : Opens M₁} (hAB : A ≤ B)
    (j : ℕ) (η : compactFirstForms I₁ I₂ A M₂ j) :
    (compactFirstDeRhamComplex.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂) hAB).f j
        ((compactFirstDeRhamComplexXIso I₁ I₂ j).inv η) =
      (compactFirstDeRhamComplexXIso I₁ I₂ j).inv
        (compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) hAB j η) := by
  rw [(Iso.eq_comp_inv _).mpr (compactFirstDeRhamComplex.extendByZero_f hAB j)]
  simp only [Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply,
    Iso.inv_hom_id_apply, ModuleCat.hom_ofHom]

omit [FiniteDimensional ℝ E₁] [SigmaCompactSpace M₁] in
private theorem compactFirstMayerVietoris_g_lift (U V : Opens M₁) {k : ℕ}
    (ψ : compactFirstClosedForms I₁ I₂ (U ⊔ V : Opens M₁) M₂ k)
    (η₁ : compactFirstForms I₁ I₂ U M₂ k) (η₂ : compactFirstForms I₁ I₂ V M₂ k)
    (hψ : compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) (le_sup_left : U ≤ U ⊔ V) k η₁ +
      compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) (le_sup_right : V ≤ U ⊔ V) k η₂ =
      ⟨ψ.1, compactFirstClosedForms_le_compactFirstForms I₁ I₂ k ψ.2⟩) :
    (compactFirstMayerVietorisShortComplex I₁ I₂ U V M₂).g.f k
        ((biprod.inl : compactFirstDeRhamComplex I₁ I₂ U M₂ ⟶
            compactFirstDeRhamComplex I₁ I₂ U M₂ ⊞ compactFirstDeRhamComplex I₁ I₂ V M₂).f k
          ((compactFirstDeRhamComplexXIso I₁ I₂ k).inv η₁) +
        (biprod.inr : compactFirstDeRhamComplex I₁ I₂ V M₂ ⟶
            compactFirstDeRhamComplex I₁ I₂ U M₂ ⊞ compactFirstDeRhamComplex I₁ I₂ V M₂).f k
          ((compactFirstDeRhamComplexXIso I₁ I₂ k).inv η₂)) =
      (compactFirstDeRhamComplexXIso I₁ I₂ k).inv
        ⟨ψ.1, compactFirstClosedForms_le_compactFirstForms I₁ I₂ k ψ.2⟩ := by
  change (biprod.desc
    (compactFirstDeRhamComplex.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
      (le_sup_left : U ≤ U ⊔ V))
    (compactFirstDeRhamComplex.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
      (le_sup_right : V ≤ U ⊔ V))).f k _ = _
  conv_rhs =>
    rw [← hψ, map_add,
      ← compactFirstDeRhamComplex_extendByZero_f_inv (le_sup_left : U ≤ U ⊔ V) k η₁,
      ← compactFirstDeRhamComplex_extendByZero_f_inv (le_sup_right : V ≤ U ⊔ V) k η₂]
  simp only [map_add, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
    biprod.inl_desc, biprod.inr_desc]

omit [FiniteDimensional ℝ E₁] [SigmaCompactSpace M₁] in
private theorem compactFirstMayerVietoris_f_lift (U V : Opens M₁) {k : ℕ}
    (η₁ : compactFirstForms I₁ I₂ U M₂ k) (η₂ : compactFirstForms I₁ I₂ V M₂ k)
    (τ : compactFirstClosedForms I₁ I₂ (U ⊓ V : Opens M₁) M₂ (k + 1))
    (hτU : compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) (inf_le_left : U ⊓ V ≤ U) (k + 1)
      ⟨τ.1, compactFirstClosedForms_le_compactFirstForms I₁ I₂ (k + 1) τ.2⟩ =
      compactFirstForms.mextDerivₗ I₁ I₂ U M₂ k η₁)
    (hτV : -compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) (inf_le_right : U ⊓ V ≤ V) (k + 1)
      ⟨τ.1, compactFirstClosedForms_le_compactFirstForms I₁ I₂ (k + 1) τ.2⟩ =
      compactFirstForms.mextDerivₗ I₁ I₂ V M₂ k η₂) :
    (compactFirstMayerVietorisShortComplex I₁ I₂ U V M₂).f.f (k + 1)
        ((compactFirstDeRhamComplexXIso I₁ I₂ (k + 1)).inv
          ⟨τ.1, compactFirstClosedForms_le_compactFirstForms I₁ I₂ (k + 1) τ.2⟩) =
      (compactFirstMayerVietorisShortComplex I₁ I₂ U V M₂).X₂.d k (k + 1)
        ((biprod.inl : compactFirstDeRhamComplex I₁ I₂ U M₂ ⟶
            compactFirstDeRhamComplex I₁ I₂ U M₂ ⊞ compactFirstDeRhamComplex I₁ I₂ V M₂).f k
          ((compactFirstDeRhamComplexXIso I₁ I₂ k).inv η₁) +
        (biprod.inr : compactFirstDeRhamComplex I₁ I₂ V M₂ ⟶
            compactFirstDeRhamComplex I₁ I₂ U M₂ ⊞ compactFirstDeRhamComplex I₁ I₂ V M₂).f k
          ((compactFirstDeRhamComplexXIso I₁ I₂ k).inv η₂)) := by
  change (biprod.lift
    (compactFirstDeRhamComplex.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
      (inf_le_left : U ⊓ V ≤ U))
    (-compactFirstDeRhamComplex.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
      (inf_le_right : U ⊓ V ≤ V))).f (k + 1) _ =
    (compactFirstDeRhamComplex I₁ I₂ U M₂ ⊞
      compactFirstDeRhamComplex I₁ I₂ V M₂).d k (k + 1) _
  have h1 : ((compactFirstDeRhamComplex.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
        (inf_le_left : U ⊓ V ≤ U)).f (k + 1))
      ((compactFirstDeRhamComplexXIso I₁ I₂ (k + 1)).inv
        ⟨τ.1, compactFirstClosedForms_le_compactFirstForms I₁ I₂ (k + 1) τ.2⟩) =
      (compactFirstDeRhamComplexXIso I₁ I₂ (k + 1)).inv
        (compactFirstForms.mextDerivₗ I₁ I₂ U M₂ k η₁) := by
    rw [compactFirstDeRhamComplex_extendByZero_f_inv, hτU]
  have h2 : -((compactFirstDeRhamComplex.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
        (inf_le_right : U ⊓ V ≤ V)).f (k + 1)
      ((compactFirstDeRhamComplexXIso I₁ I₂ (k + 1)).inv
        ⟨τ.1, compactFirstClosedForms_le_compactFirstForms I₁ I₂ (k + 1) τ.2⟩)) =
      (compactFirstDeRhamComplexXIso I₁ I₂ (k + 1)).inv
        (compactFirstForms.mextDerivₗ I₁ I₂ V M₂ k η₂) := by
    rw [compactFirstDeRhamComplex_extendByZero_f_inv, ← map_neg, hτV]
  simp only [biprod.lift_eq, HomologicalComplex.add_f_apply, ModuleCat.hom_add,
    LinearMap.add_apply, map_add]
  congr 1
  · simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, h1,
      HomologicalComplex.Hom.comm_apply, compactFirstDeRhamComplex_d_apply, Iso.inv_hom_id_apply]
  · simp only [Preadditive.neg_comp, HomologicalComplex.neg_f_apply, ModuleCat.hom_neg,
      LinearMap.neg_apply, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      HomologicalComplex.Hom.comm_apply, compactFirstDeRhamComplex_d_apply, Iso.inv_hom_id_apply]
    rw [← map_neg ((biprod.inr : compactFirstDeRhamComplex I₁ I₂ V M₂ ⟶
      compactFirstDeRhamComplex I₁ I₂ U M₂ ⊞ compactFirstDeRhamComplex I₁ I₂ V M₂).f (k + 1)).hom,
      h2]

/-- Explicit cocycle representative formula for the compact-first Mayer–Vietoris connecting
homomorphism `compactFirstMayerVietorisδ`. -/
theorem compactFirstMayerVietorisδ_mk (U V : Opens M₁) {k : ℕ}
    (ψ : compactFirstClosedForms I₁ I₂ (U ⊔ V : Opens M₁) M₂ k)
    (η₁ : compactFirstForms I₁ I₂ U M₂ k) (η₂ : compactFirstForms I₁ I₂ V M₂ k)
    (hψ : compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) (le_sup_left : U ≤ U ⊔ V) k η₁ +
      compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) (le_sup_right : V ≤ U ⊔ V) k η₂ =
      ⟨ψ.1, compactFirstClosedForms_le_compactFirstForms I₁ I₂ k ψ.2⟩)
    (τ : compactFirstClosedForms I₁ I₂ (U ⊓ V : Opens M₁) M₂ (k + 1))
    (hτU : compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) (inf_le_left : U ⊓ V ≤ U) (k + 1)
      ⟨τ.1, compactFirstClosedForms_le_compactFirstForms I₁ I₂ (k + 1) τ.2⟩ =
      compactFirstForms.mextDerivₗ I₁ I₂ U M₂ k η₁)
    (hτV : -compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) (inf_le_right : U ⊓ V ≤ V) (k + 1)
      ⟨τ.1, compactFirstClosedForms_le_compactFirstForms I₁ I₂ (k + 1) τ.2⟩ =
      compactFirstForms.mextDerivₗ I₁ I₂ V M₂ k η₂) :
    compactFirstMayerVietorisδ I₁ I₂ U V M₂ k (compactFirstDeRhamCohomology.mk I₁ I₂ k ψ) =
      compactFirstDeRhamCohomology.mk I₁ I₂ (k + 1) τ := by
  let x₂ : (compactFirstMayerVietorisShortComplex I₁ I₂ U V M₂).X₂.X k :=
    (biprod.inl : compactFirstDeRhamComplex I₁ I₂ U M₂ ⟶
      compactFirstDeRhamComplex I₁ I₂ U M₂ ⊞ compactFirstDeRhamComplex I₁ I₂ V M₂).f k
        ((compactFirstDeRhamComplexXIso I₁ I₂ k).inv η₁) +
      (biprod.inr : compactFirstDeRhamComplex I₁ I₂ V M₂ ⟶
        compactFirstDeRhamComplex I₁ I₂ U M₂ ⊞ compactFirstDeRhamComplex I₁ I₂ V M₂).f k
          ((compactFirstDeRhamComplexXIso I₁ I₂ k).inv η₂)
  have hx₂ := compactFirstMayerVietoris_g_lift U V ψ η₁ η₂ hψ
  have hτ := compactFirstMayerVietoris_f_lift U V η₁ η₂ τ hτU hτV
  rw [compactFirstMayerVietorisδ,
    compactFirstDeRhamCohomology.mk_eq_moduleCatHomologyClass,
    compactFirstDeRhamCohomology.mk_eq_moduleCatHomologyClass,
    HomologicalComplex.moduleCatHomologyClass_apply,
    HomologicalComplex.moduleCatHomologyClass_apply]
  exact (compactFirstMayerVietorisShortComplex_shortExact (I₁ := I₁) (I₂ := I₂)
    (M₂ := M₂) U V).moduleCat_δ_homologyπ k (k + 1) rfl _ x₂
    (hx₂.trans (HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _).symm) _
    ((congrArg ((compactFirstMayerVietorisShortComplex I₁ I₂ U V M₂).f.f (k + 1))
      (HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _)).trans hτ)

/-- Exactness of the compact-first Mayer–Vietoris long exact sequence in cohomology. -/
theorem exact_compactFirstMayerVietoris_cohomology (U V : Opens M₁) (k : ℕ) :
    let Fc (j : ℕ) :=
      (compactFirstDeRhamCohomology.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
          (inf_le_left : U ⊓ V ≤ U) j).prod
        (-compactFirstDeRhamCohomology.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
          (inf_le_right : U ⊓ V ≤ V) j)
    let Gc (j : ℕ) :=
      (compactFirstDeRhamCohomology.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
          (le_sup_left : U ≤ U ⊔ V) j).coprod
        (compactFirstDeRhamCohomology.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
          (le_sup_right : V ≤ U ⊔ V) j)
    Function.Exact (compactFirstMayerVietorisδ I₁ I₂ U V M₂ k) (Fc (k + 1)) ∧
      Function.Exact (Fc k) (Gc k) ∧
      Function.Exact (Gc k) (compactFirstMayerVietorisδ I₁ I₂ U V M₂ k) ∧
      Function.Injective (Fc 0) := by
  have hS : (ShortComplex.mk
      (biprod.lift
        (compactFirstDeRhamComplex.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
          (inf_le_left : U ⊓ V ≤ U))
        (-compactFirstDeRhamComplex.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
          (inf_le_right : U ⊓ V ≤ V)))
      (biprod.desc
        (compactFirstDeRhamComplex.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
          (le_sup_left : U ≤ U ⊔ V))
        (compactFirstDeRhamComplex.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
          (le_sup_right : V ≤ U ⊔ V)))
      (compactFirstMayerVietorisShortComplex I₁ I₂ U V M₂).zero).ShortExact :=
    compactFirstMayerVietorisShortComplex_shortExact (I₁ := I₁) (I₂ := I₂) (M₂ := M₂) U V
  have h123 := exact_biprod_homology_seq hS k
  have hinj := injective_biprod_homology_zero hS
  have hneg (j : ℕ) :
      (HomologicalComplex.homologyMap
        (-compactFirstDeRhamComplex.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
          (inf_le_right : U ⊓ V ≤ V)) j).hom =
      -compactFirstDeRhamCohomology.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
        (inf_le_right : U ⊓ V ≤ V) j := by
    rw [HomologicalComplex.homologyMap_neg, ModuleCat.hom_neg,
      compactFirstDeRhamComplex.homologyMap_extendByZero, ModuleCat.hom_ofHom]
  have hext (A B : Opens M₁) (hAB : A ≤ B) (j : ℕ) :
      (HomologicalComplex.homologyMap
        (compactFirstDeRhamComplex.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂) hAB) j).hom =
      compactFirstDeRhamCohomology.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂) hAB j :=
    rfl
  simp only [hext, hneg] at h123 hinj
  exact ⟨h123.1, h123.2.1, h123.2.2, hinj⟩

omit [FiniteDimensional ℝ E₁] [T2Space M₁] [SigmaCompactSpace M₁] in
private theorem smoothForm_extWedge_neg_left {U : Opens M₁} {p q : ℕ}
    (α : SmoothForm I₁ U ℝ p) (β : SmoothForm I₂ M₂ ℝ q) :
    SmoothForm.extWedge (-α) β = -SmoothForm.extWedge α β := by
  rw [SmoothForm.extWedge_def, SmoothForm.extWedge_def]
  simp only [map_neg, LinearMap.neg_apply]

omit [FiniteDimensional ℝ E₁] [SigmaCompactSpace M₁] in
private theorem compactFirstForms_extendByZero_cast_extWedge {A B : Opens M₁} (hAB : A ≤ B)
    {p q : ℕ} (τ₀ : compactlySupportedForms I₁ A (p + 1)) (β : SmoothForm I₂ M₂ ℝ q)
    (ζ : compactFirstForms I₁ I₂ A M₂ ((p + q) + 1))
    (hζ : ζ.1 = LinearEquiv.cast (R := ℝ)
      (M := fun r ↦ SmoothForm (I₁.prod I₂) (A × M₂) ℝ r)
      (by omega : (p + 1) + q = (p + q) + 1) (SmoothForm.extWedge τ₀.1 β)) :
    (compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) hAB ((p + q) + 1) ζ).1 =
    LinearEquiv.cast (R := ℝ) (M := fun r ↦ SmoothForm (I₁.prod I₂) (B × M₂) ℝ r)
      (by omega : (p + 1) + q = (p + q) + 1)
      (SmoothForm.extWedge
        (compactlySupportedForms.extendByZero (I := I₁) hAB (p + 1) τ₀).1 β) := by
  have hcast : ∀ {a b : ℕ} (hab : a = b) (ξ : compactFirstForms I₁ I₂ A M₂ a),
      (compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) hAB b
        ⟨LinearEquiv.cast (R := ℝ) (M := fun r ↦ SmoothForm (I₁.prod I₂) (A × M₂) ℝ r) hab ξ.1,
          (cast_mem_compactFirstForms_iff I₁ I₂ hab).mpr ξ.2⟩).1 =
      LinearEquiv.cast (R := ℝ) (M := fun r ↦ SmoothForm (I₁.prod I₂) (B × M₂) ℝ r) hab
        (compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) hAB a ξ).1 := by
    intro a b hab ξ; subst hab; rfl
  let ζ₀ : compactFirstForms I₁ I₂ A M₂ ((p + 1) + q) :=
    ⟨SmoothForm.extWedge τ₀.1 β, SmoothForm.extWedge_mem_compactFirstForms τ₀.2 β⟩
  have hζeq : ζ = ⟨LinearEquiv.cast (R := ℝ)
      (M := fun r ↦ SmoothForm (I₁.prod I₂) (A × M₂) ℝ r)
      (by omega : (p + 1) + q = (p + q) + 1) ζ₀.1,
      (cast_mem_compactFirstForms_iff I₁ I₂ _).mpr ζ₀.2⟩ :=
    Subtype.ext hζ
  rw [hζeq, hcast (by omega : (p + 1) + q = (p + q) + 1) ζ₀]
  exact congrArg (LinearEquiv.cast (R := ℝ) (M := fun r ↦ SmoothForm (I₁.prod I₂) (B × M₂) ℝ r)
      (by omega : (p + 1) + q = (p + q) + 1))
    (congrArg Subtype.val (compactFirstForms_extendByZero_extWedge (I₁ := I₁) (I₂ := I₂)
      (M₂ := M₂) hAB τ₀ β))

omit [FiniteDimensional ℝ E₁] [SigmaCompactSpace M₁] in
private theorem compactFirstForms_extendByZero_cast_extWedge_eq_mextDeriv {A B : Opens M₁}
    (hAB : A ≤ B) {p q : ℕ} (η : compactlySupportedForms I₁ B p)
    (τ₀ : compactlySupportedForms I₁ A (p + 1)) (β : closedForms I₂ M₂ q)
    (hτ₀ : compactlySupportedForms.extendByZero (I := I₁) hAB (p + 1) τ₀ =
      compactlySupportedForms.mextDerivₗ I₁ B p η)
    (ζ : compactFirstForms I₁ I₂ A M₂ ((p + q) + 1))
    (hζ : ζ.1 = LinearEquiv.cast (R := ℝ)
      (M := fun r ↦ SmoothForm (I₁.prod I₂) (A × M₂) ℝ r)
      (by omega : (p + 1) + q = (p + q) + 1) (SmoothForm.extWedge τ₀.1 β.1)) :
    compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) hAB ((p + q) + 1) ζ =
      compactFirstForms.mextDerivₗ I₁ I₂ B M₂ (p + q)
        ⟨SmoothForm.extWedge η.1 β.1, SmoothForm.extWedge_mem_compactFirstForms η.2 β.1⟩ := by
  apply Subtype.ext
  calc (compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) hAB ((p + q) + 1) ζ).1
      = LinearEquiv.cast (R := ℝ) (M := fun r ↦ SmoothForm (I₁.prod I₂) (B × M₂) ℝ r)
          (by omega : (p + 1) + q = (p + q) + 1)
          (SmoothForm.extWedge
            (compactlySupportedForms.extendByZero (I := I₁) hAB (p + 1) τ₀).1 β.1) :=
        compactFirstForms_extendByZero_cast_extWedge hAB τ₀ β.1 ζ hζ
    _ = LinearEquiv.cast (R := ℝ) (M := fun r ↦ SmoothForm (I₁.prod I₂) (B × M₂) ℝ r)
          (by omega : (p + 1) + q = (p + q) + 1)
          (SmoothForm.extWedge (mextDerivₗ I₁ p η.1) β.1) := by
        rw [hτ₀, compactlySupportedForms.coe_mextDerivₗ]
    _ = mextDerivₗ (I₁.prod I₂) (p + q) (SmoothForm.extWedge η.1 β.1) :=
        (smoothForm_mextDerivₗ_extWedge_of_closed η.1 β).symm
    _ = (compactFirstForms.mextDerivₗ I₁ I₂ B M₂ (p + q)
          ⟨SmoothForm.extWedge η.1 β.1, SmoothForm.extWedge_mem_compactFirstForms η.2 β.1⟩).1 :=
        (compactFirstForms.coe_mextDerivₗ I₁ I₂ (M₁ := B) (M₂ := M₂) (p + q)
          ⟨SmoothForm.extWedge η.1 β.1, SmoothForm.extWedge_mem_compactFirstForms η.2 β.1⟩).symm

omit [FiniteDimensional ℝ E₁] [SigmaCompactSpace M₁] in
private theorem compactFirstForms_neg_extendByZero_cast_extWedge_eq_mextDeriv {A B : Opens M₁}
    (hAB : A ≤ B) {p q : ℕ} (η : compactlySupportedForms I₁ B p)
    (τ₀ : compactlySupportedForms I₁ A (p + 1)) (β : closedForms I₂ M₂ q)
    (hτ₀ : -compactlySupportedForms.extendByZero (I := I₁) hAB (p + 1) τ₀ =
      compactlySupportedForms.mextDerivₗ I₁ B p η)
    (ζ : compactFirstForms I₁ I₂ A M₂ ((p + q) + 1))
    (hζ : ζ.1 = LinearEquiv.cast (R := ℝ)
      (M := fun r ↦ SmoothForm (I₁.prod I₂) (A × M₂) ℝ r)
      (by omega : (p + 1) + q = (p + q) + 1) (SmoothForm.extWedge τ₀.1 β.1)) :
    -compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) hAB ((p + q) + 1) ζ =
      compactFirstForms.mextDerivₗ I₁ I₂ B M₂ (p + q)
        ⟨SmoothForm.extWedge η.1 β.1, SmoothForm.extWedge_mem_compactFirstForms η.2 β.1⟩ := by
  apply Subtype.ext
  have h1 := congrArg Neg.neg
    (compactFirstForms_extendByZero_cast_extWedge hAB τ₀ β.1 ζ hζ)
  calc (-compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) hAB ((p + q) + 1) ζ).1
      = -(compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) hAB ((p + q) + 1) ζ).1 := rfl
    _ = -LinearEquiv.cast (R := ℝ) (M := fun r ↦ SmoothForm (I₁.prod I₂) (B × M₂) ℝ r)
          (by omega : (p + 1) + q = (p + q) + 1)
          (SmoothForm.extWedge
            (compactlySupportedForms.extendByZero (I := I₁) hAB (p + 1) τ₀).1 β.1) := h1
    _ = LinearEquiv.cast (R := ℝ) (M := fun r ↦ SmoothForm (I₁.prod I₂) (B × M₂) ℝ r)
          (by omega : (p + 1) + q = (p + q) + 1)
          (SmoothForm.extWedge
            (-compactlySupportedForms.extendByZero (I := I₁) hAB (p + 1) τ₀).1 β.1) := by
        rw [← map_neg, Submodule.coe_neg, smoothForm_extWedge_neg_left]
    _ = LinearEquiv.cast (R := ℝ) (M := fun r ↦ SmoothForm (I₁.prod I₂) (B × M₂) ℝ r)
          (by omega : (p + 1) + q = (p + q) + 1)
          (SmoothForm.extWedge (mextDerivₗ I₁ p η.1) β.1) := by
        rw [hτ₀, compactlySupportedForms.coe_mextDerivₗ]
    _ = mextDerivₗ (I₁.prod I₂) (p + q) (SmoothForm.extWedge η.1 β.1) :=
        (smoothForm_mextDerivₗ_extWedge_of_closed η.1 β).symm
    _ = (compactFirstForms.mextDerivₗ I₁ I₂ B M₂ (p + q)
          ⟨SmoothForm.extWedge η.1 β.1, SmoothForm.extWedge_mem_compactFirstForms η.2 β.1⟩).1 :=
        (compactFirstForms.coe_mextDerivₗ I₁ I₂ (M₁ := B) (M₂ := M₂) (p + q)
          ⟨SmoothForm.extWedge η.1 β.1, SmoothForm.extWedge_mem_compactFirstForms η.2 β.1⟩).symm

private theorem compactlySupportedMayerVietoris_split_closed (U V : Opens M₁) (p : ℕ)
    (φ : compactlySupportedClosedForms I₁ (U ⊔ V : Opens M₁) p) :
    ∃ (η₁ : compactlySupportedForms I₁ U p) (η₂ : compactlySupportedForms I₁ V p)
      (τ : compactlySupportedClosedForms I₁ (U ⊓ V : Opens M₁) (p + 1)),
      compactlySupportedForms.extendByZero (I := I₁) (le_sup_left : U ≤ U ⊔ V) p η₁ +
          compactlySupportedForms.extendByZero (I := I₁) (le_sup_right : V ≤ U ⊔ V) p η₂ =
        ⟨φ.1, compactlySupportedClosedForms_le_compactlySupportedForms I₁ p φ.2⟩ ∧
      compactlySupportedForms.extendByZero (I := I₁) (inf_le_left : U ⊓ V ≤ U) (p + 1)
          ⟨τ.1, compactlySupportedClosedForms_le_compactlySupportedForms I₁ (p + 1) τ.2⟩ =
        compactlySupportedForms.mextDerivₗ I₁ U p η₁ ∧
      -compactlySupportedForms.extendByZero (I := I₁) (inf_le_right : U ⊓ V ≤ V) (p + 1)
          ⟨τ.1, compactlySupportedClosedForms_le_compactlySupportedForms I₁ (p + 1) τ.2⟩ =
        compactlySupportedForms.mextDerivₗ I₁ V p η₂ ∧
      compactlySupportedMayerVietorisδ I₁ U V p
          (compactlySupportedDeRhamCohomology.mk I₁ p φ) =
        compactlySupportedDeRhamCohomology.mk I₁ (p + 1) τ := by
  obtain ⟨⟨η₁, η₂⟩, hη⟩ := compactlySupportedForms.surjective_coprod_extendByZero (I := I₁) U V
    ⟨φ.1, compactlySupportedClosedForms_le_compactlySupportedForms I₁ p φ.2⟩
  rw [LinearMap.coprod_apply] at hη
  have hsum_d :
      compactlySupportedForms.extendByZero (I := I₁) (le_sup_left : U ≤ U ⊔ V) (p + 1)
          (compactlySupportedForms.mextDerivₗ I₁ U p η₁) +
        compactlySupportedForms.extendByZero (I := I₁) (le_sup_right : V ≤ U ⊔ V) (p + 1)
          (compactlySupportedForms.mextDerivₗ I₁ V p η₂) = 0 := by
    rw [← compactlySupportedForms.mextDerivₗ_extendByZero,
      ← compactlySupportedForms.mextDerivₗ_extendByZero, ← map_add, hη]
    apply Subtype.ext
    rw [compactlySupportedForms.coe_mextDerivₗ, Submodule.coe_zero]
    exact (mem_closedForms_iff_mextDerivₗ_eq_zero I₁ φ.1).mp
      ((mem_compactlySupportedClosedForms I₁).mp φ.2).2
  obtain ⟨τ₀, hτ₀U, hτ₀V⟩ :=
    compactlySupportedForms.extendByZero_add_extendByZero_eq_zero_iff.mp hsum_d
  have hτ₀_cl : τ₀.1 ∈ compactlySupportedClosedForms I₁ (U ⊓ V : Opens M₁) (p + 1) := by
    refine (mem_compactlySupportedClosedForms I₁).mpr ⟨τ₀.2, ?_⟩
    have hclU : compactlySupportedForms.mextDerivₗ I₁ U (p + 1)
        (compactlySupportedForms.extendByZero (inf_le_left : U ⊓ V ≤ U) (p + 1) τ₀) = 0 := by
      rw [hτ₀U]
      have hdd := LinearMap.congr_fun
        (compactlySupportedForms.mextDerivₗ_comp_mextDerivₗ I₁ (M := U) p) η₁
      simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using hdd
    rw [compactlySupportedForms.mextDerivₗ_extendByZero] at hclU
    have h0 := compactlySupportedForms.extendByZero_injective (inf_le_left : U ⊓ V ≤ U) (p + 2)
      (hclU.trans (map_zero _).symm)
    have h0' := congrArg Subtype.val h0
    rw [compactlySupportedForms.coe_mextDerivₗ, Submodule.coe_zero] at h0'
    exact (mem_closedForms_iff_mextDerivₗ_eq_zero I₁ τ₀.1).mpr h0'
  have hτ₀V' : -compactlySupportedForms.extendByZero (I := I₁) (inf_le_right : U ⊓ V ≤ V) (p + 1)
      τ₀ = compactlySupportedForms.mextDerivₗ I₁ V p η₂ := by
    rw [hτ₀V, neg_neg]
  let τ : compactlySupportedClosedForms I₁ (U ⊓ V : Opens M₁) (p + 1) := ⟨τ₀.1, hτ₀_cl⟩
  exact ⟨η₁, η₂, τ, hη, hτ₀U, hτ₀V',
    compactlySupportedMayerVietorisδ_mk U V φ η₁ η₂ hη τ hτ₀U hτ₀V'⟩

/-- Compatibility of `compactFirstMayerVietorisδ` with `extWedge` and
`compactlySupportedMayerVietorisδ`. -/
theorem compactFirstMayerVietorisδ_extWedge (U V : Opens M₁) (p q : ℕ)
    (c : compactlySupportedDeRhamCohomology I₁ (U ⊔ V : Opens M₁) p)
    (d : deRhamCohomology I₂ M₂ q) :
    compactFirstMayerVietorisδ I₁ I₂ U V M₂ (p + q)
        (compactFirstDeRhamCohomology.extWedge (I₁ := I₁) (I₂ := I₂) p q c d) =
      compactFirstDeRhamCohomology.castDegree I₁ I₂ (by omega : (p + 1) + q = (p + q) + 1)
        (compactFirstDeRhamCohomology.extWedge (I₁ := I₁) (I₂ := I₂) (p + 1) q
          (compactlySupportedMayerVietorisδ I₁ U V p c) d) := by
  obtain ⟨φ, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective I₁ p c
  obtain ⟨β, rfl⟩ := deRhamCohomology.mk_surjective I₂ q d
  obtain ⟨η₁, η₂, τ, hη, hτU, hτV, hδc⟩ :=
    compactlySupportedMayerVietoris_split_closed (I₁ := I₁) U V p φ
  rw [hδc, compactFirstDeRhamCohomology.extWedge_mk, compactFirstDeRhamCohomology.extWedge_mk,
    compactFirstDeRhamCohomology.castDegree_mk]
  let ξ₁ : compactFirstForms I₁ I₂ U M₂ (p + q) :=
    ⟨SmoothForm.extWedge η₁.1 β.1, SmoothForm.extWedge_mem_compactFirstForms η₁.2 β.1⟩
  let ξ₂ : compactFirstForms I₁ I₂ V M₂ (p + q) :=
    ⟨SmoothForm.extWedge η₂.1 β.1, SmoothForm.extWedge_mem_compactFirstForms η₂.2 β.1⟩
  have hsplit : compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) (le_sup_left : U ≤ U ⊔ V)
        (p + q) ξ₁ +
      compactFirstForms.extendByZero (I₁ := I₁) (I₂ := I₂) (le_sup_right : V ≤ U ⊔ V)
        (p + q) ξ₂ =
      ⟨SmoothForm.extWedge φ.1 β.1, SmoothForm.extWedge_mem_compactFirstForms
        ((mem_compactlySupportedClosedForms I₁).mp φ.2).1 β.1⟩ := by
    rw [compactFirstForms_extendByZero_extWedge, compactFirstForms_extendByZero_extWedge]
    apply Subtype.ext
    change SmoothForm.extWedge
        (compactlySupportedForms.extendByZero (I := I₁) le_sup_left p η₁).1 β.1 +
      SmoothForm.extWedge
        (compactlySupportedForms.extendByZero (I := I₁) le_sup_right p η₂).1 β.1 =
      SmoothForm.extWedge φ.1 β.1
    rw [← congrArg Subtype.val hη]
    simp only [Submodule.coe_add, SmoothForm.extWedge_def, map_add, LinearMap.add_apply]
  refine compactFirstMayerVietorisδ_mk U V _ ξ₁ ξ₂ hsplit _ ?_ ?_
  · exact compactFirstForms_extendByZero_cast_extWedge_eq_mextDeriv (inf_le_left : U ⊓ V ≤ U)
      η₁ ⟨τ.1, compactlySupportedClosedForms_le_compactlySupportedForms I₁ (p + 1) τ.2⟩ β hτU _ rfl
  · exact compactFirstForms_neg_extendByZero_cast_extWedge_eq_mextDeriv (inf_le_right : U ⊓ V ≤ V)
      η₂ ⟨τ.1, compactlySupportedClosedForms_le_compactlySupportedForms I₁ (p + 1) τ.2⟩ β hτV _ rfl

end MayerVietorisProps

end CompactFirstMayerVietorisSmooth

end

end

end TauCeti
