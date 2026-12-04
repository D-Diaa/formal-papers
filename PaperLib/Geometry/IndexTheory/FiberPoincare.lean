/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.RealFiberPoincare
public import TauCeti.Geometry.Manifold.DeRham.Euclidean
import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Assoc

/-!
# Fiber Poincaré Lemma on Euclidean Spaces and Open Boxes

Building on the one-dimensional Fiber Poincaré Lemma (`RealFiberPoincare.lean`), this module
proves by induction on `N` the **Fiber Poincaré Lemma** on `ℝ^N × M` and on `B × M` for any open
box `B : OpenBox N` and any smooth manifold `M`:

* `H^k_{c,1}(ℝ^N × M) = 0` and `H^k_{c,1}(B × M) = 0` for all `k < N`.
* For every degree `q` and every nonzero top compactly supported class `c ∈ H^N_c(ℝ^N)`
  (respectively `c ∈ H^N_c(B)`), exterior wedging with `c` induces a linear bijection
  `H^q_dR(M) ≃ₗ H^{N+q}_{c,1}(ℝ^N × M)` (respectively `H^q_dR(M) ≃ₗ H^{N+q}_{c,1}(B × M)`).

## Main declarations

* `TauCeti.euclideanSplitCLE`, `TauCeti.euclideanSplitEquiv`: smooth coordinate splitting
  `ℝ × ℝ^N ≃ₘ ℝ^{N+1}`.
* `TauCeti.subsingleton_compactFirstDeRhamCohomology_euclidean_of_lt`,
  `TauCeti.bijective_extWedge_euclidean`: Fiber Poincaré Lemma on `ℝ^N × M`.
* `TauCeti.subsingleton_compactFirstDeRhamCohomology_openBox_of_lt`,
  `TauCeti.bijective_extWedge_openBox`: Fiber Poincaré Lemma on `B × M`.
-/

open scoped Manifold ContDiff
open Topology Set TopologicalSpace

namespace TauCeti

public section

noncomputable section

section EuclideanAndBoxFiberPoincare

/-- In a one-dimensional real vector space, any element is a scalar multiple of any nonzero
element. -/
private theorem exists_smul_eq_of_finrank_eq_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hdim : Module.finrank ℝ V = 1) {v₀ : V} (hv₀ : v₀ ≠ 0) (v : V) :
    ∃ r : ℝ, r • v₀ = v := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have hspan : Submodule.span ℝ ({v₀} : Set V) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv₀, hdim])
  have hv : v ∈ Submodule.span ℝ ({v₀} : Set V) := hspan ▸ Submodule.mem_top
  exact Submodule.mem_span_singleton.mp hv

/-- Continuous linear equivalence splitting `ℝ × ℝ^N ≃L[ℝ] ℝ^{N+1}` by prepending the `0`-th
coordinate. -/
def euclideanSplitCLE (N : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin N)) ≃L[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
  let e : (ℝ × EuclideanSpace ℝ (Fin N)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
    { toFun := fun p ↦
        (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm
          (Fin.cons p.1 (EuclideanSpace.equiv (Fin N) ℝ p.2))
      invFun := fun x ↦ (x 0, (EuclideanSpace.equiv (Fin N) ℝ).symm (fun i ↦ x i.succ))
      left_inv := fun ⟨t, x⟩ ↦ by
        refine Prod.ext (by simp) ?_
        ext i; simp
      right_inv := fun x ↦ by
        ext j
        cases j using Fin.cases <;> simp
      map_add' := fun ⟨t₁, x₁⟩ ⟨t₂, x₂⟩ ↦ by
        ext j
        cases j using Fin.cases <;> simp
      map_smul' := fun r ⟨t, x⟩ ↦ by
        ext j
        cases j using Fin.cases <;> simp }
  e.toContinuousLinearEquiv

/-- Smooth diffeomorphism `ℝ × ℝ^N ≃ₘ ℝ^{N+1}` induced by `euclideanSplitCLE`. -/
def euclideanSplitEquiv (N : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin N)) ≃ₘ⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin (N + 1)))⟯ EuclideanSpace ℝ (Fin (N + 1)) where
  toFun := euclideanSplitCLE N
  invFun := (euclideanSplitCLE N).symm
  left_inv := (euclideanSplitCLE N).left_inv
  right_inv := (euclideanSplitCLE N).right_inv
  contMDiff_toFun :=
    (euclideanSplitCLE N).toContinuousLinearMap.contMDiff.comp
      (contMDiff_fst.prodMk_space contMDiff_snd)
  contMDiff_invFun :=
    (((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin N))).comp
      (euclideanSplitCLE N).symm.toContinuousLinearMap).contMDiff).prodMk
    (((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin N))).comp
      (euclideanSplitCLE N).symm.toContinuousLinearMap).contMDiff)

/-- Pullback commutes with degree casts on smooth forms. -/
private theorem smoothForm_mpullback_cast
    {E₁ H₁ E₂ H₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [IsManifold I₁ 1 M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [IsManifold I₂ 1 M₂]
    {f : M₁ → M₂} (hf : ContMDiff I₁ I₂ ∞ f) {a b : ℕ} (hab : a = b)
    (η : SmoothForm I₂ M₂ ℝ a) :
    SmoothForm.mpullback f hf
      (LinearEquiv.cast (R := ℝ) (M := fun r ↦ SmoothForm I₂ M₂ ℝ r) hab η) =
    LinearEquiv.cast (R := ℝ) (M := fun r ↦ SmoothForm I₁ M₁ ℝ r) hab
      (SmoothForm.mpullback f hf η) := by
  subst hab; rfl

/-- Constant-`1` compactly supported closed `0`-form on `ℝ⁰`. -/
private def euclideanZeroOneForm :
    compactlySupportedClosedForms 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
      (EuclideanSpace ℝ (Fin 0)) 0 :=
  let E₀ := EuclideanSpace ℝ (Fin 0)
  let one₀ : closedForms 𝓘(ℝ, E₀) E₀ 0 :=
    (closedFormsZeroEquiv 𝓘(ℝ, E₀) E₀).symm (LocallyConstant.const E₀ (1 : ℝ))
  ⟨one₀.1, (mem_compactlySupportedClosedForms 𝓘(ℝ, E₀)).mpr
    ⟨(mem_compactlySupportedForms _).mpr
      (isCompact_univ.of_isClosed_subset (_root_.isClosed_tsupport _) (Set.subset_univ _)),
      one₀.2⟩⟩

/-- Kernel inclusion justifying `euclideanZeroSliceInv`. -/
private theorem euclideanZeroSlice_ker_le
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (q : ℕ) :
    LinearMap.ker (compactFirstDeRhamCohomology.mk 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) I
        (M₁ := EuclideanSpace ℝ (Fin 0)) (M₂ := M) (0 + q)) ≤
      LinearMap.ker ((deRhamCohomology.mk I (0 + q)).comp
        (LinearMap.codRestrict (closedForms I M (0 + q))
          ((SmoothForm.mpullback (I := I) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)).prod I)
            (fun y : M ↦ ((0 : EuclideanSpace ℝ (Fin 0)), y))
            (contMDiff_const.prodMk contMDiff_id)).comp
            (compactFirstClosedForms 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) I
              (EuclideanSpace ℝ (Fin 0)) M (0 + q)).subtype)
          fun φ ↦ mpullback_mem_closedForms (contMDiff_const.prodMk contMDiff_id)
            ((mem_compactFirstClosedForms 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) I).mp φ.2).2)) := by
  intro φ hφ
  rw [LinearMap.mem_ker, compactFirstDeRhamCohomology.mk_eq_zero_iff] at hφ
  rw [LinearMap.mem_ker, LinearMap.comp_apply, deRhamCohomology.mk_eq_zero_iff]
  cases q with
  | zero =>
    rw [exactCompactFirstForms_zero, Submodule.mem_bot] at hφ
    rw [exactForms_zero, Submodule.mem_bot]
    change SmoothForm.mpullback (fun y : M ↦ ((0 : EuclideanSpace ℝ (Fin 0)), y))
      (contMDiff_const.prodMk contMDiff_id) φ.1 = 0
    rw [hφ, map_zero]
  | succ q' =>
    change φ.1 ∈ exactCompactFirstForms 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) I
      (EuclideanSpace ℝ (Fin 0)) M ((0 + q') + 1) at hφ
    rw [exactCompactFirstForms_succ, Submodule.mem_map] at hφ
    obtain ⟨η, _, hη⟩ := hφ
    change SmoothForm.mpullback (fun y : M ↦ ((0 : EuclideanSpace ℝ (Fin 0)), y))
      (contMDiff_const.prodMk contMDiff_id) φ.1 ∈ exactForms I M ((0 + q') + 1)
    rw [exactForms_succ, LinearMap.mem_range]
    refine ⟨SmoothForm.mpullback (fun y : M ↦ ((0 : EuclideanSpace ℝ (Fin 0)), y))
      (contMDiff_const.prodMk contMDiff_id) η, ?_⟩
    rw [SmoothForm.mextDerivₗ_mpullback, hη]

/-- Inverse map `H^{0+q}_{c,1}(ℝ⁰ × M) →ₗ H^q_dR(M)` induced by `y ↦ (0, y)`. -/
private def euclideanZeroSliceInv
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (q : ℕ) :
    compactFirstDeRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) I
        (EuclideanSpace ℝ (Fin 0)) M (0 + q) →ₗ[ℝ]
      deRhamCohomology I M q :=
  (LinearEquiv.cast (R := ℝ) (M := fun r ↦ deRhamCohomology I M r) (Nat.zero_add q)).toLinearMap
    ∘ₗ LinearMap.liftOfSurjective
      (f := compactFirstDeRhamCohomology.mk 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) I
        (M₁ := EuclideanSpace ℝ (Fin 0)) (M₂ := M) (0 + q))
      (compactFirstDeRhamCohomology.mk_surjective 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) I (0 + q))
      ⟨_, euclideanZeroSlice_ker_le (I := I) (M := M) q⟩

private theorem euclideanZeroSliceInv_mk
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (q : ℕ)
    (φ : compactFirstClosedForms 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) I
      (EuclideanSpace ℝ (Fin 0)) M (0 + q)) :
    euclideanZeroSliceInv (I := I) (M := M) q
        (compactFirstDeRhamCohomology.mk 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) I (0 + q) φ) =
      LinearEquiv.cast (R := ℝ) (M := fun r ↦ deRhamCohomology I M r) (Nat.zero_add q)
        (deRhamCohomology.mk I (0 + q)
          ⟨SmoothForm.mpullback (fun y : M ↦ ((0 : EuclideanSpace ℝ (Fin 0)), y))
            (contMDiff_const.prodMk contMDiff_id) φ.1,
            mpullback_mem_closedForms (contMDiff_const.prodMk contMDiff_id)
              ((mem_compactFirstClosedForms 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) I).mp φ.2).2⟩) := by
  dsimp only [euclideanZeroSliceInv]
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe]
  congr 1
  exact LinearMap.equivOfSurjective_apply _ (euclideanZeroSlice_ker_le (I := I) (M := M) q)

/-- Base case `N = 0` of the Fiber Poincaré Lemma: wedging with any nonzero `c ∈ H⁰_c(ℝ⁰)`
induces a bijection `H^q_dR(M) ≃ₗ H^{0+q}_{c,1}(ℝ⁰ × M)`. -/
private theorem bijective_extWedge_euclidean_zero
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (q : ℕ) (c : compactlySupportedDeRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
      (EuclideanSpace ℝ (Fin 0)) 0) (hc : c ≠ 0) :
    Function.Bijective
      (compactFirstDeRhamCohomology.extWedge (I₁ := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) (I₂ := I)
        (M₁ := EuclideanSpace ℝ (Fin 0)) (M₂ := M) 0 q c) := by
  let E₀ := EuclideanSpace ℝ (Fin 0)
  have hdim : Module.finrank ℝ (compactlySupportedDeRhamCohomology 𝓘(ℝ, E₀) E₀ 0) = 1 :=
    finrank_compactlySupportedDeRhamCohomology_normedSpace E₀ (by simp [E₀])
  let one₀_c := euclideanZeroOneForm
  let one₀_sf : SmoothForm 𝓘(ℝ, E₀) E₀ ℝ 0 := one₀_c.1
  let c₀ : compactlySupportedDeRhamCohomology 𝓘(ℝ, E₀) E₀ 0 :=
    compactlySupportedDeRhamCohomology.mk 𝓘(ℝ, E₀) 0 one₀_c
  have hc₀ : c₀ ≠ 0 := by
    intro h0
    rw [compactlySupportedDeRhamCohomology.mk_eq_zero_iff, exactCompactlySupportedForms_zero,
      Submodule.mem_bot] at h0
    have h1 : one₀_sf.1 0 0 = 1 := by
      simp [one₀_sf, one₀_c, euclideanZeroOneForm, coe_closedFormsZeroEquiv_symm_apply]
    have h2 : one₀_sf.1 0 0 = 0 := by
      have := congrArg (fun η : SmoothForm 𝓘(ℝ, E₀) E₀ ℝ 0 ↦ η.1 0 0) h0
      simpa [one₀_sf] using this
    linarith
  obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one hdim hc₀ c
  have hr0 : r ≠ 0 := by
    rintro rfl; exact hc (by simpa using hr.symm)
  suffices hbij0 : Function.Bijective
      (compactFirstDeRhamCohomology.extWedge (I₁ := 𝓘(ℝ, E₀)) (I₂ := I)
        (M₁ := E₀) (M₂ := M) 0 q c₀) by
    rw [← hr, map_smul]
    refine ⟨fun x y hxy ↦ hbij0.1 (smul_right_injective _ hr0 hxy), fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := hbij0.2 (r⁻¹ • y)
    exact ⟨x, by rw [LinearMap.smul_apply, hx, smul_inv_smul₀ hr0]⟩
  let ι₀ : M → E₀ × M := fun y ↦ (0, y)
  have hι₀ : ContMDiff I (𝓘(ℝ, E₀).prod I) ∞ ι₀ := contMDiff_const.prodMk contMDiff_id
  have h1_ext (β : SmoothForm I M ℝ q) :
      SmoothForm.extWedge one₀_sf β =
        LinearEquiv.cast (R := ℝ)
          (M := fun r ↦ SmoothForm (𝓘(ℝ, E₀).prod I) (E₀ × M) ℝ r) (Nat.zero_add q).symm
          (SmoothForm.mpullback (I := 𝓘(ℝ, E₀).prod I) (I' := I) Prod.snd contMDiff_snd β) := by
    apply Subtype.ext; funext p; ext v
    have hof : (SmoothForm.mpullback (I := 𝓘(ℝ, E₀).prod I) (I' := 𝓘(ℝ, E₀))
        (Prod.fst : E₀ × M → E₀) contMDiff_fst one₀_sf).1 =
        RoughForm.ofFunction (𝓘(ℝ, E₀).prod I) (fun _ : E₀ × M ↦ (1 : ℝ)) := by
      funext x; ext w
      simp [SmoothForm.coe_mpullback, one₀_sf, one₀_c, euclideanZeroOneForm,
        coe_closedFormsZeroEquiv_symm_apply, RoughForm.ofFunction_apply]
    rw [SmoothForm.extWedge_def, SmoothForm.coe_wedge, hof, RoughForm.ofFunction_wedge_apply,
      one_mul]
    have hgen : ∀ (a b : ℕ) (hab : a = b) (η : SmoothForm (𝓘(ℝ, E₀).prod I) (E₀ × M) ℝ a)
        (w : Fin b → TangentSpace (𝓘(ℝ, E₀).prod I) p),
        (LinearEquiv.cast (R := ℝ)
          (M := fun r ↦ SmoothForm (𝓘(ℝ, E₀).prod I) (E₀ × M) ℝ r) hab η).1 p w =
        η.1 p (w ∘ Fin.cast hab) := by
      rintro a _ rfl η w; rfl
    rw [hgen _ _ (Nat.zero_add q).symm]
    rfl
  have hmk_cast : ∀ (a b : ℕ) (hab : a = b) (η : closedForms I M a),
      LinearEquiv.cast (R := ℝ) (M := fun r ↦ deRhamCohomology I M r) hab
        (deRhamCohomology.mk I a η) =
      deRhamCohomology.mk I b
        ⟨LinearEquiv.cast (R := ℝ) (M := fun r ↦ SmoothForm I M ℝ r) hab η.1,
          by subst hab; exact η.2⟩ := by
    rintro a _ rfl η; rfl
  refine Function.bijective_iff_has_inverse.mpr ⟨euclideanZeroSliceInv (I := I) (M := M) q, ?_, ?_⟩
  · intro d
    obtain ⟨β, rfl⟩ := deRhamCohomology.mk_surjective I q d
    rw [compactFirstDeRhamCohomology.extWedge_mk, euclideanZeroSliceInv_mk]
    have hpull : SmoothForm.mpullback ι₀ hι₀ (SmoothForm.extWedge one₀_sf β.1) =
        LinearEquiv.cast (R := ℝ) (M := fun r ↦ SmoothForm I M ℝ r) (Nat.zero_add q).symm β.1 := by
      rw [h1_ext β.1, smoothForm_mpullback_cast]
      congr 1
      rw [SmoothForm.mpullback_mpullback]
      have hid : (Prod.snd : E₀ × M → M) ∘ ι₀ = id := rfl
      simp [hid]
    rw [hmk_cast]
    refine congrArg (deRhamCohomology.mk I q) (Subtype.ext ?_)
    change LinearEquiv.cast (R := ℝ) (M := fun r ↦ SmoothForm I M ℝ r) (Nat.zero_add q)
      (SmoothForm.mpullback ι₀ hι₀ (SmoothForm.extWedge one₀_sf β.1)) = β.1
    rw [hpull]
    exact LinearEquiv.apply_symm_apply _ β.1
  · intro c'
    obtain ⟨φ, rfl⟩ := compactFirstDeRhamCohomology.mk_surjective 𝓘(ℝ, E₀) I (0 + q) c'
    rw [euclideanZeroSliceInv_mk, hmk_cast, compactFirstDeRhamCohomology.extWedge_mk]
    refine congrArg (compactFirstDeRhamCohomology.mk 𝓘(ℝ, E₀) I (0 + q)) (Subtype.ext ?_)
    change SmoothForm.extWedge one₀_sf
      (LinearEquiv.cast (R := ℝ) (M := fun r ↦ SmoothForm I M ℝ r) (Nat.zero_add q)
        (SmoothForm.mpullback ι₀ hι₀ φ.1)) = φ.1
    have hcc : ∀ (a b : ℕ) (h : a = b) (η : SmoothForm (𝓘(ℝ, E₀).prod I) (E₀ × M) ℝ a),
        LinearEquiv.cast (R := ℝ) (M := fun r ↦ SmoothForm (𝓘(ℝ, E₀).prod I) (E₀ × M) ℝ r) h.symm
          (LinearEquiv.cast (R := ℝ) (M := fun r ↦ SmoothForm (𝓘(ℝ, E₀).prod I) (E₀ × M) ℝ r)
            h η) = η := by
      rintro a _ rfl η; rfl
    rw [h1_ext, smoothForm_mpullback_cast, hcc, SmoothForm.mpullback_mpullback]
    have hid : ι₀ ∘ (Prod.snd : E₀ × M → M) = id := by
      funext ⟨x, y⟩; exact Prod.ext (Subsingleton.elim 0 x) rfl
    simp [hid]

section SplitProduct

variable {E₁ H₁ M₁ E₁' H₁' M₁' : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  [NormedAddCommGroup E₁'] [NormedSpace ℝ E₁'] [TopologicalSpace H₁']
  {I₁' : ModelWithCorners ℝ E₁' H₁'} [TopologicalSpace M₁'] [ChartedSpace H₁' M₁']
  [IsManifold I₁' ∞ M₁']

/-- Raw smooth `(p+1)`-form `Φ.symm^* (α₁ × α₂)` on `M₁'` for a diffeomorphism
`Φ : ℝ × M₁ ≃ₘ M₁'`. -/
private def splitProductTopFormRaw {p : ℕ}
    (Φ : (ℝ × M₁) ≃ₘ⟮𝓘(ℝ, ℝ).prod I₁, I₁'⟯ M₁')
    (α₁ : SmoothForm 𝓘(ℝ, ℝ) ℝ ℝ 1) (α₂ : SmoothForm I₁ M₁ ℝ p) :
    SmoothForm I₁' M₁' ℝ (p + 1) :=
  LinearEquiv.cast (R := ℝ) (M := fun r ↦ SmoothForm I₁' M₁' ℝ r) (Nat.add_comm 1 p)
    (SmoothForm.mpullback Φ.symm Φ.symm.contMDiff (SmoothForm.extWedge α₁ α₂))

/-- `splitProductTopFormRaw` is compactly supported and closed whenever `α₁` and `α₂` are. -/
private theorem splitProductTopFormRaw_mem {p : ℕ}
    (Φ : (ℝ × M₁) ≃ₘ⟮𝓘(ℝ, ℝ).prod I₁, I₁'⟯ M₁')
    (α₁ : compactlySupportedClosedForms 𝓘(ℝ, ℝ) ℝ 1)
    (α₂ : compactlySupportedClosedForms I₁ M₁ p) :
    splitProductTopFormRaw Φ α₁.1 α₂.1 ∈ compactlySupportedClosedForms I₁' M₁' (p + 1) := by
  have hα₁ := (mem_compactlySupportedClosedForms 𝓘(ℝ, ℝ)).mp α₁.2
  have hα₂ := (mem_compactlySupportedClosedForms I₁).mp α₂.2
  let ω_prod : SmoothForm (𝓘(ℝ, ℝ).prod I₁) (ℝ × M₁) ℝ (1 + p) :=
    SmoothForm.extWedge α₁.1 α₂.1
  have hω_supp : IsCompact (_root_.tsupport (α := (ℝ × E₁) [⋀^Fin (1 + p)]→L[ℝ] ℝ) ω_prod.1) := by
    refine (((mem_compactlySupportedForms _).mp hα₁.1).prod
      ((mem_compactlySupportedForms _).mp hα₂.1)).of_isClosed_subset
      (_root_.isClosed_tsupport _) ?_
    intro ⟨t, x⟩ hpt
    have hL : (t, x) ∈ _root_.tsupport (α := (ℝ × E₁) [⋀^Fin 1]→L[ℝ] ℝ)
        (SmoothForm.mpullback (I := 𝓘(ℝ, ℝ).prod I₁) (I' := 𝓘(ℝ, ℝ))
          (Prod.fst : ℝ × M₁ → ℝ) contMDiff_fst α₁.1).1 := by
      dsimp only [ω_prod] at hpt
      rw [SmoothForm.extWedge_def, SmoothForm.coe_wedge, RoughForm.wedge_def] at hpt
      exact RoughForm.tsupport_wedgeWith_subset_left _ _ _ hpt
    have hR : (t, x) ∈ _root_.tsupport (α := (ℝ × E₁) [⋀^Fin p]→L[ℝ] ℝ)
        (SmoothForm.mpullback (I := 𝓘(ℝ, ℝ).prod I₁) (I' := I₁)
          (Prod.snd : ℝ × M₁ → M₁) contMDiff_snd α₂.1).1 := by
      dsimp only [ω_prod] at hpt
      rw [SmoothForm.extWedge_def, SmoothForm.coe_wedge, RoughForm.wedge_def] at hpt
      exact RoughForm.tsupport_wedgeWith_subset_right _ _ _ hpt
    rw [SmoothForm.coe_mpullback] at hL hR
    exact ⟨RoughForm.tsupport_mpullback_subset_preimage continuous_fst α₁.1.1 hL,
      RoughForm.tsupport_mpullback_subset_preimage continuous_snd α₂.1.1 hR⟩
  have hω_closed : ω_prod ∈ closedForms (𝓘(ℝ, ℝ).prod I₁) (ℝ × M₁) (1 + p) :=
    SmoothForm.extWedge_mem_closedForms hα₁.2 hα₂.2
  have hgen : ∀ (a b : ℕ) (hab : a = b) (η : SmoothForm I₁' M₁' ℝ a),
      η ∈ compactlySupportedClosedForms I₁' M₁' a →
      LinearEquiv.cast (R := ℝ) (M := fun r ↦ SmoothForm I₁' M₁' ℝ r) hab η ∈
        compactlySupportedClosedForms I₁' M₁' b := by
    rintro a _ rfl η h; exact h
  have hpull_supp : SmoothForm.mpullback Φ.symm Φ.symm.contMDiff ω_prod ∈
      compactlySupportedForms I₁' M₁' (1 + p) := by
    rw [mem_compactlySupportedForms, SmoothForm.coe_mpullback]
    exact (Φ.symm.toHomeomorph.isProperMap.isCompact_preimage hω_supp).of_isClosed_subset
      (_root_.isClosed_tsupport _)
      (RoughForm.tsupport_mpullback_subset_preimage Φ.symm.continuous ω_prod.1)
  exact hgen _ _ (Nat.add_comm 1 p) _ ((mem_compactlySupportedClosedForms _).mpr
    ⟨hpull_supp, mpullback_mem_closedForms Φ.symm.contMDiff hω_closed⟩)

/-- Given a compactly supported closed 1-form `α₁` on `ℝ` and a compactly supported closed
`p`-form `α₂` on `M₁`, build the compactly supported closed `(p+1)`-form
`Φ.symm^* (α₁ × α₂)` on `M₁'`. -/
private def splitProductTopForm {p : ℕ}
    (Φ : (ℝ × M₁) ≃ₘ⟮𝓘(ℝ, ℝ).prod I₁, I₁'⟯ M₁')
    (α₁ : compactlySupportedClosedForms 𝓘(ℝ, ℝ) ℝ 1)
    (α₂ : compactlySupportedClosedForms I₁ M₁ p) :
    compactlySupportedClosedForms I₁' M₁' (p + 1) :=
  ⟨splitProductTopFormRaw Φ α₁.1 α₂.1, splitProductTopFormRaw_mem Φ α₁ α₂⟩

private theorem coe_linearEquiv_cast_smoothForm {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {a b : ℕ} (hab : a = b)
    (η : SmoothForm I M ℝ a) :
    (LinearEquiv.cast (R := ℝ) (M := fun r ↦ SmoothForm I M ℝ r) hab η).1 =
      (hab ▸ η.1 : RoughForm I M ℝ b) := by
  subst hab; rfl

private theorem mpullback_eqRec_roughForm {E H M E' H' M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M'] [ChartedSpace H' M']
    {a b : ℕ} (hab : a = b) (f : M → M') (η : RoughForm I' M' ℝ a) :
    TauCeti.mpullback I I' f (hab ▸ η : RoughForm I' M' ℝ b) =
      (hab ▸ TauCeti.mpullback I I' f η : RoughForm I M ℝ b) := by
  subst hab; rfl

private theorem wedge_eqRec_left_apply {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {a b q : ℕ} (hab : a = b) (η₁ : RoughForm I M ℝ a) (η₂ : RoughForm I M ℝ q)
    (x : M) (w : Fin (b + q) → TangentSpace I x) :
    RoughForm.wedge (hab ▸ η₁ : RoughForm I M ℝ b) η₂ x w =
      RoughForm.wedge η₁ η₂ x (w ∘ Fin.cast (congrArg (· + q) hab)) := by
  subst hab; rfl

private theorem eqRec_roughForm_apply {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {a b : ℕ} (hab : a = b) (η : RoughForm I M ℝ a) (x : M) (w : Fin b → TangentSpace I x) :
    (hab ▸ η : RoughForm I M ℝ b) x w = η x (w ∘ Fin.cast hab) := by
  subst hab; rfl

/-- LHS evaluation for `mpullback_extWedge_splitProductTopForm`. -/
private theorem mpullback_extWedge_splitProductTopForm_lhs {p : ℕ}
    (Φ : (ℝ × M₁) ≃ₘ⟮𝓘(ℝ, ℝ).prod I₁, I₁'⟯ M₁')
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (q : ℕ) (α₁ : SmoothForm 𝓘(ℝ, ℝ) ℝ ℝ 1) (α₂ : SmoothForm I₁ M₁ ℝ p)
    (β : SmoothForm I M ℝ q) (x : (ℝ × M₁) × M)
    (v : Fin (p + 1 + q) → TangentSpace ((𝓘(ℝ, ℝ).prod I₁).prod I) x) :
    (SmoothForm.mpullback (Prod.map Φ (id : M → M))
        (Φ.contMDiff.prodMap (contMDiff_id (I := I)))
        (SmoothForm.extWedge (splitProductTopFormRaw Φ α₁ α₂) β)).1 x v =
      (RoughForm.wedge
        (RoughForm.wedge
          (TauCeti.mpullback ((𝓘(ℝ, ℝ).prod I₁).prod I) 𝓘(ℝ, ℝ) (Prod.fst ∘ Prod.fst) α₁.1)
          (TauCeti.mpullback ((𝓘(ℝ, ℝ).prod I₁).prod I) I₁ (Prod.snd ∘ Prod.fst) α₂.1))
        (TauCeti.mpullback ((𝓘(ℝ, ℝ).prod I₁).prod I) I Prod.snd β.1)) x
        (v ∘ Fin.cast (by omega : 1 + p + q = p + 1 + q)) := by
  have hΦid : MDifferentiable ((𝓘(ℝ, ℝ).prod I₁).prod I) (I₁'.prod I)
      (Prod.map Φ (id : M → M)) :=
    (Φ.contMDiff.prodMap (contMDiff_id (I := I))).mdifferentiable (by simp)
  have hfst : MDifferentiable (I₁'.prod I) I₁' (Prod.fst : M₁' × M → M₁') := mdifferentiable_fst
  have hsnd : MDifferentiable (I₁'.prod I) I (Prod.snd : M₁' × M → M) := mdifferentiable_snd
  have hΦs : MDifferentiable I₁' (𝓘(ℝ, ℝ).prod I₁) (Φ.symm : M₁' → ℝ × M₁) :=
    Φ.symm.contMDiff.mdifferentiable (by simp)
  have hfst1 : MDifferentiable (𝓘(ℝ, ℝ).prod I₁) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × M₁ → ℝ) :=
    mdifferentiable_fst
  have hsnd1 : MDifferentiable (𝓘(ℝ, ℝ).prod I₁) I₁ (Prod.snd : ℝ × M₁ → M₁) := mdifferentiable_snd
  have hfstJ : MDifferentiable ((𝓘(ℝ, ℝ).prod I₁).prod I) (𝓘(ℝ, ℝ).prod I₁)
      (Prod.fst : (ℝ × M₁) × M → ℝ × M₁) := mdifferentiable_fst
  have hcomp_Φ : (Φ.symm : M₁' → ℝ × M₁) ∘ ((Prod.fst : M₁' × M → M₁') ∘
      Prod.map Φ (id : M → M)) = (Prod.fst : (ℝ × M₁) × M → ℝ × M₁) := by
    funext ⟨⟨t, a⟩, b⟩; simp
  have hcomp_R : (Prod.snd : M₁' × M → M) ∘ Prod.map Φ (id : M → M) = Prod.snd := by
    funext ⟨⟨t, a⟩, b⟩; rfl
  rw [SmoothForm.coe_mpullback, SmoothForm.extWedge_def, SmoothForm.coe_wedge,
    SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, TauCeti.mpullback_wedge]
  dsimp only [splitProductTopFormRaw]
  rw [coe_linearEquiv_cast_smoothForm, SmoothForm.coe_mpullback, SmoothForm.extWedge_def,
    SmoothForm.coe_wedge, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback,
    mpullback_eqRec_roughForm, mpullback_eqRec_roughForm, wedge_eqRec_left_apply]
  rw [← TauCeti.mpullback_comp hΦid hfst,
    ← TauCeti.mpullback_comp (hfst.comp hΦid) hΦs, hcomp_Φ, TauCeti.mpullback_wedge,
    ← TauCeti.mpullback_comp hfstJ hfst1, ← TauCeti.mpullback_comp hfstJ hsnd1,
    ← TauCeti.mpullback_comp hΦid hsnd, hcomp_R]

/-- RHS evaluation for `mpullback_extWedge_splitProductTopForm`. -/
private theorem mpullback_extWedge_splitProductTopForm_rhs {p : ℕ}
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (q : ℕ) (α₁ : SmoothForm 𝓘(ℝ, ℝ) ℝ ℝ 1) (α₂ : SmoothForm I₁ M₁ ℝ p)
    (β : SmoothForm I M ℝ q) (x : (ℝ × M₁) × M)
    (v : Fin (p + 1 + q) → TangentSpace ((𝓘(ℝ, ℝ).prod I₁).prod I) x) :
    (LinearEquiv.cast (R := ℝ)
        (M := fun r ↦ SmoothForm ((𝓘(ℝ, ℝ).prod I₁).prod I) ((ℝ × M₁) × M) ℝ r)
        (by omega : 1 + (p + q) = p + 1 + q)
        (SmoothForm.wedge
          (SmoothForm.mpullback (Prod.fst ∘ Prod.fst) (contMDiff_fst.comp contMDiff_fst) α₁)
          (SmoothForm.mpullback (fun z : (ℝ × M₁) × M ↦ (z.1.2, z.2))
            ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
            (SmoothForm.extWedge α₂ β)))).1 x v =
      (RoughForm.wedge
        (TauCeti.mpullback ((𝓘(ℝ, ℝ).prod I₁).prod I) 𝓘(ℝ, ℝ) (Prod.fst ∘ Prod.fst) α₁.1)
        (RoughForm.wedge
          (TauCeti.mpullback ((𝓘(ℝ, ℝ).prod I₁).prod I) I₁ (Prod.snd ∘ Prod.fst) α₂.1)
          (TauCeti.mpullback ((𝓘(ℝ, ℝ).prod I₁).prod I) I Prod.snd β.1))) x
        (v ∘ Fin.cast (by omega : 1 + (p + q) = p + 1 + q)) := by
  have hmid : MDifferentiable ((𝓘(ℝ, ℝ).prod I₁).prod I) (I₁.prod I)
      (fun z : (ℝ × M₁) × M ↦ (z.1.2, z.2)) :=
    (mdifferentiable_snd.comp mdifferentiable_fst).prodMk mdifferentiable_snd
  have hfst2 : MDifferentiable (I₁.prod I) I₁ (Prod.fst : M₁ × M → M₁) := mdifferentiable_fst
  have hsnd2 : MDifferentiable (I₁.prod I) I (Prod.snd : M₁ × M → M) := mdifferentiable_snd
  have hcomp_2 : (Prod.fst : M₁ × M → M₁) ∘ (fun z : (ℝ × M₁) × M ↦ (z.1.2, z.2)) =
      Prod.snd ∘ Prod.fst := by
    funext ⟨⟨t, a⟩, b⟩; rfl
  have hcomp_3 : (Prod.snd : M₁ × M → M) ∘ (fun z : (ℝ × M₁) × M ↦ (z.1.2, z.2)) =
      Prod.snd := by
    funext ⟨⟨t, a⟩, b⟩; rfl
  rw [coe_linearEquiv_cast_smoothForm, eqRec_roughForm_apply, SmoothForm.coe_wedge,
    SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, SmoothForm.extWedge_def,
    SmoothForm.coe_wedge, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback,
    TauCeti.mpullback_wedge, ← TauCeti.mpullback_comp hmid hfst2,
    ← TauCeti.mpullback_comp hmid hsnd2, hcomp_2, hcomp_3]

/-- Form-level pullback identity relating `splitProductTopFormRaw` to `extWedgeReal` and
`extWedge`. -/
private theorem mpullback_extWedge_splitProductTopForm {p : ℕ}
    (Φ : (ℝ × M₁) ≃ₘ⟮𝓘(ℝ, ℝ).prod I₁, I₁'⟯ M₁')
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (q : ℕ) (α₁ : SmoothForm 𝓘(ℝ, ℝ) ℝ ℝ 1) (α₂ : SmoothForm I₁ M₁ ℝ p)
    (β : SmoothForm I M ℝ q) :
    SmoothForm.mpullback (Prod.map Φ (id : M → M))
        (Φ.contMDiff.prodMap (contMDiff_id (I := I)))
        (SmoothForm.extWedge (splitProductTopFormRaw Φ α₁ α₂) β) =
      LinearEquiv.cast (R := ℝ)
        (M := fun r ↦ SmoothForm ((𝓘(ℝ, ℝ).prod I₁).prod I) ((ℝ × M₁) × M) ℝ r)
        (by omega : 1 + (p + q) = p + 1 + q)
        (SmoothForm.wedge
          (SmoothForm.mpullback (Prod.fst ∘ Prod.fst) (contMDiff_fst.comp contMDiff_fst) α₁)
          (SmoothForm.mpullback (fun x : (ℝ × M₁) × M ↦ (x.1.2, x.2))
            ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
            (SmoothForm.extWedge α₂ β))) := by
  apply Subtype.ext; funext x; ext v
  rw [mpullback_extWedge_splitProductTopForm_lhs Φ q α₁ α₂ β x v,
    mpullback_extWedge_splitProductTopForm_rhs q α₁ α₂ β x v, RoughForm.wedge_assoc]
  congr 1

/-- Compatibility of `splitProductTopForm` with `equivOfDiffeomorphLeft`, `extWedgeReal`,
and `extWedge`. -/
private theorem equivOfDiffeomorphLeft_extWedge_splitProductTopForm {p : ℕ}
    (Φ : (ℝ × M₁) ≃ₘ⟮𝓘(ℝ, ℝ).prod I₁, I₁'⟯ M₁')
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (q : ℕ) (α₁ : compactlySupportedClosedForms 𝓘(ℝ, ℝ) ℝ 1)
    (α₂ : compactlySupportedClosedForms I₁ M₁ p) (d : deRhamCohomology I M q) :
    compactFirstDeRhamCohomology.equivOfDiffeomorphLeft (I₂ := I) (M₂ := M) Φ (p + 1 + q)
        (compactFirstDeRhamCohomology.extWedge (I₁ := I₁') (I₂ := I) (M₁ := M₁') (M₂ := M)
          (p + 1) q (compactlySupportedDeRhamCohomology.mk I₁' (p + 1)
            (splitProductTopForm Φ α₁ α₂)) d) =
      compactFirstDeRhamCohomology.castDegree (𝓘(ℝ, ℝ).prod I₁) I (M₁ := ℝ × M₁) (M₂ := M)
        (by omega : 1 + (p + q) = p + 1 + q)
        (compactFirstDeRhamCohomology.extWedgeReal (I₁ := I₁) (I₂ := I) (M₁ := M₁) (M₂ := M)
          (p + q) (compactlySupportedDeRhamCohomology.mk 𝓘(ℝ, ℝ) 1 α₁)
          (compactFirstDeRhamCohomology.extWedge (I₁ := I₁) (I₂ := I) (M₁ := M₁) (M₂ := M) p q
            (compactlySupportedDeRhamCohomology.mk I₁ p α₂) d)) := by
  obtain ⟨β, rfl⟩ := deRhamCohomology.mk_surjective I q d
  let ηL : compactFirstClosedForms I₁' I M₁' M (p + 1 + q) :=
    ⟨SmoothForm.extWedge (splitProductTopForm Φ α₁ α₂).1 β.1,
      (mem_compactFirstClosedForms I₁' I).mpr
        ⟨SmoothForm.extWedge_mem_compactFirstForms
            ((mem_compactlySupportedClosedForms I₁').mp (splitProductTopForm Φ α₁ α₂).2).1 β.1,
          SmoothForm.extWedge_mem_closedForms
            ((mem_compactlySupportedClosedForms I₁').mp (splitProductTopForm Φ α₁ α₂).2).2 β.2⟩⟩
  let ψ : compactFirstClosedForms I₁ I M₁ M (p + q) :=
    ⟨SmoothForm.extWedge α₂.1 β.1,
      (mem_compactFirstClosedForms I₁ I).mpr
        ⟨SmoothForm.extWedge_mem_compactFirstForms
            ((mem_compactlySupportedClosedForms I₁).mp α₂.2).1 β.1,
          SmoothForm.extWedge_mem_closedForms
            ((mem_compactlySupportedClosedForms I₁).mp α₂.2).2 β.2⟩⟩
  have hL1 : compactFirstDeRhamCohomology.extWedge (I₁ := I₁') (I₂ := I) (M₁ := M₁') (M₂ := M)
      (p + 1) q (compactlySupportedDeRhamCohomology.mk I₁' (p + 1)
        (splitProductTopForm Φ α₁ α₂)) (deRhamCohomology.mk I q β) =
      compactFirstDeRhamCohomology.mk I₁' I (p + 1 + q) ηL :=
    compactFirstDeRhamCohomology.extWedge_mk (splitProductTopForm Φ α₁ α₂) β
  have hL2 : compactFirstDeRhamCohomology.equivOfDiffeomorphLeft (I₂ := I) (M₂ := M) Φ (p + 1 + q)
      (compactFirstDeRhamCohomology.mk I₁' I (p + 1 + q) ηL) =
      compactFirstDeRhamCohomology.mk (𝓘(ℝ, ℝ).prod I₁) I (p + 1 + q)
        (compactFirstClosedForms.mpullbackProd Φ.contMDiff (contMDiff_id (I := I))
          (show IsProperMap (Φ : ℝ × M₁ → M₁') from Φ.toHomeomorph.isProperMap)
          (p + 1 + q) ηL) :=
    (compactFirstDeRhamCohomology.equivOfDiffeomorphLeft_apply Φ (p + 1 + q) _).trans
      (compactFirstDeRhamCohomology.mapProd_mk _ _ _ _ _)
  have hR1 : compactFirstDeRhamCohomology.extWedge (I₁ := I₁) (I₂ := I) (M₁ := M₁) (M₂ := M) p q
      (compactlySupportedDeRhamCohomology.mk I₁ p α₂) (deRhamCohomology.mk I q β) =
      compactFirstDeRhamCohomology.mk I₁ I (p + q) ψ :=
    compactFirstDeRhamCohomology.extWedge_mk α₂ β
  let ψR : compactFirstClosedForms (𝓘(ℝ, ℝ).prod I₁) I (ℝ × M₁) M (1 + (p + q)) :=
    ⟨SmoothForm.wedge
        (SmoothForm.mpullback (Prod.fst ∘ Prod.fst) (contMDiff_fst.comp contMDiff_fst) α₁.1)
        (SmoothForm.mpullback (fun z ↦ (z.1.2, z.2))
          ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd) ψ.1),
      (mem_compactFirstClosedForms (𝓘(ℝ, ℝ).prod I₁) I).mpr
        ⟨rawRealWedge_mem_compactFirstForms
            ((mem_compactlySupportedClosedForms _).mp α₁.2).1
            ((mem_compactFirstClosedForms I₁ I).mp ψ.2).1,
          SmoothForm.wedge_mem_closedForms
            (mpullback_mem_closedForms _ ((mem_compactlySupportedClosedForms _).mp α₁.2).2)
            (mpullback_mem_closedForms _ ((mem_compactFirstClosedForms I₁ I).mp ψ.2).2)⟩⟩
  have hR2 : compactFirstDeRhamCohomology.extWedgeReal (I₁ := I₁) (I₂ := I) (M₁ := M₁) (M₂ := M)
      (p + q) (compactlySupportedDeRhamCohomology.mk 𝓘(ℝ, ℝ) 1 α₁)
      (compactFirstDeRhamCohomology.mk I₁ I (p + q) ψ) =
      compactFirstDeRhamCohomology.mk (𝓘(ℝ, ℝ).prod I₁) I (1 + (p + q)) ψR :=
    compactFirstDeRhamCohomology.extWedgeReal_mk (I₁ := I₁) (I₂ := I) α₁ ψ
  have hR3 := compactFirstDeRhamCohomology.castDegree_mk (I₁ := 𝓘(ℝ, ℝ).prod I₁) (I₂ := I)
    (by omega : 1 + (p + q) = p + 1 + q) ψR
  rw [hL1, hL2, hR1, hR2, hR3]
  refine congrArg (compactFirstDeRhamCohomology.mk (𝓘(ℝ, ℝ).prod I₁) I (p + 1 + q))
    (Subtype.ext ?_)
  rw [compactFirstClosedForms.coe_mpullbackProd]
  exact mpullback_extWedge_splitProductTopForm Φ q α₁.1 α₂.1 β.1

/-- Inductive step for bijectivity of `extWedge` on `splitProductTopForm`. -/
private theorem bijective_extWedge_splitProductTopForm [T2Space M₁] {p : ℕ}
    (Φ : (ℝ × M₁) ≃ₘ⟮𝓘(ℝ, ℝ).prod I₁, I₁'⟯ M₁')
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (q : ℕ) (α₁ : compactlySupportedClosedForms 𝓘(ℝ, ℝ) ℝ 1)
    (he₁ : compactlySupportedDeRhamCohomology.integral Manifold.Orientation.real
      (compactlySupportedDeRhamCohomology.mk 𝓘(ℝ, ℝ) 1 α₁) = 1)
    (α₂ : compactlySupportedClosedForms I₁ M₁ p)
    (h_ih : Function.Bijective
      (compactFirstDeRhamCohomology.extWedge (I₁ := I₁) (I₂ := I) (M₁ := M₁) (M₂ := M) p q
        (compactlySupportedDeRhamCohomology.mk I₁ p α₂))) :
    Function.Bijective
      (compactFirstDeRhamCohomology.extWedge (I₁ := I₁') (I₂ := I) (M₁ := M₁') (M₂ := M) (p + 1) q
        (compactlySupportedDeRhamCohomology.mk I₁' (p + 1) (splitProductTopForm Φ α₁ α₂))) := by
  have hcomp_bij : Function.Bijective
      ((compactFirstDeRhamCohomology.equivOfDiffeomorphLeft (I₂ := I) (M₂ := M) Φ
        (p + 1 + q)).toLinearMap.comp
        (compactFirstDeRhamCohomology.extWedge (I₁ := I₁') (I₂ := I) (M₁ := M₁') (M₂ := M)
          (p + 1) q (compactlySupportedDeRhamCohomology.mk I₁' (p + 1)
            (splitProductTopForm Φ α₁ α₂)))) := by
    have hfn :
        ⇑((compactFirstDeRhamCohomology.equivOfDiffeomorphLeft (I₂ := I) (M₂ := M) Φ
          (p + 1 + q)).toLinearMap.comp
          (compactFirstDeRhamCohomology.extWedge (I₁ := I₁') (I₂ := I) (M₁ := M₁') (M₂ := M)
            (p + 1) q (compactlySupportedDeRhamCohomology.mk I₁' (p + 1)
              (splitProductTopForm Φ α₁ α₂)))) =
        (compactFirstDeRhamCohomology.castDegree (𝓘(ℝ, ℝ).prod I₁) I (M₁ := ℝ × M₁) (M₂ := M)
          (by omega : 1 + (p + q) = p + 1 + q)) ∘
        (compactFirstDeRhamCohomology.extWedgeReal (I₁ := I₁) (I₂ := I) (M₁ := M₁) (M₂ := M)
          (p + q) (compactlySupportedDeRhamCohomology.mk 𝓘(ℝ, ℝ) 1 α₁)) ∘
        (compactFirstDeRhamCohomology.extWedge (I₁ := I₁) (I₂ := I) (M₁ := M₁) (M₂ := M) p q
          (compactlySupportedDeRhamCohomology.mk I₁ p α₂)) :=
      funext fun d ↦ equivOfDiffeomorphLeft_extWedge_splitProductTopForm Φ q α₁ α₂ d
    rw [hfn]
    exact ((compactFirstDeRhamCohomology.castDegree _ _ _).bijective.comp
      (bijective_extWedgeReal (p + q) _ he₁)).comp h_ih
  have hleft :=
    (compactFirstDeRhamCohomology.equivOfDiffeomorphLeft (I₂ := I) (M₂ := M) Φ
      (p + 1 + q)).bijective
  exact (Function.Bijective.of_comp_iff' hleft _).mp hcomp_bij

end SplitProduct

/-- `splitProductTopForm (euclideanSplitEquiv N) α₁ α_N` represents a nonzero class in
`H^{N+1}_c(ℝ^{N+1})` whenever `∫ α₁ = 1` and `[α_N] ≠ 0`. -/
private theorem splitProductTopForm_mk_ne_zero (N : ℕ)
    (α₁ : compactlySupportedClosedForms 𝓘(ℝ, ℝ) ℝ 1)
    (he₁ : compactlySupportedDeRhamCohomology.integral Manifold.Orientation.real
      (compactlySupportedDeRhamCohomology.mk 𝓘(ℝ, ℝ) 1 α₁) = 1)
    (α_N : compactlySupportedClosedForms 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
      (EuclideanSpace ℝ (Fin N)) N)
    (he_N : compactlySupportedDeRhamCohomology.mk 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) N α_N ≠ 0) :
    compactlySupportedDeRhamCohomology.mk 𝓘(ℝ, EuclideanSpace ℝ (Fin (N + 1))) (N + 1)
      (splitProductTopForm (euclideanSplitEquiv N) α₁ α_N) ≠ 0 := by
  let E₀ := EuclideanSpace ℝ (Fin 0)
  have hbij_point : ∀ n (c : compactlySupportedDeRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) n), c ≠ 0 →
      Function.Bijective
        (compactFirstDeRhamCohomology.extWedge (I₁ := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
          (I₂ := 𝓘(ℝ, E₀)) (M₁ := EuclideanSpace ℝ (Fin n)) (M₂ := E₀) n 0 c) := by
    intro n
    induction n with
    | zero => exact fun c hc ↦ bijective_extWedge_euclidean_zero 0 c hc
    | succ n ih =>
      intro c hc
      let E_n := EuclideanSpace ℝ (Fin n)
      let E_s := EuclideanSpace ℝ (Fin (n + 1))
      have hdim_n : Module.finrank ℝ (compactlySupportedDeRhamCohomology 𝓘(ℝ, E_n) E_n n) = 1 :=
        finrank_compactlySupportedDeRhamCohomology_normedSpace E_n (by simp [E_n])
      have hdim_s :
          Module.finrank ℝ (compactlySupportedDeRhamCohomology 𝓘(ℝ, E_s) E_s (n + 1)) = 1 :=
        finrank_compactlySupportedDeRhamCohomology_normedSpace E_s (by simp [E_s])
      have : Nontrivial (compactlySupportedDeRhamCohomology 𝓘(ℝ, E_n) E_n n) :=
        Module.nontrivial_of_finrank_pos (by rw [hdim_n]; exact one_pos)
      obtain ⟨e_n, he_n⟩ := exists_ne (0 : compactlySupportedDeRhamCohomology 𝓘(ℝ, E_n) E_n n)
      obtain ⟨β_n, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective 𝓘(ℝ, E_n) n e_n
      have hbij_w := bijective_extWedge_splitProductTopForm (euclideanSplitEquiv n)
        (I := 𝓘(ℝ, E₀)) (M := E₀) 0 α₁ he₁ β_n (ih _ he_n)
      have hw_ne : compactlySupportedDeRhamCohomology.mk 𝓘(ℝ, E_s) (n + 1)
          (splitProductTopForm (euclideanSplitEquiv n) α₁ β_n) ≠ 0 := by
        intro h0
        have : Nontrivial (deRhamCohomology 𝓘(ℝ, E₀) E₀ 0) :=
          Module.nontrivial_of_finrank_pos (R := ℝ) (by
            rw [finrank_deRhamCohomology_zero 𝓘(ℝ, E₀) E₀]; exact one_pos)
        obtain ⟨d, hd⟩ := exists_ne (0 : deRhamCohomology 𝓘(ℝ, E₀) E₀ 0)
        exact hd (hbij_w.1 (by rw [h0, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]))
      obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one hdim_s hw_ne c
      have hr0 : r ≠ 0 := by rintro rfl; exact hc (by simpa using hr.symm)
      rw [← hr, map_smul]
      refine ⟨fun x y hxy ↦ hbij_w.1 (smul_right_injective _ hr0 hxy), fun y ↦ ?_⟩
      obtain ⟨x, hx⟩ := hbij_w.2 (r⁻¹ • y)
      exact ⟨x, by rw [LinearMap.smul_apply, hx, smul_inv_smul₀ hr0]⟩
  have hbij := bijective_extWedge_splitProductTopForm (euclideanSplitEquiv N)
    (I := 𝓘(ℝ, E₀)) (M := E₀) 0 α₁ he₁ α_N (hbij_point N _ he_N)
  intro h0
  have : Nontrivial (deRhamCohomology 𝓘(ℝ, E₀) E₀ 0) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by
      rw [finrank_deRhamCohomology_zero 𝓘(ℝ, E₀) E₀]; exact one_pos)
  obtain ⟨d, hd⟩ := exists_ne (0 : deRhamCohomology 𝓘(ℝ, E₀) E₀ 0)
  exact hd (hbij.1 (by rw [h0, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]))

/-- **Fiber Poincaré Lemma (vanishing below top degree on `ℝ^N`).** For any smooth manifold `M`
and `k < N`, `H^k_{c,1}(ℝ^N × M) = 0`. -/
theorem subsingleton_compactFirstDeRhamCohomology_euclidean_of_lt {N : ℕ}
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {k : ℕ} (hk : k < N) :
    Subsingleton (compactFirstDeRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) I
      (EuclideanSpace ℝ (Fin N)) M k) := by
  induction N generalizing k with
  | zero => exact absurd hk (Nat.not_lt_zero _)
  | succ N ih =>
    let E_N := EuclideanSpace ℝ (Fin N)
    let Φ := euclideanSplitEquiv N
    obtain ⟨e₁, he₁⟩ :=
      (compactlySupportedDeRhamCohomology.bijective_integral_real Manifold.Orientation.real).2 1
    have h_eq := compactFirstDeRhamCohomology.equivOfDiffeomorphLeft (I₂ := I) (M₂ := M) Φ k
    cases k with
    | zero =>
      have : Subsingleton (compactFirstDeRhamCohomology (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E_N)) I
          (ℝ × E_N) M 0) :=
        subsingleton_compactFirstDeRhamCohomology_realProd_zero
          (I₁ := 𝓘(ℝ, E_N)) (I₂ := I) (M₁ := E_N) (M₂ := M)
      exact h_eq.toEquiv.subsingleton
    | succ k' =>
      have : Subsingleton (compactFirstDeRhamCohomology 𝓘(ℝ, E_N) I E_N M k') :=
        ih (Nat.lt_of_succ_lt_succ hk)
      have hbij := bijective_extWedgeReal (I₁ := 𝓘(ℝ, E_N)) (I₂ := I) (M₁ := E_N) (M₂ := M)
        k' e₁ he₁
      have : Subsingleton (compactFirstDeRhamCohomology (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E_N)) I
          (ℝ × E_N) M (1 + k')) :=
        (Equiv.ofBijective _ hbij).symm.subsingleton
      have : Subsingleton (compactFirstDeRhamCohomology (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E_N)) I
          (ℝ × E_N) M (k' + 1)) :=
        (compactFirstDeRhamCohomology.castDegree (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E_N)) I
          (M₁ := ℝ × E_N) (M₂ := M) (Nat.add_comm 1 k')).symm.toEquiv.subsingleton
      exact h_eq.toEquiv.subsingleton

/-- **Fiber Poincaré Lemma (isomorphism on `ℝ^N`).** For any smooth manifold `M`, degree `q`,
and nonzero class `c ∈ H^N_c(ℝ^N)`, wedging with `c` induces a bijection
`H^q_dR(M) ≃ₗ H^{N+q}_{c,1}(ℝ^N × M)`. -/
theorem bijective_extWedge_euclidean {N : ℕ}
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (q : ℕ) (c : compactlySupportedDeRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
      (EuclideanSpace ℝ (Fin N)) N) (hc : c ≠ 0) :
    Function.Bijective
      (compactFirstDeRhamCohomology.extWedge (I₁ := 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (I₂ := I)
        (M₁ := EuclideanSpace ℝ (Fin N)) (M₂ := M) N q c) := by
  induction N with
  | zero => exact bijective_extWedge_euclidean_zero q c hc
  | succ N ih =>
    let E_N := EuclideanSpace ℝ (Fin N)
    let E_S := EuclideanSpace ℝ (Fin (N + 1))
    obtain ⟨e₁, he₁⟩ :=
      (compactlySupportedDeRhamCohomology.bijective_integral_real Manifold.Orientation.real).2 1
    obtain ⟨α₁, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective 𝓘(ℝ, ℝ) 1 e₁
    have hdim_N : Module.finrank ℝ (compactlySupportedDeRhamCohomology 𝓘(ℝ, E_N) E_N N) = 1 :=
      finrank_compactlySupportedDeRhamCohomology_normedSpace E_N (by simp [E_N])
    have hdim_S :
        Module.finrank ℝ (compactlySupportedDeRhamCohomology 𝓘(ℝ, E_S) E_S (N + 1)) = 1 :=
      finrank_compactlySupportedDeRhamCohomology_normedSpace E_S (by simp [E_S])
    have : Nontrivial (compactlySupportedDeRhamCohomology 𝓘(ℝ, E_N) E_N N) :=
      Module.nontrivial_of_finrank_pos (by rw [hdim_N]; exact one_pos)
    obtain ⟨e_N, he_N⟩ := exists_ne (0 : compactlySupportedDeRhamCohomology 𝓘(ℝ, E_N) E_N N)
    obtain ⟨α_N, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective 𝓘(ℝ, E_N) N e_N
    have hbij_w :=
      bijective_extWedge_splitProductTopForm (euclideanSplitEquiv N) q α₁ he₁ α_N (ih _ he_N)
    have hw_ne := splitProductTopForm_mk_ne_zero N α₁ he₁ α_N he_N
    obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one hdim_S hw_ne c
    have hr0 : r ≠ 0 := by rintro rfl; exact hc (by simpa using hr.symm)
    rw [← hr, map_smul]
    refine ⟨fun x y hxy ↦ hbij_w.1 (smul_right_injective _ hr0 hxy), fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := hbij_w.2 (r⁻¹ • y)
    exact ⟨x, by rw [LinearMap.smul_apply, hx, smul_inv_smul₀ hr0]⟩

/-- **Fiber Poincaré Lemma (vanishing below top degree on an open box).** For any open box
`B : OpenBox N`, smooth manifold `M`, and `k < N`, `H^k_{c,1}(B × M) = 0`. -/
theorem subsingleton_compactFirstDeRhamCohomology_openBox_of_lt {N : ℕ} (B : OpenBox N)
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {k : ℕ} (hk : k < N) :
    Subsingleton (compactFirstDeRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) I
      B.toOpens M k) := by
  have : Subsingleton (compactFirstDeRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) I
      (EuclideanSpace ℝ (Fin N)) M k) :=
    subsingleton_compactFirstDeRhamCohomology_euclidean_of_lt (N := N) (I := I) (M := M) hk
  exact (compactFirstDeRhamCohomology.equivOfDiffeomorphLeft (I₂ := I) (M₂ := M)
    B.diffeomorphEuclidean k).toEquiv.subsingleton

/-- **Fiber Poincaré Lemma (isomorphism on an open box).** For any open box `B : OpenBox N`,
smooth manifold `M`, degree `q`, and nonzero class `c ∈ H^N_c(B)`, wedging with `c` induces a
bijection `H^q_dR(M) ≃ₗ H^{N+q}_{c,1}(B × M)`. -/
theorem bijective_extWedge_openBox {N : ℕ} (B : OpenBox N)
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (q : ℕ) (c : compactlySupportedDeRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) B.toOpens N)
    (hc : c ≠ 0) :
    Function.Bijective
      (compactFirstDeRhamCohomology.extWedge (I₁ := 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (I₂ := I)
        (M₁ := B.toOpens) (M₂ := M) N q c) := by
  let Φ := B.diffeomorphEuclidean.symm
  let c' : compactlySupportedDeRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
      (EuclideanSpace ℝ (Fin N)) N :=
    compactlySupportedDeRhamCohomology.map Φ.symm Φ.symm.contMDiff
      Φ.symm.toHomeomorph.isProperMap N c
  have hc' : c' ≠ 0 := by
    intro h0
    apply hc
    have h1 := congrArg
      (compactlySupportedDeRhamCohomology.map Φ Φ.contMDiff Φ.toHomeomorph.isProperMap N) h0
    rw [map_zero] at h1
    have hid : compactlySupportedDeRhamCohomology.map Φ Φ.contMDiff Φ.toHomeomorph.isProperMap N
        c' = c := by
      simpa [c'] using
        (compactlySupportedDeRhamCohomology.equivOfDiffeomorph Φ N).apply_symm_apply c
    exact hid.symm.trans h1
  have hnat : ∀ d : deRhamCohomology I M q,
      compactFirstDeRhamCohomology.equivOfDiffeomorphLeft (I₂ := I) (M₂ := M) Φ (N + q)
        (compactFirstDeRhamCohomology.extWedge (I₁ := 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (I₂ := I)
          (M₁ := EuclideanSpace ℝ (Fin N)) (M₂ := M) N q c' d) =
      compactFirstDeRhamCohomology.extWedge (I₁ := 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (I₂ := I)
        (M₁ := B.toOpens) (M₂ := M) N q c d := by
    intro d
    rw [compactFirstDeRhamCohomology.equivOfDiffeomorphLeft_apply,
      compactFirstDeRhamCohomology.mapProd_extWedge]
    have h1 : compactlySupportedDeRhamCohomology.map Φ Φ.contMDiff Φ.toHomeomorph.isProperMap N
        c' = c := by
      simpa [c'] using
        (compactlySupportedDeRhamCohomology.equivOfDiffeomorph Φ N).apply_symm_apply c
    rw [h1, deRhamCohomology.map_id, LinearMap.id_apply]
  have hfn :
      ⇑(compactFirstDeRhamCohomology.extWedge (I₁ := 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (I₂ := I)
          (M₁ := B.toOpens) (M₂ := M) N q c) =
      (compactFirstDeRhamCohomology.equivOfDiffeomorphLeft (I₂ := I) (M₂ := M) Φ (N + q)) ∘
      (compactFirstDeRhamCohomology.extWedge (I₁ := 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (I₂ := I)
        (M₁ := EuclideanSpace ℝ (Fin N)) (M₂ := M) N q c') :=
    funext fun d ↦ (hnat d).symm
  rw [hfn]
  exact (compactFirstDeRhamCohomology.equivOfDiffeomorphLeft Φ (N + q)).bijective.comp
    (bijective_extWedge_euclidean q c' hc')

end EuclideanAndBoxFiberPoincare

end

end

end TauCeti
