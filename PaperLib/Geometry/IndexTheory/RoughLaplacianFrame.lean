/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.FrameLaplacianJet
public import PaperLib.Geometry.IndexTheory.ParametrixBounds
import PaperLib.Analysis.Calculus.JetVanishing

/-!
# `C^2` Frame Representation of Rough Hodge Laplacians

Extends the Weitzenböck frame identity
`formToExtFrame F r (roughHodgeLaplacian o hpl α) x =`
`frameHodgeLaplacian F (formToExtFrame F r α) x`
from `C^∞` forms to arbitrary `C^2` forms (`IsSmoothForm 𝓘(ℝ, E) 2`) via second-order Taylor
polynomial approximation in local coordinates, and deduces:
- `PaperLib.contMDiffOn_formToExtFrame_of_isSmoothForm`: `C^n` regularity of `formToExtFrame`
  for `IsSmoothForm I n` (`n ≤ ∞`) in arbitrary dimension `d` and degree `p`, together with
  `PaperLib.contMDiffOn_formToExtFrame_of_normalFramePatch`.
- `PaperLib.extCoordToForm`, `PaperLib.formToExtFrame_extCoordToForm`,
  `PaperLib.isSmoothForm_extCoordToForm`, `PaperLib.form_eq_sum_extCoordToForm`: local frame-chart
  extension of `ExteriorSpace d`-valued maps to smooth `p`-forms in arbitrary dimension `d`.
- `PaperLib.formToExtFrame_roughHodgeLaplacian_of_isSmoothForm_two_of_smooth`: `C^2` extension of
  the frame Weitzenböck identity from `C^∞` forms in arbitrary dimension `d` and degree `p + 1`.
- `PaperLib.formToExtFrame_roughHodgeLaplacian_of_isSmoothForm_two`,
  `PaperLib.tendsto_roughHodgeLaplacian_of_tendsto_jet`,
  `PaperLib.roughHodgeLaplacian_integral_eq`: `C^2` frame Weitzenböck identity, 2-jet convergence,
  and Bochner-integral commutation on a `NormalFramePatch` for arbitrary interior degree `p + 1`,
  with middle-degree `roughMidLaplacian` corollaries
  `PaperLib.formToExtFrame_roughMidLaplacian_of_isSmoothForm_two`,
  `PaperLib.tendsto_roughMidLaplacian_of_tendsto_jet`, and
  `PaperLib.roughMidLaplacian_integral_eq`.
-/

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators

namespace PaperLib

/-! ### 1. `C^n` regularity of `formToExtFrame` and local frame extensions -/

section FrameRegularityAndExtension

/-- If `α` is a `C^n` `p`-form (`n ≤ ∞`) and `F` is a smooth `d`-frame on `U`, then
`formToExtFrame F p α` is `C^n` on `U`. -/
public theorem contMDiffOn_formToExtFrame_of_isSmoothForm
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {d p : ℕ} {U : Set M} {F : Fin d → (x : M) → TangentSpace I x}
    (hF : ∀ i, ContMDiffOn I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (F i y)) U)
    {n : WithTop ℕ∞} (hn : n ≤ ∞)
    {α : RoughForm I M ℝ p} (hα : IsSmoothForm I n α) :
    ContMDiffOn I 𝓘(ℝ, ExteriorSpace d) n (formToExtFrame F p α) U := by
  let _ : IsManifold I (n + 1) M := IsManifold.of_le (n := ∞) (by
    cases n with
    | top => simp at hn
    | coe n' => simp)
  have hEq : formToExtFrame F p α = fun y ↦
      ∑ S : Finset (Fin d), (formToExtFrame F p α y S) • extBasis S :=
    funext fun y ↦ by
      ext S
      simp_rw [← inner_extBasis_left, inner_sum, real_inner_smul_right, inner_extBasis]
      simp
  rw [hEq]
  have hsum : ∀ (s : Finset (Finset (Fin d))) (F' : _ → M → ExteriorSpace d),
      (∀ S ∈ s, ContMDiffOn I 𝓘(ℝ, ExteriorSpace d) n (F' S) U) →
      ContMDiffOn I 𝓘(ℝ, ExteriorSpace d) n (fun y ↦ ∑ S ∈ s, F' S y) U := by
    intro s F' hF'
    induction s using Finset.induction_on with
    | empty => simpa using contMDiffOn_const
    | insert a s ha ih =>
      exact ((hF' a (by simp)).add (ih fun S hS ↦ hF' S (by simp [hS]))).congr
        fun y _ ↦ Finset.sum_insert (f := fun S ↦ F' S y) ha
  refine hsum Finset.univ _ fun S _ ↦ ?_
  have hS : (fun y ↦ formToExtFrame F p α y S • extBasis S) = fun y ↦
      (if h : S.card = p then
        α y (fun i ↦ F (Set.powersetCard.ofFinEmbEquiv.symm ⟨S, h⟩ i) y) else 0) •
        extBasis S :=
    funext fun y ↦ congrArg (· • extBasis S) (formToExtFrame_apply_coord F p α y S)
  rw [hS]
  by_cases hcard : S.card = p
  · simp only [hcard, ↓reduceDIte]
    have hcoeff : ContMDiffOn I 𝓘(ℝ) n
        (fun y ↦ α y (fun i ↦ F (Set.powersetCard.ofFinEmbEquiv.symm ⟨S, hcard⟩ i) y)) U := by
      let Ealt := fun x : M ↦ TangentSpace I x [⋀^Fin p]→L[ℝ] (Bundle.Trivial M ℝ x)
      have hαb : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin p]→L[ℝ] ℝ)) n
          (fun y ↦ TotalSpace.mk' (E [⋀^Fin p]→L[ℝ] ℝ) (E := Ealt) y (α y)) U :=
        hα.contMDiff.contMDiffOn
      have happly := ContMDiffOn.continuousAlternatingMap_bundle_apply
        (b := id) (v := fun i y ↦ F (Set.powersetCard.ofFinEmbEquiv.symm ⟨S, hcard⟩ i) y)
        hαb (fun i ↦ (hF (Set.powersetCard.ofFinEmbEquiv.symm ⟨S, hcard⟩ i)).of_le hn)
      exact fun y hy ↦ (contMDiffWithinAt_totalSpace_iff.1 (happly y hy)).2
    exact hcoeff.smul contMDiffOn_const
  · simp only [hcard, ↓reduceDIte, zero_smul]
    exact contMDiffOn_const

/-- Specialization of `PaperLib.contMDiffOn_formToExtFrame_of_isSmoothForm` to a
`NormalFramePatch`. -/
public theorem contMDiffOn_formToExtFrame_of_normalFramePatch
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
    {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}
    (P : NormalFramePatch hdim o) {p : ℕ}
    {n : WithTop ℕ∞} (hn : n ≤ ∞)
    {α : RoughForm 𝓘(ℝ, E) M ℝ p} (hα : IsSmoothForm 𝓘(ℝ, E) n α) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ExteriorSpace (4 * k)) n
      (formToExtFrame P.frame p α) P.frameSet :=
  contMDiffOn_formToExtFrame_of_isSmoothForm (fun i ↦ P.isLocalFrame.contMDiffOn i) hn hα

/-- Pull a local `ExteriorSpace d`-valued function along a coordinate map `coord : M → V` back to
a global rough `p`-form on `M` using a smooth orthonormal frame `F` on `U` and a cutoff
`bumpM : M → ℝ`. -/
public def extCoordToForm
    {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {d : ℕ} {U : Set M} {F : Fin d → (x : M) → TangentSpace I x}
    (hF : IsLocalFrameOn I E ∞ F U) (horth : ∀ x ∈ U, Orthonormal ℝ (fun i ↦ F i x))
    (coord : M → V) (bumpM : M → ℝ) (p : ℕ)
    (g : V → ExteriorSpace d) : RoughForm I M ℝ p :=
  fun y ↦ @dite _ (y ∈ U) (Classical.propDecidable _)
    (fun hy ↦ bumpM y • extToForm (frameOrthonormalBasis hF horth hy) p (g (coord y)))
    (fun _ ↦ 0)

/-- Frame representation of `extCoordToForm` inside the frame domain `U`. -/
public theorem formToExtFrame_extCoordToForm
    {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {d : ℕ} {U : Set M} {F : Fin d → (x : M) → TangentSpace I x}
    (hF : IsLocalFrameOn I E ∞ F U) (horth : ∀ x ∈ U, Orthonormal ℝ (fun i ↦ F i x))
    (coord : M → V) (bumpM : M → ℝ) (p : ℕ) (g : V → ExteriorSpace d)
    {y : M} (hy : y ∈ U) :
    formToExtFrame F p (extCoordToForm hF horth coord bumpM p g) y =
      bumpM y • extDegProj d p (g (coord y)) := by
  rw [formToExtFrame_eq_formToExt hF horth p _ hy]
  have heq : extCoordToForm hF horth coord bumpM p g y =
      bumpM y • extToForm (frameOrthonormalBasis hF horth hy) p (g (coord y)) := by
    simp [extCoordToForm, hy]
  rw [heq, map_smul, formToExt_extToForm]

/-- Local smoothness criterion for rough `p`-forms in arbitrary dimension `d`: around every `x₀`,
either `α` vanishes near `x₀` or `formToExtFrame F p α` is `C^n` at `x₀` in a smooth local
orthonormal frame `F` on an open set `U`. -/
private theorem isSmoothForm_of_local_orthonormal_frame
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {d p : ℕ} {n : WithTop ℕ∞} (hn : n ≤ ∞) {α : RoughForm 𝓘(ℝ, E) M ℝ p}
    (hloc : ∀ x₀ : M, (∀ᶠ y in 𝓝 x₀, α y = 0) ∨
      ∃ (U : Set M) (F : Fin d → (x : M) → TangentSpace 𝓘(ℝ, E) x),
        IsOpen U ∧ x₀ ∈ U ∧ IsLocalFrameOn 𝓘(ℝ, E) E ∞ F U ∧
        (∀ x ∈ U, Orthonormal ℝ (fun i ↦ F i x)) ∧
        ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ExteriorSpace d) n (formToExtFrame F p α) x₀) :
    IsSmoothForm 𝓘(ℝ, E) n α := by
  let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x₀ v
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  rcases hloc x₀ with hzero | ⟨U, F, hU, hx₀, hF, horth, hα_sm⟩
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hzero] with y hy
    simp [hy]
  · have hbase : e.baseSet ∈ 𝓝 x₀ :=
      e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)
    have hU_nhds : U ∈ 𝓝 x₀ := hU.mem_nhds hx₀
    have hcoeff : ∀ (i : Fin p) (a : Fin d),
        ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) n
          (fun y ↦ ⟪F a y, e.symmL ℝ y (v i)⟫_ℝ) x₀ := fun i a ↦ by
      have hFa : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
          (fun y ↦ TotalSpace.mk' E
            (E := fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) y (F a y)) x₀ :=
        (hF.contMDiffOn a).contMDiffAt hU_nhds
      have hvi : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
          (fun y ↦ TotalSpace.mk' E (E := fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) y
            (e.symmL ℝ y (v i))) x₀ := by
        rw [contMDiffAt_section_iff]
        refine (contMDiffAt_const (c := v i)).congr_of_eventuallyEq ?_
        filter_upwards [hbase] with y hy
        change (e ⟨y, e.symmL ℝ y (v i)⟩).2 = v i
        rw [e.symmL_apply hy, e.apply_mk_symm hy]
      have hinner := ContMDiffAt.inner_bundle (IB := 𝓘(ℝ, E)) (F := E)
        (E := fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) hFa hvi
      exact hinner.of_le hn
    have hcoord : ∀ (f : Fin p → Fin d),
        ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) n
          (fun y ↦ α y (fun i ↦ F (f i) y)) x₀ := fun f ↦ by
      by_cases hinj : Function.Injective f
      · let S : Finset (Fin d) := Finset.univ.image f
        have hScard : S.card = p := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        let s₀ : Set.powersetCard (Fin d) p := ⟨S, hScard⟩
        let u := Set.powersetCard.ofFinEmbEquiv.symm s₀
        have hrange : Set.range u = Set.range f := by
          ext a; rw [Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
          change a ∈ S ↔ a ∈ Set.range f
          simp [S]
        have hσ_ex : ∃ σ : Equiv.Perm (Fin p), f = u ∘ σ := by
          have hmem : ∀ i, ∃ j, u j = f i := fun i ↦ by
            have hi : f i ∈ Set.range u := by rw [hrange]; exact Set.mem_range_self i
            exact hi
          choose g hg using hmem
          have hginj : Function.Injective g := fun i₁ i₂ h ↦
            hinj (by rw [← hg i₁, ← hg i₂, h])
          exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj),
            funext fun i ↦ (hg i).symm⟩
        obtain ⟨σ, hσ⟩ := hσ_ex
        have hsm_s : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) n
            (fun y ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              ⟪extBasis s₀.1, formToExtFrame F p α y⟫_ℝ) x₀ :=
          contMDiffAt_const.mul ((innerSL ℝ (extBasis s₀.1)).contDiff.contMDiff.contMDiffAt.comp
            x₀ hα_sm)
        refine hsm_s.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [inner_extBasis_left, formToExtFrame_apply_coord]
        split_ifs with hS
        · rw [hσ]
          have hperm := (α y).toAlternatingMap.map_perm (fun j ↦ F (u j) y) σ
          change α y (fun i ↦ F (u (σ i)) y) =
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * α y (fun j ↦ F (u j) y)
          simpa [Function.comp_def, Units.smul_def, zsmul_eq_mul] using hperm
        · exact False.elim (hS s₀.2)
      · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hinj
        refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ ?_)
        exact ContinuousAlternatingMap.map_eq_zero_of_eq (α y) _ (by simp [hij]) hne
    have hsum_sm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) n
        (fun y ↦ ∑ f : Fin p → Fin d,
          (∏ i : Fin p, ⟪F (f i) y, e.symmL ℝ y (v i)⟫_ℝ) *
            α y (fun i ↦ F (f i) y)) x₀ := by
      have hsum : ∀ (s : Finset (Fin p → Fin d)) (F' : _ → M → ℝ),
          (∀ f ∈ s, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) n (F' f) x₀) →
          ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) n (fun y ↦ ∑ f ∈ s, F' f y) x₀ := by
        intro s F' hF'
        induction s using Finset.induction_on with
        | empty => simpa using contMDiffAt_const
        | insert a s ha ih =>
          exact ((hF' a (by simp)).add (ih fun f hf ↦ hF' f (by simp [hf]))).congr_of_eventuallyEq
            (Eventually.of_forall fun y ↦ Finset.sum_insert (f := fun f ↦ F' f y) ha)
      have hprod : ∀ (s : Finset (Fin p)) (G : Fin p → M → ℝ),
          (∀ i ∈ s, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) n (G i) x₀) →
          ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) n (fun y ↦ ∏ i ∈ s, G i y) x₀ := by
        intro s G hG
        induction s using Finset.induction_on with
        | empty => simpa using contMDiffAt_const
        | insert a s ha ih =>
          exact ((hG a (by simp)).mul (ih fun i hi ↦ hG i (by simp [hi]))).congr_of_eventuallyEq
            (Eventually.of_forall fun y ↦ Finset.prod_insert (f := fun i ↦ G i y) ha)
      exact hsum Finset.univ _ fun f _ ↦
        (hprod Finset.univ _ fun i _ ↦ hcoeff i (f i)).mul (hcoord f)
    refine hsum_sm.congr_of_eventuallyEq ?_
    filter_upwards [hU_nhds] with y hy
    have hv_eq : (e.symmL ℝ y ∘ v) = fun i ↦ ∑ a : Fin d,
        ⟪F a y, e.symmL ℝ y (v i)⟫_ℝ • F a y := funext fun i ↦ by
      simpa only [Function.comp_apply, frameOrthonormalBasis_apply] using
        ((frameOrthonormalBasis hF horth hy).sum_repr' (e.symmL ℝ y (v i))).symm
    conv_lhs => rw [hv_eq]
    rw [ContinuousAlternatingMap.map_sum_finset]
    exact Finset.sum_congr rfl fun f _ ↦ by
      rw [ContinuousAlternatingMap.map_smul_univ]; rfl

/-- `extCoordToForm` produces a global `C^∞` `p`-form whenever `bumpM` is smooth with
`tsupport bumpM ⊆ U`, `coord` is `C^∞` on `U`, and `g` is `C^∞` at every `coord y` (`y ∈ U`). -/
public theorem isSmoothForm_extCoordToForm
    {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {d : ℕ} {U : Set M} (hU : IsOpen U) {F : Fin d → (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hF : IsLocalFrameOn 𝓘(ℝ, E) E ∞ F U) (horth : ∀ x ∈ U, Orthonormal ℝ (fun i ↦ F i x))
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {coord : M → V} (hcoord : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ coord U)
    {bumpM : M → ℝ} (hbump_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ bumpM)
    (hbump_supp : tsupport bumpM ⊆ U) (p : ℕ)
    {g : V → ExteriorSpace d} (hg : ∀ y ∈ U, ContDiffAt ℝ ∞ g (coord y)) :
    IsSmoothForm 𝓘(ℝ, E) ∞ (extCoordToForm hF horth coord bumpM p g) := by
  refine isSmoothForm_of_local_orthonormal_frame (d := d) le_rfl fun x₀ ↦ ?_
  by_cases hx₀ : x₀ ∈ U
  · refine Or.inr ⟨U, F, hU, hx₀, hF, horth, ?_⟩
    have hcd_g : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ExteriorSpace d) ∞ (fun y ↦ g (coord y)) x₀ :=
      (hg x₀ hx₀).contMDiffAt.comp x₀ (hcoord.contMDiffAt (hU.mem_nhds hx₀))
    have hcd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ExteriorSpace d) ∞
        (fun y ↦ bumpM y • extDegProj d p (g (coord y))) x₀ :=
      (hbump_cd x₀).smul ((extDegProj d p).contDiff.contMDiff.contMDiffAt.comp x₀ hcd_g)
    refine hcd.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hx₀] with y hy
    exact formToExtFrame_extCoordToForm hF horth coord bumpM p g hy
  · refine Or.inl ?_
    have hnot : x₀ ∉ tsupport bumpM := fun h ↦ hx₀ (hbump_supp h)
    filter_upwards [(isClosed_tsupport bumpM).isOpen_compl.mem_nhds hnot] with y hy
    have hb0 : bumpM y = 0 := image_eq_zero_of_notMem_tsupport hy
    by_cases hy' : y ∈ U <;> simp [extCoordToForm, hy', hb0]

/-- Local frame expansion of a `p`-form `η` on `U` where `bumpM = 1`. -/
public theorem form_eq_sum_extCoordToForm
    {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {d : ℕ} {U : Set M} {F : Fin d → (x : M) → TangentSpace I x}
    (hF : IsLocalFrameOn I E ∞ F U) (horth : ∀ x ∈ U, Orthonormal ℝ (fun i ↦ F i x))
    (coord : M → V) {bumpM : M → ℝ} (p : ℕ) (η : RoughForm I M ℝ p)
    {y : M} (hy : y ∈ U) (hb1 : bumpM y = 1) :
    η y = ∑ S : Finset (Fin d),
      formToExtFrame F p η y S •
        extCoordToForm hF horth coord bumpM p (fun _ ↦ extBasis S) y := by
  have h1_ext : formToExtFrame F p η y =
      ∑ S : Finset (Fin d), formToExtFrame F p η y S • extBasis S := by
    ext S
    simp_rw [← inner_extBasis_left, inner_sum, real_inner_smul_right, inner_extBasis]
    simp
  have hback : η y = extToForm (frameOrthonormalBasis hF horth hy) p (formToExtFrame F p η y) := by
    rw [formToExtFrame_eq_formToExt hF horth p η hy, extToForm_formToExt]
  conv_lhs => rw [hback, h1_ext, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_smul]
  congr 1
  simp [extCoordToForm, hy, hb1]

end FrameRegularityAndExtension

/-! ### 2. `C^2` extension via second-order Taylor approximation -/

section RoughLaplacianExtension

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

omit [FiniteDimensional ℝ E] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- `mfderiv (extChartAt 𝓘(ℝ, E) x₀).symm` cancels `mfderiv (extChartAt 𝓘(ℝ, E) x₀)`. -/
private theorem mfderiv_extChartAt_symm_comp_extChartAt (x₀ : M) {y : M}
    (hys : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source) (v : TangentSpace 𝓘(ℝ, E) y) :
    mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E))
      (extChartAt 𝓘(ℝ, E) x₀ y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) y v) = v := by
  rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
  have hyt : extChartAt 𝓘(ℝ, E) x₀ y ∈ (extChartAt 𝓘(ℝ, E) x₀).target :=
    (extChartAt 𝓘(ℝ, E) x₀).map_source hys
  have hmd1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
      (extChartAt 𝓘(ℝ, E) x₀ y) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hyt)).mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) y := by
    have hmem : (chartAt E x₀).source ∈ 𝓝 y := by
      rw [← extChartAt_source (I := 𝓘(ℝ, E))]
      exact (isOpen_extChartAt_source x₀).mem_nhds hys
    exact ((contMDiffOn_extChartAt (n := ∞)).contMDiffAt hmem).mdifferentiableAt (by simp)
  have hinv : (extChartAt 𝓘(ℝ, E) x₀).symm ∘ extChartAt 𝓘(ℝ, E) x₀ =ᶠ[𝓝 y] id := by
    filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hys] with w hw
    exact (extChartAt 𝓘(ℝ, E) x₀).left_inv hw
  have hcomp_md := hmd1.hasMFDerivAt.comp y hmd2.hasMFDerivAt
  have hid_md := (hasMFDerivAt_id (I := 𝓘(ℝ, E)) y).congr_of_eventuallyEq_abuse hinv
  have hEq := hasMFDerivAt_unique hcomp_md hid_md
  exact congrArg (fun L ↦ L v) hEq

omit [FiniteDimensional ℝ E] in
private theorem vanish1_extDeriv_of_vanish2 {p : ℕ}
    {η' : E → E [⋀^Fin p]→L[ℝ] ℝ} {z₀ : E}
    (hη'_cd : ContDiffAt ℝ 2 η' z₀)
    (h1 : fderiv ℝ η' z₀ = 0) (h2 : fderiv ℝ (fderiv ℝ η') z₀ = 0) :
    extDeriv η' z₀ = 0 ∧ fderiv ℝ (extDeriv η') z₀ = 0 := by
  have hEq : extDeriv η' = fun z ↦
      ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ (fderiv ℝ η' z) :=
    funext fun _ ↦ rfl
  rw [hEq]
  have h0 : ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ (fderiv ℝ η' z₀) = 0 := by
    rw [h1, map_zero]
  have hd : DifferentiableAt ℝ (fderiv ℝ η') z₀ :=
    (hη'_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfd : fderiv ℝ (fun z ↦
      ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ (fderiv ℝ η' z)) z₀ = 0 := by
    let L : (E →L[ℝ] E [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin (p + 1)]→L[ℝ] ℝ :=
      ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ
    have h := (L.hasFDerivAt.comp z₀ hd.hasFDerivAt).fderiv
    change fderiv ℝ (fun z ↦ L (fderiv ℝ η' z)) z₀ = _ at h
    rw [h, h2, ContinuousLinearMap.comp_zero]
  exact ⟨h0, hfd⟩

private theorem extDeriv_eq_zero_of_vanish1 {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {p : ℕ} {η' : E' → E' [⋀^Fin p]→L[ℝ] ℝ} {z₀ : E'}
    (h1 : fderiv ℝ η' z₀ = 0) :
    extDeriv η' z₀ = 0 := by
  change ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E' ℝ (fderiv ℝ η' z₀) = 0
  rw [h1, map_zero]

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Construct a smooth bump function supported in a compact subset of an open set `U` inside a
chart around `x₀` and equal to `1` near `x₀`. -/
private theorem exists_smooth_bump_open {U : Set M} (hU : IsOpen U) {x₀ : M} (hx₀ : x₀ ∈ U) :
    ∃ bumpM : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ bumpM ∧ tsupport bumpM ⊆ U ∧
      bumpM =ᶠ[𝓝 x₀] 1 := by
  let V : Set M := U ∩ (extChartAt 𝓘(ℝ, E) x₀).source
  have hV_open : IsOpen V := hU.inter (isOpen_extChartAt_source x₀)
  have hx₀V : x₀ ∈ V := ⟨hx₀, mem_extChartAt_source x₀⟩
  let φ := extChartAt 𝓘(ℝ, E) x₀
  let z₀ : E := φ x₀
  let imgV : Set E := φ.target ∩ φ.symm ⁻¹' V
  have himgV_open : IsOpen imgV :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀) hV_open
  have hz₀_imgV : z₀ ∈ imgV :=
    ⟨mem_extChartAt_target x₀, by simp [z₀, φ, hx₀V]⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (himgV_open.mem_nhds hz₀_imgV)
  let χ : ContDiffBump z₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
  let bumpM : M → ℝ := Set.indicator V (fun z ↦ χ (φ z))
  have hcb_sub : Metric.closedBall z₀ χ.rOut ⊆ imgV :=
    (Metric.closedBall_subset_ball (by change r / 2 < r; linarith)).trans hr_sub
  have hsupp_sub : tsupport bumpM ⊆ φ.symm '' Metric.closedBall z₀ χ.rOut := by
    have hcomp : IsCompact (φ.symm '' Metric.closedBall z₀ χ.rOut) :=
      (isCompact_closedBall z₀ χ.rOut).image_of_continuousOn
        ((continuousOn_extChartAt_symm x₀).mono (hcb_sub.trans Set.inter_subset_left))
    refine closure_minimal (fun z hz ↦ ?_) hcomp.isClosed
    have hzV : z ∈ V := by
      by_contra hnot
      exact hz (Set.indicator_of_notMem hnot _)
    have hχ_ne : χ (φ z) ≠ 0 := fun h0 ↦ hz (by simp [bumpM, Set.indicator_of_mem hzV, h0])
    have hmem_ball : φ z ∈ Metric.ball z₀ χ.rOut :=
      χ.support_eq ▸ Function.mem_support.mpr hχ_ne
    exact ⟨φ z, Metric.ball_subset_closedBall hmem_ball, φ.left_inv hzV.2⟩
  have hsupp_U : tsupport bumpM ⊆ U :=
    hsupp_sub.trans fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ (hcb_sub hu).2.1
  have hφ_cd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ V :=
    contMDiffOn_extChartAt.mono (Set.inter_subset_right.trans (by rw [extChartAt_source]))
  have hcd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ bumpM := fun z ↦ by
    by_cases hz : z ∈ V
    · have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y ↦ χ (φ y)) z :=
        (χ.contDiff.contMDiff.contMDiffAt).comp z (hφ_cd.contMDiffAt (hV_open.mem_nhds hz))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hV_open.mem_nhds hz] with y hy
      exact Set.indicator_of_mem hy _
    · have hnot : z ∉ tsupport bumpM := fun h ↦
        hz (hsupp_sub h |> fun ⟨u, hu, hEq⟩ ↦ hEq ▸ (hcb_sub hu).2)
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport bumpM).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
  have hev1 : bumpM =ᶠ[𝓝 x₀] 1 := by
    have hcont : ContinuousAt φ x₀ := (hφ_cd.contMDiffAt (hV_open.mem_nhds hx₀V)).continuousAt
    have hpre : φ ⁻¹' Metric.ball z₀ χ.rIn ∈ 𝓝 x₀ :=
      hcont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self χ.rIn_pos))
    filter_upwards [hV_open.mem_nhds hx₀V, hpre] with y hy hyb
    simp only [bumpM, Set.indicator_of_mem hy, Pi.one_apply]
    exact χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hyb)
  exact ⟨bumpM, hcd, hsupp_U, hev1⟩

private theorem vanish1_hodgeStar_inChartAt
    {d : ℕ} {U : Set M} (hU : IsOpen U)
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin d))
    {F : Fin d → (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hF : IsLocalFrameOn 𝓘(ℝ, E) E ∞ F U) (horth : ∀ x ∈ U, Orthonormal ℝ (fun i ↦ F i x))
    {x₀ : M} (hx₀ : x₀ ∈ U) {p l : ℕ} (hpl : p + l = d)
    {η : RoughForm 𝓘(ℝ, E) M ℝ p} (hη : IsSmoothForm 𝓘(ℝ, E) 1 η)
    (h0 : η.inChartAt x₀ (extChartAt 𝓘(ℝ, E) x₀ x₀) = 0)
    (h1 : fderiv ℝ (η.inChartAt x₀) (extChartAt 𝓘(ℝ, E) x₀ x₀) = 0) :
    (RoughForm.hodgeStar o hpl η).inChartAt x₀ (extChartAt 𝓘(ℝ, E) x₀ x₀) = 0 ∧
      fderiv ℝ ((RoughForm.hodgeStar o hpl η).inChartAt x₀)
        (extChartAt 𝓘(ℝ, E) x₀ x₀) = 0 := by
  let _ : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold 𝓘(ℝ, E) ((1 : WithTop ℕ∞) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold 𝓘(ℝ, E) ((∞ : WithTop ℕ∞) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let z₀ : E := extChartAt 𝓘(ℝ, E) x₀ x₀
  have hz₀_int : z₀ ∈ interior (extChartAt 𝓘(ℝ, E) x₀).target := by
    rw [IsOpen.interior_eq (isOpen_extChartAt_target x₀)]
    exact mem_extChartAt_target x₀
  let V : Set M := U ∩ (extChartAt 𝓘(ℝ, E) x₀).source
  have hV_open : IsOpen V := hU.inter (isOpen_extChartAt_source x₀)
  have hx₀V : x₀ ∈ V := ⟨hx₀, mem_extChartAt_source x₀⟩
  have hFV : IsLocalFrameOn 𝓘(ℝ, E) E ∞ F V := hF.mono Set.inter_subset_left
  have horthV : ∀ x ∈ V, Orthonormal ℝ (fun i ↦ F i x) := fun x hx ↦ horth x hx.1
  have hφ_cd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) x₀) V :=
    contMDiffOn_extChartAt.mono (Set.inter_subset_right.trans (by rw [extChartAt_source]))
  obtain ⟨bumpM, hbump_cd, hbump_supp, hbump_ev1⟩ :=
    exists_smooth_bump_open (E := E) hV_open hx₀V
  let eForm : Finset (Fin d) → RoughForm 𝓘(ℝ, E) M ℝ p :=
    fun S ↦ extCoordToForm hFV horthV (extChartAt 𝓘(ℝ, E) x₀) bumpM p (fun _ ↦ extBasis S)
  have heForm_sm : ∀ S, IsSmoothForm 𝓘(ℝ, E) ∞ (eForm S) := fun S ↦
    isSmoothForm_extCoordToForm hV_open hFV horthV hφ_cd hbump_cd hbump_supp p
      fun _ _ ↦ contDiffAt_const
  have hstar_eForm_sm : ∀ S, IsSmoothForm 𝓘(ℝ, E) ∞ (RoughForm.hodgeStar o hpl (eForm S)) :=
    fun S ↦ (heForm_sm S).hodgeStar o hpl
  have hη_exp : ∀ᶠ y in 𝓝 x₀,
      RoughForm.hodgeStar o hpl η y =
        ∑ S : Finset (Fin d),
          formToExtFrame F p η y S • RoughForm.hodgeStar o hpl (eForm S) y := by
    filter_upwards [hV_open.mem_nhds hx₀V, hbump_ev1] with y hy hb1
    rw [RoughForm.hodgeStar_apply,
      form_eq_sum_extCoordToForm hFV horthV (extChartAt 𝓘(ℝ, E) x₀) p η hy hb1, map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [map_smul, RoughForm.hodgeStar_apply]
  have hsymm_cont : ContinuousAt (extChartAt 𝓘(ℝ, E) x₀).symm z₀ :=
    (continuousOn_extChartAt_symm x₀).continuousAt
      ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))
  have hsymm_z₀ : (extChartAt 𝓘(ℝ, E) x₀).symm z₀ = x₀ :=
    (extChartAt 𝓘(ℝ, E) x₀).left_inv (mem_extChartAt_source x₀)
  have hstar_inChart : (RoughForm.hodgeStar o hpl η).inChartAt x₀ =ᶠ[𝓝 z₀]
      fun z ↦ ∑ S : Finset (Fin d),
        formToExtFrame F p η ((extChartAt 𝓘(ℝ, E) x₀).symm z) S •
          (RoughForm.hodgeStar o hpl (eForm S)).inChartAt x₀ z := by
    filter_upwards [hsymm_cont.preimage_mem_nhds (hsymm_z₀ ▸ hη_exp)] with z hz
    ext v
    rw [RoughForm.inChartAt_apply, hz]
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      RoughForm.inChartAt_apply, smul_eq_mul]
  let c : Finset (Fin d) → E → ℝ := fun S z ↦
    formToExtFrame F p η ((extChartAt 𝓘(ℝ, E) x₀).symm z) S
  have hc_vanish : ∀ S : Finset (Fin d),
      DifferentiableAt ℝ (c S) z₀ ∧ c S z₀ = 0 ∧ fderiv ℝ (c S) z₀ = 0 := fun S ↦ by
    by_cases hcard : S.card = p
    · let u_S := Set.powersetCard.ofFinEmbEquiv.symm ⟨S, hcard⟩
      let w : Fin p → E → E := fun j z ↦
        mvfderiv 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) ((extChartAt 𝓘(ℝ, E) x₀).symm z)
          (F (u_S j) ((extChartAt 𝓘(ℝ, E) x₀).symm z))
      have hw_cd : ∀ j : Fin p, ContDiffAt ℝ ∞ (w j) z₀ := fun j ↦ by
        have hmv : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
            (fun y ↦ mvfderiv 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) y (F (u_S j) y)) V :=
          hφ_cd.contMDiffOn_mvfderiv_apply hV_open
            ((hF.contMDiffOn (u_S j)).mono Set.inter_subset_left) (by simp)
        have hsymm_cd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) x₀).symm z₀ :=
          (contMDiffOn_extChartAt_symm x₀).contMDiffAt
            ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))
        have hmv_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
            (fun y ↦ mvfderiv 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) y (F (u_S j) y))
            ((extChartAt 𝓘(ℝ, E) x₀).symm z₀) := by
          rw [hsymm_z₀]
          exact hmv.contMDiffAt (hV_open.mem_nhds hx₀V)
        exact contMDiffAt_iff_contDiffAt.mp (hmv_at.comp z₀ hsymm_cd)
      have hc_ev : c S =ᶠ[𝓝 z₀] fun z ↦ (η.inChartAt x₀ z) (fun j ↦ w j z) := by
        have hsrc : (extChartAt 𝓘(ℝ, E) x₀).symm ⁻¹' (extChartAt 𝓘(ℝ, E) x₀).source ∈ 𝓝 z₀ :=
          hsymm_cont.preimage_mem_nhds
            ((isOpen_extChartAt_source x₀).mem_nhds (hsymm_z₀.symm ▸ mem_extChartAt_source x₀))
        filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀),
          hsrc] with z hzt hzs
        simp only [c, formToExtFrame_apply_coord, hcard, ↓reduceDIte, RoughForm.inChartAt_apply]
        congr 1
        funext j
        have hcomp := mfderiv_extChartAt_symm_comp_extChartAt x₀ hzs
          (F (u_S j) ((extChartAt 𝓘(ℝ, E) x₀).symm z))
        rw [(extChartAt 𝓘(ℝ, E) x₀).right_inv hzt] at hcomp
        dsimp only [w]
        rw [mvfderiv_apply_eq_mfderiv_apply]
        exact hcomp.symm
      let B := Module.finBasis ℝ (E [⋀^Fin p]→L[ℝ] ℝ)
      have hη_inChart_d : DifferentiableAt ℝ (η.inChartAt x₀) z₀ :=
        ((hη.contDiffOn_inChartAt_interior_target x₀).contDiffAt
          (isOpen_interior.mem_nhds hz₀_int)).differentiableAt one_ne_zero
      let term : Fin (Module.finrank ℝ (E [⋀^Fin p]→L[ℝ] ℝ)) → E → ℝ := fun b z ↦
        (B.coord b (η.inChartAt x₀ z)) * (B b (fun j ↦ w j z))
      have hterm_eq : (fun z ↦ (η.inChartAt x₀ z) (fun j ↦ w j z)) =
          fun z ↦ ∑ b, term b z := funext fun z ↦ by
        conv_lhs => rw [← B.sum_repr (η.inChartAt x₀ z)]
        simp only [term, Basis.coord_apply, ContinuousAlternatingMap.sum_apply,
          ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      have hterm_v : ∀ b, DifferentiableAt ℝ (term b) z₀ ∧ term b z₀ = 0 ∧
          fderiv ℝ (term b) z₀ = 0 := fun b ↦ by
        let L_b : (E [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (B.coord b)
        have hLb_d : DifferentiableAt ℝ (fun z ↦ L_b (η.inChartAt x₀ z)) z₀ :=
          L_b.differentiableAt.comp z₀ hη_inChart_d
        have hLb0 : L_b (η.inChartAt x₀ z₀) = 0 := by rw [h0, map_zero]
        have hLb1 : fderiv ℝ (fun z ↦ L_b (η.inChartAt x₀ z)) z₀ = 0 := by
          have h := (L_b.hasFDerivAt.comp z₀ hη_inChart_d.hasFDerivAt).fderiv
          change fderiv ℝ (fun z ↦ L_b (η.inChartAt x₀ z)) z₀ = _ at h
          rw [h, h1, ContinuousLinearMap.comp_zero]
        have hBb_d : DifferentiableAt ℝ (fun z ↦ B b (fun j ↦ w j z)) z₀ := by
          have hw_d : DifferentiableAt ℝ (fun z ↦ fun j ↦ w j z) z₀ :=
            differentiableAt_pi.mpr fun j ↦ (hw_cd j).differentiableAt (by simp)
          exact (((B b).contDiff (n := 1)).differentiable one_ne_zero _).comp z₀ hw_d
        have hv := vanish1_smul hLb_d hBb_d hLb0 hLb1
        exact ⟨hLb_d.smul hBb_d, hv.1, hv.2⟩
      have hsum_v := vanish1_sum (s := Finset.univ) (fun b _ ↦ (hterm_v b).1)
        (fun b _ ↦ (hterm_v b).2.1) (fun b _ ↦ (hterm_v b).2.2)
      have hsum_d : DifferentiableAt ℝ (fun z ↦ ∑ b, term b z) z₀ :=
        DifferentiableAt.fun_sum fun b _ ↦ (hterm_v b).1
      have h0_eq : (η.inChartAt x₀ z₀) (fun j ↦ w j z₀) = ∑ b, term b z₀ := congrFun hterm_eq z₀
      have h1_eq : fderiv ℝ (fun z ↦ (η.inChartAt x₀ z) (fun j ↦ w j z)) z₀ = 0 := by
        rw [hterm_eq]; exact hsum_v.2
      exact ⟨(hterm_eq ▸ hsum_d).congr_of_eventuallyEq hc_ev,
        by rw [hc_ev.self_of_nhds]; dsimp only; rw [h0_eq]; exact hsum_v.1,
        by rw [hc_ev.fderiv_eq]; exact h1_eq⟩
    · have hc0 : c S = 0 := funext fun z ↦ by
        simp [c, formToExtFrame_apply_coord, hcard]
      rw [hc0]
      exact ⟨differentiableAt_const 0, rfl, by simp⟩
  have hterm_s : ∀ S : Finset (Fin d),
      DifferentiableAt ℝ (fun z ↦ c S z • (RoughForm.hodgeStar o hpl (eForm S)).inChartAt x₀ z)
        z₀ ∧
      c S z₀ • (RoughForm.hodgeStar o hpl (eForm S)).inChartAt x₀ z₀ = 0 ∧
      fderiv ℝ (fun z ↦ c S z • (RoughForm.hodgeStar o hpl (eForm S)).inChartAt x₀ z) z₀ = 0 :=
    fun S ↦ by
      have he_d : DifferentiableAt ℝ ((RoughForm.hodgeStar o hpl (eForm S)).inChartAt x₀) z₀ :=
        (((hstar_eForm_sm S).contDiffOn_inChartAt_interior_target x₀).contDiffAt
          (isOpen_interior.mem_nhds hz₀_int)).differentiableAt (by simp)
      have hv := vanish1_smul (hc_vanish S).1 he_d (hc_vanish S).2.1 (hc_vanish S).2.2
      exact ⟨(hc_vanish S).1.smul he_d, hv.1, hv.2⟩
  have hsum_all := vanish1_sum (s := Finset.univ)
    (fun S _ ↦ (hterm_s S).1) (fun S _ ↦ (hterm_s S).2.1) (fun S _ ↦ (hterm_s S).2.2)
  exact ⟨by rw [hstar_inChart.self_of_nhds]; exact hsum_all.1,
    by rw [hstar_inChart.fderiv_eq]; exact hsum_all.2⟩

private theorem roughHodgeLaplacian_eq_zero_of_vanish2_frame
    {d : ℕ} {U : Set M} (hU : IsOpen U)
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin d))
    {F : Fin d → (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hF : IsLocalFrameOn 𝓘(ℝ, E) E ∞ F U) (horth : ∀ x ∈ U, Orthonormal ℝ (fun i ↦ F i x))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {coord : M → V} {inv : V → M} {coordU : Set V}
    (hcoordU : IsOpen coordU) (hcoord_cd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ coord U)
    (hinv_cd : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ inv coordU)
    (hinv_mem : ∀ u ∈ coordU, inv u ∈ U)
    (hinv_coord : ∀ y ∈ U, inv (coord y) = y)
    {x₀ : M} (hx₀ : x₀ ∈ U) (hx₀_c : coord x₀ ∈ coordU)
    {p l : ℕ} (hpl : p + 1 + (l + 1) = d)
    {γ : RoughForm 𝓘(ℝ, E) M ℝ (p + 1)} (hγ : IsSmoothForm 𝓘(ℝ, E) 2 γ)
    (h0 : formToExtFrame F (p + 1) γ (inv (coord x₀)) = 0)
    (h1 : fderiv ℝ (formToExtFrame F (p + 1) γ ∘ inv) (coord x₀) = 0)
    (h2 : fderiv ℝ (fderiv ℝ (formToExtFrame F (p + 1) γ ∘ inv)) (coord x₀) = 0) :
    roughHodgeLaplacian o hpl γ x₀ = 0 := by
  let _ : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold 𝓘(ℝ, E) ((2 : WithTop ℕ∞) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold 𝓘(ℝ, E) ((1 : WithTop ℕ∞) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold 𝓘(ℝ, E) ((∞ : WithTop ℕ∞) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let z₀ : E := extChartAt 𝓘(ℝ, E) x₀ x₀
  have hz₀_int : z₀ ∈ interior (extChartAt 𝓘(ℝ, E) x₀).target := by
    rw [IsOpen.interior_eq (isOpen_extChartAt_target x₀)]
    exact mem_extChartAt_target x₀
  have hsymm_cont : ContinuousAt (extChartAt 𝓘(ℝ, E) x₀).symm z₀ :=
    (continuousOn_extChartAt_symm x₀).continuousAt
      ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))
  have hsymm_z₀ : (extChartAt 𝓘(ℝ, E) x₀).symm z₀ = x₀ :=
    (extChartAt 𝓘(ℝ, E) x₀).left_inv (mem_extChartAt_source x₀)
  obtain ⟨bumpM, hbump_cd, hbump_supp, hbump_ev1⟩ := exists_smooth_bump_open (E := E) hU hx₀
  let eForm : Finset (Fin d) → RoughForm 𝓘(ℝ, E) M ℝ (p + 1) :=
    fun S ↦ extCoordToForm hF horth coord bumpM (p + 1) (fun _ ↦ extBasis S)
  have heForm_sm : ∀ S, IsSmoothForm 𝓘(ℝ, E) ∞ (eForm S) := fun S ↦
    isSmoothForm_extCoordToForm hU hF horth hcoord_cd hbump_cd hbump_supp (p + 1)
      fun _ _ ↦ contDiffAt_const
  let ψ : E → V := fun z ↦ coord ((extChartAt 𝓘(ℝ, E) x₀).symm z)
  have hψ_z₀ : ψ z₀ = coord x₀ := by dsimp only [ψ]; rw [hsymm_z₀]
  have hψ_cd : ContDiffAt ℝ 2 ψ z₀ := by
    have h1_cd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ coord ((extChartAt 𝓘(ℝ, E) x₀).symm z₀) := by
      rw [hsymm_z₀]
      exact hcoord_cd.contMDiffAt (hU.mem_nhds hx₀)
    have h2_cd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) x₀).symm z₀ :=
      (contMDiffOn_extChartAt_symm x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))
    exact (contMDiffAt_iff_contDiffAt.mp (h1_cd.comp z₀ h2_cd)).of_le (by simp)
  let fγ : V → ExteriorSpace d := formToExtFrame F (p + 1) γ ∘ inv
  have hfγ_cd : ContDiffAt ℝ 2 fγ (coord x₀) := by
    have h1_m := contMDiffOn_formToExtFrame_of_isSmoothForm (fun i ↦ hF.contMDiffOn i)
      (by simp) hγ
    have h2_m := h1_m.comp (hinv_cd.of_le (by simp)) hinv_mem
    exact (contMDiffOn_iff_contDiffOn.mp h2_m).contDiffAt (hcoordU.mem_nhds hx₀_c)
  have hcoord_v2 : ∀ S : Finset (Fin d),
      ContDiffAt ℝ 2 (fun z ↦ fγ (ψ z) S) z₀ ∧ fγ (ψ z₀) S = 0 ∧
      fderiv ℝ (fun z ↦ fγ (ψ z) S) z₀ = 0 ∧
      fderiv ℝ (fderiv ℝ (fun z ↦ fγ (ψ z) S)) z₀ = 0 := fun S ↦ by
    let projS : ExteriorSpace d →L[ℝ] ℝ := innerSL ℝ (extBasis S)
    have hproj_eq : ∀ v : ExteriorSpace d, projS v = v S := fun v ↦ by
      simp [projS, inner_extBasis_left]
    have hS_cd : ContDiffAt ℝ 2 (projS ∘ fγ) (ψ z₀) :=
      (projS.contDiff (n := 2)).contDiffAt.comp (ψ z₀) (hψ_z₀.symm ▸ hfγ_cd)
    have hS0 : (projS ∘ fγ) (ψ z₀) = 0 := by simp [Function.comp_apply, hψ_z₀, fγ, h0]
    have hS1 : fderiv ℝ (projS ∘ fγ) (ψ z₀) = 0 := by
      rw [hψ_z₀, (projS.hasFDerivAt.comp (coord x₀)
        (hfγ_cd.differentiableAt (by norm_num)).hasFDerivAt).fderiv, h1,
        ContinuousLinearMap.comp_zero]
    have hS2 : fderiv ℝ (fderiv ℝ (projS ∘ fγ)) (ψ z₀) = 0 := by
      obtain ⟨U₁, hU₁_nhds, hU₁_cd⟩ := hfγ_cd.contDiffOn le_rfl (by simp)
      obtain ⟨W, hW_sub, hW_open, huW⟩ := mem_nhds_iff.mp hU₁_nhds
      have hfev : fderiv ℝ (projS ∘ fγ) =ᶠ[𝓝 (coord x₀)]
          fun u ↦ projS.comp (fderiv ℝ fγ u) := by
        filter_upwards [hW_open.mem_nhds huW] with u hu
        have hd := ((hU₁_cd.mono hW_sub).contDiffAt (hW_open.mem_nhds hu)).differentiableAt
          (by norm_num)
        exact (projS.hasFDerivAt.comp u hd.hasFDerivAt).fderiv
      rw [hψ_z₀, hfev.fderiv_eq]
      let Lcomp := ContinuousLinearMap.compL ℝ V (ExteriorSpace d) ℝ projS
      have hd' : DifferentiableAt ℝ (fderiv ℝ fγ) (coord x₀) :=
        (hfγ_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have hfd := (Lcomp.hasFDerivAt.comp (coord x₀) hd'.hasFDerivAt).fderiv
      change fderiv ℝ (fun u ↦ projS.comp (fderiv ℝ fγ u)) (coord x₀) = _ at hfd
      rw [hfd, h2, ContinuousLinearMap.comp_zero]
    have hc2 := vanish2_comp hS_cd hψ_cd hS0 hS1 hS2
    have hEq_S : (fun z ↦ fγ (ψ z) S) = (projS ∘ fγ) ∘ ψ := funext fun z ↦ (hproj_eq _).symm
    rw [hEq_S]
    exact ⟨hS_cd.comp z₀ hψ_cd, by rw [← hproj_eq]; exact hc2.1, hc2.2.1, hc2.2.2⟩
  have hγ_exp : ∀ᶠ y in 𝓝 x₀,
      γ y = ∑ S : Finset (Fin d), formToExtFrame F (p + 1) γ y S • eForm S y := by
    filter_upwards [hU.mem_nhds hx₀, hbump_ev1] with y hy hb1
    exact form_eq_sum_extCoordToForm hF horth coord (p + 1) γ hy hb1
  have hvanish_del_d : ∀ {q r : ℕ} (hqr : q + 1 + r = d)
      (β' : RoughForm 𝓘(ℝ, E) M ℝ q) (hβ' : IsSmoothForm 𝓘(ℝ, E) 2 β')
      (gForm : Finset (Fin d) → RoughForm 𝓘(ℝ, E) M ℝ q)
      (hg_sm : ∀ S, IsSmoothForm 𝓘(ℝ, E) ∞ (gForm S))
      (hexp : ∀ᶠ y in 𝓝 x₀, β' y = ∑ S : Finset (Fin d),
        formToExtFrame F (p + 1) γ y S • gForm S y),
      mextDeriv (RoughForm.hodgeStar o hqr (mextDeriv β')) x₀ = 0 :=
    fun {q r} hqr β' hβ' gForm hg_sm hexp ↦ by
    have hfr_pre : (extChartAt 𝓘(ℝ, E) x₀).symm ⁻¹' U ∈ 𝓝 z₀ :=
      hsymm_cont.preimage_mem_nhds (hU.mem_nhds (hsymm_z₀.symm ▸ hx₀))
    have hβ'_inChart : β'.inChartAt x₀ =ᶠ[𝓝 z₀]
        fun z ↦ ∑ S : Finset (Fin d), fγ (ψ z) S • (gForm S).inChartAt x₀ z := by
      filter_upwards [hsymm_cont.preimage_mem_nhds (hsymm_z₀ ▸ hexp), hfr_pre] with z hz hzfr
      ext v
      rw [RoughForm.inChartAt_apply, hz]
      simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
        RoughForm.inChartAt_apply, smul_eq_mul, fγ, ψ, Function.comp_apply,
        hinv_coord _ hzfr]
    have hterm_v2 : ∀ S : Finset (Fin d),
        ContDiffAt ℝ 2 (fun z ↦ fγ (ψ z) S • (gForm S).inChartAt x₀ z) z₀ ∧
        fγ (ψ z₀) S • (gForm S).inChartAt x₀ z₀ = 0 ∧
        fderiv ℝ (fun z ↦ fγ (ψ z) S • (gForm S).inChartAt x₀ z) z₀ = 0 ∧
        fderiv ℝ (fderiv ℝ (fun z ↦ fγ (ψ z) S • (gForm S).inChartAt x₀ z)) z₀ = 0 := fun S ↦ by
      have hg_cd : ContDiffAt ℝ 2 ((gForm S).inChartAt x₀) z₀ :=
        ((((hg_sm S).contDiffOn_inChartAt_interior_target x₀).contDiffAt
          (isOpen_interior.mem_nhds hz₀_int))).of_le (by simp)
      have hv := vanish2_smul (hcoord_v2 S).1 hg_cd (hcoord_v2 S).2.1 (hcoord_v2 S).2.2.1
        (hcoord_v2 S).2.2.2
      exact ⟨(hcoord_v2 S).1.smul hg_cd, hv.1, hv.2.1, hv.2.2⟩
    have hsum_v2 := vanish2_sum (s := Finset.univ)
      (fun S _ ↦ (hterm_v2 S).1) (fun S _ ↦ (hterm_v2 S).2.1) (fun S _ ↦ (hterm_v2 S).2.2.1)
      (fun S _ ↦ (hterm_v2 S).2.2.2)
    have hβ'_cd : ContDiffAt ℝ 2 (β'.inChartAt x₀) z₀ :=
      ((hβ'.contDiffOn_inChartAt_interior_target x₀).contDiffAt (isOpen_interior.mem_nhds hz₀_int))
    have hβ'1 : fderiv ℝ (β'.inChartAt x₀) z₀ = 0 := by
      rw [hβ'_inChart.fderiv_eq]; exact hsum_v2.2.1
    have hβ'2 : fderiv ℝ (fderiv ℝ (β'.inChartAt x₀)) z₀ = 0 := by
      have hfev : fderiv ℝ (β'.inChartAt x₀) =ᶠ[𝓝 z₀]
          fderiv ℝ (fun z ↦ ∑ S : Finset (Fin d), fγ (ψ z) S • (gForm S).inChartAt x₀ z) :=
        hβ'_inChart.fderiv
      rw [hfev.fderiv_eq]; exact hsum_v2.2.2
    have hdβ'_sm : IsSmoothForm 𝓘(ℝ, E) 1 (mextDeriv β') :=
      isSmoothForm_mextDeriv (I := 𝓘(ℝ, E)) hβ' (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have hdβ'_ev : (mextDeriv β').inChartAt x₀ =ᶠ[𝓝 z₀] extDeriv (β'.inChartAt x₀) := by
      filter_upwards [isOpen_interior.mem_nhds hz₀_int] with z hz
      exact (hβ'.of_le (by norm_num)).inChartAt_mextDeriv_eq_extDeriv x₀ hz
    have hvd := vanish1_extDeriv_of_vanish2 hβ'_cd hβ'1 hβ'2
    have hst := vanish1_hodgeStar_inChartAt hU o hF horth hx₀ hqr
      hdβ'_sm (by rw [hdβ'_ev.self_of_nhds]; exact hvd.1)
      (by rw [hdβ'_ev.fderiv_eq]; exact hvd.2)
    have hst_sm : IsSmoothForm 𝓘(ℝ, E) 1 (RoughForm.hodgeStar o hqr (mextDeriv β')) :=
      hdβ'_sm.hodgeStar o _
    have hdd_inChart :
        (mextDeriv (RoughForm.hodgeStar o hqr (mextDeriv β'))).inChartAt x₀ z₀ = 0 := by
      rw [hst_sm.inChartAt_mextDeriv_eq_extDeriv x₀ hz₀_int]
      exact extDeriv_eq_zero_of_vanish1 hst.2
    ext v
    let wv : Fin (r + 1) → E :=
      fun j ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x₀ (v j)
    have hmv := RoughForm.inChartAt_apply
      (mextDeriv (RoughForm.hodgeStar o hqr (mextDeriv β'))) x₀ z₀ wv
    rw [hdd_inChart, ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at hmv
    have hcongr : ∀ {y : M} (hy : y = x₀) (u : Fin (r + 1) → TangentSpace 𝓘(ℝ, E) y),
        (∀ j, (u j : E) = (v j : E)) →
        mextDeriv (RoughForm.hodgeStar o hqr (mextDeriv β')) y u =
        mextDeriv (RoughForm.hodgeStar o hqr (mextDeriv β')) x₀ v := by
      rintro _ rfl u hu; congr 1; exact funext hu
    have hEq := hcongr hsymm_z₀
      (fun j ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
        (range 𝓘(ℝ, E)) z₀ (wv j))
      (fun j ↦ mfderiv_extChartAt_symm_comp_extChartAt x₀ (mem_extChartAt_source x₀) (v j))
    rw [hEq] at hmv
    simpa using hmv.symm
  have hstar_γ_exp : ∀ᶠ y in 𝓝 x₀,
      RoughForm.hodgeStar o (by omega : p + 1 + (l + 1) = d) γ y =
        ∑ S : Finset (Fin d), formToExtFrame F (p + 1) γ y S •
          RoughForm.hodgeStar o (by omega : p + 1 + (l + 1) = d) (eForm S) y := by
    filter_upwards [hγ_exp] with y hy
    rw [RoughForm.hodgeStar_apply, hy, map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [map_smul, RoughForm.hodgeStar_apply]
  have h1_dd := hvanish_del_d (by omega : p + 1 + 1 + l = d) γ hγ eForm heForm_sm hγ_exp
  have h2_dd := hvanish_del_d (by omega : l + 1 + 1 + p = d)
    (RoughForm.hodgeStar o hpl γ) (hγ.hodgeStar o hpl)
    (fun S ↦ RoughForm.hodgeStar o hpl (eForm S))
    (fun S ↦ (heForm_sm S).hodgeStar o hpl) hstar_γ_exp
  rw [roughHodgeLaplacian_def, Pi.add_apply]
  have hcod1 : roughCodifferential o (p := p + 1) (l := l) (by omega) (mextDeriv γ) x₀ = 0 := by
    have hinv := congrArg (RoughForm.hodgeStar o (by omega : (l + 1) + (p + 1) = d))
      (hodgeStar_roughCodifferential o (p := p + 1) (l := l) (by omega)
        (by omega : (p + 1) + (l + 1) = d) (mextDeriv γ))
    rw [RoughForm.hodgeStar_hodgeStar, map_smul] at hinv
    have hval := congrFun hinv x₀
    simp only [Pi.smul_apply, RoughForm.hodgeStar_apply] at hval
    rw [h1_dd, map_zero, smul_zero] at hval
    exact (smul_eq_zero.mp hval).resolve_left (pow_ne_zero _ (by norm_num))
  have hcod2 : mextDeriv (roughCodifferential o (p := p) (l := l + 1) hpl γ) x₀ = 0 := by
    have hinv := congrArg (RoughForm.hodgeStar o (by omega : (l + 1 + 1) + p = d))
      (hodgeStar_roughCodifferential o (p := p) (l := l + 1) hpl
        (by omega : p + (l + 1 + 1) = d) γ)
    rw [RoughForm.hodgeStar_hodgeStar, map_smul] at hinv
    have hcod_eq : roughCodifferential o (p := p) (l := l + 1) hpl γ =
        ((-1 : ℝ) ^ ((l + 1 + 1) * p + (p + 1))) •
          RoughForm.hodgeStar o (by omega : (l + 1 + 1) + p = d)
            (mextDeriv (RoughForm.hodgeStar o hpl γ)) := by
      have h2_s := congrArg (fun δ ↦ ((-1 : ℝ) ^ ((l + 1 + 1) * p)) • δ) hinv
      rw [smul_smul, ← pow_add, mul_comm p (l + 1 + 1), ← two_mul, pow_mul, neg_one_sq,
        one_pow, one_smul, smul_smul, ← pow_add] at h2_s
      exact h2_s
    rw [hcod_eq, mextDeriv_smul, Pi.smul_apply, h2_dd, smul_zero]
  rw [hcod1, hcod2, add_zero]

/-- In arbitrary dimension `d`, `frameHodgeLaplacian F (g ∘ coord) x₀` depends only on the 2-jet
`(g (coord x₀), fderiv ℝ g (coord x₀), fderiv ℝ (fderiv ℝ g) (coord x₀))` in any smooth local
chart `(V, coord, inv, coordU)`. -/
private theorem frameHodgeLaplacian_eq_of_chart_jet_eq
    {d : ℕ} {U : Set M} (hU : IsOpen U)
    {F : Fin d → (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hF : IsLocalFrameOn 𝓘(ℝ, E) E ∞ F U)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {coord : M → V} {inv : V → M} {coordU : Set V}
    (hcoordU : IsOpen coordU) (hcoord_cd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ coord U)
    (hinv_cd : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ inv coordU)
    (hinv_mem : ∀ u ∈ coordU, inv u ∈ U)
    (hinv_coord : ∀ y ∈ U, inv (coord y) = y)
    {x₀ : M} (hx₀ : x₀ ∈ U) (hx₀_c : coord x₀ ∈ coordU)
    {g₁ g₂ : V → ExteriorSpace d}
    (hg₁ : ContDiffAt ℝ 2 g₁ (coord x₀)) (hg₂ : ContDiffAt ℝ 2 g₂ (coord x₀))
    (h0 : g₁ (coord x₀) = g₂ (coord x₀))
    (h1 : fderiv ℝ g₁ (coord x₀) = fderiv ℝ g₂ (coord x₀))
    (h2 : fderiv ℝ (fderiv ℝ g₁) (coord x₀) = fderiv ℝ (fderiv ℝ g₂) (coord x₀)) :
    frameHodgeLaplacian F (g₁ ∘ coord) x₀ = frameHodgeLaplacian F (g₂ ∘ coord) x₀ := by
  let u₀ := coord x₀
  have hU_nhds : U ∈ 𝓝 x₀ := hU.mem_nhds hx₀
  have hcoordU_nhds : coordU ∈ 𝓝 u₀ := hcoordU.mem_nhds hx₀_c
  have hcoord_cont : ContinuousAt coord x₀ := (hcoord_cd.contMDiffAt hU_nhds).continuousAt
  let w : Fin d → M → V := fun j z ↦ mvfderiv 𝓘(ℝ, E) coord z (F j z)
  let wu : Fin d → V → V := fun j u ↦ w j (inv u)
  let A : Fin d → V → (ExteriorSpace d →L[ℝ] ExteriorSpace d) := fun j u ↦
    LinearMap.toContinuousLinearMap (soAction (fun p q ↦ frameConn F j p q (inv u)))
  have hwu_diff : ∀ j : Fin d, DifferentiableAt ℝ (wu j) u₀ := fun j ↦ by
    have hmv : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (w j) U :=
      hcoord_cd.contMDiffOn_mvfderiv_apply hU (hF.contMDiffOn j) (by simp)
    have hcomp : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (wu j) u₀ :=
      (hmv.contMDiffAt (hU.mem_nhds (hinv_mem u₀ hx₀_c))).comp u₀
        (hinv_cd.contMDiffAt hcoordU_nhds)
    exact (contMDiffAt_iff_contDiffAt.mp hcomp).differentiableAt (by simp)
  have hA_diff : ∀ j : Fin d, DifferentiableAt ℝ (A j) u₀ := fun j ↦ by
    have hEq : A j = fun u ↦ ∑ p : Fin d, ∑ q : Fin d,
        frameConn F j p q (inv u) •
          LinearMap.toContinuousLinearMap (extWedge p * extContract q) := by
      ext u y S
      simp only [A, soAction_def, LinearMap.sum_apply, LinearMap.smul_apply, sum_apply,
        smul_apply, LinearMap.coe_toContinuousLinearMap']
    rw [hEq]
    refine DifferentiableAt.fun_sum fun p _ ↦ DifferentiableAt.fun_sum fun q _ ↦ ?_
    have hc : ContDiffAt ℝ ∞ (fun u ↦ frameConn F j p q (inv u)) u₀ :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_frameConn hU hF j p q).contMDiffAt
          (hU.mem_nhds (hinv_mem u₀ hx₀_c))).comp u₀ (hinv_cd.contMDiffAt hcoordU_nhds))
    exact (hc.differentiableAt (by simp)).smul_const _
  have hcov1_eq : ∀ j : Fin d,
      frameExtCovDeriv F j (g₁ ∘ coord) x₀ = frameExtCovDeriv F j (g₂ ∘ coord) x₀ := fun j ↦ by
    have hct : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) coord x₀ :=
      (hcoord_cd.contMDiffAt hU_nhds).mdifferentiableAt (by simp)
    rw [frameExtCovDeriv_def, frameExtCovDeriv_def,
      mvfderiv_comp_apply_of_differentiableAt (hg₁.differentiableAt (by norm_num)) hct,
      mvfderiv_comp_apply_of_differentiableAt (hg₂.differentiableAt (by norm_num)) hct,
      Function.comp_apply, Function.comp_apply, h0, h1]
  have hcov2_eq : ∀ i : Fin d,
      frameExtCovDeriv₂ F i i (g₁ ∘ coord) x₀ = frameExtCovDeriv₂ F i i (g₂ ∘ coord) x₀ :=
    fun i ↦ by
    let G : (V → ExteriorSpace d) → V → ExteriorSpace d := fun g u ↦
      fderiv ℝ g u (wu i u) + A i u (g u)
    have hwu_eval : ∀ z ∈ U, wu i (coord z) = mvfderiv 𝓘(ℝ, E) coord z (F i z) := fun z hz ↦ by
      have hcongr : ∀ {y : M}, y = z →
          mvfderiv 𝓘(ℝ, E) coord y (F i y) = mvfderiv 𝓘(ℝ, E) coord z (F i z) := by
        rintro _ rfl; rfl
      exact hcongr (hinv_coord z hz)
    have hG_ev : ∀ (g : V → ExteriorSpace d), ContDiffAt ℝ 2 g u₀ →
        frameExtCovDeriv F i (g ∘ coord) =ᶠ[𝓝 x₀] G g ∘ coord := fun g hg ↦ by
      obtain ⟨W₀, hW₀_nhds, hW₀_cd⟩ := hg.contDiffOn le_rfl (by simp)
      obtain ⟨W, hW_sub, hW_open, huW⟩ := mem_nhds_iff.mp (Filter.inter_mem hW₀_nhds hcoordU_nhds)
      have hpre : coord ⁻¹' W ∈ 𝓝 x₀ := hcoord_cont.preimage_mem_nhds (hW_open.mem_nhds huW)
      filter_upwards [hU_nhds, hpre] with z hz hzW
      have hct : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) coord z :=
        (hcoord_cd.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp)
      have hdg : DifferentiableAt ℝ g (coord z) :=
        ((hW₀_cd.mono (hW_sub.trans Set.inter_subset_left)).contDiffAt
          (hW_open.mem_nhds hzW)).differentiableAt (by norm_num)
      rw [frameExtCovDeriv_def, mvfderiv_comp_apply_of_differentiableAt hdg hct]
      simp only [G, A, Function.comp_apply, hinv_coord z hz, hwu_eval z hz]
      rfl
    have hG_fderiv : ∀ (g : V → ExteriorSpace d), ContDiffAt ℝ 2 g u₀ →
        DifferentiableAt ℝ (G g) u₀ ∧
        fderiv ℝ (G g) u₀ (wu i u₀) =
          fderiv ℝ (fderiv ℝ g) u₀ (wu i u₀) (wu i u₀) +
          fderiv ℝ g u₀ (fderiv ℝ (wu i) u₀ (wu i u₀)) +
          fderiv ℝ (A i) u₀ (wu i u₀) (g u₀) +
          A i u₀ (fderiv ℝ g u₀ (wu i u₀)) := fun g hg ↦ by
      have hdg : DifferentiableAt ℝ g u₀ := hg.differentiableAt (by norm_num)
      have hddg : DifferentiableAt ℝ (fderiv ℝ g) u₀ :=
        (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have h12 := (hddg.hasFDerivAt.clm_apply (hwu_diff i).hasFDerivAt).add
        ((hA_diff i).hasFDerivAt.clm_apply hdg.hasFDerivAt)
      refine ⟨h12.differentiableAt, ?_⟩
      have hfd12 := h12.fderiv
      change fderiv ℝ (G g) u₀ = _ at hfd12
      rw [hfd12]
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
      abel
    have hct₀ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) coord x₀ :=
      (hcoord_cd.contMDiffAt hU_nhds).mdifferentiableAt (by simp)
    have hwi_eq : mvfderiv 𝓘(ℝ, E) coord x₀ (F i x₀) = wu i u₀ :=
      (hwu_eval x₀ hx₀).symm
    have hstep : ∀ (g : V → ExteriorSpace d), ContDiffAt ℝ 2 g u₀ →
        frameExtCovDeriv F i (frameExtCovDeriv F i (g ∘ coord)) x₀ =
          fderiv ℝ (fderiv ℝ g) u₀ (wu i u₀) (wu i u₀) +
          fderiv ℝ g u₀ (fderiv ℝ (wu i) u₀ (wu i u₀)) +
          fderiv ℝ (A i) u₀ (wu i u₀) (g u₀) +
          A i u₀ (fderiv ℝ g u₀ (wu i u₀)) +
          A i u₀ (fderiv ℝ g u₀ (wu i u₀) + A i u₀ (g u₀)) := fun g hg ↦ by
      rw [frameExtCovDeriv_congr F i (hG_ev g hg), frameExtCovDeriv_def,
        mvfderiv_comp_apply_of_differentiableAt (hG_fderiv g hg).1 hct₀,
        hwi_eq, (hG_fderiv g hg).2, Function.comp_apply]
      have hso : soAction (fun p q ↦ frameConn F i p q x₀) (G g u₀) =
          A i u₀ (fderiv ℝ g u₀ (wu i u₀) + A i u₀ (g u₀)) := by
        simp only [A, u₀, hinv_coord x₀ hx₀, G]
        rfl
      rw [hso]
    rw [frameExtCovDeriv₂_def, frameExtCovDeriv₂_def, hstep g₁ hg₁, hstep g₂ hg₂, h0, h1, h2]
    congr 1
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hcov1_eq p]
  rw [frameHodgeLaplacian_def, frameHodgeLaplacian_def, frameRoughLaplacian_def,
    frameRoughLaplacian_def, Function.comp_apply, Function.comp_apply, h0]
  congr 2
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ hcov2_eq i

/-- **General `C^2` extension of the frame Weitzenböck identity** in arbitrary dimension `d` and
arbitrary interior degree `p + 1` (`p + 1 + (l + 1) = d`): if the identity holds at `x₀` for all
`C^∞` `(p + 1)`-forms, then it extends to all `C^2` `(p + 1)`-forms (`IsSmoothForm 𝓘(ℝ, E) 2`). -/
public theorem formToExtFrame_roughHodgeLaplacian_of_isSmoothForm_two_of_smooth
    {d : ℕ} {U : Set M} (hU : IsOpen U)
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin d))
    {F : Fin d → (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hF : IsLocalFrameOn 𝓘(ℝ, E) E ∞ F U) (horth : ∀ x ∈ U, Orthonormal ℝ (fun i ↦ F i x))
    {p l : ℕ} (hpl : p + 1 + (l + 1) = d) {x₀ : M} (hx₀ : x₀ ∈ U)
    (hsmooth : ∀ β : RoughForm 𝓘(ℝ, E) M ℝ (p + 1), IsSmoothForm 𝓘(ℝ, E) ∞ β →
      formToExtFrame F (p + 1) (roughHodgeLaplacian o hpl β) x₀ =
        frameHodgeLaplacian F (formToExtFrame F (p + 1) β) x₀)
    {α : RoughForm 𝓘(ℝ, E) M ℝ (p + 1)} (hα : IsSmoothForm 𝓘(ℝ, E) 2 α) :
    formToExtFrame F (p + 1) (roughHodgeLaplacian o hpl α) x₀ =
      frameHodgeLaplacian F (formToExtFrame F (p + 1) α) x₀ := by
  let _ : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (n := ∞) (by simp)
  let V : Set M := U ∩ (extChartAt 𝓘(ℝ, E) x₀).source
  have hV_open : IsOpen V := hU.inter (isOpen_extChartAt_source x₀)
  have hx₀V : x₀ ∈ V := ⟨hx₀, mem_extChartAt_source x₀⟩
  have hFV : IsLocalFrameOn 𝓘(ℝ, E) E ∞ F V := hF.mono Set.inter_subset_left
  have horthV : ∀ x ∈ V, Orthonormal ℝ (fun i ↦ F i x) := fun x hx ↦ horth x hx.1
  let φ := extChartAt 𝓘(ℝ, E) x₀
  let coord : M → E := φ
  let inv : E → M := φ.symm
  let coordU : Set E := φ.target ∩ φ.symm ⁻¹' V
  have hcoordU_open : IsOpen coordU :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀) hV_open
  have hx₀_c : coord x₀ ∈ coordU :=
    ⟨mem_extChartAt_target x₀, by simp [coord, φ, hx₀V]⟩
  have hcoord_cd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ coord V :=
    contMDiffOn_extChartAt.mono (Set.inter_subset_right.trans (by rw [extChartAt_source]))
  have hinv_cd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ inv coordU :=
    (contMDiffOn_extChartAt_symm x₀).mono Set.inter_subset_left
  have hinv_mem : ∀ u ∈ coordU, inv u ∈ V := fun _ hu ↦ hu.2
  have hcoord_inv : ∀ u ∈ coordU, coord (inv u) = u := fun _ hu ↦ φ.right_inv hu.1
  have hinv_coord : ∀ y ∈ V, inv (coord y) = y := fun _ hy ↦ φ.left_inv hy.2
  let u₀ : E := coord x₀
  let f : E → ExteriorSpace d := formToExtFrame F (p + 1) α ∘ inv
  have hf_cdOn : ContDiffOn ℝ 2 f coordU := by
    have h1 := contMDiffOn_formToExtFrame_of_isSmoothForm (fun i ↦ hFV.contMDiffOn i)
      (by simp) hα
    exact contMDiffOn_iff_contDiffOn.mp (h1.comp (hinv_cd.of_le (by simp)) hinv_mem)
  have hf_cd : ContDiffAt ℝ 2 f u₀ := hf_cdOn.contDiffAt (hcoordU_open.mem_nhds hx₀_c)
  let A₁ := fderiv ℝ f u₀
  let B₂ := fderiv ℝ (fderiv ℝ f) u₀
  have hB₂_symm : ∀ v w, B₂ v w = B₂ w v := hf_cd.isSymmSndFDerivAt (by simp)
  let tay : E → ExteriorSpace d := fun u ↦
    f u₀ + A₁ (u - u₀) + (1 / 2 : ℝ) • B₂ (u - u₀) (u - u₀)
  have htay_cd : ContDiff ℝ ∞ tay := by
    have hsub : ContDiff ℝ ∞ (fun u : E ↦ u - u₀) := contDiff_id.sub contDiff_const
    have hlin : ContDiff ℝ ∞ (fun u ↦ A₁ (u - u₀)) := A₁.contDiff.comp hsub
    have hquad : ContDiff ℝ ∞ (fun u ↦ B₂ (u - u₀) (u - u₀)) :=
      (B₂.contDiff.comp hsub).clm_apply hsub
    exact (contDiff_const.add hlin).add (hquad.const_smul (1 / 2 : ℝ))
  have htay_0 : tay u₀ = f u₀ := by simp [tay]
  have htay_fderiv_eq : ∀ u, fderiv ℝ tay u =
      A₁ + ContinuousLinearMap.flip B₂ (u - u₀) := fun u ↦ by
    have hsub : HasFDerivAt (fun w : E ↦ w - u₀) (ContinuousLinearMap.id ℝ _) u :=
      (hasFDerivAt_id u).sub_const u₀
    have hlin : HasFDerivAt (fun w ↦ A₁ (w - u₀)) A₁ u := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using A₁.hasFDerivAt.comp u hsub
    have hq_raw : HasFDerivAt (fun w ↦ B₂ (w - u₀) (w - u₀))
        ((B₂ (u - u₀)) + ContinuousLinearMap.flip B₂ (u - u₀)) u := by
      have h := (B₂.hasFDerivAt.comp u hsub).clm_apply hsub
      have hder : (⇑B₂ ∘ fun w ↦ w - u₀) u ∘L ContinuousLinearMap.id ℝ _ +
          (B₂ ∘L ContinuousLinearMap.id ℝ _).flip (u - u₀) =
          B₂ (u - u₀) + ContinuousLinearMap.flip B₂ (u - u₀) := by
        ext v; simp
      rw [hder] at h
      exact h
    have hq_symm : (B₂ (u - u₀)) + ContinuousLinearMap.flip B₂ (u - u₀) =
        (2 : ℝ) • ContinuousLinearMap.flip B₂ (u - u₀) := by
      ext v; simp [hB₂_symm, two_smul]
    rw [hq_symm] at hq_raw
    have hq : HasFDerivAt (fun w ↦ (1 / 2 : ℝ) • B₂ (w - u₀) (w - u₀))
        (ContinuousLinearMap.flip B₂ (u - u₀)) u := by
      have h := hq_raw.const_smul (1 / 2 : ℝ)
      have hder : (1 / 2 : ℝ) • ((2 : ℝ) • ContinuousLinearMap.flip B₂ (u - u₀)) =
          ContinuousLinearMap.flip B₂ (u - u₀) := by
        ext v; simp [smul_smul]
      rw [hder] at h
      exact h
    exact (((hasFDerivAt_const (f u₀) u).add hlin).add hq).fderiv.trans (by simp)
  have htay_1 : fderiv ℝ tay u₀ = A₁ := by simp [htay_fderiv_eq]
  have htay_2 : fderiv ℝ (fderiv ℝ tay) u₀ = B₂ := by
    have hEq : fderiv ℝ tay = fun u ↦ A₁ + ContinuousLinearMap.flip B₂ (u - u₀) :=
      funext htay_fderiv_eq
    rw [hEq]
    have hsub : HasFDerivAt (fun w : E ↦ w - u₀) (ContinuousLinearMap.id ℝ _) u₀ :=
      (hasFDerivAt_id u₀).sub_const u₀
    have h := (hasFDerivAt_const A₁ u₀).add ((ContinuousLinearMap.flip B₂).hasFDerivAt.comp u₀ hsub)
    have hfd := h.fderiv
    change fderiv ℝ (fun u ↦ A₁ + ContinuousLinearMap.flip B₂ (u - u₀)) u₀ = _ at hfd
    rw [hfd]
    ext v w
    simp [hB₂_symm]
  have hproj_f : ∀ u ∈ coordU, extDegProj d (p + 1) (f u) = f u := fun u hu ↦ by
    have hfr := hinv_mem u hu
    simp only [f, Function.comp_apply]
    rw [formToExtFrame_eq_formToExt hFV horthV (p + 1) α hfr,
      ← extToForm_formToExt (frameOrthonormalBasis hFV horthV hfr) (p + 1) (α (inv u)),
      formToExt_extToForm, ← ContinuousLinearMap.comp_apply, extDegProj_comp_extDegProj]
  have hproj_tay : ∀ u, extDegProj d (p + 1) (tay u) = tay u := fun u ↦ by
    let Pdeg := extDegProj d (p + 1)
    have hfev : Pdeg ∘ f =ᶠ[𝓝 u₀] f := by
      filter_upwards [hcoordU_open.mem_nhds hx₀_c] with w hw
      exact hproj_f w hw
    have hP0 : Pdeg (f u₀) = f u₀ := hproj_f u₀ hx₀_c
    have hP1 : Pdeg.comp A₁ = A₁ := by
      dsimp only [A₁]
      calc Pdeg.comp (fderiv ℝ f u₀)
          = fderiv ℝ (Pdeg ∘ f) u₀ :=
            (Pdeg.hasFDerivAt.comp u₀
              (hf_cd.differentiableAt (by norm_num)).hasFDerivAt).fderiv.symm
        _ = fderiv ℝ f u₀ := hfev.fderiv_eq
    have hP2 : ∀ v w, Pdeg (B₂ v w) = B₂ v w := fun v w ↦ by
      have hfev1 : fderiv ℝ f =ᶠ[𝓝 u₀] fun y ↦ Pdeg.comp (fderiv ℝ f y) := by
        filter_upwards [hcoordU_open.mem_nhds hx₀_c] with y hy
        have hEv_y : Pdeg ∘ f =ᶠ[𝓝 y] f := by
          filter_upwards [hcoordU_open.mem_nhds hy] with z hz
          exact hproj_f z hz
        have hdy : DifferentiableAt ℝ f y :=
          (hf_cdOn.contDiffAt (hcoordU_open.mem_nhds hy)).differentiableAt (by norm_num)
        calc fderiv ℝ f y = fderiv ℝ (Pdeg ∘ f) y := hEv_y.fderiv_eq.symm
          _ = Pdeg.comp (fderiv ℝ f y) := (Pdeg.hasFDerivAt.comp y hdy.hasFDerivAt).fderiv
      let Lcomp := ContinuousLinearMap.compL ℝ E (ExteriorSpace d) (ExteriorSpace d) Pdeg
      have hd' : DifferentiableAt ℝ (fderiv ℝ f) u₀ :=
        (hf_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have h2eq : B₂ = Lcomp.comp B₂ := by
        change fderiv ℝ (fderiv ℝ f) u₀ = _
        rw [hfev1.fderiv_eq]
        exact (Lcomp.hasFDerivAt.comp u₀ hd'.hasFDerivAt).fderiv
      have hvw := congrArg (fun T ↦ T v w) h2eq
      simpa [Lcomp] using hvw.symm
    change Pdeg (tay u) = tay u
    have h1u : Pdeg (A₁ (u - u₀)) = A₁ (u - u₀) := congrArg (fun T ↦ T (u - u₀)) hP1
    simp only [tay, map_add, map_smul, hP0, h1u, hP2]
  obtain ⟨bumpM, hbump_cd, hbump_supp, hbump_ev1⟩ :=
    exists_smooth_bump_open (E := E) hV_open hx₀V
  let β : RoughForm 𝓘(ℝ, E) M ℝ (p + 1) :=
    extCoordToForm hFV horthV coord bumpM (p + 1) tay
  have hβ_sm : IsSmoothForm 𝓘(ℝ, E) ∞ β :=
    isSmoothForm_extCoordToForm hV_open hFV horthV hcoord_cd hbump_cd hbump_supp (p + 1)
      fun _ _ ↦ htay_cd.contDiffAt
  have hβ_frame_ev : formToExtFrame F (p + 1) β ∘ inv =ᶠ[𝓝 u₀] tay := by
    have hcont : ContinuousAt inv u₀ :=
      (hinv_cd.contMDiffAt (hcoordU_open.mem_nhds hx₀_c)).continuousAt
    have hcf_u₀ : inv u₀ = x₀ := hinv_coord x₀ hx₀V
    filter_upwards [hcoordU_open.mem_nhds hx₀_c,
      hcont.preimage_mem_nhds (hcf_u₀ ▸ hbump_ev1)] with u hu hb1
    simp only [Function.comp_apply, β]
    rw [formToExtFrame_extCoordToForm hFV horthV coord bumpM (p + 1) tay (hinv_mem u hu),
      hb1, Pi.one_apply, one_smul, hcoord_inv u hu, hproj_tay]
  let γ : RoughForm 𝓘(ℝ, E) M ℝ (p + 1) := α - β
  have hγ_sm : IsSmoothForm 𝓘(ℝ, E) 2 γ := by
    change IsSmoothForm 𝓘(ℝ, E) 2 (α - β)
    rw [sub_eq_add_neg]
    exact hα.add (hβ_sm.of_le (by simp)).neg
  have hγ_frame_ev : formToExtFrame F (p + 1) γ ∘ inv =ᶠ[𝓝 u₀] fun u ↦ f u - tay u := by
    filter_upwards [hβ_frame_ev] with u hu
    simp only [Function.comp_apply, γ]
    have hsub_ext : formToExtFrame F (p + 1) (α - β) (inv u) =
        formToExtFrame F (p + 1) α (inv u) - formToExtFrame F (p + 1) β (inv u) := by
      ext S
      simp only [PiLp.sub_apply, formToExtFrame_apply_coord]
      split_ifs <;> simp
    rw [hsub_ext]
    exact congrArg (f u - ·) hu
  have hγ0 : formToExtFrame F (p + 1) γ (inv u₀) = 0 := by
    have h := hγ_frame_ev.self_of_nhds
    simp only [Function.comp_apply] at h
    rw [h, htay_0, sub_self]
  have hγ1 : fderiv ℝ (formToExtFrame F (p + 1) γ ∘ inv) u₀ = 0 := by
    have hsub := ((hf_cd.differentiableAt (by norm_num)).hasFDerivAt.sub
      (htay_cd.differentiable (by simp) u₀).hasFDerivAt).fderiv
    change fderiv ℝ (fun u ↦ f u - tay u) u₀ = _ at hsub
    rw [hγ_frame_ev.fderiv_eq, hsub, htay_1, sub_self]
  have hγ2 : fderiv ℝ (fderiv ℝ (formToExtFrame F (p + 1) γ ∘ inv)) u₀ = 0 := by
    obtain ⟨U₁, hU₁_nhds, hU₁_cd⟩ := hf_cd.contDiffOn le_rfl (by simp)
    obtain ⟨W, hW_sub, hW_open, huW⟩ := mem_nhds_iff.mp hU₁_nhds
    have hfev : fderiv ℝ (formToExtFrame F (p + 1) γ ∘ inv) =ᶠ[𝓝 u₀]
        fun u ↦ fderiv ℝ f u - fderiv ℝ tay u := by
      filter_upwards [hγ_frame_ev.fderiv (𝕜 := ℝ), hW_open.mem_nhds huW] with u hdu hu
      rw [hdu]
      have hfd := ((hU₁_cd.mono hW_sub).contDiffAt (hW_open.mem_nhds hu)).differentiableAt
        (by norm_num)
      exact (hfd.hasFDerivAt.sub (htay_cd.differentiable (by simp) u).hasFDerivAt).fderiv
    have hsub2 := (((hf_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt.sub
      ((htay_cd.contDiffAt.fderiv_right (m := 1) (by simp)).differentiableAt
        one_ne_zero).hasFDerivAt).fderiv
    change fderiv ℝ (fun u ↦ fderiv ℝ f u - fderiv ℝ tay u) u₀ = _ at hsub2
    rw [hfev.fderiv_eq, hsub2, htay_2, sub_self]
  have hΔγ : roughHodgeLaplacian o hpl γ x₀ = 0 :=
    roughHodgeLaplacian_eq_zero_of_vanish2_frame hV_open o hFV horthV hcoordU_open hcoord_cd
      hinv_cd hinv_mem hinv_coord hx₀V hx₀_c hpl hγ_sm hγ0 hγ1 hγ2
  have hα_eq : α = γ + β := (sub_add_cancel α β).symm
  have hΔα_eq : roughHodgeLaplacian o hpl α x₀ = roughHodgeLaplacian o hpl β x₀ := by
    conv_lhs => rw [hα_eq]
    rw [roughHodgeLaplacian_add o hpl hγ_sm (hβ_sm.of_le (by simp)), Pi.add_apply, hΔγ, zero_add]
  have hLHS : formToExtFrame F (p + 1) (roughHodgeLaplacian o hpl α) x₀ =
      formToExtFrame F (p + 1) (roughHodgeLaplacian o hpl β) x₀ := by
    ext S
    simp only [formToExtFrame_apply_coord, hΔα_eq]
  rw [hLHS, hsmooth β hβ_sm]
  have hβ_congr : formToExtFrame F (p + 1) β =ᶠ[𝓝 x₀] tay ∘ coord := by
    have hcont : ContinuousAt coord x₀ :=
      (hcoord_cd.contMDiffAt (hV_open.mem_nhds hx₀V)).continuousAt
    filter_upwards [hV_open.mem_nhds hx₀V, hcont.preimage_mem_nhds hβ_frame_ev] with y hy h
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, hinv_coord y hy] at h
    exact h
  have hα_congr : formToExtFrame F (p + 1) α =ᶠ[𝓝 x₀] f ∘ coord := by
    filter_upwards [hV_open.mem_nhds hx₀V] with y hy
    simp only [f, Function.comp_apply, hinv_coord y hy]
  rw [frameHodgeLaplacian_congr F hβ_congr, frameHodgeLaplacian_congr F hα_congr]
  exact frameHodgeLaplacian_eq_of_chart_jet_eq hV_open hFV hcoordU_open hcoord_cd hinv_cd hinv_mem
    hinv_coord hx₀V hx₀_c (htay_cd.contDiffAt.of_le (by simp)) hf_cd htay_0 htay_1 htay_2

section NormalPatchDegreeGeneral

variable {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

/-- **Frame Weitzenböck identity for `C^2` forms in arbitrary interior degree `p + 1`**: extends
`formToExtFrame_hodgeLaplacian` from `C^∞` forms to arbitrary `IsSmoothForm 𝓘(ℝ, E) 2` forms
on any `NormalFramePatch hdim o`. -/
public theorem formToExtFrame_roughHodgeLaplacian_of_isSmoothForm_two
    (P : NormalFramePatch hdim o) {p l : ℕ} (hpl : p + 1 + (l + 1) = 4 * k)
    {α : RoughForm 𝓘(ℝ, E) M ℝ (p + 1)} (hα : IsSmoothForm 𝓘(ℝ, E) 2 α)
    {x₀ : M} (hx₀ : x₀ ∈ P.frameSet) :
    formToExtFrame P.frame (p + 1) (roughHodgeLaplacian o hpl α) x₀ =
      frameHodgeLaplacian P.frame (formToExtFrame P.frame (p + 1) α) x₀ := by
  refine formToExtFrame_roughHodgeLaplacian_of_isSmoothForm_two_of_smooth
    P.isOpen_frameSet o P.isLocalFrame P.orthonormal hpl hx₀ (fun β hβ ↦ ?_) hα
  have hvol_one : ∀ y (hy : y ∈ P.frameSet),
      riemannianVolumeForm o y (frameOrthonormalBasis P.isLocalFrame P.orthonormal hy) = 1 :=
    fun y hy ↦ by
      rw [frameOrthonormalBasis_eq_frameBasisAt P hy]
      exact P.posOriented_frameBasisAt hy
  have hsmooth := formToExtFrame_hodgeLaplacian P.isOpen_frameSet o P.isLocalFrame P.orthonormal
    hvol_one hpl ⟨β, hβ.mem_smoothBundleForms⟩ hx₀
  rwa [← roughHodgeLaplacian_coe_smoothForm] at hsmooth

/-- Continuity of `roughHodgeLaplacian` at `x₀ ∈ P.frameSet` in arbitrary interior degree `p + 1`
under convergence of the 2-jet in `P.frame` coordinates. -/
public theorem tendsto_roughHodgeLaplacian_of_tendsto_jet {ι : Type*} {l : Filter ι}
    (P : NormalFramePatch hdim o) {x₀ : M} (hx₀ : x₀ ∈ P.frameSet)
    {p q : ℕ} (hpq : p + 1 + (q + 1) = 4 * k)
    {α : ι → RoughForm 𝓘(ℝ, E) M ℝ (p + 1)} {α₀ : RoughForm 𝓘(ℝ, E) M ℝ (p + 1)}
    (hα : ∀ᶠ i in l, IsSmoothForm 𝓘(ℝ, E) 2 (α i)) (hα₀ : IsSmoothForm 𝓘(ℝ, E) 2 α₀)
    (h0 : Tendsto (fun i ↦ formToExtFrame P.frame (p + 1) (α i) x₀) l
      (𝓝 (formToExtFrame P.frame (p + 1) α₀ x₀)))
    (h1 : Tendsto (fun i ↦ fderiv ℝ (formToExtFrame P.frame (p + 1) (α i) ∘ P.chartFromV)
        (P.chartToV x₀)) l
      (𝓝 (fderiv ℝ (formToExtFrame P.frame (p + 1) α₀ ∘ P.chartFromV) (P.chartToV x₀))))
    (h2 : Tendsto (fun i ↦ fderiv ℝ (fderiv ℝ (formToExtFrame P.frame (p + 1) (α i) ∘
        P.chartFromV)) (P.chartToV x₀)) l
      (𝓝 (fderiv ℝ (fderiv ℝ (formToExtFrame P.frame (p + 1) α₀ ∘ P.chartFromV))
        (P.chartToV x₀)))) :
    Tendsto (fun i ↦ roughHodgeLaplacian o hpq (α i) x₀) l
      (𝓝 (roughHodgeLaplacian o hpq α₀ x₀)) := by
  let u₀ := P.chartToV x₀
  have hu₀ : u₀ ∈ P.frameCoord := P.chartToV_mem_frameCoord hx₀
  have hcf_u₀ : P.chartFromV u₀ = x₀ := P.chartFromV_chartToV hx₀
  have hcd_all : ∀ β : RoughForm 𝓘(ℝ, E) M ℝ (p + 1), IsSmoothForm 𝓘(ℝ, E) 2 β →
      ContDiffAt ℝ 2 (formToExtFrame P.frame (p + 1) β ∘ P.chartFromV) u₀ := fun β hβ ↦
    (contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_formToExtFrame_of_normalFramePatch P (by simp) hβ).comp
        (P.contMDiffOn_chartFromV_frameCoord.of_le (by simp))
        fun _ hu ↦ P.chartFromV_mem_frameSet hu)).contDiffAt (P.isOpen_frameCoord.mem_nhds hu₀)
  have hcongr : ∀ β : RoughForm 𝓘(ℝ, E) M ℝ (p + 1),
      frameHodgeLaplacian P.frame ((formToExtFrame P.frame (p + 1) β ∘ P.chartFromV) ∘ P.chartToV)
        (P.chartFromV u₀) =
      frameHodgeLaplacian P.frame (formToExtFrame P.frame (p + 1) β) x₀ := fun β ↦ by
    rw [hcf_u₀]
    refine frameHodgeLaplacian_congr P.frame ?_
    filter_upwards [P.isOpen_frameSet.mem_nhds hx₀] with y hy
    simp [Function.comp_apply, P.chartFromV_chartToV hy]
  have ht_ext :
      Tendsto (fun i ↦ formToExtFrame P.frame (p + 1) (roughHodgeLaplacian o hpq (α i)) x₀)
        l (𝓝 (formToExtFrame P.frame (p + 1) (roughHodgeLaplacian o hpq α₀) x₀)) := by
    have ht_lap := tendsto_frameHodgeLaplacian_of_tendsto_jet P hu₀
      (hα.mono fun i hi ↦ hcd_all (α i) hi) (hcd_all α₀ hα₀)
      (by simpa [Function.comp_apply, hcf_u₀] using h0) h1 h2
    rw [hcongr α₀, ← formToExtFrame_roughHodgeLaplacian_of_isSmoothForm_two P hpq hα₀ hx₀] at ht_lap
    refine ht_lap.congr' (hα.mono fun i hi ↦ ?_)
    rw [hcongr (α i), ← formToExtFrame_roughHodgeLaplacian_of_isSmoothForm_two P hpq hi hx₀]
  have hback : ∀ β : RoughForm 𝓘(ℝ, E) M ℝ (p + 1),
      extToForm (P.frameBasisAt hx₀) (p + 1) (formToExtFrame P.frame (p + 1) β x₀) = β x₀ :=
    fun β ↦ by
      rw [formToExtFrame_eq_formToExt P.isLocalFrame P.orthonormal (p + 1) β hx₀,
        frameOrthonormalBasis_eq_frameBasisAt P hx₀, extToForm_formToExt]
  have ht_form := ((extToForm (P.frameBasisAt hx₀) (p + 1)).toContinuousLinearMap.continuous.tendsto
    _).comp ht_ext
  simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap', hback] using ht_form

/-- Commutation of `roughHodgeLaplacian` with Bochner integration over a parameter space in
arbitrary interior degree `p + 1` whenever the 0, 1, 2-jets in `P.frame` coordinates commute with
the integral. -/
public theorem roughHodgeLaplacian_integral_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (P : NormalFramePatch hdim o) {x₀ : M} (hx₀ : x₀ ∈ P.frameSet)
    {p q : ℕ} (hpq : p + 1 + (q + 1) = 4 * k)
    {F : α → RoughForm 𝓘(ℝ, E) M ℝ (p + 1)}
    (hF_int_all : ∀ y ∈ P.frameSet, Integrable (fun a ↦ F a y) μ)
    (hF_sm : ∀ᵐ a ∂μ, IsSmoothForm 𝓘(ℝ, E) 2 (F a))
    (hInt_sm : IsSmoothForm 𝓘(ℝ, E) 2 (fun y ↦ ∫ a, F a y ∂μ))
    (hint0 : Integrable (fun a ↦ formToExtFrame P.frame (p + 1) (F a) x₀) μ)
    (hint1 : Integrable (fun a ↦ fderiv ℝ (formToExtFrame P.frame (p + 1) (F a) ∘ P.chartFromV)
      (P.chartToV x₀)) μ)
    (hint2 : Integrable (fun a ↦ fderiv ℝ (fderiv ℝ (formToExtFrame P.frame (p + 1) (F a) ∘
      P.chartFromV)) (P.chartToV x₀)) μ)
    (hf1 : fderiv ℝ (fun u ↦ ∫ a, formToExtFrame P.frame (p + 1) (F a) (P.chartFromV u) ∂μ)
        (P.chartToV x₀) =
      ∫ a, fderiv ℝ (formToExtFrame P.frame (p + 1) (F a) ∘ P.chartFromV) (P.chartToV x₀) ∂μ)
    (hf2 : fderiv ℝ (fderiv ℝ (fun u ↦
        ∫ a, formToExtFrame P.frame (p + 1) (F a) (P.chartFromV u) ∂μ)) (P.chartToV x₀) =
      ∫ a, fderiv ℝ (fderiv ℝ (formToExtFrame P.frame (p + 1) (F a) ∘ P.chartFromV))
        (P.chartToV x₀) ∂μ) :
    roughHodgeLaplacian o hpq (fun y ↦ ∫ a, F a y ∂μ) x₀ =
      ∫ a, roughHodgeLaplacian o hpq (F a) x₀ ∂μ := by
  let u₀ := P.chartToV x₀
  have hu₀ : u₀ ∈ P.frameCoord := P.chartToV_mem_frameCoord hx₀
  have hcf_u₀ : P.chartFromV u₀ = x₀ := P.chartFromV_chartToV hx₀
  let g : α → EuclideanSpace ℝ (Fin (4 * k)) → ExteriorSpace (4 * k) :=
    fun a ↦ formToExtFrame P.frame (p + 1) (F a) ∘ P.chartFromV
  have hG_eq : ∀ y ∈ P.frameSet,
      formToExtFrame P.frame (p + 1) (fun z ↦ ∫ a, F a z ∂μ) y =
        ∫ a, g a (P.chartToV y) ∂μ := fun y hy ↦ by
    rw [formToExtFrame_eq_formToExt P.isLocalFrame P.orthonormal (p + 1) _ hy,
      frameOrthonormalBasis_eq_frameBasisAt P hy]
    have hcomm := (formToExt (P.frameBasisAt hy) (p + 1)).toContinuousLinearMap.integral_comp_comm
      (hF_int_all y hy)
    change (formToExt (P.frameBasisAt hy) (p + 1)).toContinuousLinearMap (∫ a, F a y ∂μ) = _
    rw [← hcomm]
    refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
    simp only [g, Function.comp_apply, P.chartFromV_chartToV hy,
      formToExtFrame_eq_formToExt P.isLocalFrame P.orthonormal (p + 1) (F a) hy,
      frameOrthonormalBasis_eq_frameBasisAt P hy, LinearMap.coe_toContinuousLinearMap']
  have hG_eq_coord : (fun u ↦ ∫ a, g a u ∂μ) =ᶠ[𝓝 u₀]
      formToExtFrame P.frame (p + 1) (fun z ↦ ∫ a, F a z ∂μ) ∘ P.chartFromV := by
    filter_upwards [P.isOpen_frameCoord.mem_nhds hu₀] with u hu
    simp only [Function.comp_apply]
    rw [hG_eq _ (P.chartFromV_mem_frameSet hu), P.chartToV_chartFromV_of_frameCoord hu]
  have hcd_all : ∀ β : RoughForm 𝓘(ℝ, E) M ℝ (p + 1), IsSmoothForm 𝓘(ℝ, E) 2 β →
      ContDiffAt ℝ 2 (formToExtFrame P.frame (p + 1) β ∘ P.chartFromV) u₀ := fun β hβ ↦
    (contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_formToExtFrame_of_normalFramePatch P (by simp) hβ).comp
        (P.contMDiffOn_chartFromV_frameCoord.of_le (by simp))
        fun _ hu ↦ P.chartFromV_mem_frameSet hu)).contDiffAt (P.isOpen_frameCoord.mem_nhds hu₀)
  have hG_cd : ContDiffAt ℝ 2 (fun u ↦ ∫ a, g a u ∂μ) u₀ :=
    (hcd_all _ hInt_sm).congr_of_eventuallyEq hG_eq_coord
  have hg_cd : ∀ᵐ a ∂μ, ContDiffAt ℝ 2 (g a) u₀ := hF_sm.mono fun a ha ↦ hcd_all (F a) ha
  have hlap_eq := frameHodgeLaplacian_integral_eq P hu₀ hG_cd hg_cd
    (by simpa [g, Function.comp_apply, hcf_u₀] using hint0) hint1 hint2 hf1 hf2
  have hLHS_congr : formToExtFrame P.frame (p + 1) (roughHodgeLaplacian o hpq
        (fun y ↦ ∫ a, F a y ∂μ)) x₀ =
      frameHodgeLaplacian P.frame ((fun u ↦ ∫ a, g a u ∂μ) ∘ P.chartToV) (P.chartFromV u₀) := by
    rw [formToExtFrame_roughHodgeLaplacian_of_isSmoothForm_two P hpq hInt_sm hx₀, hcf_u₀]
    refine frameHodgeLaplacian_congr P.frame ?_
    filter_upwards [P.isOpen_frameSet.mem_nhds hx₀] with y hy
    exact hG_eq y hy
  have hRHS_congr : (∫ a, frameHodgeLaplacian P.frame (g a ∘ P.chartToV) (P.chartFromV u₀) ∂μ) =
      ∫ a, formToExtFrame P.frame (p + 1) (roughHodgeLaplacian o hpq (F a)) x₀ ∂μ := by
    refine integral_congr_ae (hF_sm.mono fun a ha ↦ ?_)
    dsimp only
    rw [formToExtFrame_roughHodgeLaplacian_of_isSmoothForm_two P hpq ha hx₀, hcf_u₀]
    refine frameHodgeLaplacian_congr P.frame ?_
    filter_upwards [P.isOpen_frameSet.mem_nhds hx₀] with y hy
    simp only [g, Function.comp_apply, P.chartFromV_chartToV hy]
  have hExt_eq : formToExtFrame P.frame (p + 1)
        (roughHodgeLaplacian o hpq (fun y ↦ ∫ a, F a y ∂μ)) x₀ =
      ∫ a, formToExtFrame P.frame (p + 1) (roughHodgeLaplacian o hpq (F a)) x₀ ∂μ :=
    hLHS_congr.trans (hlap_eq.trans hRHS_congr)
  have hint_lap_ext : Integrable
      (fun a ↦ formToExtFrame P.frame (p + 1) (roughHodgeLaplacian o hpq (F a)) x₀) μ := by
    have hint_jet : Integrable (fun a ↦ frameLapJet0 P u₀ (g a u₀) +
        frameLapJet1 P u₀ (fderiv ℝ (g a) u₀) +
        frameLapJet2 P u₀ (fderiv ℝ (fderiv ℝ (g a)) u₀)) μ :=
      (((frameLapJet0 P u₀).integrable_comp
          (by simpa [g, Function.comp_apply, hcf_u₀] using hint0)).add
        ((frameLapJet1 P u₀).integrable_comp hint1)).add
        ((frameLapJet2 P u₀).integrable_comp hint2)
    refine hint_jet.congr (hF_sm.mono fun a ha ↦ ?_)
    dsimp only
    rw [← frameHodgeLaplacian_eq_clm_jet P hu₀ (hcd_all (F a) ha),
      formToExtFrame_roughHodgeLaplacian_of_isSmoothForm_two P hpq ha hx₀, hcf_u₀]
    refine frameHodgeLaplacian_congr P.frame ?_
    filter_upwards [P.isOpen_frameSet.mem_nhds hx₀] with y hy
    simp only [Function.comp_apply, P.chartFromV_chartToV hy]
  have hback := congrArg (extToForm (P.frameBasisAt hx₀) (p + 1)).toContinuousLinearMap hExt_eq
  rw [← (extToForm (P.frameBasisAt hx₀) (p + 1)).toContinuousLinearMap.integral_comp_comm
    hint_lap_ext] at hback
  have hL_id : ∀ β : RoughForm 𝓘(ℝ, E) M ℝ (p + 1),
      (extToForm (P.frameBasisAt hx₀) (p + 1)).toContinuousLinearMap
        (formToExtFrame P.frame (p + 1) β x₀) = β x₀ := fun β ↦ by
    change extToForm (P.frameBasisAt hx₀) (p + 1) (formToExtFrame P.frame (p + 1) β x₀) = β x₀
    rw [formToExtFrame_eq_formToExt P.isLocalFrame P.orthonormal (p + 1) β hx₀,
      frameOrthonormalBasis_eq_frameBasisAt P hx₀, extToForm_formToExt]
  rw [hL_id] at hback
  exact hback.trans
    (integral_congr_ae (ae_of_all _ fun a ↦ hL_id (roughHodgeLaplacian o hpq (F a))))

/-- **Frame Weitzenböck identity for `C^2` middle-degree forms**: specialization of
`PaperLib.formToExtFrame_roughHodgeLaplacian_of_isSmoothForm_two` to `roughMidLaplacian` in degree
`2 * k` (`1 ≤ k`). -/
public theorem formToExtFrame_roughMidLaplacian_of_isSmoothForm_two (hk : 1 ≤ k)
    (P : NormalFramePatch hdim o) {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)}
    (hα : IsSmoothForm 𝓘(ℝ, E) 2 α) {x₀ : M} (hx₀ : x₀ ∈ P.frameSet) :
    formToExtFrame P.frame (2 * k) (roughMidLaplacian hk o α) x₀ =
      frameHodgeLaplacian P.frame (formToExtFrame P.frame (2 * k) α) x₀ := by
  cases k with
  | zero => omega
  | succ k' =>
    rw [roughMidLaplacian_succ]
    exact formToExtFrame_roughHodgeLaplacian_of_isSmoothForm_two P
      (p := 2 * k' + 1) (l := 2 * k' + 1) (by omega) hα hx₀

/-- Continuity of `roughMidLaplacian` at `x₀ ∈ P.frameSet` under convergence of the 2-jet in
`P.frame` coordinates. -/
public theorem tendsto_roughMidLaplacian_of_tendsto_jet {ι : Type*} {l : Filter ι} (hk : 1 ≤ k)
    (P : NormalFramePatch hdim o) {x₀ : M} (hx₀ : x₀ ∈ P.frameSet)
    {α : ι → RoughForm 𝓘(ℝ, E) M ℝ (2 * k)} {α₀ : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)}
    (hα : ∀ᶠ i in l, IsSmoothForm 𝓘(ℝ, E) 2 (α i)) (hα₀ : IsSmoothForm 𝓘(ℝ, E) 2 α₀)
    (h0 : Tendsto (fun i ↦ formToExtFrame P.frame (2 * k) (α i) x₀) l
      (𝓝 (formToExtFrame P.frame (2 * k) α₀ x₀)))
    (h1 : Tendsto (fun i ↦ fderiv ℝ (formToExtFrame P.frame (2 * k) (α i) ∘ P.chartFromV)
        (P.chartToV x₀)) l
      (𝓝 (fderiv ℝ (formToExtFrame P.frame (2 * k) α₀ ∘ P.chartFromV) (P.chartToV x₀))))
    (h2 : Tendsto (fun i ↦ fderiv ℝ (fderiv ℝ (formToExtFrame P.frame (2 * k) (α i) ∘
        P.chartFromV)) (P.chartToV x₀)) l
      (𝓝 (fderiv ℝ (fderiv ℝ (formToExtFrame P.frame (2 * k) α₀ ∘ P.chartFromV))
        (P.chartToV x₀)))) :
    Tendsto (fun i ↦ roughMidLaplacian hk o (α i) x₀) l (𝓝 (roughMidLaplacian hk o α₀ x₀)) := by
  cases k with
  | zero => omega
  | succ k' =>
    simp_rw [roughMidLaplacian_succ]
    exact tendsto_roughHodgeLaplacian_of_tendsto_jet P hx₀
      (p := 2 * k' + 1) (q := 2 * k' + 1) (by omega) hα hα₀ h0 h1 h2

/-- Commutation of `roughMidLaplacian` with Bochner integration over a parameter space whenever
the 0, 1, 2-jets in `P.frame` coordinates commute with the integral. -/
public theorem roughMidLaplacian_integral_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hk : 1 ≤ k) (P : NormalFramePatch hdim o) {x₀ : M} (hx₀ : x₀ ∈ P.frameSet)
    {F : α → RoughForm 𝓘(ℝ, E) M ℝ (2 * k)}
    (hF_int_all : ∀ y ∈ P.frameSet, Integrable (fun a ↦ F a y) μ)
    (hF_sm : ∀ᵐ a ∂μ, IsSmoothForm 𝓘(ℝ, E) 2 (F a))
    (hInt_sm : IsSmoothForm 𝓘(ℝ, E) 2 (fun y ↦ ∫ a, F a y ∂μ))
    (hint0 : Integrable (fun a ↦ formToExtFrame P.frame (2 * k) (F a) x₀) μ)
    (hint1 : Integrable (fun a ↦ fderiv ℝ (formToExtFrame P.frame (2 * k) (F a) ∘ P.chartFromV)
      (P.chartToV x₀)) μ)
    (hint2 : Integrable (fun a ↦ fderiv ℝ (fderiv ℝ (formToExtFrame P.frame (2 * k) (F a) ∘
      P.chartFromV)) (P.chartToV x₀)) μ)
    (hf1 : fderiv ℝ (fun u ↦ ∫ a, formToExtFrame P.frame (2 * k) (F a) (P.chartFromV u) ∂μ)
        (P.chartToV x₀) =
      ∫ a, fderiv ℝ (formToExtFrame P.frame (2 * k) (F a) ∘ P.chartFromV) (P.chartToV x₀) ∂μ)
    (hf2 : fderiv ℝ (fderiv ℝ (fun u ↦
        ∫ a, formToExtFrame P.frame (2 * k) (F a) (P.chartFromV u) ∂μ)) (P.chartToV x₀) =
      ∫ a, fderiv ℝ (fderiv ℝ (formToExtFrame P.frame (2 * k) (F a) ∘ P.chartFromV))
        (P.chartToV x₀) ∂μ) :
    roughMidLaplacian hk o (fun y ↦ ∫ a, F a y ∂μ) x₀ =
      ∫ a, roughMidLaplacian hk o (F a) x₀ ∂μ := by
  cases k with
  | zero => omega
  | succ k' =>
    simp_rw [roughMidLaplacian_succ]
    exact roughHodgeLaplacian_integral_eq P hx₀
      (p := 2 * k' + 1) (q := 2 * k' + 1) (by omega) hF_int_all hF_sm hInt_sm
      hint0 hint1 hint2 hf1 hf2

end NormalPatchDegreeGeneral

end RoughLaplacianExtension

end PaperLib

end
