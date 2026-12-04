/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import TauCeti.Geometry.Manifold.ConstantRank

/-!
# The Constant-Rank Level Set Theorem for Embedded Submanifolds

For a `C^r` map `f : M → N` (`1 ≤ r`) from a finite-dimensional boundaryless `C^r` real manifold
to a boundaryless `C^r` Banach manifold, any level set `(f ⁻¹' {c}) ∩ U` on whose ambient open
neighborhood `f` has locally constant rank `k` is a `C^r` embedded submanifold of dimension
`finrank ℝ E - k`, with intrinsic tangent subspace equal to `ker (mfderiv I J f y)` at every
point. This generalizes `PaperLib.Manifold.isEmbeddedSubmanifold_preimage_regularValue` from
submersions to arbitrary maps of locally constant rank.

## Main results

- `PaperLib.Manifold.submanifoldTangentSubspace_le_ker_mfderiv`: the intrinsic tangent subspace of
  any subset locally contained in a fiber `f ⁻¹' {c}` lies in `ker (mfderiv I J f y)`.
- `PaperLib.Manifold.isEmbeddedSubmanifold_preimage_inter_locallyConstantRank`,
  `PaperLib.Manifold.submanifoldTangentSubspace_preimage_inter_locallyConstantRank`: the local
  constant-rank level set theorem on a subset `U ⊆ M`.
- `PaperLib.Manifold.isEmbeddedSubmanifold_preimage_inter_constantRank`,
  `PaperLib.Manifold.submanifoldTangentSubspace_preimage_inter_constantRank`: constant rank `k`
  throughout an open set `U`.
- `PaperLib.Manifold.isEmbeddedSubmanifold_preimage_of_constantRankOn`,
  `PaperLib.Manifold.submanifoldTangentSubspace_preimage_of_constantRankOn`: constant rank on an
  open neighborhood of `f ⁻¹' {c}`.
- `PaperLib.Manifold.isEmbeddedSubmanifold_preimage_constantRank`,
  `PaperLib.Manifold.submanifoldTangentSubspace_preimage_constantRank`: global constant rank on `M`.

## References

- J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2012, Theorem 5.12, doi:10.1007/978-1-4419-9982-5.
- M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  doi:10.1007/978-1-4684-9449-5.
- F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer, 1983, doi:10.1007/978-1-4757-1799-0.
- M. Golubitsky and V. Guillemin, *Stable Mappings and Their Singularities*, Graduate Texts in
  Mathematics 14, Springer, 1973, doi:10.1007/978-1-4615-7904-5.
- H. Whitney, *Differentiable Manifolds*, Ann. of Math. **37** (1936), 645–680,
  doi:10.2307/1968482.
-/

public section

open Filter Function Manifold Module Set Topology
open scoped ContDiff Manifold Topology

namespace PaperLib.Manifold

/-! ### Tangent vectors of subsets contained in a level set -/

section TangentSubset

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N]

/-- If a subset `Z ⊆ M` is locally contained in a level set `f ⁻¹' {c}` near `y ∈ Z`, then its
intrinsic tangent subspace at `y` lies in the kernel of `mfderiv I J f y`. No differentiability of
`f` is required: where `f` fails to be differentiable, `mfderiv` is zero and its kernel is `⊤`. -/
theorem submanifoldTangentSubspace_le_ker_mfderiv {f : M → N} {c : N} {Z : Set M} {y : M}
    (hyZ : y ∈ Z) (hfZ : ∀ᶠ z in 𝓝 y, z ∈ Z → f z = c) :
    submanifoldTangentSubspace I Z y ≤ LinearMap.ker (mfderiv I J f y).toLinearMap := by
  by_cases hf : MDifferentiableAt I J f y
  · have hfy : f y = c := hfZ.self_of_nhds hyZ
    rw [submanifoldTangentSubspace_def]
    change Submodule.span ℝ (tangentConeAt ℝ (extChartAt I y '' (Z ∩ (extChartAt I y).source))
      (extChartAt I y y)) ≤ LinearMap.ker (mfderiv I J f y : E →L[ℝ] F).toLinearMap
    refine Submodule.span_le.2 fun v hv ↦ ?_
    obtain ⟨V, hVZ, hV_open, hVy⟩ := mem_nhds_iff.1 hfZ
    let g : E → F := extChartAt J (f y) ∘ f ∘ (extChartAt I y).symm
    let a : E := extChartAt I y y
    have hdiff : DifferentiableAt ℝ g a := by
      simpa only [writtenInExtChartAt] using hf.differentiableAt_writtenInExtChartAt
    have hmf : mfderiv I J f y = fderiv ℝ g a := hf.mfderiv_eq_fderiv_extChartAt_conj rfl
    have hgderiv : HasFDerivAt g (mfderiv I J f y) a := by
      rw [hmf]
      exact hdiff.hasFDerivAt
    let W : Set E := (extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' V
    have hW_open : IsOpen W :=
      (continuousOn_extChartAt_symm y).isOpen_inter_preimage (isOpen_extChartAt_target y) hV_open
    have haW : a ∈ W :=
      ⟨mem_extChartAt_target y, by
        simpa only [a, mem_preimage, (extChartAt I y).left_inv (mem_extChartAt_source y)]
          using hVy⟩
    let S : Set E := extChartAt I y '' (Z ∩ (extChartAt I y).source)
    have hv' : v ∈ tangentConeAt ℝ (S ∩ W) a := by
      rwa [tangentConeAt_inter_nhds (hW_open.mem_nhds haW)]
    have hmaps := (hgderiv.hasFDerivWithinAt (s := S ∩ W)).mapsTo_tangent_cone hv'
    have himg : g '' (S ∩ W) ⊆ ({g a} : Set F) := by
      rintro _ ⟨w, ⟨⟨z, ⟨hzZ, hzsrc⟩, rfl⟩, -, hwV⟩, rfl⟩
      rw [mem_preimage, (extChartAt I y).left_inv hzsrc] at hwV
      have hfz : f z = c := hVZ hwV hzZ
      simp only [g, Function.comp_apply, (extChartAt I y).left_inv hzsrc, hfz, hfy, a,
        (extChartAt I y).left_inv (mem_extChartAt_source y), mem_singleton_iff]
    have hsub : tangentConeAt ℝ (g '' (S ∩ W)) (g a) ⊆ ({0} : Set F) := by
      have hnot : ¬AccPt (g a) (𝓟 ({g a} : Set F)) := by
        rw [accPt_iff_clusterPt, inf_principal]
        simp [ClusterPt]
      exact (tangentConeAt_mono himg).trans (tangentConeAt_subset_zero hnot)
    have hv0 : (mfderiv I J f y) v ∈ ({0} : Set F) := hsub hmaps
    change (mfderiv I J f y : E →L[ℝ] F) v = 0
    exact mem_singleton_iff.1 hv0
  · rw [mfderiv_zero_of_not_mdifferentiableAt hf]
    intro v _
    simp only [ContinuousLinearMap.toLinearMap_zero, LinearMap.ker_zero, Submodule.mem_top]

end TangentSubset

/-! ### Constant-rank level set theorems -/

section ConstantRankLevelSet

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace G N]

/-- Build a `C^r` slice chart flattening `Z` onto `Fin (finrank ℝ E - k) → ℝ` around a point
`y ∈ f ⁻¹' {c} ∩ U` near which `f` has constant rank `k` and locally cuts out `Z`. -/
private theorem exists_sliceChart_constantRank
    {r : ℕ∞ω} [IsManifold I r M] [IsManifold J r N] (hr : 1 ≤ r)
    {f : M → N} {U : Set M} {c : N} {k : ℕ} {Z : Set M}
    (hf : ContMDiffOn I J r f U) {y : M} (hfc : f y = c)
    (hZ_eq : ∀ V ⊆ U, ∀ z ∈ V, z ∈ Z ↔ f z = c)
    (hV : ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧ ∀ z ∈ V, TauCeti.mfderivRank I J f z = k) :
    ∃ e : OpenPartialHomeomorph M
        ((Fin (Module.finrank ℝ E - k) → ℝ) ×
          (Fin (Module.finrank ℝ E - (Module.finrank ℝ E - k)) → ℝ)),
      y ∈ e.source ∧
      TauCeti.IsSliceChart e
        (Set.univ ×ˢ ({0} : Set (Fin (Module.finrank ℝ E - (Module.finrank ℝ E - k)) → ℝ))) Z ∧
      ContMDiffOn I 𝓘(ℝ, (Fin (Module.finrank ℝ E - k) → ℝ) ×
        (Fin (Module.finrank ℝ E - (Module.finrank ℝ E - k)) → ℝ)) r e e.source ∧
      ContMDiffOn 𝓘(ℝ, (Fin (Module.finrank ℝ E - k) → ℝ) ×
        (Fin (Module.finrank ℝ E - (Module.finrank ℝ E - k)) → ℝ)) I r e.symm e.target := by
  obtain ⟨V, hV_open, hyV, hVU, hVrank⟩ := hV
  have hfV : ContMDiffOn I J r f V := hf.mono hVU
  have hrk : ∀ z ∈ V, TauCeti.mfderivRank I J f z ≤ TauCeti.mfderivRank I J f y := fun z hz ↦ by
    rw [hVrank z hz, hVrank y hyV]
  obtain ⟨φ, hyφ, hφV, -, hφ, hφsymm, hker⟩ :=
    hfV.exists_openPartialHomeomorph_apply_eq_iff_mem_ker hV_open hyV hr hrk
  let castE : TangentSpace I y ≃L[ℝ] E := tangentSpaceCastModel I y
  let K : Submodule ℝ (TangentSpace I y) := (mfderiv I J f y).ker
  let K₀ : Submodule ℝ E := K.map castE.toLinearEquiv.toLinearMap
  have hfinK : Module.finrank ℝ K = Module.finrank ℝ E - k := by
    dsimp only [K]
    have hadd := TauCeti.finrank_ker_mfderiv_add_mfderivRank (I := I) (J := J) (f := f) (x := y)
    rw [hVrank y hyV] at hadd
    omega
  have hfinK₀ : Module.finrank ℝ K₀ = Module.finrank ℝ E - k := by
    change Module.finrank ℝ (K.map castE.toLinearEquiv.toLinearMap) = _
    rw [LinearEquiv.finrank_map_eq, hfinK]
  let d : ℕ := Module.finrank ℝ E - k
  obtain ⟨W, hKW⟩ := K₀.exists_isCompl
  have hfinW : Module.finrank ℝ W = Module.finrank ℝ E - d := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq K₀ W
    rw [hKW.sup_eq_top, hKW.inf_eq_bot, finrank_top, finrank_bot, add_zero, hfinK₀] at hsum
    omega
  let eK : K₀ ≃ₗ[ℝ] (Fin d → ℝ) :=
    LinearEquiv.ofFinrankEq K₀ (Fin d → ℝ) (by rw [hfinK₀, Module.finrank_fin_fun])
  let eW : W ≃ₗ[ℝ] (Fin (Module.finrank ℝ E - d) → ℝ) :=
    LinearEquiv.ofFinrankEq W (Fin (Module.finrank ℝ E - d) → ℝ)
      (by rw [hfinW, Module.finrank_fin_fun])
  let split : E ≃ₗ[ℝ] (K₀ × W) := (K₀.prodEquivOfIsCompl W hKW).symm
  let L : E ≃L[ℝ] ((Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) :=
    (split.trans (LinearEquiv.prodCongr eK eW)).toContinuousLinearEquiv
  have hL_snd (u : E) : (L u).2 = 0 ↔ u ∈ K₀ := by
    change eW (split u).2 = 0 ↔ u ∈ K₀
    rw [map_eq_zero_iff eW eW.injective,
      Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero K₀ W hKW]
  let e := φ.transHomeomorph L.toHomeomorph
  have he_src : e.source = φ.source := OpenPartialHomeomorph.transHomeomorph_source _ _
  have he_smooth : ContMDiffOn I 𝓘(ℝ, (Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) r
      e e.source := by
    have hfun : (⇑e : M → (Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) = L ∘ φ :=
      funext fun _ ↦ rfl
    rw [hfun, he_src]
    exact L.contDiff.contMDiff.comp_contMDiffOn hφ
  have he_symm_smooth : ContMDiffOn 𝓘(ℝ, (Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) I r
      e.symm e.target := by
    have hfun : (⇑e.symm : (Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ) → M) =
        φ.symm ∘ L.symm := funext fun _ ↦ rfl
    rw [hfun]
    exact hφsymm.comp L.symm.contDiff.contMDiff.contMDiffOn fun w hw ↦ by
      simpa only [e, OpenPartialHomeomorph.transHomeomorph_target, mem_preimage,
        ContinuousLinearEquiv.coe_symm_toHomeomorph] using hw
  have hslice : TauCeti.IsSliceChart e
      (Set.univ ×ˢ ({0} : Set (Fin (Module.finrank ℝ E - d) → ℝ))) Z := by
    refine TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_
    rw [he_src] at hz
    rw [hZ_eq V hVU z (hφV hz), ← hfc, hker z hz]
    have hcast : castE.symm (φ z) ∈ K ↔ φ z ∈ K₀ := by
      simp only [K₀, Submodule.mem_map, LinearEquiv.coe_coe,
        ContinuousLinearEquiv.coe_toLinearEquiv]
      constructor
      · intro h; exact ⟨castE.symm (φ z), h, castE.apply_symm_apply (φ z)⟩
      · rintro ⟨w, hw, hweq⟩; rwa [← hweq, castE.symm_apply_apply]
    rw [hcast, ← hL_snd]
    simp only [e, OpenPartialHomeomorph.transHomeomorph_apply,
      ContinuousLinearEquiv.coe_toHomeomorph, Function.comp_apply, mem_prod, mem_univ,
      mem_singleton_iff, true_and]
  exact ⟨e, (by rwa [he_src]), hslice, he_smooth, he_symm_smooth⟩

/-- **Constant-Rank Level Set Theorem (locally constant rank on a subset).** Let `f : M → N`
be a `C^r` map (`1 ≤ r`) on a subset `U ⊆ M` from a finite-dimensional boundaryless manifold
to a boundaryless Banach manifold. If around every point of `(f ⁻¹' {c}) ∩ U` there is an open
neighborhood inside `U` on which `TauCeti.mfderivRank I J f` equals `k`, then `(f ⁻¹' {c}) ∩ U` is
a `C^r` embedded submanifold of dimension `finrank ℝ E - k`. -/
theorem isEmbeddedSubmanifold_preimage_inter_locallyConstantRank
    {r : ℕ∞ω} [IsManifold I r M] [IsManifold J r N] (hr : 1 ≤ r)
    {f : M → N} {U : Set M} {c : N} {k : ℕ}
    (hf : ContMDiffOn I J r f U)
    (hrank : ∀ y ∈ f ⁻¹' {c} ∩ U,
      ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧ ∀ z ∈ V, TauCeti.mfderivRank I J f z = k) :
    IsEmbeddedSubmanifold I r (Module.finrank ℝ E - k) (f ⁻¹' {c} ∩ U) := by
  rw [isEmbeddedSubmanifold_def]
  refine ⟨Nat.sub_le _ _, fun y hy ↦ ?_⟩
  exact exists_sliceChart_constantRank hr hf hy.1
    (fun _ hVU z hzV ↦ ⟨fun h ↦ h.1, fun hfc ↦ ⟨hfc, hVU hzV⟩⟩) (hrank y hy)

/-- Under the hypotheses of
`PaperLib.Manifold.isEmbeddedSubmanifold_preimage_inter_locallyConstantRank`, at every point
`y ∈ (f ⁻¹' {c}) ∩ U` the intrinsic tangent subspace of `(f ⁻¹' {c}) ∩ U` equals
`ker (mfderiv I J f y)`. -/
theorem submanifoldTangentSubspace_preimage_inter_locallyConstantRank
    {r : ℕ∞ω} [IsManifold I r M] [IsManifold J r N] (hr : 1 ≤ r)
    {f : M → N} {U : Set M} {c : N} {k : ℕ}
    (hf : ContMDiffOn I J r f U)
    (hrank : ∀ y ∈ f ⁻¹' {c} ∩ U,
      ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧ ∀ z ∈ V, TauCeti.mfderivRank I J f z = k)
    {y : M} (hy : y ∈ f ⁻¹' {c} ∩ U) :
    submanifoldTangentSubspace I (f ⁻¹' {c} ∩ U) y =
      LinearMap.ker (mfderiv I J f y).toLinearMap := by
  have hsub := isEmbeddedSubmanifold_preimage_inter_locallyConstantRank hr hf hrank
  refine Submodule.eq_of_le_of_finrank_eq
    (submanifoldTangentSubspace_le_ker_mfderiv hy (Eventually.of_forall fun _ hz ↦ hz.1)) ?_
  rw [hsub.finrank_submanifoldTangentSubspace hr hy]
  obtain ⟨_, _, hyV, _, hVrank⟩ := hrank y hy
  have hadd := TauCeti.finrank_ker_mfderiv_add_mfderivRank (I := I) (J := J) (f := f) (x := y)
  rw [hVrank y hyV] at hadd
  omega

/-- **Constant-Rank Level Set Theorem (constant rank on an open set).** If `f : M → N` is `C^r`
(`1 ≤ r`) on an open subset `U ⊆ M` and has constant rank `k` everywhere on `U`, then
`(f ⁻¹' {c}) ∩ U` is a `C^r` embedded submanifold of dimension `finrank ℝ E - k`. -/
theorem isEmbeddedSubmanifold_preimage_inter_constantRank
    {r : ℕ∞ω} [IsManifold I r M] [IsManifold J r N] (hr : 1 ≤ r)
    {f : M → N} {U : Set M} {c : N} {k : ℕ}
    (hf : ContMDiffOn I J r f U) (hU : IsOpen U)
    (hrank : ∀ y ∈ U, TauCeti.mfderivRank I J f y = k) :
    IsEmbeddedSubmanifold I r (Module.finrank ℝ E - k) (f ⁻¹' {c} ∩ U) :=
  isEmbeddedSubmanifold_preimage_inter_locallyConstantRank hr hf
    fun _ hy ↦ ⟨U, hU, hy.2, Subset.rfl, hrank⟩

/-- If `f : M → N` is `C^r` (`1 ≤ r`) and has constant rank `k` on an open set `U ⊆ M`, then at
every `y ∈ (f ⁻¹' {c}) ∩ U` the intrinsic tangent subspace of `(f ⁻¹' {c}) ∩ U` is
`ker (mfderiv I J f y)`. -/
theorem submanifoldTangentSubspace_preimage_inter_constantRank
    {r : ℕ∞ω} [IsManifold I r M] [IsManifold J r N] (hr : 1 ≤ r)
    {f : M → N} {U : Set M} {c : N} {k : ℕ}
    (hf : ContMDiffOn I J r f U) (hU : IsOpen U)
    (hrank : ∀ y ∈ U, TauCeti.mfderivRank I J f y = k) {y : M} (hy : y ∈ f ⁻¹' {c} ∩ U) :
    submanifoldTangentSubspace I (f ⁻¹' {c} ∩ U) y = LinearMap.ker (mfderiv I J f y).toLinearMap :=
  submanifoldTangentSubspace_preimage_inter_locallyConstantRank hr hf
    (fun _ hz ↦ ⟨U, hU, hz.2, Subset.rfl, hrank⟩) hy

/-- **Constant-Rank Level Set Theorem (on an open neighborhood of the fiber).** If `f ⁻¹' {c}`
is contained in an open set `U` on which `f` is `C^r` (`1 ≤ r`) with constant rank `k`, then
`f ⁻¹' {c}` is a `C^r` embedded submanifold of dimension `finrank ℝ E - k`. -/
theorem isEmbeddedSubmanifold_preimage_of_constantRankOn
    {r : ℕ∞ω} [IsManifold I r M] [IsManifold J r N] (hr : 1 ≤ r)
    {f : M → N} {U : Set M} {c : N} {k : ℕ}
    (hf : ContMDiffOn I J r f U) (hU : IsOpen U) (hsub : f ⁻¹' {c} ⊆ U)
    (hrank : ∀ y ∈ U, TauCeti.mfderivRank I J f y = k) :
    IsEmbeddedSubmanifold I r (Module.finrank ℝ E - k) (f ⁻¹' {c}) := by
  have heq : f ⁻¹' {c} ∩ U = f ⁻¹' {c} := inter_eq_left.2 hsub
  rw [← heq]
  exact isEmbeddedSubmanifold_preimage_inter_constantRank hr hf hU hrank

/-- Under the hypotheses of
`PaperLib.Manifold.isEmbeddedSubmanifold_preimage_of_constantRankOn`, the intrinsic tangent
subspace of `f ⁻¹' {c}` at any `y ∈ f ⁻¹' {c}` is `ker (mfderiv I J f y)`. -/
theorem submanifoldTangentSubspace_preimage_of_constantRankOn
    {r : ℕ∞ω} [IsManifold I r M] [IsManifold J r N] (hr : 1 ≤ r)
    {f : M → N} {U : Set M} {c : N} {k : ℕ}
    (hf : ContMDiffOn I J r f U) (hU : IsOpen U) (hsub : f ⁻¹' {c} ⊆ U)
    (hrank : ∀ y ∈ U, TauCeti.mfderivRank I J f y = k) {y : M} (hy : y ∈ f ⁻¹' {c}) :
    submanifoldTangentSubspace I (f ⁻¹' {c}) y = LinearMap.ker (mfderiv I J f y).toLinearMap := by
  have heq : f ⁻¹' {c} ∩ U = f ⁻¹' {c} := inter_eq_left.2 hsub
  rw [← heq]
  exact submanifoldTangentSubspace_preimage_inter_constantRank hr hf hU hrank ⟨hy, hsub hy⟩

/-- **Global Constant-Rank Level Set Theorem.** If a global `C^r` map `f : M → N` (`1 ≤ r`) has
constant rank `k` everywhere on `M`, then every fiber `f ⁻¹' {c}` is a `C^r` embedded
submanifold of dimension `finrank ℝ E - k`. -/
theorem isEmbeddedSubmanifold_preimage_constantRank
    {r : ℕ∞ω} [IsManifold I r M] [IsManifold J r N] (hr : 1 ≤ r)
    {f : M → N} {c : N} {k : ℕ}
    (hf : ContMDiff I J r f) (hrank : ∀ x : M, TauCeti.mfderivRank I J f x = k) :
    IsEmbeddedSubmanifold I r (Module.finrank ℝ E - k) (f ⁻¹' {c}) :=
  isEmbeddedSubmanifold_preimage_of_constantRankOn hr hf.contMDiffOn isOpen_univ
    (subset_univ _) fun y _ ↦ hrank y

/-- At every point `y ∈ f ⁻¹' {c}` of a fiber of a global `C^r` map `f : M → N` (`1 ≤ r`) of
constant rank `k`, the intrinsic tangent subspace of `f ⁻¹' {c}` is `ker (mfderiv I J f y)`. -/
theorem submanifoldTangentSubspace_preimage_constantRank
    {r : ℕ∞ω} [IsManifold I r M] [IsManifold J r N] (hr : 1 ≤ r)
    {f : M → N} {c : N} {k : ℕ}
    (hf : ContMDiff I J r f) (hrank : ∀ x : M, TauCeti.mfderivRank I J f x = k)
    {y : M} (hy : y ∈ f ⁻¹' {c}) :
    submanifoldTangentSubspace I (f ⁻¹' {c}) y = LinearMap.ker (mfderiv I J f y).toLinearMap :=
  submanifoldTangentSubspace_preimage_of_constantRankOn hr hf.contMDiffOn isOpen_univ
    (subset_univ _) (fun z _ ↦ hrank z) hy

end ConstantRankLevelSet

end PaperLib.Manifold
