module

public import PaperLib.Geometry.WaveFront.GaussChart

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# $\mathcal{A}$-Invariance of Planar Jet Criteria and Whitney's Fold Recognition Theorem

This module proves under standard Lean axioms:
1. Smooth inverse-function construction of local diffeomorphisms (`OpenPartialHomeomorph ℝ² ℝ²`)
   from nonvanishing planar Jacobian determinants `planarJacDet Φ p ≠ 0`.
2. Full local smooth $\mathcal{A}$-invariance (`IsPlanarAEquivAt`) of `IsPlanarCorankOneAt` and all
   five Whitney–Rieger–Saji differential criteria (`SatisfiesPlanarFoldCriterionAt` through
   `SatisfiesPlanarBeaksCriterionAt`), yielding standard Lean axioms necessity of the jet criteria
   for fold,
   cusp, swallowtail, lips, and beaks map germs, negative witnesses, and pairwise disjointness.
3. **Whitney's Fold Recognition Theorem** (`isPlanarFoldAt_iff_satisfiesPlanarFoldCriterionAt` and
   `isGaussFoldAt_iff_of_identifier_null`): a $C^\infty$ planar map germ is locally $\mathcal{A}$-
   equivalent to `(u, v) ↦ (u, v^2)` if and only if it satisfies the intrinsic fold criterion.
4. **Hypothesis-sharpness witness** (`gooseModel`, `(u, v) ↦ (u, v^4 + u v^2)`): a corank-1 smooth
   planar map germ with `dΛ(0) = 0` and `det(Hess Λ(0)) < 0` that fails `η² Λ(0) ≠ 0` and is not a
   beaks singularity.

## Main declarations

* `WaveFront.IsPlanarAEquivAt.satisfiesPlanarFoldCriterionAt`..
  `WaveFront.IsPlanarAEquivAt.satisfiesPlanarBeaksCriterionAt`
* `WaveFront.isPlanarFoldAt_iff_satisfiesPlanarFoldCriterionAt`,
  `WaveFront.isPlanarFoldAt_iff_of_identifier_null`,
  `WaveFront.isGaussFoldAt_iff_of_identifier_null`
* `WaveFront.gooseModel`, `WaveFront.gooseModel_beaks_sharpness`
-/

@[expose] public section

open Filter InnerProductGeometry Matrix Set Topology WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace WaveFront

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Local smooth diffeomorphisms on `ℝ²` via the inverse function theorem -/

/-- Construct a smooth `OpenPartialHomeomorph ℝ² ℝ²` at `p` from any smooth map `Φ : ℝ² → ℝ²`
with `planarJacDet Φ p ≠ 0`. -/
theorem exists_openPartialHomeomorph_of_planarJacDet_ne_zero {Φ : ℝ² → ℝ²} {p : ℝ²}
    (hΦc : ContDiffAt ℝ ∞ Φ p) (hdet : planarJacDet Φ p ≠ 0) :
    ∃ φ : OpenPartialHomeomorph ℝ² ℝ²,
      (φ : ℝ² → ℝ²) = Φ ∧ p ∈ φ.source ∧ ContDiffAt ℝ ∞ φ p ∧ ContDiffAt ℝ ∞ φ.symm (Φ p) := by
  set A := fderiv ℝ Φ p
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hA_ker : LinearMap.ker (A : ℝ² →ₗ[ℝ] ℝ²) = ⊥ := by
    have hdet_mat : (LinearMap.toMatrix b b (A : ℝ² →ₗ[ℝ] ℝ²)).det ≠ 0 := by
      rwa [← planarJacDet_eq_det_toMatrix]
    rw [Submodule.eq_bot_iff]; intro v hv
    have hAv : A v = 0 := hv
    have hmv : (LinearMap.toMatrix b b (A : ℝ² →ₗ[ℝ] ℝ²)).mulVec (b.repr v) = 0 := by
      rw [LinearMap.toMatrix_mulVec_repr]; change ⇑(b.repr (A v)) = 0; simp [hAv]
    have hrepr : ⇑(b.repr v) = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet_mat hmv
    have hrepr' : b.repr v = 0 := Finsupp.ext fun i ↦ congrFun hrepr i
    exact b.repr.injective (by simpa using hrepr')
  have hA_range : LinearMap.range (A : ℝ² →ₗ[ℝ] ℝ²) = ⊤ := by
    rw [LinearMap.range_eq_top]
    exact LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hA_ker)
  let e : ℝ² ≃L[ℝ] ℝ² := ContinuousLinearEquiv.ofBijective A hA_ker hA_range
  have hΦ_fd : HasFDerivAt Φ (e : ℝ² →L[ℝ] ℝ²) p :=
    (hΦc.differentiableAt (by simp)).hasFDerivAt
  let φ := hΦc.toOpenPartialHomeomorph Φ hΦ_fd (by simp)
  have hcoe : (φ : ℝ² → ℝ²) = Φ := hΦc.toOpenPartialHomeomorph_coe hΦ_fd (by simp)
  have hmem : p ∈ φ.source := hΦc.mem_toOpenPartialHomeomorph_source hΦ_fd (by simp)
  have htgt : Φ p ∈ φ.target := hΦc.image_mem_toOpenPartialHomeomorph_target hΦ_fd (by simp)
  have hsp : φ.symm (Φ p) = p := by
    have hfp : φ p = Φ p := congrFun hcoe p
    rw [← hfp]; exact φ.left_inv hmem
  refine ⟨φ, hcoe, hmem, hcoe ▸ hΦc, ?_⟩
  exact φ.contDiffAt_symm htgt (hsp.symm ▸ hΦ_fd) (hsp.symm ▸ hΦc)

/-- `planarJacDet` depends only on the germ `=ᶠ[𝓝 p]`. -/
theorem planarJacDet_congr_of_eventuallyEq {f g : ℝ² → ℝ²} {p : ℝ²} (h : f =ᶠ[𝓝 p] g) :
    planarJacDet f p = planarJacDet g p := by
  simp only [planarJacDet_def, partialU_def, partialV_def, h.fderiv_eq]

/-- `planarJacDet` of a smooth map is smooth. -/
theorem planarJacDet_contDiffAt {g : ℝ² → ℝ²} {p : ℝ²} (hg : ContDiffAt ℝ ∞ g p) :
    ContDiffAt ℝ ∞ (planarJacDet g) p :=
  (isPlanarIdentifierAt_planarJacDet hg).1

private theorem eventually_differentiableAt_of_contDiffAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono fun _ hy ↦
    hy.differentiableAt (by simp)

/-- For a differentiable local homeomorphism `θ : OpenPartialHomeomorph ℝ² ℝ²` at `p`, the Fréchet
derivatives of `θ` and `θ.symm` are mutually inverse at `p` and `θ p`. -/
theorem fderiv_openPartialHomeomorph_comp_symm {θ : OpenPartialHomeomorph ℝ² ℝ²} {p : ℝ²}
    (hp : p ∈ θ.source) (hd : DifferentiableAt ℝ θ p) (hds : DifferentiableAt ℝ θ.symm (θ p)) :
    (fderiv ℝ θ p).comp (fderiv ℝ θ.symm (θ p)) = ContinuousLinearMap.id ℝ ℝ² ∧
      (fderiv ℝ θ.symm (θ p)).comp (fderiv ℝ θ p) = ContinuousLinearMap.id ℝ ℝ² := by
  have hpt : θ p ∈ θ.target := θ.map_source hp
  have hsp : θ.symm (θ p) = p := θ.left_inv hp
  have hev_l : θ.symm ∘ θ =ᶠ[𝓝 p] id :=
    Filter.eventually_of_mem (θ.open_source.mem_nhds hp) fun q hq ↦ θ.left_inv hq
  have hev_r : θ ∘ θ.symm =ᶠ[𝓝 (θ p)] id :=
    Filter.eventually_of_mem (θ.open_target.mem_nhds hpt) fun y hy ↦ θ.right_inv hy
  refine ⟨?_, ?_⟩
  · have h1 := hev_r.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_id, fderiv_comp (θ p) (hsp.symm ▸ hd) hds] at h1
    simpa [hsp] using h1
  · have h2 := hev_l.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_id, fderiv_comp p hds hd] at h2
    exact h2

/-- A local smooth diffeomorphism `θ : OpenPartialHomeomorph ℝ² ℝ²` at `p` has nonvanishing
Jacobian determinant `planarJacDet θ p ≠ 0`. -/
theorem planarJacDet_ne_zero_of_openPartialHomeomorph {θ : OpenPartialHomeomorph ℝ² ℝ²} {p : ℝ²}
    (hp : p ∈ θ.source) (hθ : ContDiffAt ℝ ∞ θ p) (hθs : ContDiffAt ℝ ∞ θ.symm (θ p)) :
    planarJacDet θ p ≠ 0 := by
  have hev_l : θ.symm ∘ θ =ᶠ[𝓝 p] id :=
    Filter.eventually_of_mem (θ.open_source.mem_nhds hp) fun q hq ↦ θ.left_inv hq
  have hmul : planarJacDet (θ.symm ∘ θ) p = 1 := by
    rw [planarJacDet_congr_of_eventuallyEq hev_l, planarJacDet_def, partialU_def, partialV_def,
      fderiv_id]
    simp
  rw [planarJacDet_comp (hθs.differentiableAt (by simp)) (hθ.differentiableAt (by simp))] at hmul
  exact right_ne_zero_of_mul_eq_one hmul

/-- Smoothness of the pullback vector field `q ↦ fderiv ℝ θ.symm (θ q) (η (θ q))`. -/
theorem contDiffAt_pullbackField {θ : OpenPartialHomeomorph ℝ² ℝ²} {η : ℝ² → ℝ²} {p : ℝ²}
    (hθ : ContDiffAt ℝ ∞ θ p) (hθs : ContDiffAt ℝ ∞ θ.symm (θ p)) (hη : ContDiffAt ℝ ∞ η (θ p)) :
    ContDiffAt ℝ ∞ (fun q ↦ fderiv ℝ θ.symm (θ q) (η (θ q))) p := by
  have h0 : ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ θ.symm y (EuclideanSpace.single 0 1)) (θ p) :=
    (hθs.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have h1 : ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ θ.symm y (EuclideanSpace.single 1 1)) (θ p) :=
    (hθs.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hηc : ContDiffAt ℝ ∞ (η ∘ θ) p := hη.comp p hθ
  have heq : (fun q ↦ fderiv ℝ θ.symm (θ q) (η (θ q))) =
      fun q ↦ P0 (η (θ q)) • fderiv ℝ θ.symm (θ q) (EuclideanSpace.single 0 1) +
        P1 (η (θ q)) • fderiv ℝ θ.symm (θ q) (EuclideanSpace.single 1 1) := by
    funext q
    have hηq : η (θ q) = P0 (η (θ q)) • EuclideanSpace.single 0 (1 : ℝ) +
        P1 (η (θ q)) • EuclideanSpace.single 1 (1 : ℝ) := by
      ext i; fin_cases i <;> simp [P0, P1]
    conv_lhs => rw [hηq]
    rw [map_add, map_smul, map_smul]
  rw [heq]
  exact ((P0.contDiff.contDiffAt.comp p hηc).smul (h0.comp p hθ)).add
    ((P1.contDiff.contDiffAt.comp p hηc).smul (h1.comp p hθ))

/-- Iterated directional derivatives of `φ ∘ θ` along the pullback vector field
`η_f q := fderiv ℝ θ.symm (θ q) (η (θ q))` agree locally with `(iterDirDeriv η m φ) ∘ θ`. -/
theorem iterDirDeriv_pullback_eventuallyEq {θ : OpenPartialHomeomorph ℝ² ℝ²} {η : ℝ² → ℝ²}
    {φ : ℝ² → ℝ} {p : ℝ²} (hp : p ∈ θ.source) (hθ : ContDiffAt ℝ ∞ θ p)
    (hθs : ContDiffAt ℝ ∞ θ.symm (θ p)) (hη : ContDiffAt ℝ ∞ η (θ p))
    (hφ : ContDiffAt ℝ ∞ φ (θ p)) :
    ∀ m : ℕ, iterDirDeriv (fun q ↦ fderiv ℝ θ.symm (θ q) (η (θ q))) m (φ ∘ θ) =ᶠ[𝓝 p]
      (iterDirDeriv η m φ) ∘ θ
  | 0 => Eventually.of_forall fun _ ↦ rfl
  | m + 1 => by
      set η_f : ℝ² → ℝ² := fun q ↦ fderiv ℝ θ.symm (θ q) (η (θ q))
      have ih := iterDirDeriv_pullback_eventuallyEq hp hθ hθs hη hφ m
      have hψc : ContDiffAt ℝ ∞ (iterDirDeriv η m φ) (θ p) := by
        clear ih
        induction m with
        | zero => exact hφ
        | succ k hk => exact hη.dirDeriv hk (m := ∞) (by simp)
      have hθ_ev := eventually_differentiableAt_of_contDiffAt hθ
      have hθs_ev := hθ.continuousAt.tendsto.eventually
        (eventually_differentiableAt_of_contDiffAt hθs)
      have hψ_ev := hθ.continuousAt.tendsto.eventually
        (eventually_differentiableAt_of_contDiffAt hψc)
      filter_upwards [ih.eventually_nhds, θ.open_source.mem_nhds hp, hθ_ev, hθs_ev, hψ_ev] with
        q (hq_ih : iterDirDeriv η_f m (φ ∘ θ) =ᶠ[𝓝 q] (iterDirDeriv η m φ) ∘ θ)
        hq_src hθq hθsq hψq
      rw [iterDirDeriv_succ, dirDeriv_def, hq_ih.fderiv_eq, fderiv_comp q hψq hθq,
        ContinuousLinearMap.comp_apply]
      have hinv := (fderiv_openPartialHomeomorph_comp_symm hq_src hθq hθsq).1
      have hpush : fderiv ℝ θ q (η_f q) = η (θ q) := by
        simpa [η_f] using DFunLike.congr_fun hinv (η (θ q))
      rw [hpush]; rfl

/-! ### 2. $\mathcal{A}$-invariance of corank-1 and Whitney–Rieger–Saji differential criteria -/

/-- Local smooth $\mathcal{A}$-equivalence preserves smooth corank-1 planar singularities. -/
theorem IsPlanarAEquivAt.isPlanarCorankOneAt {f k : ℝ² → ℝ²} {p₁ p₂ : ℝ²}
    (h : IsPlanarAEquivAt f k p₁ p₂) (hkc : ContDiffAt ℝ ∞ k p₂)
    (hcor : IsPlanarCorankOneAt k p₂) :
    IsPlanarCorankOneAt f p₁ := by
  have hfc : ContDiffAt ℝ ∞ f p₁ := h.contDiffAt_left hkc
  obtain ⟨θ, Θ, hp₁, hθp, hθ, hθs, hfp₁, hΘfp, hΘ, hΘs, heq⟩ := h
  have hcomp_ev : Θ ∘ f =ᶠ[𝓝 p₁] k ∘ θ := heq.mono fun q hq ↦ hq.2
  have hΘ_det : planarJacDet Θ (f p₁) ≠ 0 :=
    planarJacDet_ne_zero_of_openPartialHomeomorph hfp₁ hΘ (hΘfp.symm ▸ hΘs)
  have hjac_eq : planarJacDet Θ (f p₁) * planarJacDet f p₁ =
      planarJacDet k p₂ * planarJacDet θ p₁ := by
    have h1 := planarJacDet_congr_of_eventuallyEq hcomp_ev
    rw [planarJacDet_comp (hΘ.differentiableAt (by simp)) (hfc.differentiableAt (by simp)),
      planarJacDet_comp (hθp ▸ hkc.differentiableAt (by simp))
        (hθ.differentiableAt (by simp)), hθp] at h1
    exact h1
  refine ⟨?_, fun hdf0 ↦ hcor.2 ?_⟩
  · rw [hcor.1, zero_mul] at hjac_eq
    exact (mul_eq_zero.mp hjac_eq).resolve_left hΘ_det
  · have hdf_comp : fderiv ℝ (k ∘ θ) p₁ = 0 := by
      rw [← hcomp_ev.fderiv_eq, fderiv_comp p₁ (hΘ.differentiableAt (by simp))
        (hfc.differentiableAt (by simp)), hdf0, ContinuousLinearMap.comp_zero]
    rw [fderiv_comp p₁ (hθp ▸ hkc.differentiableAt (by simp))
      (hθ.differentiableAt (by simp)), hθp] at hdf_comp
    have hinv := (fderiv_openPartialHomeomorph_comp_symm hp₁
      (hθ.differentiableAt (by simp)) ((hθp ▸ hθs).differentiableAt (by simp))).1
    rw [hθp] at hinv
    have hmul := congrArg (fun L : ℝ² →L[ℝ] ℝ² ↦ L.comp (fderiv ℝ θ.symm p₂)) hdf_comp
    simpa [ContinuousLinearMap.comp_assoc, hinv] using hmul

/-- Pullback of `IsPlanarIdentifierAt` and `IsPlanarNullFieldAt` across `IsPlanarAEquivAt`. -/
private theorem IsPlanarAEquivAt.pullback_identifier_and_null {f k : ℝ² → ℝ²} {Λ : ℝ² → ℝ}
    {η : ℝ² → ℝ²} {p₁ p₂ : ℝ²} (h : IsPlanarAEquivAt f k p₁ p₂) (hkc : ContDiffAt ℝ ∞ k p₂)
    (hΛ : IsPlanarIdentifierAt k Λ p₂) :
    ∃ (θ : OpenPartialHomeomorph ℝ² ℝ²),
      p₁ ∈ θ.source ∧ θ p₁ = p₂ ∧ ContDiffAt ℝ ∞ θ p₁ ∧ ContDiffAt ℝ ∞ θ.symm p₂ ∧
      IsPlanarIdentifierAt f (Λ ∘ θ) p₁ ∧
      (IsPlanarNullFieldAt k Λ η p₂ →
        IsPlanarNullFieldAt f (Λ ∘ θ) (fun q ↦ fderiv ℝ θ.symm (θ q) (η (θ q))) p₁) := by
  have hfc : ContDiffAt ℝ ∞ f p₁ := h.contDiffAt_left hkc
  obtain ⟨θ, Θ, hp₁, hθp, hθ, hθs, hfp₁, hΘfp, hΘ, hΘs, heq⟩ := h
  refine ⟨θ, hp₁, hθp, hθ, hθs, ?_, fun hη ↦ ?_⟩
  · obtain ⟨hΛc, μ, hμc, hμ0, heq_μ⟩ := hΛ
    have hΘ_det_ne : planarJacDet Θ (f p₁) ≠ 0 :=
      planarJacDet_ne_zero_of_openPartialHomeomorph hfp₁ hΘ (hΘfp.symm ▸ hΘs)
    have hθ_det_ne : planarJacDet θ p₁ ≠ 0 :=
      planarJacDet_ne_zero_of_openPartialHomeomorph hp₁ hθ (hθp ▸ hθs)
    let μ_f : ℝ² → ℝ := fun q ↦ planarJacDet θ q / planarJacDet Θ (f q) * μ (θ q)
    have hμ_f_c : ContDiffAt ℝ ∞ μ_f p₁ :=
      (((planarJacDet_contDiffAt hθ).div ((planarJacDet_contDiffAt hΘ).comp p₁ hfc) hΘ_det_ne).mul
        ((hθp ▸ hμc).comp p₁ hθ))
    have hμ_f_0 : μ_f p₁ ≠ 0 :=
      mul_ne_zero (div_ne_zero hθ_det_ne hΘ_det_ne) (by simpa [hθp] using hμ0)
    refine ⟨(hθp ▸ hΛc).comp p₁ hθ, μ_f, hμ_f_c, hμ_f_0, ?_⟩
    have hcomp_ev : Θ ∘ f =ᶠ[𝓝 p₁] k ∘ θ := heq.mono fun q hq ↦ hq.2
    have hf_ev := eventually_differentiableAt_of_contDiffAt hfc
    have hθ_ev := eventually_differentiableAt_of_contDiffAt hθ
    have hΘ_ev := hfc.continuousAt.tendsto.eventually
      (eventually_differentiableAt_of_contDiffAt hΘ)
    have hk_ev := hθ.continuousAt.tendsto.eventually
      (eventually_differentiableAt_of_contDiffAt (hθp ▸ hkc))
    have hμ_ev := hθ.continuousAt.tendsto.eventually (hθp ▸ heq_μ)
    have hdetΘ_ev := ((planarJacDet_contDiffAt hΘ).comp p₁ hfc).continuousAt.eventually_ne
      hΘ_det_ne
    filter_upwards [hcomp_ev.eventually_nhds, hf_ev, hθ_ev, hΘ_ev, hk_ev, hμ_ev, hdetΘ_ev]
      with q (hcq : Θ ∘ f =ᶠ[𝓝 q] k ∘ θ) hfq hθq hΘq hkq hμq hdetΘq
    have h1 := planarJacDet_congr_of_eventuallyEq hcq
    rw [planarJacDet_comp hΘq hfq, planarJacDet_comp hkq hθq, hμq] at h1
    dsimp only [μ_f, Function.comp_apply] at *
    field_simp [hdetΘq]
    linear_combination h1
  · set η_f : ℝ² → ℝ² := fun q ↦ fderiv ℝ θ.symm (θ q) (η (θ q))
    have hη_f_c : ContDiffAt ℝ ∞ η_f p₁ :=
      contDiffAt_pullbackField hθ (hθp ▸ hθs) (hθp ▸ hη.1)
    have hinv_p := (fderiv_openPartialHomeomorph_comp_symm hp₁
      (hθ.differentiableAt (by simp)) ((hθp ▸ hθs).differentiableAt (by simp))).1
    have hη_f_0 : η_f p₁ ≠ 0 := by
      intro hz
      have hpush : fderiv ℝ θ p₁ (η_f p₁) = η p₂ := by
        have := DFunLike.congr_fun hinv_p (η (θ p₁))
        simpa [η_f, hθp] using this
      rw [hz, map_zero] at hpush
      exact hη.2.1 hpush.symm
    refine ⟨hη_f_c, hη_f_0, ?_⟩
    have hcomp_ev : Θ ∘ f =ᶠ[𝓝 p₁] k ∘ θ := heq.mono fun q hq ↦ hq.2
    have hf_ev := eventually_differentiableAt_of_contDiffAt hfc
    have hθ_ev := eventually_differentiableAt_of_contDiffAt hθ
    have hθs_ev := hθ.continuousAt.tendsto.eventually
      (eventually_differentiableAt_of_contDiffAt (hθp ▸ hθs))
    have hΘ_ev := hfc.continuousAt.tendsto.eventually
      (eventually_differentiableAt_of_contDiffAt hΘ)
    have hΘs_ev := (hΘ.comp p₁ hfc).continuousAt.tendsto.eventually
      (eventually_differentiableAt_of_contDiffAt (hΘfp.symm ▸ hΘs))
    have hk_ev := hθ.continuousAt.tendsto.eventually
      (eventually_differentiableAt_of_contDiffAt (hθp ▸ hkc))
    have hnull_ev := hθ.continuousAt.tendsto.eventually (hθp ▸ hη.2.2)
    filter_upwards [heq, hcomp_ev.eventually_nhds, θ.open_source.mem_nhds hp₁,
      hf_ev, hθ_ev, hθs_ev, hΘ_ev, hΘs_ev, hk_ev, hnull_ev]
      with q hq_mem (hcq : Θ ∘ f =ᶠ[𝓝 q] k ∘ θ) hq_src hfq hθq hθsq hΘq hΘsq hkq hnullq hΛq
    have hpush : fderiv ℝ θ q (η_f q) = η (θ q) := by
      simpa [η_f] using DFunLike.congr_fun
        (fderiv_openPartialHomeomorph_comp_symm hq_src hθq hθsq).1 (η (θ q))
    have hfd_eq := DFunLike.congr_fun (hcq.fderiv_eq (𝕜 := ℝ)) (η_f q)
    rw [fderiv_comp q hΘq hfq, fderiv_comp q hkq hθq,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hpush,
      hnullq hΛq] at hfd_eq
    have hΘ_inv := (fderiv_openPartialHomeomorph_comp_symm hq_mem.1 hΘq hΘsq).2
    have happly := congrArg (fderiv ℝ Θ.symm (Θ (f q))) hfd_eq
    simpa [map_zero] using (DFunLike.congr_fun hΘ_inv (fderiv ℝ f q (η_f q))).symm.trans happly

/-- Local smooth $\mathcal{A}$-equivalence preserves `SatisfiesPlanarFoldCriterionAt`. -/
theorem IsPlanarAEquivAt.satisfiesPlanarFoldCriterionAt {f k : ℝ² → ℝ²} {p₁ p₂ : ℝ²}
    (h : IsPlanarAEquivAt f k p₁ p₂) (hkc : ContDiffAt ℝ ∞ k p₂)
    (hk : SatisfiesPlanarFoldCriterionAt k p₂) :
    SatisfiesPlanarFoldCriterionAt f p₁ := by
  obtain ⟨Λ, η, hcor, hΛ, hη, h1⟩ := hk
  obtain ⟨θ, hp₁, hθp, hθ, hθs, hΛ_f, hη_imp⟩ := h.pullback_identifier_and_null hkc hΛ
  refine ⟨Λ ∘ θ, fun q ↦ fderiv ℝ θ.symm (θ q) (η (θ q)),
    h.isPlanarCorankOneAt hkc hcor, hΛ_f, hη_imp hη, ?_⟩
  have hev := iterDirDeriv_pullback_eventuallyEq hp₁ hθ (hθp ▸ hθs) (hθp ▸ hη.1) (hθp ▸ hΛ.1) 1
  change iterDirDeriv (fun q ↦ fderiv ℝ θ.symm (θ q) (η (θ q))) 1 (Λ ∘ θ) p₁ ≠ 0
  rw [hev.self_of_nhds, Function.comp_apply, hθp, iterDirDeriv_one]
  exact h1

/-- Local smooth $\mathcal{A}$-equivalence preserves `SatisfiesPlanarCuspCriterionAt`. -/
theorem IsPlanarAEquivAt.satisfiesPlanarCuspCriterionAt {f k : ℝ² → ℝ²} {p₁ p₂ : ℝ²}
    (h : IsPlanarAEquivAt f k p₁ p₂) (hkc : ContDiffAt ℝ ∞ k p₂)
    (hk : SatisfiesPlanarCuspCriterionAt k p₂) :
    SatisfiesPlanarCuspCriterionAt f p₁ := by
  obtain ⟨Λ, η, hcor, hΛ, hη, hdΛ, h1, h2⟩ := hk
  obtain ⟨θ, hp₁, hθp, hθ, hθs, hΛ_f, hη_imp⟩ := h.pullback_identifier_and_null hkc hΛ
  have hdΛ_f : fderiv ℝ (Λ ∘ θ) p₁ ≠ 0 := by
    intro hz
    rw [fderiv_comp p₁ (hθp ▸ hΛ.1.differentiableAt (by simp))
      (hθ.differentiableAt (by simp)), hθp] at hz
    have hinv := (fderiv_openPartialHomeomorph_comp_symm hp₁
      (hθ.differentiableAt (by simp)) ((hθp ▸ hθs).differentiableAt (by simp))).1
    rw [hθp] at hinv
    have hmul := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L.comp (fderiv ℝ θ.symm p₂)) hz
    exact hdΛ (by simpa [ContinuousLinearMap.comp_assoc, hinv] using hmul)
  have hev1 := iterDirDeriv_pullback_eventuallyEq hp₁ hθ (hθp ▸ hθs) (hθp ▸ hη.1) (hθp ▸ hΛ.1) 1
  have hev2 := iterDirDeriv_pullback_eventuallyEq hp₁ hθ (hθp ▸ hθs) (hθp ▸ hη.1) (hθp ▸ hΛ.1) 2
  refine ⟨Λ ∘ θ, fun q ↦ fderiv ℝ θ.symm (θ q) (η (θ q)),
    h.isPlanarCorankOneAt hkc hcor, hΛ_f, hη_imp hη, hdΛ_f, ?_, ?_⟩
  · change iterDirDeriv (fun q ↦ fderiv ℝ θ.symm (θ q) (η (θ q))) 1 (Λ ∘ θ) p₁ = 0
    rw [hev1.self_of_nhds, Function.comp_apply, hθp, iterDirDeriv_one]
    exact h1
  · rw [hev2.self_of_nhds, Function.comp_apply, hθp]
    exact h2

/-- Local smooth $\mathcal{A}$-equivalence preserves `SatisfiesPlanarSwallowtailCriterionAt`. -/
theorem IsPlanarAEquivAt.satisfiesPlanarSwallowtailCriterionAt {f k : ℝ² → ℝ²} {p₁ p₂ : ℝ²}
    (h : IsPlanarAEquivAt f k p₁ p₂) (hkc : ContDiffAt ℝ ∞ k p₂)
    (hk : SatisfiesPlanarSwallowtailCriterionAt k p₂) :
    SatisfiesPlanarSwallowtailCriterionAt f p₁ := by
  obtain ⟨Λ, η, hcor, hΛ, hη, hdΛ, h1, h2, h3⟩ := hk
  obtain ⟨θ, hp₁, hθp, hθ, hθs, hΛ_f, hη_imp⟩ := h.pullback_identifier_and_null hkc hΛ
  have hdΛ_f : fderiv ℝ (Λ ∘ θ) p₁ ≠ 0 := by
    intro hz
    rw [fderiv_comp p₁ (hθp ▸ hΛ.1.differentiableAt (by simp))
      (hθ.differentiableAt (by simp)), hθp] at hz
    have hinv := (fderiv_openPartialHomeomorph_comp_symm hp₁
      (hθ.differentiableAt (by simp)) ((hθp ▸ hθs).differentiableAt (by simp))).1
    rw [hθp] at hinv
    have hmul := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L.comp (fderiv ℝ θ.symm p₂)) hz
    exact hdΛ (by simpa [ContinuousLinearMap.comp_assoc, hinv] using hmul)
  have hev1 := iterDirDeriv_pullback_eventuallyEq hp₁ hθ (hθp ▸ hθs) (hθp ▸ hη.1) (hθp ▸ hΛ.1) 1
  have hev2 := iterDirDeriv_pullback_eventuallyEq hp₁ hθ (hθp ▸ hθs) (hθp ▸ hη.1) (hθp ▸ hΛ.1) 2
  have hev3 := iterDirDeriv_pullback_eventuallyEq hp₁ hθ (hθp ▸ hθs) (hθp ▸ hη.1) (hθp ▸ hΛ.1) 3
  refine ⟨Λ ∘ θ, fun q ↦ fderiv ℝ θ.symm (θ q) (η (θ q)),
    h.isPlanarCorankOneAt hkc hcor, hΛ_f, hη_imp hη, hdΛ_f, ?_, ?_, ?_⟩
  · change iterDirDeriv (fun q ↦ fderiv ℝ θ.symm (θ q) (η (θ q))) 1 (Λ ∘ θ) p₁ = 0
    rw [hev1.self_of_nhds, Function.comp_apply, hθp, iterDirDeriv_one]
    exact h1
  · rw [hev2.self_of_nhds, Function.comp_apply, hθp]
    exact h2
  · rw [hev3.self_of_nhds, Function.comp_apply, hθp]
    exact h3

/-- Local smooth $\mathcal{A}$-equivalence preserves `SatisfiesPlanarLipsCriterionAt`. -/
theorem IsPlanarAEquivAt.satisfiesPlanarLipsCriterionAt {f k : ℝ² → ℝ²} {p₁ p₂ : ℝ²}
    (h : IsPlanarAEquivAt f k p₁ p₂) (hkc : ContDiffAt ℝ ∞ k p₂)
    (hk : SatisfiesPlanarLipsCriterionAt k p₂) :
    SatisfiesPlanarLipsCriterionAt f p₁ := by
  obtain ⟨Λ, hcor, hΛ, hcrit, hpos⟩ := hk
  obtain ⟨θ, hp₁, hθp, hθ, hθs, hΛ_f, _⟩ := h.pullback_identifier_and_null (η := 0) hkc hΛ
  have hcrit_f : fderiv ℝ (Λ ∘ θ) p₁ = 0 := by
    rw [fderiv_comp p₁ (hθp ▸ hΛ.1.differentiableAt (by simp))
      (hθ.differentiableAt (by simp)), hθp, hcrit, ContinuousLinearMap.zero_comp]
  have hθ_det : planarJacDet θ p₁ ≠ 0 :=
    planarJacDet_ne_zero_of_openPartialHomeomorph hp₁ hθ (hθp ▸ hθs)
  have hdet_eq := planarHessian_det_comp_of_critical
    (hθp ▸ hΛ.1.of_le (by simp)) (hθ.of_le (by simp)) (by simpa [hθp] using hcrit)
  refine ⟨Λ ∘ θ, h.isPlanarCorankOneAt hkc hcor, hΛ_f, hcrit_f, ?_⟩
  rw [hdet_eq, hθp]
  exact mul_pos (sq_pos_of_ne_zero hθ_det) hpos

/-- Local smooth $\mathcal{A}$-equivalence preserves `SatisfiesPlanarBeaksCriterionAt`. -/
theorem IsPlanarAEquivAt.satisfiesPlanarBeaksCriterionAt {f k : ℝ² → ℝ²} {p₁ p₂ : ℝ²}
    (h : IsPlanarAEquivAt f k p₁ p₂) (hkc : ContDiffAt ℝ ∞ k p₂)
    (hk : SatisfiesPlanarBeaksCriterionAt k p₂) :
    SatisfiesPlanarBeaksCriterionAt f p₁ := by
  obtain ⟨Λ, η, hcor, hΛ, hη, hcrit, hneg, h2⟩ := hk
  obtain ⟨θ, hp₁, hθp, hθ, hθs, hΛ_f, hη_imp⟩ := h.pullback_identifier_and_null hkc hΛ
  have hcrit_f : fderiv ℝ (Λ ∘ θ) p₁ = 0 := by
    rw [fderiv_comp p₁ (hθp ▸ hΛ.1.differentiableAt (by simp))
      (hθ.differentiableAt (by simp)), hθp, hcrit, ContinuousLinearMap.zero_comp]
  have hθ_det : planarJacDet θ p₁ ≠ 0 :=
    planarJacDet_ne_zero_of_openPartialHomeomorph hp₁ hθ (hθp ▸ hθs)
  have hdet_eq := planarHessian_det_comp_of_critical
    (hθp ▸ hΛ.1.of_le (by simp)) (hθ.of_le (by simp)) (by simpa [hθp] using hcrit)
  have hev2 := iterDirDeriv_pullback_eventuallyEq hp₁ hθ (hθp ▸ hθs) (hθp ▸ hη.1) (hθp ▸ hΛ.1) 2
  refine ⟨Λ ∘ θ, fun q ↦ fderiv ℝ θ.symm (θ q) (η (θ q)),
    h.isPlanarCorankOneAt hkc hcor, hΛ_f, hη_imp hη, hcrit_f, ?_, ?_⟩
  · rw [hdet_eq, hθp]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hθ_det) hneg
  · rw [hev2.self_of_nhds, Function.comp_apply, hθp]
    exact h2

/-! ### 3. necessity of the differential criteria for planar and Gauss singularities (under standard
  Lean axioms) -/

private lemma contDiff_planarGraph {F : ℝ² → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun q : ℝ² ↦ (toLp 2 ![q 0, F q] : ℝ²)) := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  have heq : (fun q : ℝ² ↦ (toLp 2 ![q 0, F q] : ℝ²)) =
      fun q ↦ P0 q • EuclideanSpace.single 0 (1 : ℝ) +
        F q • EuclideanSpace.single 1 (1 : ℝ) := by
    funext q; ext i; fin_cases i <;> simp [P0]
  rw [heq]
  exact (P0.contDiff.smul contDiff_const).add (hF.smul contDiff_const)

/-- `planarFoldModel` is $C^\infty$ on `ℝ²`. -/
theorem contDiff_planarFoldModel : ContDiff ℝ ∞ planarFoldModel :=
  contDiff_planarGraph ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).contDiff.pow 2)

/-- `planarCuspModel` is $C^\infty$ on `ℝ²`. -/
theorem contDiff_planarCuspModel : ContDiff ℝ ∞ planarCuspModel := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  exact contDiff_planarGraph ((P1.contDiff.pow 3).add (P0.contDiff.mul P1.contDiff))

/-- `planarSwallowtailModel` is $C^\infty$ on `ℝ²`. -/
theorem contDiff_planarSwallowtailModel : ContDiff ℝ ∞ planarSwallowtailModel := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  exact contDiff_planarGraph ((P1.contDiff.pow 4).add (P0.contDiff.mul P1.contDiff))

/-- `planarLipsModel` is $C^\infty$ on `ℝ²`. -/
theorem contDiff_planarLipsModel : ContDiff ℝ ∞ planarLipsModel := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  exact contDiff_planarGraph ((P1.contDiff.pow 3).add ((P0.contDiff.pow 2).mul P1.contDiff))

/-- `planarBeaksModel` is $C^\infty$ on `ℝ²`. -/
theorem contDiff_planarBeaksModel : ContDiff ℝ ∞ planarBeaksModel := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  exact contDiff_planarGraph ((P1.contDiff.pow 3).sub ((P0.contDiff.pow 2).mul P1.contDiff))

/-- Standard Lean axioms necessity: every planar fold germ satisfies
  `SatisfiesPlanarFoldCriterionAt`. -/
theorem IsPlanarFoldAt.satisfiesPlanarFoldCriterionAt {g : ℝ² → ℝ²} {p : ℝ²}
    (h : IsPlanarFoldAt g p) : SatisfiesPlanarFoldCriterionAt g p :=
  IsPlanarAEquivAt.satisfiesPlanarFoldCriterionAt h contDiff_planarFoldModel.contDiffAt
    satisfiesPlanarFoldCriterionAt_planarFoldModel_zero

/-- Standard Lean axioms necessity: every planar cusp germ satisfies
  `SatisfiesPlanarCuspCriterionAt`. -/
theorem IsPlanarCuspAt.satisfiesPlanarCuspCriterionAt {g : ℝ² → ℝ²} {p : ℝ²}
    (h : IsPlanarCuspAt g p) : SatisfiesPlanarCuspCriterionAt g p :=
  IsPlanarAEquivAt.satisfiesPlanarCuspCriterionAt h contDiff_planarCuspModel.contDiffAt
    satisfiesPlanarCuspCriterionAt_planarCuspModel_zero

/-- Standard Lean axioms necessity: every planar swallowtail germ satisfies
`SatisfiesPlanarSwallowtailCriterionAt`. -/
theorem IsPlanarSwallowtailAt.satisfiesPlanarSwallowtailCriterionAt {g : ℝ² → ℝ²} {p : ℝ²}
    (h : IsPlanarSwallowtailAt g p) : SatisfiesPlanarSwallowtailCriterionAt g p :=
  IsPlanarAEquivAt.satisfiesPlanarSwallowtailCriterionAt h
    contDiff_planarSwallowtailModel.contDiffAt
    satisfiesPlanarSwallowtailCriterionAt_planarSwallowtailModel_zero

/-- Standard Lean axioms necessity: every planar lips germ satisfies
  `SatisfiesPlanarLipsCriterionAt`. -/
theorem IsPlanarLipsAt.satisfiesPlanarLipsCriterionAt {g : ℝ² → ℝ²} {p : ℝ²}
    (h : IsPlanarLipsAt g p) : SatisfiesPlanarLipsCriterionAt g p :=
  IsPlanarAEquivAt.satisfiesPlanarLipsCriterionAt h contDiff_planarLipsModel.contDiffAt
    satisfiesPlanarLipsCriterionAt_planarLipsModel_zero

/-- Standard Lean axioms necessity: every planar beaks germ satisfies
  `SatisfiesPlanarBeaksCriterionAt`. -/
theorem IsPlanarBeaksAt.satisfiesPlanarBeaksCriterionAt {g : ℝ² → ℝ²} {p : ℝ²}
    (h : IsPlanarBeaksAt g p) : SatisfiesPlanarBeaksCriterionAt g p :=
  IsPlanarAEquivAt.satisfiesPlanarBeaksCriterionAt h contDiff_planarBeaksModel.contDiffAt
    satisfiesPlanarBeaksCriterionAt_planarBeaksModel_zero

/-- Negative witness: the identity map on `ℝ²` is not a planar fold at `0`. -/
theorem not_isPlanarFoldAt_id_zero : ¬ IsPlanarFoldAt (id : ℝ² → ℝ²) 0 :=
  fun h ↦ not_satisfiesPlanarFoldCriterionAt_id_zero h.satisfiesPlanarFoldCriterionAt

/-- Negative witness: the identity map on `ℝ²` is not a planar cusp at `0`. -/
theorem not_isPlanarCuspAt_id_zero : ¬ IsPlanarCuspAt (id : ℝ² → ℝ²) 0 :=
  fun h ↦ not_satisfiesPlanarCuspCriterionAt_id_zero h.satisfiesPlanarCuspCriterionAt

/-- Negative witness: the identity map on `ℝ²` is not a planar swallowtail at `0`. -/
theorem not_isPlanarSwallowtailAt_id_zero : ¬ IsPlanarSwallowtailAt (id : ℝ² → ℝ²) 0 :=
  fun h ↦ not_satisfiesPlanarSwallowtailCriterionAt_id_zero h.satisfiesPlanarSwallowtailCriterionAt

/-- Negative witness: the identity map on `ℝ²` is not a planar lips singularity at `0`. -/
theorem not_isPlanarLipsAt_id_zero : ¬ IsPlanarLipsAt (id : ℝ² → ℝ²) 0 :=
  fun h ↦ not_isPlanarCorankOneAt_id h.satisfiesPlanarLipsCriterionAt.choose_spec.1

/-- Negative witness: the identity map on `ℝ²` is not a planar beaks singularity at `0`. -/
theorem not_isPlanarBeaksAt_id_zero : ¬ IsPlanarBeaksAt (id : ℝ² → ℝ²) 0 :=
  fun h ↦ not_satisfiesPlanarBeaksCriterionAt_id_zero h.satisfiesPlanarBeaksCriterionAt

/-- If `ν` has a spherical fold singularity at `p`, then `gaussIdentifier ν p = 0`. -/
theorem IsGaussFoldAt.gaussIdentifier_eq_zero {ν : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hopen : IsOpen U) (hp : p ∈ U) (hνc : ContDiffOn ℝ ∞ ν U) (hunit : ∀ r ∈ U, ‖ν r‖ = 1)
    (hfold : IsGaussFoldAt ν p) :
    gaussIdentifier ν p = 0 := by
  obtain ⟨_, _, hcor, _, _, _⟩ := hfold.satisfiesPlanarFoldCriterionAt
  have hjac := hcor.1
  rw [planarJacDet_gaussChart_eq_mul_gaussIdentifier hopen hp hp hνc hunit,
    real_inner_self_eq_norm_sq, hunit p hp, one_pow, one_mul] at hjac
  exact hjac

/-- If `ν` has a spherical cusp singularity at `p`, then every smooth singularity identifier `Λ`
of `gaussChart ν p` at `p` has nonvanishing differential at `p`. -/
theorem IsGaussCuspAt.fderiv_identifier_ne_zero {ν : ℝ² → ℝ³} {Λ : ℝ² → ℝ} {p : ℝ²}
    (hcusp : IsGaussCuspAt ν p) (hΛ : IsPlanarIdentifierAt (gaussChart ν p) Λ p)
    (hΛ0 : Λ p = 0) :
    fderiv ℝ Λ p ≠ 0 := by
  obtain ⟨Λ', _, hcor, hΛ', _, hdΛ', _, _⟩ := hcusp.satisfiesPlanarCuspCriterionAt
  intro h0
  apply hdΛ'
  rw [hΛ'.fderiv_eq_zero_iff (hΛ'.eq_zero_iff.mpr hcor.1), ← hΛ.fderiv_eq_zero_iff hΛ0]
  exact h0

/-! ### 4. Whitney Fold Recognition Theorem (under standard Lean axioms)-/

/-- Auxiliary graph-form Whitney fold recognition at the origin: if `h : ℝ² → ℝ` is $C^\infty$
at `0` with `h 0 = 0`, `partialV h 0 = 0`, and `partialV (partialV h) 0 ≠ 0`, then
`q ↦ (q 0, h q)` is a planar fold at `0`. -/
private theorem isPlanarFoldAt_graph_of_partialVV_ne_zero {h : ℝ² → ℝ}
    (hhc : ContDiffAt ℝ ∞ h 0) (hh0 : h 0 = 0) (hhv0 : partialV h 0 = 0)
    (hhvv0 : partialV (partialV h) 0 ≠ 0) :
    IsPlanarFoldAt (fun q : ℝ² ↦ toLp 2 ![q 0, h q]) 0 := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hvec_c : ∀ {a b : ℝ² → ℝ} {p : ℝ²}, ContDiffAt ℝ ∞ a p → ContDiffAt ℝ ∞ b p →
      ContDiffAt ℝ ∞ (fun q : ℝ² ↦ (toLp 2 ![a q, b q] : ℝ²)) p := by
    intro a b p ha hb
    have heq : (fun q : ℝ² ↦ (toLp 2 ![a q, b q] : ℝ²)) =
        fun q ↦ a q • EuclideanSpace.single 0 (1 : ℝ) +
          b q • EuclideanSpace.single 1 (1 : ℝ) := by
      funext q; ext i; fin_cases i <;> simp
    rw [heq]; exact (ha.smul contDiffAt_const).add (hb.smul contDiffAt_const)
  have hvec_jac : ∀ {b : ℝ² → ℝ}, DifferentiableAt ℝ b 0 →
      planarJacDet (fun q : ℝ² ↦ (toLp 2 ![q 0, b q] : ℝ²)) 0 = partialV b 0 :=
    fun hb ↦ planarJacDet_graph hb
  -- Step 1: Straighten the critical locus `partialV h = 0` via `Ψ(u, v) = (u, partialV h (u, v))`.
  have hhv_c : ContDiffAt ℝ ∞ (partialV h) 0 := hhc.partialV (m := ∞) (by simp)
  let Ψ : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0, partialV h q]
  have hΨ_c : ContDiffAt ℝ ∞ Ψ 0 := hvec_c P0.contDiff.contDiffAt hhv_c
  have hΨ0 : Ψ 0 = 0 := by ext i; fin_cases i <;> simp [Ψ, hhv0]
  have hΨ_det : planarJacDet Ψ 0 ≠ 0 := by
    rw [hvec_jac (hhv_c.differentiableAt (by simp))]; exact hhvv0
  obtain ⟨ψ, hψ_coe, h0_ψ, hψ_c, hψs_c⟩ :=
    exists_openPartialHomeomorph_of_planarJacDet_ne_zero hΨ_c hΨ_det
  rw [hΨ0] at hψs_c
  -- Smooth curve `c(u) := (ψ.symm (u, 0))_1` solving `partialV h (u, c(u)) = 0`.
  let ι₀ : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0, 0]
  have hι₀_c : ContDiffAt ℝ ∞ ι₀ 0 := hvec_c P0.contDiff.contDiffAt contDiffAt_const
  have hι₀0 : ι₀ 0 = 0 := by ext i; fin_cases i <;> simp [ι₀]
  let c_map : ℝ² → ℝ := fun q ↦ ψ.symm (ι₀ q) 1
  have hc_c : ContDiffAt ℝ ∞ c_map 0 :=
    P1.contDiff.contDiffAt.comp 0 ((hι₀0.symm ▸ hψs_c).comp 0 hι₀_c)
  have hc0 : c_map 0 = 0 := by
    have hsp : ψ.symm 0 = 0 := by simpa [hψ_coe, hΨ0] using ψ.left_inv h0_ψ
    simp [c_map, hι₀0, hsp]
  have hc_sol : ∀ᶠ q in 𝓝 (0 : ℝ²), partialV h (toLp 2 ![q 0, c_map q]) = 0 := by
    have htgt : (0 : ℝ²) ∈ ψ.target := by simpa [hψ_coe, hΨ0] using ψ.map_source h0_ψ
    have hmem := hι₀_c.continuousAt.tendsto.eventually (hι₀0.symm ▸ ψ.open_target.mem_nhds htgt)
    filter_upwards [hmem] with q hq
    have hr := ψ.right_inv hq
    rw [hψ_coe] at hr
    have hr0 : ψ.symm (ι₀ q) 0 = q 0 := by
      have := congrArg (fun z : ℝ² ↦ z 0) hr; simpa [Ψ, ι₀] using this
    have hr1 : partialV h (ψ.symm (ι₀ q)) = 0 := by
      have := congrArg (fun z : ℝ² ↦ z 1) hr; simpa [Ψ, ι₀] using this
    have hpt : (toLp 2 ![q 0, c_map q] : ℝ²) = ψ.symm (ι₀ q) := by
      ext i; fin_cases i <;> simp [c_map, hr0]
    rw [hpt, hr1]
  -- Shear source `(u, w) ↦ (u, w + c_map(u, 0))` and target `(X, Y) ↦ (X, Y - h(X, c_map(X, 0)))`.
  let c₁ : ℝ → ℝ := fun u ↦ c_map (toLp 2 ![u, 0])
  have hc₁_comp : ∀ q : ℝ², c₁ (q 0) = c_map q := fun q ↦ by simp [c₁, c_map, ι₀]
  let Φ₁ : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0, q 1 - c_map q]
  have hΦ₁_c : ContDiffAt ℝ ∞ Φ₁ 0 :=
    hvec_c P0.contDiff.contDiffAt (P1.contDiff.contDiffAt.sub hc_c)
  have hΦ₁0 : Φ₁ 0 = 0 := by ext i; fin_cases i <;> simp [Φ₁, hc0]
  have hΦ₁_det : planarJacDet Φ₁ 0 ≠ 0 := by
    have hd_sub : DifferentiableAt ℝ (fun q : ℝ² ↦ q 1 - c_map q) 0 :=
      P1.differentiableAt.fun_sub (hc_c.differentiableAt (by simp))
    rw [hvec_jac hd_sub]
    have hcv : partialV c_map 0 = 0 := by
      rw [partialV_eq_deriv (hc_c.differentiableAt (by simp))]
      have hconst : (fun t : ℝ ↦ c_map (toLp 2 ![(0 : ℝ²) 0, t])) = fun _ ↦ c_map 0 := by
        funext t; simp [c_map, ι₀]
      rw [hconst]; simp
    have hP1v : partialV P1 0 = 1 := by rw [partialV_def, P1.fderiv]; simp [P1]
    change partialV (fun q ↦ P1 q - c_map q) 0 ≠ 0
    rw [partialV_sub P1.differentiableAt (hc_c.differentiableAt (by simp)), hP1v, hcv]
    norm_num
  obtain ⟨θ₁, hθ₁_coe, h0_θ₁, hθ₁_c, hθ₁s_c⟩ :=
    exists_openPartialHomeomorph_of_planarJacDet_ne_zero hΦ₁_c hΦ₁_det
  rw [hΦ₁0] at hθ₁s_c
  let baseVal : ℝ² → ℝ := fun X ↦ h (toLp 2 ![X 0, c_map X])
  have hbase_pt : (toLp 2 ![(0 : ℝ²) 0, c_map 0] : ℝ²) = 0 := by
    ext i; fin_cases i <;> simp [hc0]
  have hbase_c : ContDiffAt ℝ ∞ baseVal 0 :=
    (hbase_pt.symm ▸ hhc).comp 0 (hvec_c P0.contDiff.contDiffAt hc_c)
  have hbase0 : baseVal 0 = 0 := by
    dsimp only [baseVal]
    rw [hbase_pt, hh0]
  let Ξ₁ : ℝ² → ℝ² := fun X ↦ toLp 2 ![X 0, X 1 - baseVal X]
  have hΞ₁_c : ContDiffAt ℝ ∞ Ξ₁ 0 :=
    hvec_c P0.contDiff.contDiffAt (P1.contDiff.contDiffAt.sub hbase_c)
  have hΞ₁0 : Ξ₁ 0 = 0 := by ext i; fin_cases i <;> simp [Ξ₁, hbase0]
  have hΞ₁_det : planarJacDet Ξ₁ 0 ≠ 0 := by
    have hd_sub : DifferentiableAt ℝ (fun X : ℝ² ↦ X 1 - baseVal X) 0 :=
      P1.differentiableAt.fun_sub (hbase_c.differentiableAt (by simp))
    rw [hvec_jac hd_sub]
    have hbv : partialV baseVal 0 = 0 := by
      rw [partialV_eq_deriv (hbase_c.differentiableAt (by simp))]
      have hconst : (fun t : ℝ ↦ baseVal (toLp 2 ![(0 : ℝ²) 0, t])) = fun _ ↦ baseVal 0 := by
        funext t; simp [baseVal, c_map, ι₀]
      rw [hconst]; simp
    have hP1v : partialV P1 0 = 1 := by rw [partialV_def, P1.fderiv]; simp [P1]
    change partialV (fun X ↦ P1 X - baseVal X) 0 ≠ 0
    rw [partialV_sub P1.differentiableAt (hbase_c.differentiableAt (by simp)), hP1v, hbv]
    norm_num
  obtain ⟨Θ₁, hΘ₁_coe, h0_Θ₁, hΘ₁_c, hΘ₁s_c⟩ :=
    exists_openPartialHomeomorph_of_planarJacDet_ne_zero hΞ₁_c hΞ₁_det
  rw [hΞ₁0] at hΘ₁s_c
  -- Centered function `h₂(u, w) := h(u, w + c_map(u, w)) - h(u, c_map(u, w))`.
  let shift : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0, q 1 + c_map q]
  have hshift0 : shift 0 = 0 := by ext i; fin_cases i <;> simp [shift, hc0]
  have hshift_c : ContDiffAt ℝ ∞ shift 0 :=
    hvec_c P0.contDiff.contDiffAt (P1.contDiff.contDiffAt.add hc_c)
  let h₂ : ℝ² → ℝ := fun q ↦ h (shift q) - baseVal q
  have hh₂_c : ContDiffAt ℝ ∞ h₂ 0 := ((hshift0.symm ▸ hhc).comp 0 hshift_c).sub hbase_c
  let g₀ : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0, h q]
  let g₂ : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0, h₂ q]
  have hg₀0 : g₀ 0 = 0 := by ext i; fin_cases i <;> simp [g₀, hh0]
  have hg₀_c : ContDiffAt ℝ ∞ g₀ 0 := hvec_c P0.contDiff.contDiffAt hhc
  have haeq₁ : IsPlanarAEquivAt g₀ g₂ 0 0 := by
    refine ⟨θ₁, Θ₁, h0_θ₁, by rw [hθ₁_coe, hΦ₁0], hθ₁_c, hθ₁s_c,
      by rw [hg₀0]; exact h0_Θ₁, by rw [hg₀0, hΘ₁_coe, hΞ₁0]; ext i; fin_cases i <;> simp [g₂, h₂,
        hshift0, hh0, hbase0],
      by rw [hg₀0]; exact hΘ₁_c,
      by rw [show g₂ 0 = 0 by ext i; fin_cases i <;> simp [g₂, h₂, hshift0, hh0, hbase0]];
         exact hΘ₁s_c, ?_⟩
    have hmem_Θ₁ := hg₀_c.continuousAt.tendsto.eventually
      (hg₀0.symm ▸ Θ₁.open_source.mem_nhds h0_Θ₁)
    filter_upwards [hmem_Θ₁] with q hq
    refine ⟨hq, ?_⟩
    rw [hΘ₁_coe, hθ₁_coe]
    have hcm_g : c_map (g₀ q) = c_map q := by simp [g₀, c_map, ι₀]
    have hcm_Φ : c_map (Φ₁ q) = c_map q := by simp [Φ₁, c_map, ι₀]
    have hb_g : baseVal (g₀ q) = baseVal q := by simp [baseVal, g₀, hcm_g]
    have hb_Φ : baseVal (Φ₁ q) = baseVal q := by simp [baseVal, Φ₁, hcm_Φ]
    have hsh_Φ : shift (Φ₁ q) = q := by
      ext i; fin_cases i <;> simp [shift, Φ₁, hcm_Φ]
    ext i; fin_cases i <;> simp [Ξ₁, Φ₁, g₀, g₂, h₂, hb_g, hb_Φ, hsh_Φ]
  -- Step 2: Double vertical Hadamard factorization `h₂(u, w) = w^2 * Q₂(u, w)` near `0`.
  let L₀ : ℝ² →L[ℝ] ℝ² := P0.smulRight (EuclideanSpace.single 0 (1 : ℝ))
  have hι₀_lin : ι₀ = ⇑L₀ := by
    funext q; ext i; fin_cases i <;> simp [ι₀, L₀, P0]
  have hc_pv : ∀ᶠ q in 𝓝 (0 : ℝ²), partialV c_map q = 0 := by
    have hψs_ev := hι₀_c.continuousAt.tendsto.eventually
      (eventually_differentiableAt_of_contDiffAt (hι₀0.symm ▸ hψs_c))
    filter_upwards [hψs_ev] with q hψsq
    have hd_ι : DifferentiableAt ℝ ι₀ q := by rw [hι₀_lin]; exact L₀.differentiableAt
    have hd_inner : DifferentiableAt ℝ (ψ.symm ∘ ι₀) q := hψsq.comp q hd_ι
    rw [partialV_def, show c_map = P1 ∘ (ψ.symm ∘ ι₀) from rfl,
      fderiv_comp q P1.differentiableAt hd_inner, fderiv_comp q hψsq hd_ι,
      hι₀_lin, L₀.fderiv]
    simp [L₀, P0]
  have hshift_pv : ∀ᶠ q in 𝓝 (0 : ℝ²),
      fderiv ℝ shift q (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 := by
    have hc_ev := eventually_differentiableAt_of_contDiffAt hc_c
    filter_upwards [hc_ev, hc_pv] with q hcq hcpv
    have hsh_eq : shift = fun r ↦ P0 r • EuclideanSpace.single 0 (1 : ℝ) +
        (P1 r + c_map r) • EuclideanSpace.single 1 (1 : ℝ) := by
      funext r; ext i; fin_cases i <;> simp [shift, P0, P1]
    change partialV shift q = EuclideanSpace.single 1 1
    rw [hsh_eq, partialV_add (P0.differentiableAt.fun_smul (differentiableAt_const _))
        ((P1.differentiableAt.fun_add hcq).fun_smul (differentiableAt_const _)),
      partialV_smul P0.differentiableAt (differentiableAt_const _),
      partialV_smul (P1.differentiableAt.fun_add hcq) (differentiableAt_const _),
      partialV_const, partialV_const, smul_zero, smul_zero, add_zero, add_zero,
      partialV_add P1.differentiableAt hcq, hcpv, add_zero]
    have hP0v : partialV P0 q = 0 := by rw [partialV_def, P0.fderiv]; simp [P0]
    have hP1v : partialV P1 q = 1 := by rw [partialV_def, P1.fderiv]; simp [P1]
    rw [hP0v, hP1v, zero_smul, one_smul, zero_add]
  have hbase_pv : ∀ᶠ q in 𝓝 (0 : ℝ²), partialV baseVal q = 0 := by
    have hb_ev := eventually_differentiableAt_of_contDiffAt hbase_c
    filter_upwards [hb_ev] with q hbq
    rw [partialV_eq_deriv hbq]
    have hconst : (fun t : ℝ ↦ baseVal (toLp 2 ![q 0, t])) = fun _ ↦ baseVal q := by
      funext t; simp [baseVal, c_map, ι₀]
    rw [hconst]; simp
  have hh₂_pv_ev : partialV h₂ =ᶠ[𝓝 (0 : ℝ²)] fun q ↦ partialV h (shift q) := by
    have hsh_ev := eventually_differentiableAt_of_contDiffAt hshift_c
    have hh_ev := hshift_c.continuousAt.tendsto.eventually
      (eventually_differentiableAt_of_contDiffAt (hshift0.symm ▸ hhc))
    have hb_ev := eventually_differentiableAt_of_contDiffAt hbase_c
    filter_upwards [hsh_ev, hh_ev, hb_ev, hshift_pv, hbase_pv] with q hshq hhq hbq hshpv hbpv
    have hd_comp : DifferentiableAt ℝ (h ∘ shift) q := hhq.comp q hshq
    change partialV (fun r ↦ (h ∘ shift) r - baseVal r) q = partialV h (shift q)
    rw [partialV_sub hd_comp hbq, hbpv, sub_zero,
      partialV_def, fderiv_comp q hhq hshq, ContinuousLinearMap.comp_apply, hshpv, ← partialV_def]
  have hh₂_line : ∀ q : ℝ², q 1 = 0 → h₂ q = 0 := fun q hq1 ↦ by
    have hsh : shift q = toLp 2 ![q 0, c_map q] := by ext i; fin_cases i <;> simp [shift, hq1]
    simp [h₂, baseVal, hsh]
  have hh₂v_line : ∀ᶠ q in 𝓝 (0 : ℝ²), q 1 = 0 → partialV h₂ q = 0 := by
    filter_upwards [hh₂_pv_ev, hc_sol] with q hpv hcsol hq1
    have hsh : shift q = toLp 2 ![q 0, c_map q] := by ext i; fin_cases i <;> simp [shift, hq1]
    rw [hpv, hsh, hcsol]
  have hh₂vv0 : partialV (partialV h₂) 0 ≠ 0 := by
    have hpv_eq : partialV (partialV h₂) 0 = partialV (fun q ↦ partialV h (shift q)) 0 := by
      rw [partialV_def, hh₂_pv_ev.fderiv_eq, ← partialV_def]
    rw [hpv_eq, partialV_def]
    change fderiv ℝ (partialV h ∘ shift) 0 (EuclideanSpace.single 1 1) ≠ 0
    rw [fderiv_comp 0 (hshift0.symm ▸ hhv_c.differentiableAt (by simp))
        (hshift_c.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, hshift_pv.self_of_nhds, hshift0, ← partialV_def]
    exact hhvv0
  let Q₁ : ℝ² → ℝ := verticalFactor h₂ 0
  have hQ₁_c : ContDiffAt ℝ ∞ Q₁ 0 := contDiffAt_verticalFactor_of_contDiffAt hh₂_c
  let Q₂ : ℝ² → ℝ := verticalFactor Q₁ 0
  have hQ₂_c : ContDiffAt ℝ ∞ Q₂ 0 := contDiffAt_verticalFactor_of_contDiffAt hQ₁_c
  have hh₂_fac₁ : h₂ =ᶠ[𝓝 (0 : ℝ²)] fun q ↦ q 1 * Q₁ q := by
    obtain ⟨U₁, hU₁_nhds, hU₁_c1⟩ := (hh₂_c.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn
      (m := 1) le_rfl (by simp)
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hU₁_nhds
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁_pos)] with q hq
    simpa [Q₁, smul_eq_mul] using verticalFactor_mul_eq (hU₁_c1.mono hr₁_sub)
      (fun z _ hz ↦ hh₂_line z (by simpa using hz)) hq
  have hQ₁_fac : Q₁ =ᶠ[𝓝 (0 : ℝ²)] fun q ↦ q 1 * Q₂ q := by
    obtain ⟨U₂, hU₂_nhds, hU₂_c1⟩ := (hQ₁_c.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn
      (m := 1) le_rfl (by simp)
    obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU₂_nhds hh₂v_line)
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₂_pos)] with q hq
    refine (verticalFactor_mul_eq (hU₂_c1.mono fun z hz ↦ (hr₂_sub hz).1) (fun z hz hz0 ↦ ?_)
      hq).trans (by simp [Q₂, smul_eq_mul])
    have hz0' : z 1 = (0 : ℝ²) 1 := hz0
    rw [show Q₁ z = verticalFactor h₂ 0 z from rfl, verticalFactor_on_line h₂ hz0']
    exact (hr₂_sub hz).2 (by simpa using hz0')
  have hh₂_sq : h₂ =ᶠ[𝓝 (0 : ℝ²)] fun q ↦ q 1 ^ 2 * Q₂ q := by
    filter_upwards [hh₂_fac₁, hQ₁_fac] with q h1 h2
    rw [h1, h2]; ring
  have hQ₂0_ne : Q₂ 0 ≠ 0 := by
    have hpv_sq : partialV h₂ =ᶠ[𝓝 (0 : ℝ²)]
        fun q ↦ 2 * q 1 * Q₂ q + q 1 ^ 2 * partialV Q₂ q := by
      have hQ₂_ev := eventually_differentiableAt_of_contDiffAt hQ₂_c
      filter_upwards [hh₂_sq.eventually_nhds, hQ₂_ev] with
        q (hsq : h₂ =ᶠ[𝓝 q] fun r ↦ r 1 ^ 2 * Q₂ r) hQ₂q
      rw [partialV_def, hsq.fderiv_eq, ← partialV_def]
      have hd_sq : DifferentiableAt ℝ (fun r : ℝ² ↦ r 1 ^ 2) q := P1.differentiableAt.fun_pow 2
      have hpv_r1 : partialV (fun r : ℝ² ↦ r 1 ^ 2) q = 2 * q 1 := by
        rw [partialV_eq_deriv hd_sq]
        have h1 : (fun t : ℝ ↦ (toLp 2 ![q 0, t] : ℝ²) 1 ^ 2) = fun t ↦ t ^ 2 := by
          funext t; simp
        rw [h1]; exact (hasDerivAt_pow 2 (q 1)).deriv.trans (by ring)
      have hmul := partialV_mul hd_sq hQ₂q
      simpa [hpv_r1, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hmul
    have hpvv_eq : partialV (partialV h₂) 0 = 2 * Q₂ 0 := by
      rw [partialV_def, hpv_sq.fderiv_eq, ← partialV_def]
      have hQ₂v_c : ContDiffAt ℝ ∞ (partialV Q₂) 0 := hQ₂_c.partialV (m := ∞) (by simp)
      have hd1 : DifferentiableAt ℝ (fun q : ℝ² ↦ 2 * q 1 * Q₂ q) 0 :=
        ((differentiableAt_const (2 : ℝ)).fun_mul P1.differentiableAt).fun_mul
          (hQ₂_c.differentiableAt (by simp))
      have hd2 : DifferentiableAt ℝ (fun q : ℝ² ↦ q 1 ^ 2 * partialV Q₂ q) 0 :=
        (P1.differentiableAt.fun_pow 2).fun_mul (hQ₂v_c.differentiableAt (by simp))
      rw [partialV_eq_deriv (hd1.fun_add hd2)]
      have hline : (fun t : ℝ ↦ 2 * (toLp 2 ![(0 : ℝ²) 0, t] : ℝ²) 1 *
            Q₂ (toLp 2 ![(0 : ℝ²) 0, t]) +
          (toLp 2 ![(0 : ℝ²) 0, t] : ℝ²) 1 ^ 2 * partialV Q₂ (toLp 2 ![(0 : ℝ²) 0, t])) =
          fun t ↦ 2 * t * Q₂ (toLp 2 ![0, t]) + t ^ 2 * partialV Q₂ (toLp 2 ![0, t]) := by
        funext t; simp
      rw [hline]
      have hι₁_c : ContDiff ℝ ∞ (fun t : ℝ ↦ (toLp 2 ![0, t] : ℝ²)) := by
        have heq : (fun t : ℝ ↦ (toLp 2 ![0, t] : ℝ²)) =
            fun t ↦ t • EuclideanSpace.single 1 (1 : ℝ) := by
          funext t; ext i; fin_cases i <;> simp
        rw [heq]; exact contDiff_id.smul contDiff_const
      have h00 : (toLp 2 ![(0 : ℝ), 0] : ℝ²) = 0 := by ext i; fin_cases i <;> simp
      have hQ₂_t : DifferentiableAt ℝ (fun t : ℝ ↦ Q₂ (toLp 2 ![0, t])) 0 :=
        show DifferentiableAt ℝ (Q₂ ∘ fun t : ℝ ↦ toLp 2 ![0, t]) 0 from
          (h00.symm ▸ hQ₂_c.differentiableAt (by simp)).comp 0 (hι₁_c.differentiable (by simp) 0)
      have hQ₂v_t : DifferentiableAt ℝ (fun t : ℝ ↦ partialV Q₂ (toLp 2 ![0, t])) 0 :=
        show DifferentiableAt ℝ (partialV Q₂ ∘ fun t : ℝ ↦ toLp 2 ![0, t]) 0 from
          (h00.symm ▸ hQ₂v_c.differentiableAt (by simp)).comp 0 (hι₁_c.differentiable (by simp) 0)
      have hd_a : HasDerivAt (fun t : ℝ ↦ 2 * t * Q₂ (toLp 2 ![0, t]))
          (2 * 1 * Q₂ (toLp 2 ![0, 0]) + 2 * 0 * deriv (fun t ↦ Q₂ (toLp 2 ![0, t])) 0) 0 :=
        ((hasDerivAt_id 0).const_mul (2 : ℝ)).mul hQ₂_t.hasDerivAt
      have hd_b : HasDerivAt (fun t : ℝ ↦ t ^ 2 * partialV Q₂ (toLp 2 ![0, t]))
          ((2 * (0 : ℝ) ^ (2 - 1)) * partialV Q₂ (toLp 2 ![0, 0]) +
            (0 : ℝ) ^ 2 * deriv (fun t ↦ partialV Q₂ (toLp 2 ![0, t])) 0) 0 :=
        (hasDerivAt_pow 2 (0 : ℝ)).mul hQ₂v_t.hasDerivAt
      have hd_ab : HasDerivAt
          (fun t : ℝ ↦ 2 * t * Q₂ (toLp 2 ![0, t]) + t ^ 2 * partialV Q₂ (toLp 2 ![0, t])) _ 0 :=
        hd_a.add hd_b
      change deriv (fun t ↦ 2 * t * Q₂ (toLp 2 ![0, t]) + t ^ 2 * partialV Q₂ (toLp 2 ![0, t]))
        0 = 2 * Q₂ 0
      rw [hd_ab.deriv, h00]; ring
    intro h0; exact hh₂vv0 (by rw [hpvv_eq, h0, mul_zero])
  -- Step 3: Square-root scaling `w ↦ w * √(s * Q₂(u, w))` with `s = ±1`.
  let s : ℝ := if 0 < Q₂ 0 then 1 else -1
  have hs_ne : s ≠ 0 := by dsimp [s]; split_ifs <;> norm_num
  have hs_pos : 0 < s * Q₂ 0 := by
    dsimp [s]; split_ifs with hp
    · linarith
    · have hlt : Q₂ 0 < 0 := lt_of_le_of_ne (not_lt.mp hp) hQ₂0_ne
      linarith
  let α : ℝ² → ℝ := fun q ↦ Real.sqrt (s * Q₂ q)
  have hα_c : ContDiffAt ℝ ∞ α 0 :=
    (contDiffAt_const.mul hQ₂_c).sqrt (ne_of_gt hs_pos)
  have hα0_ne : α 0 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs_pos)
  let Φ₂ : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0, q 1 * α q]
  have hΦ₂_c : ContDiffAt ℝ ∞ Φ₂ 0 :=
    hvec_c P0.contDiff.contDiffAt (P1.contDiff.contDiffAt.mul hα_c)
  have hΦ₂0 : Φ₂ 0 = 0 := by ext i; fin_cases i <;> simp [Φ₂]
  have hΦ₂_det : planarJacDet Φ₂ 0 ≠ 0 := by
    have hd_b₂ : DifferentiableAt ℝ (fun q : ℝ² ↦ q 1 * α q) 0 :=
      P1.differentiableAt.fun_mul (hα_c.differentiableAt (by simp))
    rw [hvec_jac hd_b₂, partialV_eq_deriv hd_b₂]
    have hline : (fun t : ℝ ↦ (toLp 2 ![(0 : ℝ²) 0, t] : ℝ²) 1 *
        α (toLp 2 ![(0 : ℝ²) 0, t])) = fun t ↦ t * α (toLp 2 ![0, t]) := by
      funext t; simp
    rw [hline]
    have hι₁_c : ContDiff ℝ ∞ (fun t : ℝ ↦ (toLp 2 ![0, t] : ℝ²)) := by
      have heq : (fun t : ℝ ↦ (toLp 2 ![0, t] : ℝ²)) =
          fun t ↦ t • EuclideanSpace.single 1 (1 : ℝ) := by
        funext t; ext i; fin_cases i <;> simp
      rw [heq]; exact contDiff_id.smul contDiff_const
    have h00 : (toLp 2 ![(0 : ℝ), 0] : ℝ²) = 0 := by ext i; fin_cases i <;> simp
    have hα_t : DifferentiableAt ℝ (fun t : ℝ ↦ α (toLp 2 ![0, t])) 0 :=
      show DifferentiableAt ℝ (α ∘ fun t : ℝ ↦ toLp 2 ![0, t]) 0 from
        (h00.symm ▸ hα_c.differentiableAt (by simp)).comp 0 (hι₁_c.differentiable (by simp) 0)
    have hd_mul : HasDerivAt (fun t : ℝ ↦ t * α (toLp 2 ![0, t])) _ 0 :=
      (hasDerivAt_id (0 : ℝ)).mul hα_t.hasDerivAt
    change deriv (fun t : ℝ ↦ t * α (toLp 2 ![0, t])) 0 ≠ 0
    rw [hd_mul.deriv]
    simpa [h00] using hα0_ne
  obtain ⟨θ₂, hθ₂_coe, h0_θ₂, hθ₂_c, hθ₂s_c⟩ :=
    exists_openPartialHomeomorph_of_planarJacDet_ne_zero hΦ₂_c hΦ₂_det
  rw [hΦ₂0] at hθ₂s_c
  let Ξ₂ : ℝ² → ℝ² := fun X ↦ toLp 2 ![X 0, s * X 1]
  have hΞ₂_c : ContDiffAt ℝ ∞ Ξ₂ 0 :=
    hvec_c P0.contDiff.contDiffAt (contDiffAt_const.mul P1.contDiff.contDiffAt)
  have hΞ₂0 : Ξ₂ 0 = 0 := by ext i; fin_cases i <;> simp [Ξ₂]
  have hΞ₂_det : planarJacDet Ξ₂ 0 ≠ 0 := by
    have hd_ξ₂ : DifferentiableAt ℝ (fun X : ℝ² ↦ s * X 1) 0 :=
      (differentiableAt_const s).fun_mul P1.differentiableAt
    rw [hvec_jac hd_ξ₂, partialV_eq_deriv hd_ξ₂]
    have hline : (fun t : ℝ ↦ s * (toLp 2 ![(0 : ℝ²) 0, t] : ℝ²) 1) = fun t ↦ s * t := by
      funext t; simp
    rw [hline]
    have hd_lin : HasDerivAt (fun t : ℝ ↦ s * t) (s * 1) 0 := (hasDerivAt_id (0 : ℝ)).const_mul s
    change deriv (fun t ↦ s * t) 0 ≠ 0
    rw [hd_lin.deriv, mul_one]
    exact hs_ne
  obtain ⟨Θ₂, hΘ₂_coe, h0_Θ₂, hΘ₂_c, hΘ₂s_c⟩ :=
    exists_openPartialHomeomorph_of_planarJacDet_ne_zero hΞ₂_c hΞ₂_det
  rw [hΞ₂0] at hΘ₂s_c
  have hg₂0 : g₂ 0 = 0 := by ext i; fin_cases i <;> simp [g₂, hh₂_line 0 rfl]
  have hg₂_c : ContDiffAt ℝ ∞ g₂ 0 := hvec_c P0.contDiff.contDiffAt hh₂_c
  have hpf0 : planarFoldModel 0 = 0 := by ext i; fin_cases i <;> simp
  have haeq₂ : IsPlanarAEquivAt g₂ planarFoldModel 0 0 := by
    refine ⟨θ₂, Θ₂, h0_θ₂, by rw [hθ₂_coe, hΦ₂0], hθ₂_c, hθ₂s_c,
      by rw [hg₂0]; exact h0_Θ₂, by rw [hg₂0, hΘ₂_coe, hΞ₂0, hpf0],
      by rw [hg₂0]; exact hΘ₂_c, by rw [hpf0]; exact hΘ₂s_c, ?_⟩
    have hmem_Θ₂ := hg₂_c.continuousAt.tendsto.eventually
      (hg₂0.symm ▸ Θ₂.open_source.mem_nhds h0_Θ₂)
    have hpos_ev := (contDiffAt_const.mul hQ₂_c).continuousAt.eventually
      (Ioi_mem_nhds hs_pos)
    filter_upwards [hmem_Θ₂, hh₂_sq, hpos_ev] with q hq_mem hsq hpos_q
    refine ⟨hq_mem, ?_⟩
    rw [hΘ₂_coe, hθ₂_coe]
    ext i; fin_cases i
    · simp [Ξ₂, g₂, planarFoldModel_apply, Φ₂]
    · simp [Ξ₂, g₂, planarFoldModel_apply, Φ₂, hsq, mul_pow,
        show α q ^ 2 = s * Q₂ q from Real.sq_sqrt (le_of_lt hpos_q)]
      ring
  exact haeq₁.trans haeq₂

/-- **Whitney's Fold Recognition Theorem (standard Lean axioms only)**: a smooth planar map germ `g
  : ℝ² → ℝ²` at
`p` is a fold singularity (`IsPlanarFoldAt g p`) if and only if it satisfies the intrinsic
Whitney–Rieger–Saji differential criterion (`SatisfiesPlanarFoldCriterionAt g p`). -/
theorem isPlanarFoldAt_iff_satisfiesPlanarFoldCriterionAt {g : ℝ² → ℝ²} {p : ℝ²}
    (hg : ContDiffAt ℝ ∞ g p) :
    IsPlanarFoldAt g p ↔ SatisfiesPlanarFoldCriterionAt g p := by
  refine ⟨fun h ↦ h.satisfiesPlanarFoldCriterionAt, fun hfold ↦ ?_⟩
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hvec_c : ∀ {a b : ℝ² → ℝ} {z : ℝ²}, ContDiffAt ℝ ∞ a z → ContDiffAt ℝ ∞ b z →
      ContDiffAt ℝ ∞ (fun q : ℝ² ↦ (toLp 2 ![a q, b q] : ℝ²)) z := by
    intro a b z ha hb
    have heq : (fun q : ℝ² ↦ (toLp 2 ![a q, b q] : ℝ²)) =
        fun q ↦ a q • EuclideanSpace.single 0 (1 : ℝ) +
          b q • EuclideanSpace.single 1 (1 : ℝ) := by
      funext q; ext i; fin_cases i <;> simp
    rw [heq]; exact (ha.smul contDiffAt_const).add (hb.smul contDiffAt_const)
  -- Step 1: Center `p` and `g p` and arrange `partialU (g_b · 0) 0 ≠ 0` by global affine
  -- homeomorphisms.
  have hcor_g : IsPlanarCorankOneAt g p := hfold.choose_spec.choose_spec.1
  have hne_uv : partialU g p ≠ 0 ∨ partialV g p ≠ 0 :=
    (fderiv_ne_zero_iff_partialU_or_partialV g p).mp hcor_g.2
  let swap2 : ℝ² ≃L[ℝ] ℝ² :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun q ↦ toLp 2 ![q 1, q 0]
        invFun := fun q ↦ toLp 2 ![q 1, q 0]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp
        left_inv := fun x ↦ by ext i; fin_cases i <;> simp
        right_inv := fun x ↦ by ext i; fin_cases i <;> simp }
  let e_src : Homeomorph ℝ² ℝ² :=
    if partialU g p = 0 then swap2.toHomeomorph.trans (Homeomorph.addLeft p)
    else Homeomorph.addLeft p
  have he_src0 : e_src 0 = p := by
    dsimp [e_src]; split_ifs <;> simp [swap2]
  have he_src_c : ContDiff ℝ ∞ e_src := by
    dsimp [e_src]; split_ifs
    · change ContDiff ℝ ∞ (fun q ↦ p + swap2 q)
      exact contDiff_const.add swap2.contDiff
    · change ContDiff ℝ ∞ (fun q ↦ p + q)
      exact contDiff_const.add contDiff_id
  have he_srcs_c : ContDiff ℝ ∞ e_src.symm := by
    dsimp [e_src]; split_ifs
    · change ContDiff ℝ ∞ (fun q ↦ swap2 (-p + q))
      exact swap2.contDiff.comp (contDiff_const.add contDiff_id)
    · change ContDiff ℝ ∞ (fun q ↦ -p + q)
      exact contDiff_const.add contDiff_id
  let g_a : ℝ² → ℝ² := g ∘ e_src
  have hg_a_c : ContDiffAt ℝ ∞ g_a 0 := (he_src0.symm ▸ hg).comp 0 he_src_c.contDiffAt
  have hpu_ga : partialU g_a 0 ≠ 0 := by
    dsimp [g_a, e_src]
    split_ifs with hpu
    · have hpv : partialV g p ≠ 0 := hne_uv.resolve_left (not_not.mpr hpu)
      have hfd : fderiv ℝ (fun q : ℝ² ↦ p + swap2 q) 0 = (swap2 : ℝ² →L[ℝ] ℝ²) := by
        simpa using (swap2.hasFDerivAt.const_add p).fderiv
      have hp0 : p + swap2 0 = p := by simp [swap2]
      have hd_in : DifferentiableAt ℝ (fun q : ℝ² ↦ p + swap2 q) 0 :=
        (differentiableAt_const p).add swap2.differentiableAt
      rw [partialU_def]
      change fderiv ℝ (g ∘ fun q ↦ p + swap2 q) 0 (EuclideanSpace.single 0 1) ≠ 0
      rw [fderiv_comp 0 (hp0.symm ▸ hg.differentiableAt (by simp)) hd_in, hfd, hp0]
      have hsw : swap2 (EuclideanSpace.single 0 1) = EuclideanSpace.single 1 1 := by
        ext i; fin_cases i <;> simp [swap2]
      simpa [ContinuousLinearMap.comp_apply, hsw, ← partialV_def] using hpv
    · have hfd : fderiv ℝ (fun q : ℝ² ↦ p + q) 0 = ContinuousLinearMap.id ℝ ℝ² := by
        simpa using ((hasFDerivAt_id (0 : ℝ²)).const_add p).fderiv
      have hp0 : p + (0 : ℝ²) = p := by simp
      have hd_in : DifferentiableAt ℝ (fun q : ℝ² ↦ p + q) 0 :=
        (differentiableAt_const p).add differentiableAt_id
      rw [partialU_def]
      change fderiv ℝ (g ∘ fun q ↦ p + q) 0 (EuclideanSpace.single 0 1) ≠ 0
      rw [fderiv_comp 0 (hp0.symm ▸ hg.differentiableAt (by simp)) hd_in, hfd, hp0]
      simpa [← partialU_def] using hpu
  have hcoord_ga : partialU g_a 0 0 ≠ 0 ∨ partialU g_a 0 1 ≠ 0 := by
    by_contra hboth
    rw [not_or, not_not, not_not] at hboth
    exact hpu_ga (by ext i; fin_cases i <;> [exact hboth.1; exact hboth.2])
  let e_tgt : Homeomorph ℝ² ℝ² :=
    if partialU g_a 0 0 = 0 then (Homeomorph.subRight (g_a 0)).trans swap2.toHomeomorph
    else Homeomorph.subRight (g_a 0)
  have he_tgt0 : e_tgt (g_a 0) = 0 := by
    dsimp [e_tgt]; split_ifs <;> simp [swap2]
  have he_tgt_c : ContDiff ℝ ∞ e_tgt := by
    dsimp [e_tgt]; split_ifs
    · change ContDiff ℝ ∞ (fun q ↦ swap2 (q - g_a 0))
      exact swap2.contDiff.comp (contDiff_id.sub contDiff_const)
    · change ContDiff ℝ ∞ (fun q ↦ q - g_a 0)
      exact contDiff_id.sub contDiff_const
  have he_tgts_c : ContDiff ℝ ∞ e_tgt.symm := by
    dsimp [e_tgt]; split_ifs
    · change ContDiff ℝ ∞ (fun q ↦ swap2 q + g_a 0)
      exact swap2.contDiff.add contDiff_const
    · change ContDiff ℝ ∞ (fun q ↦ q + g_a 0)
      exact contDiff_id.add contDiff_const
  let g_b : ℝ² → ℝ² := e_tgt ∘ g_a
  have hg_b_c : ContDiffAt ℝ ∞ g_b 0 := he_tgt_c.contDiffAt.comp 0 hg_a_c
  have hg_b0 : g_b 0 = 0 := he_tgt0
  have haeq_gb : IsPlanarAEquivAt g g_b p 0 := by
    refine ⟨e_src.symm.toOpenPartialHomeomorph, e_tgt.toOpenPartialHomeomorph,
      mem_univ p, by change e_src.symm p = 0; rw [← he_src0, e_src.symm_apply_apply],
      he_srcs_c.contDiffAt, he_src_c.contDiffAt,
      mem_univ (g p), by change e_tgt (g p) = e_tgt (g (e_src 0)); rw [he_src0],
      he_tgt_c.contDiffAt, he_tgts_c.contDiffAt, ?_⟩
    exact Eventually.of_forall fun q ↦ ⟨mem_univ (g q), by
      change e_tgt (g q) = e_tgt (g (e_src (e_src.symm q)))
      rw [e_src.apply_symm_apply]⟩
  have hpu_gb0 : partialU (fun q ↦ g_b q 0) 0 ≠ 0 := by
    have hp0_u : partialU (fun q ↦ g_b q 0) 0 = partialU g_b 0 0 := by
      change fderiv ℝ (P0 ∘ g_b) 0 (EuclideanSpace.single 0 1) = P0 (partialU g_b 0)
      rw [fderiv_comp 0 P0.differentiableAt (hg_b_c.differentiableAt (by simp)), P0.fderiv]
      simp [P0, partialU_def]
    rw [hp0_u]
    dsimp [g_b, e_tgt]
    split_ifs with hc0
    · have hc1 : partialU g_a 0 1 ≠ 0 := hcoord_ga.resolve_left (not_not.mpr hc0)
      have hfd : fderiv ℝ (fun y : ℝ² ↦ swap2 (y - g_a 0)) (g_a 0) =
          (swap2 : ℝ² →L[ℝ] ℝ²) :=
        (swap2.hasFDerivAt.comp (g_a 0)
          ((hasFDerivAt_id (g_a 0)).sub_const (g_a 0))).fderiv
      rw [partialU_def]
      change fderiv ℝ ((fun y ↦ swap2 (y - g_a 0)) ∘ g_a) 0 (EuclideanSpace.single 0 1) 0 ≠ 0
      have hd_sw : DifferentiableAt ℝ (fun y : ℝ² ↦ swap2 (y - g_a 0)) (g_a 0) :=
        swap2.differentiableAt.comp (g_a 0)
          (differentiableAt_id.sub (differentiableAt_const (g_a 0)))
      rw [fderiv_comp 0 hd_sw (hg_a_c.differentiableAt (by simp)), hfd]
      simpa [ContinuousLinearMap.comp_apply, swap2, ← partialU_def] using hc1
    · have hfd : fderiv ℝ (fun y : ℝ² ↦ y - g_a 0) (g_a 0) = ContinuousLinearMap.id ℝ ℝ² := by
        simpa using ((hasFDerivAt_id (g_a 0)).sub_const (g_a 0)).fderiv
      rw [partialU_def]
      change fderiv ℝ ((fun y ↦ y - g_a 0) ∘ g_a) 0 (EuclideanSpace.single 0 1) 0 ≠ 0
      have hd_sub : DifferentiableAt ℝ (fun y : ℝ² ↦ y - g_a 0) (g_a 0) :=
        differentiableAt_id.sub (differentiableAt_const (g_a 0))
      rw [fderiv_comp 0 hd_sub (hg_a_c.differentiableAt (by simp)), hfd]
      simpa [← partialU_def] using hc0
  -- Step 2: Straighten the first coordinate of `g_b` to `(u, h(u, v))`.
  let Φ_s : ℝ² → ℝ² := fun q ↦ toLp 2 ![g_b q 0, q 1]
  have hΦ_s_c : ContDiffAt ℝ ∞ Φ_s 0 :=
    hvec_c (P0.contDiff.contDiffAt.comp 0 hg_b_c) P1.contDiff.contDiffAt
  have hΦ_s0 : Φ_s 0 = 0 := by ext i; fin_cases i <;> simp [Φ_s, hg_b0]
  have hΦ_s_det : planarJacDet Φ_s 0 ≠ 0 := by
    have heq : Φ_s = fun q ↦ (P0 (g_b q)) • EuclideanSpace.single 0 (1 : ℝ) +
        P1 q • EuclideanSpace.single 1 (1 : ℝ) := by
      funext q; ext i; fin_cases i <;> simp [Φ_s, P0, P1]
    have hd0 : DifferentiableAt ℝ (fun q ↦ P0 (g_b q)) 0 :=
      P0.differentiableAt.comp 0 (hg_b_c.differentiableAt (by simp))
    have hpu : partialU Φ_s 0 = toLp 2 ![partialU (fun q ↦ g_b q 0) 0, 0] := by
      rw [heq, partialU_add (hd0.fun_smul (differentiableAt_const _))
          (P1.differentiableAt.fun_smul (differentiableAt_const _)),
        partialU_smul hd0 (differentiableAt_const _),
        partialU_smul P1.differentiableAt (differentiableAt_const _),
        partialU_const, partialU_const, smul_zero, smul_zero, add_zero, add_zero]
      have hP1u : partialU P1 0 = 0 := by rw [partialU_def, P1.fderiv]; simp [P1]
      ext i; fin_cases i <;> simp [P0, hP1u]
    have hpv : partialV Φ_s 0 = toLp 2 ![partialV (fun q ↦ g_b q 0) 0, 1] := by
      rw [heq, partialV_add (hd0.fun_smul (differentiableAt_const _))
          (P1.differentiableAt.fun_smul (differentiableAt_const _)),
        partialV_smul hd0 (differentiableAt_const _),
        partialV_smul P1.differentiableAt (differentiableAt_const _),
        partialV_const, partialV_const, smul_zero, smul_zero, add_zero, add_zero]
      have hP1v : partialV P1 0 = 1 := by rw [partialV_def, P1.fderiv]; simp [P1]
      ext i; fin_cases i <;> simp [P0, hP1v]
    rw [planarJacDet_def, hpu, hpv]; simpa using hpu_gb0
  obtain ⟨φ_s, hφ_s_coe, h0_φ_s, hφ_s_c, hφ_ss_c⟩ :=
    exists_openPartialHomeomorph_of_planarJacDet_ne_zero hΦ_s_c hΦ_s_det
  rw [hΦ_s0] at hφ_ss_c
  let h : ℝ² → ℝ := fun y ↦ g_b (φ_s.symm y) 1
  have hφ_ss0 : φ_s.symm 0 = 0 := by simpa [hφ_s_coe, hΦ_s0] using φ_s.left_inv h0_φ_s
  have hhc : ContDiffAt ℝ ∞ h 0 :=
    P1.contDiff.contDiffAt.comp 0 ((hφ_ss0.symm ▸ hg_b_c).comp 0 hφ_ss_c)
  have hh0 : h 0 = 0 := by simp [h, hφ_ss0, hg_b0]
  let g₀ : ℝ² → ℝ² := fun y ↦ toLp 2 ![y 0, h y]
  have hg₀0 : g₀ 0 = 0 := by ext i; fin_cases i <;> simp [g₀, hh0]
  have haeq_g₀ : IsPlanarAEquivAt g_b g₀ 0 0 := by
    refine ⟨φ_s, OpenPartialHomeomorph.refl ℝ², h0_φ_s, by rw [hφ_s_coe, hΦ_s0], hφ_s_c, hφ_ss_c,
      mem_univ _, by simp [hg_b0, hg₀0], contDiffAt_id, contDiffAt_id, ?_⟩
    filter_upwards [φ_s.open_source.mem_nhds h0_φ_s] with q hq
    refine ⟨mem_univ _, ?_⟩
    have hl := φ_s.left_inv hq
    ext i; fin_cases i
    · simp [g₀, hφ_s_coe, Φ_s]
    · simp [g₀, h, hl]
  have haeq_tot : IsPlanarAEquivAt g g₀ p 0 := haeq_gb.trans haeq_g₀
  have hfold_g₀ : SatisfiesPlanarFoldCriterionAt g₀ 0 :=
    IsPlanarAEquivAt.satisfiesPlanarFoldCriterionAt haeq_tot.symm hg hfold
  -- Step 3: Read off `partialV h 0 = 0` and `partialV (partialV h) 0 ≠ 0` on `g₀`.
  have hcor_g₀ : IsPlanarCorankOneAt g₀ 0 := hfold_g₀.choose_spec.choose_spec.1
  have hh_ev : ∀ᶠ q in 𝓝 (0 : ℝ²), DifferentiableAt ℝ h q :=
    ((hhc.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun _ (hhq : ContDiffAt ℝ 1 h _) ↦ hhq.differentiableAt one_ne_zero
  have hjac_g₀ : planarJacDet g₀ =ᶠ[𝓝 (0 : ℝ²)] partialV h :=
    hh_ev.mono fun _ hhq ↦ planarJacDet_graph hhq
  have hhv0 : partialV h 0 = 0 := by
    rw [← hjac_g₀.self_of_nhds, hcor_g₀.1]
  have hId_g₀ : IsPlanarIdentifierAt g₀ (partialV h) 0 :=
    ⟨hhc.partialV (m := ∞) (by simp), fun _ ↦ 1, contDiffAt_const, one_ne_zero,
      hjac_g₀.mono fun q hq ↦ by rw [hq, one_mul]⟩
  have hNull_g₀ : IsPlanarNullFieldAt g₀ (partialV h) (fun _ ↦ EuclideanSpace.single 1 1) 0 := by
    refine ⟨contDiffAt_const, fun hz ↦ by
        have := congrArg (fun v : ℝ² ↦ v 1) hz; simp at this, ?_⟩
    filter_upwards [hh_ev] with q hhq hhvq
    rw [← partialV_def]
    have hg₀_eq : g₀ = fun r ↦ P0 r • EuclideanSpace.single 0 (1 : ℝ) +
        h r • EuclideanSpace.single 1 (1 : ℝ) := by
      funext r; ext i; fin_cases i <;> simp [g₀, P0]
    rw [hg₀_eq, partialV_add (P0.differentiableAt.fun_smul (differentiableAt_const _))
        (hhq.fun_smul (differentiableAt_const _)),
      partialV_smul P0.differentiableAt (differentiableAt_const _),
      partialV_smul hhq (differentiableAt_const _),
      partialV_const, partialV_const, smul_zero, smul_zero, add_zero, add_zero]
    have hP0v : partialV P0 q = 0 := by rw [partialV_def, P0.fderiv]; simp [P0]
    rw [hP0v, hhvq, zero_smul, zero_smul, add_zero]
  have hhvv0 : partialV (partialV h) 0 ≠ 0 := by
    have hdir := (satisfiesPlanarFoldCriterionAt_iff_of_identifier_null hcor_g₀ hId_g₀
      hNull_g₀).mp hfold_g₀
    simpa [dirDeriv_def, ← partialV_def] using hdir
  exact haeq_tot.trans (isPlanarFoldAt_graph_of_partialVV_ne_zero hhc hh0 hhv0 hhvv0)

/-- **Whitney fold recognition with arbitrary identifier and null field**: for any smooth corank-1
planar map `g` at `p`, identifier `Λ`, and null field `η`,
`IsPlanarFoldAt g p ↔ dirDeriv η Λ p ≠ 0`. -/
theorem isPlanarFoldAt_iff_of_identifier_null {g : ℝ² → ℝ²} {Λ : ℝ² → ℝ} {η : ℝ² → ℝ²} {p : ℝ²}
    (hg : ContDiffAt ℝ ∞ g p) (hcor : IsPlanarCorankOneAt g p)
    (hΛ : IsPlanarIdentifierAt g Λ p) (hη : IsPlanarNullFieldAt g Λ η p) :
    IsPlanarFoldAt g p ↔ dirDeriv η Λ p ≠ 0 :=
  (isPlanarFoldAt_iff_satisfiesPlanarFoldCriterionAt hg).trans
    (satisfiesPlanarFoldCriterionAt_iff_of_identifier_null hcor hΛ hη)

/-- **Spherical Gauss-map fold characterization (standard Lean axioms only)** for any smooth unit
  normal map
`ν : U → S²` with corank-1 Gauss map at `p`, identifier `Λ`, and null field `η`. -/
theorem isGaussFoldAt_iff_of_identifier_null {ν : ℝ² → ℝ³} {Λ : ℝ² → ℝ} {η : ℝ² → ℝ²}
    {U : Set ℝ²} {p : ℝ²}
    (hopen : IsOpen U) (hp : p ∈ U) (hνc : ContDiffOn ℝ ∞ ν U) (hunit : ∀ r ∈ U, ‖ν r‖ = 1)
    (hΛ0 : gaussIdentifier ν p = 0) (hdne : fderiv ℝ ν p ≠ 0)
    (hΛ : IsPlanarIdentifierAt (gaussChart ν p) Λ p)
    (hη : IsPlanarNullFieldAt (gaussChart ν p) Λ η p) :
    IsGaussFoldAt ν p ↔ dirDeriv η Λ p ≠ 0 :=
  isPlanarFoldAt_iff_of_identifier_null
    (ContDiffAt.gaussChart (hνc.contDiffAt (hopen.mem_nhds hp)))
    (isPlanarCorankOneAt_gaussChart hopen hp hνc hunit hΛ0 hdne) hΛ hη

/-! ### 5. Hypothesis-sharpness witness (`gooseModel`) -/

/-- Canonical **goose** planar map `(u, v) ↦ (u, v^4 + u v^2)` demonstrating the necessity of the
`iterDirDeriv η 2 Λ p ≠ 0` hypothesis in the Whitney–Rieger–Saji beaks recognition theorem. -/
def gooseModel (q : ℝ²) : ℝ² := toLp 2 ![q 0, q 1 ^ 4 + q 0 * q 1 ^ 2]

/-- Coordinate evaluation of `WaveFront.gooseModel`. -/
@[simp, grind =] theorem gooseModel_apply (q : ℝ²) :
    gooseModel q = toLp 2 ![q 0, q 1 ^ 4 + q 0 * q 1 ^ 2] := rfl

/-- **Sharpness of the `η² Λ(p) ≠ 0` condition for beaks singularities (standard Lean axioms
  only)**:
`gooseModel` is $C^\infty$ of corank 1 at `0`, its Jacobian determinant
`Λ = planarJacDet gooseModel` has `fderiv ℝ Λ 0 = 0` and `(planarHessian Λ 0).det = -4 < 0`, yet
`iterDirDeriv η 2 Λ 0 = 0` along the canonical null field `η = ∂_v` and
`¬ IsPlanarBeaksAt gooseModel 0`. -/
theorem gooseModel_beaks_sharpness :
    ContDiff ℝ ∞ gooseModel ∧
    IsPlanarCorankOneAt gooseModel 0 ∧
    fderiv ℝ (planarJacDet gooseModel) 0 = 0 ∧
    (planarHessian (planarJacDet gooseModel) 0).det < 0 ∧
    IsPlanarNullFieldAt gooseModel (planarJacDet gooseModel)
      (fun _ ↦ EuclideanSpace.single 1 (1 : ℝ)) 0 ∧
    iterDirDeriv (fun _ ↦ EuclideanSpace.single 1 (1 : ℝ)) 2 (planarJacDet gooseModel) 0 = 0 ∧
    ¬ IsPlanarBeaksAt gooseModel 0 := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hF : ContDiff ℝ ∞ (fun q : ℝ² ↦ q 1 ^ 4 + q 0 * q 1 ^ 2) :=
    (P1.contDiff.pow 4).add (P0.contDiff.mul (P1.contDiff.pow 2))
  have hg : ContDiff ℝ ∞ gooseModel := contDiff_planarGraph hF
  have hFv : partialV (fun q : ℝ² ↦ q 1 ^ 4 + q 0 * q 1 ^ 2) =
      fun q : ℝ² ↦ 4 * q 1 ^ 3 + 2 * q 0 * q 1 := by
    funext q; rw [partialV_eq_deriv (hF.differentiable (by simp) q)]
    have h1 : (fun t : ℝ ↦ (toLp 2 ![q 0, t] : ℝ²) 1 ^ 4 + (toLp 2 ![q 0, t] : ℝ²) 0 *
        (toLp 2 ![q 0, t] : ℝ²) 1 ^ 2) = fun t ↦ t ^ 4 + q 0 * t ^ 2 := by funext t; simp
    rw [h1]
    exact ((hasDerivAt_pow 4 (q 1)).add
      ((hasDerivAt_pow 2 (q 1)).const_mul (q 0))).deriv.trans (by ring)
  have hjac : planarJacDet gooseModel = fun q : ℝ² ↦ 4 * q 1 ^ 3 + 2 * q 0 * q 1 := by
    rw [← hFv]; exact funext fun q ↦ planarJacDet_graph (hF.differentiable (by simp) q)
  have hcor : IsPlanarCorankOneAt gooseModel 0 := by
    refine ⟨by rw [hjac]; simp, fun hz ↦ ?_⟩
    have hge : gooseModel = fun q : ℝ² ↦ P0 q • EuclideanSpace.single 0 (1 : ℝ) +
        (q 1 ^ 4 + q 0 * q 1 ^ 2) • EuclideanSpace.single 1 (1 : ℝ) := by
      funext q; ext i; fin_cases i <;> simp [gooseModel, P0]
    have hU : partialU gooseModel 0 0 = 1 := by
      rw [hge, partialU_add (P0.differentiableAt.fun_smul (differentiableAt_const _))
          ((hF.differentiable (by simp) 0).fun_smul (differentiableAt_const _)),
        partialU_smul P0.differentiableAt (differentiableAt_const _),
        partialU_smul (hF.differentiable (by simp) 0) (differentiableAt_const _),
        partialU_const, partialU_const, smul_zero, smul_zero, add_zero, add_zero]
      have hP0u : partialU P0 0 = 1 := by rw [partialU_def, P0.fderiv]; simp [P0]
      simp [hP0u]
    have hU0 : partialU gooseModel 0 0 = 0 := by simp [partialU_def, hz]
    linarith
  let Λ : ℝ² → ℝ := fun q ↦ 4 * q 1 ^ 3 + 2 * q 0 * q 1
  have hΛd : ∀ q : ℝ², DifferentiableAt ℝ Λ q := fun q ↦
    ((differentiableAt_const (4 : ℝ)).fun_mul (P1.differentiableAt.fun_pow 3)).fun_add
      (((differentiableAt_const (2 : ℝ)).fun_mul P0.differentiableAt).fun_mul P1.differentiableAt)
  have hΛu : partialU Λ = fun q : ℝ² ↦ 2 * q 1 := by
    funext q; rw [partialU_eq_deriv (hΛd q)]
    have h1 : (fun t : ℝ ↦ Λ (toLp 2 ![t, q 1])) = fun t ↦ 4 * q 1 ^ 3 + 2 * t * q 1 := by
      funext t; simp [Λ]
    rw [h1]
    exact ((hasDerivAt_const (q 0) (4 * q 1 ^ 3)).add
      (((hasDerivAt_id (q 0)).const_mul (2 : ℝ)).mul_const (q 1))).deriv.trans (by ring)
  have hΛv : partialV Λ = fun q : ℝ² ↦ 12 * q 1 ^ 2 + 2 * q 0 := by
    funext q; rw [partialV_eq_deriv (hΛd q)]
    have h1 : (fun t : ℝ ↦ Λ (toLp 2 ![q 0, t])) = fun t ↦ 4 * t ^ 3 + 2 * q 0 * t := by
      funext t; simp [Λ]
    rw [h1]
    exact (((hasDerivAt_pow 3 (q 1)).const_mul (4 : ℝ)).add
      ((hasDerivAt_id (q 1)).const_mul (2 * q 0))).deriv.trans (by ring)
  have hcrit : fderiv ℝ Λ 0 = 0 := by
    ext v; rw [fderiv_eq_partialU_add_partialV, hΛu, hΛv]; simp
  have hd0 : DifferentiableAt ℝ (fun q : ℝ² ↦ 2 * q 1) 0 :=
    (differentiableAt_const (2 : ℝ)).fun_mul P1.differentiableAt
  have hd1 : DifferentiableAt ℝ (fun q : ℝ² ↦ 12 * q 1 ^ 2 + 2 * q 0) 0 :=
    ((differentiableAt_const (12 : ℝ)).fun_mul (P1.differentiableAt.fun_pow 2)).fun_add
      ((differentiableAt_const (2 : ℝ)).fun_mul P0.differentiableAt)
  have hvv : partialV (fun q : ℝ² ↦ 12 * q 1 ^ 2 + 2 * q 0) 0 = 0 := by
    rw [partialV_eq_deriv hd1]
    have h1 : (fun t : ℝ ↦ 12 * (toLp 2 ![(0 : ℝ²) 0, t] : ℝ²) 1 ^ 2 +
        2 * (toLp 2 ![(0 : ℝ²) 0, t] : ℝ²) 0) = fun t ↦ 12 * t ^ 2 := by funext t; simp
    rw [h1]; exact ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (12 : ℝ)).deriv.trans (by ring)
  have hdet_neg : (planarHessian Λ 0).det < 0 := by
    rw [planarHessian_det_eq, hΛu, hΛv, hvv]
    have huu : partialU (fun q : ℝ² ↦ 2 * q 1) 0 = 0 := by
      rw [partialU_eq_deriv hd0]
      have h1 : (fun t : ℝ ↦ 2 * (toLp 2 ![t, (0 : ℝ²) 1] : ℝ²) 1) = fun _ ↦ 0 := by
        funext t; simp
      rw [h1]; simp
    have huv : partialU (fun q : ℝ² ↦ 12 * q 1 ^ 2 + 2 * q 0) 0 = 2 := by
      rw [partialU_eq_deriv hd1]
      have h1 : (fun t : ℝ ↦ 12 * (toLp 2 ![t, (0 : ℝ²) 1] : ℝ²) 1 ^ 2 +
          2 * (toLp 2 ![t, (0 : ℝ²) 1] : ℝ²) 0) = fun t ↦ 2 * t := by funext t; simp
      rw [h1]; simp
    have hvu : partialV (fun q : ℝ² ↦ 2 * q 1) 0 = 2 := by
      rw [partialV_eq_deriv hd0]
      have h1 : (fun t : ℝ ↦ 2 * (toLp 2 ![(0 : ℝ²) 0, t] : ℝ²) 1) = fun t ↦ 2 * t := by
        funext t; simp
      rw [h1]; simp
    rw [huu, huv, hvu]; norm_num
  let η : ℝ² → ℝ² := fun _ ↦ EuclideanSpace.single 1 (1 : ℝ)
  have hnull : IsPlanarNullFieldAt gooseModel Λ η 0 := by
    refine ⟨contDiffAt_const, fun hz ↦ by
        have := congrArg (fun v : ℝ² ↦ v 1) hz; simp [η] at this, ?_⟩
    filter_upwards with q hq
    rw [← partialV_def]
    have hge : gooseModel = fun r : ℝ² ↦ P0 r • EuclideanSpace.single 0 (1 : ℝ) +
        (r 1 ^ 4 + r 0 * r 1 ^ 2) • EuclideanSpace.single 1 (1 : ℝ) := by
      funext r; ext i; fin_cases i <;> simp [gooseModel, P0]
    rw [hge, partialV_add (P0.differentiableAt.fun_smul (differentiableAt_const _))
        ((hF.differentiable (by simp) q).fun_smul (differentiableAt_const _)),
      partialV_smul P0.differentiableAt (differentiableAt_const _),
      partialV_smul (hF.differentiable (by simp) q) (differentiableAt_const _),
      partialV_const, partialV_const, smul_zero, smul_zero, add_zero, add_zero]
    have hP0v : partialV P0 q = 0 := by rw [partialV_def, P0.fderiv]; simp [P0]
    rw [hP0v, hFv]
    change (0 : ℝ) • EuclideanSpace.single 0 1 + Λ q • EuclideanSpace.single 1 1 = 0
    simp [hq]
  have hη2 : iterDirDeriv η 2 Λ 0 = 0 := by
    rw [iterDirDeriv_succ, iterDirDeriv_one]
    have h1 : dirDeriv η Λ = fun q : ℝ² ↦ 12 * q 1 ^ 2 + 2 * q 0 := by
      funext q; rw [dirDeriv_def, ← partialV_def, hΛv]
    rw [h1, dirDeriv_def, ← partialV_def, hvv]
  have hnot_beaks : ¬ IsPlanarBeaksAt gooseModel 0 := by
    intro hb
    have hsat := hb.satisfiesPlanarBeaksCriterionAt
    have hId : IsPlanarIdentifierAt gooseModel Λ 0 := by
      rw [show Λ = planarJacDet gooseModel from hjac.symm]
      exact isPlanarIdentifierAt_planarJacDet hg.contDiffAt
    have h2ne := ((satisfiesPlanarBeaksCriterionAt_iff_of_identifier_null hcor hId hnull).mp
      hsat).2.2
    exact h2ne hη2
  refine ⟨hg, hcor, ?_, ?_, ?_, ?_, hnot_beaks⟩
  · rwa [hjac]
  · rwa [hjac]
  · rwa [hjac]
  · rwa [hjac]

end

end WaveFront

