module

public import PaperLib.KnotTheory.Slice.RibbonConcordance
public import TauCeti.Geometry.Manifold.Instances.Sphere

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Local Punctured Graph Chart at a Non-Maximal Critical Point

This module constructs the local punctured graph normal-form chart around a non-maximal critical
point of the height function `F.height` of a smooth concordance `F : Concordance K₀ K₁` in
`S³ × ℝ`, under standard Lean axioms. At a critical point `p₀` of `F.height`, the spatial
differential of `F` into `S³ ⊂ ℝ⁴` is injective and orthogonal to `y₀ := ((F p₀).1 : ℝ⁴)`.
Completing an orthonormal basis `{b₁, b₂}` of this tangent plane and `y₀` to an orthonormal frame
`{y₀, b₁, b₂, b₃}` of `ℝ⁴`, the Inverse Function Theorem represents `F` locally as a graph
`(φ, ψ)` over `B(0, ρ) ⊂ ℝ²` and straightens `V ∩ (Set.range F)ᶜ` onto the punctured box
`B(0, ρ) × (((-δ₀, δ₀) × (-δ₀, δ₀)) \ {(0, 0)})` respecting `t = ψ(x) + w`, with
`ψ(x*) > F.height p₀` for some `x* ∈ B(0, ρ)` since `p₀` is not a local maximum.

## Main declarations

* `KnotTheory.Slice.exists_criticalGraphChart`: existence of the local punctured graph normal-form
  chart around any non-maximal critical point of `F.height`.
-/

public section

noncomputable section

open Filter Function Metric Module Set Topology
open scoped ContDiff InnerProductSpace Manifold

namespace KnotTheory.Slice

open TauCeti TauCeti.SmoothEmbedding

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private abbrev R4 := EuclideanSpace ℝ (Fin 4)

private abbrev S3 := sphere (0 : R4) 1

/-! ### 1. Centered Euclidean Chart on `Circle × ℝ` -/

private def prodEquivFin2 : R2 ≃L[ℝ] EuclideanSpace ℝ (Fin 1) × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ (WithLp.toLp 2 ![x 0], x 1)
      invFun := fun p ↦ WithLp.toLp 2 ![p.1 0, p.2]
      map_add' := fun x y ↦ Prod.ext (by ext i; fin_cases i; simp) rfl
      map_smul' := fun r x ↦ Prod.ext (by ext i; fin_cases i; simp) rfl
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun p ↦ Prod.ext (by ext i; fin_cases i; simp) rfl }

private def centeredChart (p₀ : Circle × ℝ) : OpenPartialHomeomorph (Circle × ℝ) R2 :=
  ((chartAt (EuclideanSpace ℝ (Fin 1)) p₀.1).prod (OpenPartialHomeomorph.refl ℝ)).trans
    ((Homeomorph.subRight (chartAt (EuclideanSpace ℝ (Fin 1)) p₀.1 p₀.1, p₀.2)).trans
      prodEquivFin2.symm.toHomeomorph).toOpenPartialHomeomorph

private lemma mem_centeredChart_source (p₀ : Circle × ℝ) : p₀ ∈ (centeredChart p₀).source := by
  simp [centeredChart, mem_chart_source]

private lemma centeredChart_apply_self (p₀ : Circle × ℝ) : centeredChart p₀ p₀ = 0 := by
  simp [centeredChart]

private lemma zero_mem_centeredChart_target (p₀ : Circle × ℝ) :
    (0 : R2) ∈ (centeredChart p₀).target := by
  simpa [centeredChart_apply_self p₀] using
    (centeredChart p₀).map_source (mem_centeredChart_source p₀)

private lemma centeredChart_symm_zero (p₀ : Circle × ℝ) : (centeredChart p₀).symm 0 = p₀ := by
  simpa [centeredChart_apply_self p₀] using
    (centeredChart p₀).left_inv (mem_centeredChart_source p₀)

private lemma contMDiffAt_centeredChart (p₀ : Circle × ℝ) :
    ContMDiffAt ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, R2) ∞ (centeredChart p₀) p₀ := by
  let c₁ := chartAt (EuclideanSpace ℝ (Fin 1)) p₀.1
  have hc₁ : ContMDiffAt (𝓡 1) (𝓡 1) ∞ c₁ p₀.1 :=
    (contMDiffOn_chart (I := 𝓡 1) (x := p₀.1)).contMDiffAt
      (c₁.open_source.mem_nhds (mem_chart_source _ p₀.1))
  let L₁ : EuclideanSpace ℝ (Fin 1) →L[ℝ] R2 :=
    prodEquivFin2.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 1)) ℝ)
  let L₂ : ℝ →L[ℝ] R2 :=
    prodEquivFin2.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1)) ℝ)
  have h1 : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, R2) ∞
      (fun p : Circle × ℝ ↦ L₁ (c₁ p.1 - c₁ p₀.1)) p₀ :=
    (((L₁.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.contMDiffAt).comp p₀.1 hc₁)
      |>.comp p₀ contMDiff_fst.contMDiffAt
  have h2 : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, R2) ∞
      (fun p : Circle × ℝ ↦ L₂ (p.2 - p₀.2)) p₀ :=
    ((L₂.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.contMDiffAt).comp
      p₀ contMDiff_snd.contMDiffAt
  refine (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
  have hsum : ∀ (a : EuclideanSpace ℝ (Fin 1)) (b : ℝ), L₁ a + L₂ b =
    prodEquivFin2.symm (a, b) := by
    intro a b
    simp only [L₁, L₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, ContinuousLinearEquiv.coe_coe, ← map_add]
    simp
  simp only [centeredChart, OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.prod_apply,
    OpenPartialHomeomorph.refl_apply, Homeomorph.toOpenPartialHomeomorph_apply,
    Homeomorph.trans_apply, Homeomorph.coe_subRight, ContinuousLinearEquiv.coe_toHomeomorph,
    Prod.mk_sub_mk, c₁]
  exact (hsum _ _).symm

private lemma contMDiffAt_centeredChart_symm (p₀ : Circle × ℝ) :
    ContMDiffAt 𝓘(ℝ, R2) ((𝓡 1).prod 𝓘(ℝ)) ∞ (centeredChart p₀).symm 0 := by
  let c₁ := chartAt (EuclideanSpace ℝ (Fin 1)) p₀.1
  have hc₁_symm : ContMDiffAt (𝓡 1) (𝓡 1) ∞ c₁.symm (c₁ p₀.1) :=
    (contMDiffOn_chart_symm (I := 𝓡 1) (x := p₀.1)).contMDiffAt
      (c₁.open_target.mem_nhds (c₁.map_source (mem_chart_source _ p₀.1)))
  have h1_aff : ContMDiffAt 𝓘(ℝ, R2) (𝓡 1) ∞ (fun u : R2 ↦ (prodEquivFin2 u).1 + c₁ p₀.1) 0 :=
    ((contDiff_fst.comp prodEquivFin2.contDiff).add contDiff_const).contMDiff.contMDiffAt
  have h0_eq : (prodEquivFin2 0).1 + c₁ p₀.1 = c₁ p₀.1 := by simp
  rw [← h0_eq] at hc₁_symm
  have h1 := hc₁_symm.comp 0 h1_aff
  have h2 : ContMDiffAt 𝓘(ℝ, R2) 𝓘(ℝ) ∞ (fun u : R2 ↦ (prodEquivFin2 u).2 + p₀.2) 0 :=
    ((contDiff_snd.comp prodEquivFin2.contDiff).add contDiff_const).contMDiff.contMDiffAt
  refine (h1.prodMk h2).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
  simp [centeredChart, c₁, Homeomorph.subRight, Prod.add_def]

private lemma injective_mfderiv_centeredChart_symm (p₀ : Circle × ℝ) :
    Injective (mfderiv 𝓘(ℝ, R2) ((𝓡 1).prod 𝓘(ℝ)) (centeredChart p₀).symm 0) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, R2) ((𝓡 1).prod 𝓘(ℝ)) (centeredChart p₀).symm 0 :=
    (contMDiffAt_centeredChart_symm p₀).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, R2)
      (centeredChart p₀) ((centeredChart p₀).symm 0) := by
    rw [centeredChart_symm_zero]
    exact (contMDiffAt_centeredChart p₀).mdifferentiableAt (by simp)
  have hev : (centeredChart p₀ ∘ (centeredChart p₀).symm) =ᶠ[𝓝 (0 : R2)] _root_.id := by
    filter_upwards [(centeredChart p₀).open_target.mem_nhds (zero_mem_centeredChart_target p₀)]
      with u hu
    exact (centeredChart p₀).right_inv hu
  have hcomp_deriv : HasMFDerivAt 𝓘(ℝ, R2) 𝓘(ℝ, R2) _root_.id 0
      ((mfderiv ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, R2) (centeredChart p₀) ((centeredChart p₀).symm 0)).comp
        (mfderiv 𝓘(ℝ, R2) ((𝓡 1).prod 𝓘(ℝ)) (centeredChart p₀).symm 0)) :=
    (h2.hasMFDerivAt.comp 0 h1.hasMFDerivAt).congr_of_eventuallyEq hev.symm
  have hcomp : (mfderiv ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, R2)
      (centeredChart p₀) ((centeredChart p₀).symm 0)).comp
      (mfderiv 𝓘(ℝ, R2) ((𝓡 1).prod 𝓘(ℝ)) (centeredChart p₀).symm 0) =
      ContinuousLinearMap.id ℝ _ := by
    rw [← hcomp_deriv.mfderiv, mfderiv_id]
  exact Function.LeftInverse.injective fun v ↦ DFunLike.congr_fun hcomp v

/-! ### 2. Adapted Orthonormal Frame in `ℝ⁴` -/

private lemma exists_adapted_orthonormalBasis (y₀ : R4) (hy₀ : ‖y₀‖ = 1)
    (L : R2 →L[ℝ] R4) (hL_inj : Injective L) (hL_orth : ∀ v, ⟪L v, y₀⟫_ℝ = 0) :
    ∃ B : OrthonormalBasis (Fin 4) ℝ R4, B 0 = y₀ ∧ (∀ v, ⟪L v, B 3⟫_ℝ = 0) := by
  let V : Submodule ℝ R4 := LinearMap.range L.toLinearMap
  have hfinV : finrank ℝ V = 2 := by rw [LinearMap.finrank_range_of_inj hL_inj]; simp
  let eV : OrthonormalBasis (Fin 2) ℝ V := (stdOrthonormalBasis ℝ V).reindex (finCongr hfinV)
  let b₁ : R4 := (eV 0).1
  let b₂ : R4 := (eV 1).1
  have hV_orth_y₀ : ∀ w ∈ V, ⟪w, y₀⟫_ℝ = 0 := by rintro _ ⟨v, rfl⟩; exact hL_orth v
  have hinf : V ⊓ (ℝ ∙ y₀) = ⊥ := by
    rw [eq_bot_iff]
    rintro w ⟨hwV, hwy⟩
    change w ∈ ℝ ∙ y₀ at hwy
    rcases Submodule.mem_span_singleton.mp hwy with ⟨c, rfl⟩
    have hc : ⟪c • y₀, y₀⟫_ℝ = 0 := hV_orth_y₀ _ hwV
    rw [inner_smul_left, real_inner_self_eq_norm_sq, hy₀] at hc
    simp only [starRingEnd_apply, star_trivial, one_pow, mul_one] at hc
    simp [hc]
  have hy₀_ne : y₀ ≠ 0 := by intro h; rw [h, norm_zero] at hy₀; norm_num at hy₀
  have hfin_sup : finrank ℝ ↥(V ⊔ (ℝ ∙ y₀)) = 3 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq V (ℝ ∙ y₀)
    rw [hinf, finrank_bot, add_zero, hfinV, finrank_span_singleton hy₀_ne] at h; omega
  let W : Submodule ℝ R4 := (V ⊔ (ℝ ∙ y₀))ᗮ
  have hfinW : finrank ℝ W = 1 := by
    have h := Submodule.finrank_add_finrank_orthogonal (V ⊔ (ℝ ∙ y₀))
    have h4 : finrank ℝ R4 = 4 := by simp
    change finrank ℝ ↥(V ⊔ ℝ ∙ y₀) + finrank ℝ W = finrank ℝ R4 at h
    rw [hfin_sup, h4] at h; omega
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := W) (by
    intro h; rw [h, finrank_bot] at hfinW; omega)
  let b₃ : R4 := ‖w‖⁻¹ • w
  have hb₃_mem : b₃ ∈ W := W.smul_mem _ hwW
  have hb₃_norm : ‖b₃‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  have hb₃_orth_y₀ : ⟪b₃, y₀⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact hb₃_mem y₀ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y₀))
  have hb₃_orth_V : ∀ u ∈ V, ⟪u, b₃⟫_ℝ = 0 := fun u hu ↦ hb₃_mem u (Submodule.mem_sup_left hu)
  have heV_orth := orthonormal_iff_ite.mp eV.orthonormal
  have hb₁_norm : ⟪b₁, b₁⟫_ℝ = 1 := by
    simpa only [Submodule.coe_inner, ↓reduceIte] using heV_orth 0 0
  have hb₂_norm : ⟪b₂, b₂⟫_ℝ = 1 := by
    simpa only [Submodule.coe_inner, ↓reduceIte] using heV_orth 1 1
  have hb₁₂ : ⟪b₁, b₂⟫_ℝ = 0 := by
    have hne : (0 : Fin 2) ≠ 1 := by decide
    simpa only [Submodule.coe_inner, hne, ↓reduceIte] using heV_orth 0 1
  let f : Fin 4 → R4 := ![y₀, b₁, b₂, b₃]
  have hf_orth : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    have hy0_sq : ⟪y₀, y₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hy₀]; norm_num
    have hb3_sq : ⟪b₃, b₃⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb₃_norm]; norm_num
    have hb₂₁ : ⟪b₂, b₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact hb₁₂
    have h10 : ⟪b₁, y₀⟫_ℝ = 0 := hV_orth_y₀ b₁ (eV 0).2
    have h20 : ⟪b₂, y₀⟫_ℝ = 0 := hV_orth_y₀ b₂ (eV 1).2
    have h13 : ⟪b₁, b₃⟫_ℝ = 0 := hb₃_orth_V b₁ (eV 0).2
    have h23 : ⟪b₂, b₃⟫_ℝ = 0 := hb₃_orth_V b₂ (eV 1).2
    fin_cases i <;> fin_cases j <;> dsimp [f]
    · exact hy0_sq
    · rw [real_inner_comm]; exact h10
    · rw [real_inner_comm]; exact h20
    · rw [real_inner_comm]; exact hb₃_orth_y₀
    · exact h10
    · exact hb₁_norm
    · exact hb₁₂
    · exact h13
    · exact h20
    · exact hb₂₁
    · exact hb₂_norm
    · exact h23
    · exact hb₃_orth_y₀
    · rw [real_inner_comm]; exact h13
    · rw [real_inner_comm]; exact h23
    · exact hb3_sq
  have hcard : finrank ℝ R4 = Fintype.card (Fin 4) := by simp
  have hspan : ⊤ ≤ Submodule.span ℝ (range f) := by
    let hbas := basisOfOrthonormalOfCardEqFinrank hf_orth hcard.symm
    have hcoe : ⇑hbas = f := coe_basisOfOrthonormalOfCardEqFinrank hf_orth hcard.symm
    exact (by rw [← hcoe]; exact hbas.span_eq : Submodule.span ℝ (range f) = ⊤).ge
  refine ⟨OrthonormalBasis.mk hf_orth hspan, by simp [OrthonormalBasis.coe_mk, f], fun v ↦ ?_⟩
  simpa [OrthonormalBasis.coe_mk, f] using hb₃_orth_V (L v) ⟨v, rfl⟩

private lemma orthonormalBasis_fin4_expand (B : OrthonormalBasis (Fin 4) ℝ R4) (y : R4) :
    y = ⟪y, B 0⟫_ℝ • B 0 + ⟪y, B 1⟫_ℝ • B 1 + ⟪y, B 2⟫_ℝ • B 2 + ⟪y, B 3⟫_ℝ • B 3 := by
  have h := (B.sum_repr' y).symm
  rw [Fin.sum_univ_four] at h
  simpa [real_inner_comm, add_assoc] using h

private lemma orthonormalBasis_fin4_norm_sq (B : OrthonormalBasis (Fin 4) ℝ R4) (y : R4) :
    ‖y‖ ^ 2 = ⟪y, B 0⟫_ℝ ^ 2 + ⟪y, B 1⟫_ℝ ^ 2 + ⟪y, B 2⟫_ℝ ^ 2 + ⟪y, B 3⟫_ℝ ^ 2 := by
  have h := B.sum_sq_norm_inner_right y
  rw [Fin.sum_univ_four] at h
  simpa [Real.norm_eq_abs, sq_abs, real_inner_comm, add_assoc] using h.symm

private lemma orthonormalBasis_fin4_inner_linComb
    (B : OrthonormalBasis (Fin 4) ℝ R4) (c₀ c₁ c₂ c₃ : ℝ) :
    let v := c₀ • B 0 + c₁ • B 1 + c₂ • B 2 + c₃ • B 3
    ⟪v, B 0⟫_ℝ = c₀ ∧ ⟪v, B 1⟫_ℝ = c₁ ∧ ⟪v, B 2⟫_ℝ = c₂ ∧ ⟪v, B 3⟫_ℝ = c₃ := by
  have horth := orthonormal_iff_ite.mp B.orthonormal
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [inner_add_left, inner_smul_left, horth]

private lemma euclideanSpace_fin2_norm_sq (x : R2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-! ### 3. Spatial Derivative at a Critical Point -/

private lemma spatial_deriv_props {K₀ K₁ : SmoothCircleEmbedding (𝓡 3) S3}
    (F : Concordance K₀ K₁) {p₀ : Circle × ℝ}
    (hcrit : p₀ ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height) :
    let g : R2 → R4 := fun u ↦ ((F ((centeredChart p₀).symm u)).1 : R4)
    ContDiffAt ℝ ∞ g 0 ∧ Injective (fderiv ℝ g 0) ∧
      (∀ v, ⟪fderiv ℝ g 0 v, ((F p₀).1 : R4)⟫_ℝ = 0) := by
  let γ := centeredChart p₀
  let g : R2 → R4 := fun u ↦ ((F (γ.symm u)).1 : R4)
  let y₀ : R4 := ((F p₀).1 : R4)
  have hγs_smooth : ContMDiffAt 𝓘(ℝ, R2) ((𝓡 1).prod 𝓘(ℝ)) ∞ γ.symm 0 :=
    contMDiffAt_centeredChart_symm p₀
  have hF_smooth : ContMDiff ((𝓡 1).prod 𝓘(ℝ)) ((𝓡 3).prod 𝓘(ℝ)) ∞ F :=
    F.toSmoothEmbedding.contMDiff
  have hcoe_smooth : ContMDiff (𝓡 3) 𝓘(ℝ, R4) ∞ ((↑) : S3 → R4) := contMDiff_coe_sphere
  have hg_smooth : ContDiffAt ℝ ∞ g 0 :=
    contMDiffAt_iff_contDiffAt.mp
      ((hcoe_smooth.comp (contMDiff_fst.comp hF_smooth)).contMDiffAt.comp 0 hγs_smooth)
  have hF_diff := hF_smooth.contMDiffAt (x := p₀) |>.mdifferentiableAt (by simp)
  have hγs_diff := hγs_smooth.mdifferentiableAt (by simp)
  have hcoe_diff := hcoe_smooth.contMDiffAt (x := (F p₀).1) |>.mdifferentiableAt (by simp)
  have hF1_diff : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ)) (𝓡 3) (fun p ↦ (F p).1) p₀ :=
    (contMDiff_fst.comp hF_smooth).contMDiffAt (x := p₀) |>.mdifferentiableAt (by simp)
  have hsym0 : γ.symm 0 = p₀ := centeredChart_symm_zero p₀
  let ft0 : TangentSpace 𝓘(ℝ, R2) (0 : R2) ≃L[ℝ] R2 :=
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : R2)
  have hdv_eq : ∀ v : R2, fderiv ℝ g 0 v =
      mvfderiv (𝓡 3) ((↑) : S3 → R4) (F p₀).1
        ((mfderiv ((𝓡 1).prod 𝓘(ℝ)) ((𝓡 3).prod 𝓘(ℝ)) F p₀
          (mfderiv 𝓘(ℝ, R2) ((𝓡 1).prod 𝓘(ℝ)) γ.symm 0 (ft0.symm v))).1) := by
    intro v
    have hv_eq : fderiv ℝ g 0 v = mvfderiv 𝓘(ℝ, R2) g 0 (ft0.symm v) := by
      rw [mvfderiv_eq_fderiv]; simp [ft0]
    have hc1 := mvfderiv_comp (I := (𝓡 1).prod 𝓘(ℝ)) (I' := 𝓘(ℝ, R2))
      (f := γ.symm) (g := Subtype.val ∘ fun p ↦ (F p).1) 0
      (by rw [hsym0]; exact hcoe_diff.comp p₀ hF1_diff) hγs_diff
    rw [hsym0] at hc1
    let w0 : TangentSpace ((𝓡 1).prod 𝓘(ℝ)) p₀ :=
      mfderiv 𝓘(ℝ, R2) ((𝓡 1).prod 𝓘(ℝ)) γ.symm 0 (ft0.symm v)
    have h1 : mvfderiv 𝓘(ℝ, R2) g 0 (ft0.symm v) =
        mvfderiv ((𝓡 1).prod 𝓘(ℝ)) (Subtype.val ∘ fun p ↦ (F p).1) p₀ w0 :=
      DFunLike.congr_fun hc1 (ft0.symm v)
    have h2 : mvfderiv ((𝓡 1).prod 𝓘(ℝ)) (Subtype.val ∘ fun p ↦ (F p).1) p₀ w0 =
        mvfderiv (𝓡 3) ((↑) : S3 → R4) (F p₀).1
          (mfderiv ((𝓡 1).prod 𝓘(ℝ)) (𝓡 3) (fun p ↦ (F p).1) p₀ w0) :=
      DFunLike.congr_fun (mvfderiv_comp p₀ hcoe_diff hF1_diff) w0
    rw [hv_eq, h1, h2, hF_diff.mfderiv_fst_apply w0]
  refine ⟨hg_smooth, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro v hv
    let w : TangentSpace ((𝓡 1).prod 𝓘(ℝ)) p₀ :=
      mfderiv 𝓘(ℝ, R2) ((𝓡 1).prod 𝓘(ℝ)) γ.symm 0 (ft0.symm v)
    let z : TangentSpace (𝓡 3) (F p₀).1 × TangentSpace 𝓘(ℝ) (F p₀).2 :=
      mfderiv ((𝓡 1).prod 𝓘(ℝ)) ((𝓡 3).prod 𝓘(ℝ)) F p₀ w
    have hz1 : z.1 = 0 := (@injective_mvfderiv_subtypeVal_sphere _ _ _ 3
      (finrank_euclideanSpace_fin_succ_fact 3) (F p₀).1) <|
      (show mvfderiv (𝓡 3) ((↑) : S3 → R4) (F p₀).1 z.1 = 0 by rw [← hdv_eq v]; exact hv).trans
        (map_zero _).symm
    have hz2 : z.2 = 0 := by
      have hcrit0 : mfderiv ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ) (fun p ↦ (F p).2) p₀ = 0 := by
        rw [← funext F.height_def]; exact mem_criticalPoints_iff_mfderiv_eq_zero.mp hcrit
      rw [← hF_diff.mfderiv_snd_apply w, hcrit0]; rfl
    have hz : (mfderiv ((𝓡 1).prod 𝓘(ℝ)) ((𝓡 3).prod 𝓘(ℝ)) F p₀ w :
        TangentSpace ((𝓡 3).prod 𝓘(ℝ)) (F p₀)) = 0 := Prod.ext hz1 hz2
    have hw : w = 0 := by
      have hinjF := F.toSmoothEmbedding.isImmersion.mfderiv_injective (by simp) p₀
      rw [F.coe_toSmoothEmbedding] at hinjF; exact hinjF (hz.trans (map_zero _).symm)
    exact ft0.symm.injective
      ((injective_mfderiv_centeredChart_symm p₀ (hw.trans (map_zero _).symm)).trans
        (map_zero _).symm)
  · intro v
    rw [hdv_eq v, real_inner_comm]
    have hmem : mvfderiv (𝓡 3) ((↑) : S3 → R4) (F p₀).1
        ((mfderiv ((𝓡 1).prod 𝓘(ℝ)) ((𝓡 3).prod 𝓘(ℝ)) F p₀
          (mfderiv 𝓘(ℝ, R2) ((𝓡 1).prod 𝓘(ℝ)) γ.symm 0 (ft0.symm v))).1) ∈ (ℝ ∙ y₀)ᗮ := by
      rw [← @range_mvfderiv_subtypeVal _ _ _ 3 (finrank_euclideanSpace_fin_succ_fact 3) (F p₀).1]
      exact ⟨_, rfl⟩
    exact hmem y₀ (Submodule.mem_span_singleton_self y₀)

/-! ### 4. Local Graph and Straightened Box Data -/

private structure LocalGraphData {K₀ K₁ : SmoothCircleEmbedding (𝓡 3) S3}
    (F : Concordance K₀ K₁) (p₀ : Circle × ℝ) where
  B : OrthonormalBasis (Fin 4) ℝ R4
  hB0 : B 0 = ((F p₀).1 : R4)
  π_x : R4 →L[ℝ] R2
  hπx0 : ∀ y, π_x y 0 = ⟪y, B 1⟫_ℝ
  hπx1 : ∀ y, π_x y 1 = ⟪y, B 2⟫_ℝ
  eα : OpenPartialHomeomorph R2 R2
  heα_coe : ∀ u, eα u = π_x ((F ((centeredChart p₀).symm u)).1 : R4)
  heα_symm0 : eα.symm 0 = 0
  O_u : Set R2
  hO_u_open : IsOpen O_u
  h0_O_u : (0 : R2) ∈ O_u
  hO_u_sub_src : O_u ⊆ eα.source
  hO_u_sub_tgt : O_u ⊆ (centeredChart p₀).target
  hO_u_pos : ∀ u ∈ O_u, 0 < ⟪((F ((centeredChart p₀).symm u)).1 : R4), B 0⟫_ℝ
  ρ₀ : ℝ
  hρ₀_pos : 0 < ρ₀
  hρ₀_tgt : Metric.ball (0 : R2) ρ₀ ⊆ eα.target
  hρ₀_O_u : ∀ x ∈ Metric.ball (0 : R2) ρ₀, eα.symm x ∈ O_u

private lemma exists_localGraphData {K₀ K₁ : SmoothCircleEmbedding (𝓡 3) S3}
    (F : Concordance K₀ K₁) {p₀ : Circle × ℝ}
    (hcrit : p₀ ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height) :
    Nonempty (LocalGraphData F p₀) := by
  let γ := centeredChart p₀
  let g : R2 → R4 := fun u ↦ ((F (γ.symm u)).1 : R4)
  let y₀ : R4 := ((F p₀).1 : R4)
  have hy₀_norm : ‖y₀‖ = 1 := mem_sphere_zero_iff_norm.mp (F p₀).1.2
  have hg0 : g 0 = y₀ := by simp [g, y₀, γ, centeredChart_symm_zero]
  obtain ⟨hg_smooth, hL_inj, hL_orth⟩ := spatial_deriv_props F hcrit
  let L : R2 →L[ℝ] R4 := fderiv ℝ g 0
  obtain ⟨B, hB0, hL_orth3⟩ := exists_adapted_orthonormalBasis y₀ hy₀_norm L hL_inj hL_orth
  let π_x : R4 →L[ℝ] R2 := LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 2 ![⟪y, B 1⟫_ℝ, ⟪y, B 2⟫_ℝ]
      map_add' := fun y₁ y₂ ↦ by ext i; fin_cases i <;> simp [inner_add_left]
      map_smul' := fun r y ↦ by ext i; fin_cases i <;> simp [inner_smul_left] }
  have hπx0 : ∀ y, π_x y 0 = ⟪y, B 1⟫_ℝ := fun _ ↦ rfl
  have hπx1 : ∀ y, π_x y 1 = ⟪y, B 2⟫_ℝ := fun _ ↦ rfl
  have hπL_inj : Injective (π_x.comp L) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : ⟪L v, B 1⟫_ℝ = 0 := by simpa [hπx0] using congrArg (fun x : R2 ↦ x 0) hv
    have h2 : ⟪L v, B 2⟫_ℝ = 0 := by simpa [hπx1] using congrArg (fun x : R2 ↦ x 1) hv
    have hLv : L v = 0 := by
      rw [orthonormalBasis_fin4_expand B (L v), hB0, hL_orth v]; simp [h1, h2, hL_orth3 v]
    exact hL_inj (hLv.trans (map_zero L).symm)
  let eL : R2 ≃L[ℝ] R2 := (LinearEquiv.ofBijective (π_x.comp L).toLinearMap
    ⟨hπL_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hπL_inj⟩)
    |>.toContinuousLinearEquiv
  let α : R2 → R2 := π_x ∘ g
  have hα0 : α 0 = 0 := by
    have horth := orthonormal_iff_ite.mp B.orthonormal
    ext i; fin_cases i
    · simp [α, hg0, hπx0, ← hB0, horth 0 1]
    · simp [α, hg0, hπx1, ← hB0, horth 0 2]
  have hα_strict : HasStrictFDerivAt α (eL : R2 →L[ℝ] R2) 0 :=
    (π_x.contDiff.contDiffAt.comp 0 hg_smooth).hasStrictFDerivAt
      (π_x.hasFDerivAt.comp 0 (hg_smooth.differentiableAt (by simp)).hasFDerivAt) (by simp)
  let eα := hα_strict.toOpenPartialHomeomorph α
  have heα_coe : ∀ u, eα u = α u := fun u ↦ congrFun hα_strict.toOpenPartialHomeomorph_coe u
  have h0_src : (0 : R2) ∈ eα.source := hα_strict.mem_toOpenPartialHomeomorph_source
  have h0_tgt : (0 : R2) ∈ eα.target := by
    have h := eα.map_source h0_src; rwa [heα_coe 0, hα0] at h
  have heα_symm0 : eα.symm 0 = 0 := by
    have h := eα.left_inv h0_src; rwa [heα_coe 0, hα0] at h
  have hg_contOn : ContinuousOn g γ.target :=
    (continuous_subtype_val.comp (continuous_fst.comp
      F.toSmoothEmbedding.isEmbedding.continuous)).comp_continuousOn γ.symm.continuousOn
  let O_u : Set R2 := eα.source ∩ (γ.target ∩ (fun u ↦ ⟪g u, B 0⟫_ℝ) ⁻¹' Ioi 0)
  have hO_u_open : IsOpen O_u :=
    eα.open_source.inter
      ((hg_contOn.inner continuousOn_const).isOpen_inter_preimage γ.open_target isOpen_Ioi)
  have h0_O_u : (0 : R2) ∈ O_u := by
    refine ⟨h0_src, zero_mem_centeredChart_target p₀, ?_⟩
    change 0 < ⟪g 0, B 0⟫_ℝ; rw [hg0, hB0, real_inner_self_eq_norm_sq, hy₀_norm]; norm_num
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.isOpen_iff.mp
    (eα.symm.continuousOn.isOpen_inter_preimage eα.open_target hO_u_open) 0
    ⟨h0_tgt, by simpa [heα_symm0] using h0_O_u⟩
  exact ⟨{
    B := B, hB0 := hB0, π_x := π_x, hπx0 := hπx0, hπx1 := hπx1
    eα := eα, heα_coe := heα_coe, heα_symm0 := heα_symm0
    O_u := O_u, hO_u_open := hO_u_open, h0_O_u := h0_O_u
    hO_u_sub_src := fun _ hu ↦ hu.1, hO_u_sub_tgt := fun _ hu ↦ hu.2.1
    hO_u_pos := fun _ hu ↦ hu.2.2, ρ₀ := ρ₀, hρ₀_pos := hρ₀_pos
    hρ₀_tgt := fun _ hx ↦ (hρ₀_sub hx).1, hρ₀_O_u := fun _ hx ↦ (hρ₀_sub hx).2 }⟩

section Helpers

variable {K₀ K₁ : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {F : Concordance K₀ K₁} {p₀ : Circle × ℝ}
  {W₀ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ)} {δ_max : ℝ}

private def LocalGraphData.phi (D : LocalGraphData F p₀) (x : R2) : ℝ :=
  ⟪((F ((centeredChart p₀).symm (D.eα.symm x))).1 : R4), D.B 3⟫_ℝ

private def LocalGraphData.psi (D : LocalGraphData F p₀) (x : R2) : ℝ :=
  F.height ((centeredChart p₀).symm (D.eα.symm x))

private def LocalGraphData.phiVec (D : LocalGraphData F p₀) (p : R2 × (ℝ × ℝ)) : R4 :=
  Real.sqrt (1 - ‖p.1‖ ^ 2 - (p.2.1 + D.phi p.1) ^ 2) • D.B 0 +
    (p.1 0) • D.B 1 + (p.1 1) • D.B 2 + (p.2.1 + D.phi p.1) • D.B 3

private def LocalGraphData.psiMap (D : LocalGraphData F p₀) (q : S3 × ℝ) : R2 × (ℝ × ℝ) :=
  (D.π_x (q.1 : R4),
    (⟪(q.1 : R4), D.B 3⟫_ℝ - D.phi (D.π_x (q.1 : R4)), q.2 - D.psi (D.π_x (q.1 : R4))))

private lemma LocalGraphData.pi_x_B0 (D : LocalGraphData F p₀) : D.π_x (D.B 0) = 0 := by
  have horth := orthonormal_iff_ite.mp D.B.orthonormal
  ext i; fin_cases i
  · simp [D.hπx0, horth 0 1]
  · simp [D.hπx1, horth 0 2]

private lemma LocalGraphData.phi_zero (D : LocalGraphData F p₀) : D.phi 0 = 0 := by
  have h03 : ⟪D.B 0, D.B 3⟫_ℝ = 0 := by
    have horth := orthonormal_iff_ite.mp D.B.orthonormal; simp [horth 0 3]
  dsimp only [LocalGraphData.phi]
  rw [D.heα_symm0, centeredChart_symm_zero, ← D.hB0, h03]

private lemma LocalGraphData.psi_zero (D : LocalGraphData F p₀) : D.psi 0 = F.height p₀ := by
  dsimp only [LocalGraphData.psi]; rw [D.heα_symm0, centeredChart_symm_zero]

private lemma LocalGraphData.continuousOn_phi_psi (D : LocalGraphData F p₀) :
    ContinuousOn D.phi (Metric.ball 0 D.ρ₀) ∧ ContinuousOn D.psi (Metric.ball 0 D.ρ₀) := by
  have hg_cont : ContinuousOn (fun u : R2 ↦ ((F ((centeredChart p₀).symm u)).1 : R4))
      (centeredChart p₀).target :=
    (continuous_subtype_val.comp (continuous_fst.comp
      F.toSmoothEmbedding.isEmbedding.continuous)).comp_continuousOn
      (centeredChart p₀).symm.continuousOn
  have hh_cont : ContinuousOn (fun u : R2 ↦ F.height ((centeredChart p₀).symm u))
      (centeredChart p₀).target :=
    F.continuous_height.comp_continuousOn (centeredChart p₀).symm.continuousOn
  have hq_cont := D.eα.symm.continuousOn.mono D.hρ₀_tgt
  have hq_maps : MapsTo D.eα.symm (Metric.ball 0 D.ρ₀) (centeredChart p₀).target :=
    fun x hx ↦ D.hO_u_sub_tgt (D.hρ₀_O_u x hx)
  exact ⟨(hg_cont.comp hq_cont hq_maps).inner continuousOn_const, hh_cont.comp hq_cont hq_maps⟩

private lemma continuousAt_straightenedInv (B : OrthonormalBasis (Fin 4) ℝ R4) {φ ψ : R2 → ℝ}
    (hφ : ContinuousAt φ 0) (hψ : ContinuousAt ψ 0) :
    ContinuousAt (fun p : R2 × (ℝ × ℝ) ↦ ‖p.1‖ ^ 2 + (p.2.1 + φ p.1) ^ 2) (0, (0, 0)) ∧
      ContinuousAt (fun p : R2 × (ℝ × ℝ) ↦
        (Real.sqrt (1 - ‖p.1‖ ^ 2 - (p.2.1 + φ p.1) ^ 2) • B 0 +
          (p.1 0) • B 1 + (p.1 1) • B 2 + (p.2.1 + φ p.1) • B 3, ψ p.1 + p.2.2)) (0, (0, 0)) := by
  have hφ_fst : ContinuousAt (fun p : R2 × (ℝ × ℝ) ↦ φ p.1) (0, (0, 0)) :=
    ContinuousAt.comp (g := φ) (f := Prod.fst) hφ continuous_fst.continuousAt
  have hψ_fst : ContinuousAt (fun p : R2 × (ℝ × ℝ) ↦ ψ p.1) (0, (0, 0)) :=
    ContinuousAt.comp (g := ψ) (f := Prod.fst) hψ continuous_fst.continuousAt
  have hrad : ContinuousAt (fun p : R2 × (ℝ × ℝ) ↦ ‖p.1‖ ^ 2 + (p.2.1 + φ p.1) ^ 2) (0, (0, 0)) :=
    (((continuous_norm.comp continuous_fst).pow 2).continuousAt).add
      (((continuous_fst.comp continuous_snd).continuousAt.add hφ_fst).pow 2)
  have hsub : ContinuousAt (fun p : R2 × (ℝ × ℝ) ↦
      1 - (‖p.1‖ ^ 2 + (p.2.1 + φ p.1) ^ 2)) (0, (0, 0)) := continuousAt_const.sub hrad
  have hsqrt : ContinuousAt (fun p : R2 × (ℝ × ℝ) ↦
      Real.sqrt (1 - ‖p.1‖ ^ 2 - (p.2.1 + φ p.1) ^ 2)) (0, (0, 0)) :=
    (Real.continuous_sqrt.continuousAt.comp hsub).congr (Eventually.of_forall fun p ↦ by
      change Real.sqrt (1 - (‖p.1‖ ^ 2 + (p.2.1 + φ p.1) ^ 2)) = _; congr 1; ring)
  exact ⟨hrad, ((((hsqrt.smul continuousAt_const).add
      (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_fst).smul
        continuous_const).continuousAt).add
      (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_fst).smul
        continuous_const).continuousAt).add
      (((continuous_fst.comp continuous_snd).continuousAt.add hφ_fst).smul continuousAt_const))
    |>.prodMk (hψ_fst.add (continuous_snd.comp continuous_snd).continuousAt)⟩

end Helpers

private structure StraightenedBoxData {K₀ K₁ : SmoothCircleEmbedding (𝓡 3) S3}
    (F : Concordance K₀ K₁) (p₀ : Circle × ℝ) (W₀ : Set (S3 × ℝ)) (δ_max : ℝ) where
  D : LocalGraphData F p₀
  ρ : ℝ
  δ₀ : ℝ
  hρ_pos : 0 < ρ
  hδ₀_pos : 0 < δ₀
  hδ₀_lt_max : δ₀ < δ_max
  W_emb : Set (S3 × ℝ)
  W₁ : Set (S3 × ℝ)
  hW_emb_pre : F ⁻¹' W_emb = (centeredChart p₀).symm '' D.O_u
  hW₁_open : IsOpen W₁
  hW₁_sub_W₀ : W₁ ⊆ W₀
  hW₁_sub_emb : W₁ ⊆ W_emb
  hW₁_pos : ∀ q ∈ W₁, 0 < ⟪(q.1 : R4), D.B 0⟫_ℝ
  hW₁_ball : ∀ q ∈ W₁, D.π_x (q.1 : R4) ∈ Metric.ball 0 D.ρ₀
  hFp₀_W₁ : F p₀ ∈ W₁
  hψ_bound : ∀ x ∈ Metric.ball (0 : R2) ρ, |D.psi x - F.height p₀| < δ₀ / 4
  hBox_props : ∀ p : R2 × (ℝ × ℝ),
    p.1 ∈ Metric.ball 0 ρ → p.2.1 ∈ Ioo (-δ₀) δ₀ → p.2.2 ∈ Ioo (-δ₀) δ₀ →
      p.1 ∈ Metric.ball 0 D.ρ₀ ∧ ‖p.1‖ ^ 2 + (p.2.1 + D.phi p.1) ^ 2 < 1 ∧
      ∀ (hs : D.phiVec p ∈ S3), (⟨D.phiVec p, hs⟩, D.psi p.1 + p.2.2) ∈ W₁

section BoxHelpers

variable {K₀ K₁ : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {F : Concordance K₀ K₁} {p₀ : Circle × ℝ}
  {W₀ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ)} {δ_max : ℝ}

private def StraightenedBoxData.box (S : StraightenedBoxData F p₀ W₀ δ_max) :
    Set (R2 × (ℝ × ℝ)) :=
  {p | p.1 ∈ Metric.ball 0 S.ρ ∧ p.2.1 ∈ Ioo (-S.δ₀) S.δ₀ ∧ p.2.2 ∈ Ioo (-S.δ₀) S.δ₀}

private lemma exists_box_radii {φ ψ : R2 → ℝ} {W₁_amb : Set (R4 × ℝ)}
    {B : OrthonormalBasis (Fin 4) ℝ R4} {ρ₀ c δ_max : ℝ}
    (hρ₀ : 0 < ρ₀) (hδ_max : 0 < δ_max) (hφ0 : φ 0 = 0) (hψ0 : ψ 0 = c)
    (hφ_cont : ContinuousAt φ 0) (hψ_cont : ContinuousAt ψ 0)
    (hW_open : IsOpen W₁_amb) (h0_mem : (B 0, c) ∈ W₁_amb) :
    ∃ (ρ δ₀ : ℝ), 0 < ρ ∧ 0 < δ₀ ∧ δ₀ < δ_max ∧
      (∀ x ∈ Metric.ball (0 : R2) ρ, |ψ x - c| < δ₀ / 4) ∧
      (∀ p : R2 × (ℝ × ℝ), p.1 ∈ Metric.ball 0 ρ →
        p.2.1 ∈ Ioo (-δ₀) δ₀ → p.2.2 ∈ Ioo (-δ₀) δ₀ →
        p.1 ∈ Metric.ball 0 ρ₀ ∧ ‖p.1‖ ^ 2 + (p.2.1 + φ p.1) ^ 2 < 1 ∧
        (Real.sqrt (1 - ‖p.1‖ ^ 2 - (p.2.1 + φ p.1) ^ 2) • B 0 +
          (p.1 0) • B 1 + (p.1 1) • B 2 + (p.2.1 + φ p.1) • B 3, ψ p.1 + p.2.2) ∈ W₁_amb) := by
  let Φ : R2 × (ℝ × ℝ) → R4 × ℝ := fun p ↦
    (Real.sqrt (1 - ‖p.1‖ ^ 2 - (p.2.1 + φ p.1) ^ 2) • B 0 +
      (p.1 0) • B 1 + (p.1 1) • B 2 + (p.2.1 + φ p.1) • B 3, ψ p.1 + p.2.2)
  have hΦ0 : Φ (0, (0, 0)) = (B 0, c) := by
    refine Prod.ext ?_ (by simp [Φ, hψ0])
    dsimp only [Φ]
    rw [hφ0, norm_zero, zero_pow two_ne_zero, zero_add, zero_pow two_ne_zero,
      sub_zero, sub_zero, Real.sqrt_one, one_smul, PiLp.zero_apply, PiLp.zero_apply,
      zero_smul, add_zero, zero_smul, add_zero, zero_smul, add_zero]
  obtain ⟨hrad_cont, hΦ_cont⟩ := continuousAt_straightenedInv B hφ_cont hψ_cont
  have hΦ0_mem : Φ (0, (0, 0)) ∈ W₁_amb := by rw [hΦ0]; exact h0_mem
  have hrad0 : ‖(0 : R2)‖ ^ 2 + ((0 : ℝ) + φ 0) ^ 2 < 1 := by rw [norm_zero, hφ0]; norm_num
  have hcond : {p : R2 × (ℝ × ℝ) |
      p.1 ∈ Metric.ball 0 ρ₀ ∧ ‖p.1‖ ^ 2 + (p.2.1 + φ p.1) ^ 2 < 1 ∧ Φ p ∈ W₁_amb} ∈
      𝓝 ((0 : R2), ((0 : ℝ), (0 : ℝ))) :=
    (continuous_fst.continuousAt.eventually
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ₀))).and
      ((hrad_cont.eventually (isOpen_Iio.mem_nhds hrad0)).and
        (hΦ_cont.eventually (hW_open.mem_nhds hΦ0_mem)))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hcond
  obtain ⟨s₁, hs₁, s₂₃, hs₂₃, hsub1⟩ := hcond
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hs₂₃
  obtain ⟨s₂, hs₂, s₃, hs₃, hsub2⟩ := hs₂₃
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hs₁
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hs₂
  obtain ⟨r₃, hr₃_pos, hr₃_sub⟩ := Metric.mem_nhds_iff.mp hs₃
  let δ₀ : ℝ := min (δ_max / 2) (min (r₂ / 2) (r₃ / 2))
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hδ_max) (lt_min (half_pos hr₂_pos) (half_pos hr₃_pos))
  have hδ₀_lt_max : δ₀ < δ_max := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_max)
  have hδ₀_lt_r₂ : δ₀ < r₂ :=
    lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hr₂_pos)
  have hδ₀_lt_r₃ : δ₀ < r₃ :=
    lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (half_lt_self hr₃_pos)
  have hψ0_lt : |ψ 0 - c| < δ₀ / 4 := by rw [hψ0, sub_self, abs_zero]; linarith
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_prop⟩ := Metric.eventually_nhds_iff.mp
    (((hψ_cont.sub continuousAt_const).abs).eventually (isOpen_Iio.mem_nhds hψ0_lt))
  let ρ : ℝ := min ρ₁ (min (r₁ / 2) (ρ₀ / 2))
  have hρ_pos : 0 < ρ := lt_min hρ₁_pos (lt_min (half_pos hr₁_pos) (half_pos hρ₀))
  have hρ_lt_r₁ : ρ < r₁ :=
    lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hr₁_pos)
  refine ⟨ρ, δ₀, hρ_pos, hδ₀_pos, hδ₀_lt_max,
    fun x hx ↦ hρ₁_prop (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _)),
    fun p hp1 hp21 hp22 ↦ hsub1 ⟨hr₁_sub (lt_trans (Metric.mem_ball.mp hp1) hρ_lt_r₁),
      hsub2 ⟨hr₂_sub ?_, hr₃_sub ?_⟩⟩⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hp21.1], by linarith [hp21.2]⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hp22.1], by linarith [hp22.2]⟩

private lemma exists_straightenedBoxData (F : Concordance K₀ K₁) (D : LocalGraphData F p₀)
    (hW₀_open : IsOpen W₀) (hW₀_mem : F p₀ ∈ W₀) (hδ_max : 0 < δ_max) :
    Nonempty (StraightenedBoxData F p₀ W₀ δ_max) := by
  have hy₀_norm : ‖D.B 0‖ = 1 := by rw [D.hB0]; exact mem_sphere_zero_iff_norm.mp (F p₀).1.2
  have hU_src_open : IsOpen ((centeredChart p₀).symm '' D.O_u) := by
    rw [(centeredChart p₀).symm_image_eq_source_inter_preimage D.hO_u_sub_tgt]
    exact (centeredChart p₀).continuousOn.isOpen_inter_preimage
      (centeredChart p₀).open_source D.hO_u_open
  obtain ⟨W_emb, hW_emb_open, hW_emb_pre⟩ :=
    F.toSmoothEmbedding.isEmbedding.isInducing.isOpen_iff.mp hU_src_open
  rw [F.coe_toSmoothEmbedding] at hW_emb_pre
  let W₁ : Set (S3 × ℝ) :=
    W₀ ∩ W_emb ∩ (fun q : S3 × ℝ ↦ ⟪(q.1 : R4), D.B 0⟫_ℝ) ⁻¹' Ioi 0 ∩
      (fun q : S3 × ℝ ↦ D.π_x (q.1 : R4)) ⁻¹' Metric.ball 0 D.ρ₀
  have hcoe_cont : Continuous (fun q : S3 × ℝ ↦ (q.1 : R4)) :=
    continuous_subtype_val.comp continuous_fst
  have hW₁_open : IsOpen W₁ :=
    ((hW₀_open.inter hW_emb_open).inter
      (isOpen_Ioi.preimage (hcoe_cont.inner continuous_const))).inter
      (Metric.isOpen_ball.preimage (D.π_x.continuous.comp hcoe_cont))
  have hFp₀_W₁ : F p₀ ∈ W₁ := by
    refine ⟨⟨⟨hW₀_mem, ?_⟩, ?_⟩, ?_⟩
    · change p₀ ∈ F ⁻¹' W_emb; rw [hW_emb_pre]; exact ⟨0, D.h0_O_u, centeredChart_symm_zero p₀⟩
    · change 0 < ⟪((F p₀).1 : R4), D.B 0⟫_ℝ
      rw [← D.hB0, real_inner_self_eq_norm_sq, hy₀_norm]; norm_num
    · change D.π_x ((F p₀).1 : R4) ∈ Metric.ball 0 D.ρ₀
      rw [← D.hB0, D.pi_x_B0]; exact Metric.mem_ball_self D.hρ₀_pos
  have hemb_amb : IsEmbedding (Prod.map ((↑) : S3 → R4) (_root_.id : ℝ → ℝ)) :=
    IsEmbedding.subtypeVal.prodMap IsEmbedding.id
  obtain ⟨W₁_amb, hW₁_amb_open, hW₁_amb_pre⟩ := hemb_amb.isInducing.isOpen_iff.mp hW₁_open
  have hcont := D.continuousOn_phi_psi
  have h0_mem : (D.B 0, F.height p₀) ∈ W₁_amb := by
    rw [D.hB0, F.height_def]
    have hmem : F p₀ ∈ Prod.map Subtype.val _root_.id ⁻¹' W₁_amb := by
      rw [hW₁_amb_pre]; exact hFp₀_W₁
    exact hmem
  obtain ⟨ρ, δ₀, hρ_pos, hδ₀_pos, hδ₀_lt_max, hψ_bound, hbox⟩ :=
    exists_box_radii D.hρ₀_pos hδ_max D.phi_zero D.psi_zero
      (hcont.1.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self D.hρ₀_pos)))
      (hcont.2.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self D.hρ₀_pos)))
      hW₁_amb_open h0_mem
  refine ⟨{
    D := D, ρ := ρ, δ₀ := δ₀, hρ_pos := hρ_pos, hδ₀_pos := hδ₀_pos, hδ₀_lt_max := hδ₀_lt_max
    W_emb := W_emb, W₁ := W₁, hW_emb_pre := hW_emb_pre, hW₁_open := hW₁_open
    hW₁_sub_W₀ := fun _ hq ↦ hq.1.1.1, hW₁_sub_emb := fun _ hq ↦ hq.1.1.2
    hW₁_pos := fun _ hq ↦ hq.1.2, hW₁_ball := fun _ hq ↦ hq.2, hFp₀_W₁ := hFp₀_W₁
    hψ_bound := hψ_bound
    hBox_props := fun p hp1 hp21 hp22 ↦ by
      obtain ⟨h1, h2, h3⟩ := hbox p hp1 hp21 hp22
      exact ⟨h1, h2, fun _ ↦ by rw [← hW₁_amb_pre]; exact h3⟩ }⟩

/-! ### 5. Verification Lemmas for Straightened Chart -/

private lemma phiVec_mem_sphere (S : StraightenedBoxData F p₀ W₀ δ_max) {p : R2 × (ℝ × ℝ)}
    (hp : p ∈ S.box) : S.D.phiVec p ∈ S3 := by
  rw [mem_sphere_zero_iff_norm]
  have hrad : 0 ≤ 1 - ‖p.1‖ ^ 2 - (p.2.1 + S.D.phi p.1) ^ 2 := by
    linarith [(S.hBox_props p hp.1 hp.2.1 hp.2.2).2.1]
  have hin := orthonormalBasis_fin4_inner_linComb S.D.B
    (Real.sqrt (1 - ‖p.1‖ ^ 2 - (p.2.1 + S.D.phi p.1) ^ 2)) (p.1 0) (p.1 1) (p.2.1 + S.D.phi p.1)
  have hnsq : ‖S.D.phiVec p‖ ^ 2 = 1 := by
    rw [orthonormalBasis_fin4_norm_sq S.D.B (S.D.phiVec p)]
    dsimp only [LocalGraphData.phiVec]
    rw [hin.1, hin.2.1, hin.2.2.1, hin.2.2.2, Real.sq_sqrt hrad, euclideanSpace_fin2_norm_sq p.1]
    ring
  nlinarith [norm_nonneg (S.D.phiVec p)]

private lemma psiMap_phiVec (S : StraightenedBoxData F p₀ W₀ δ_max) {p : R2 × (ℝ × ℝ)}
    (hp : p ∈ S.box) :
    S.D.psiMap (⟨S.D.phiVec p, phiVec_mem_sphere S hp⟩, S.D.psi p.1 + p.2.2) = p := by
  have hin := orthonormalBasis_fin4_inner_linComb S.D.B
    (Real.sqrt (1 - ‖p.1‖ ^ 2 - (p.2.1 + S.D.phi p.1) ^ 2)) (p.1 0) (p.1 1) (p.2.1 + S.D.phi p.1)
  have hπ : S.D.π_x (S.D.phiVec p) = p.1 := by
    ext i; fin_cases i
    · change S.D.π_x (S.D.phiVec p) 0 = p.1 0; rw [S.D.hπx0]; exact hin.2.1
    · change S.D.π_x (S.D.phiVec p) 1 = p.1 1; rw [S.D.hπx1]; exact hin.2.2.1
  refine Prod.ext hπ (Prod.ext ?_ ?_)
  · change ⟪S.D.phiVec p, S.D.B 3⟫_ℝ - S.D.phi (S.D.π_x (S.D.phiVec p)) = p.2.1
    rw [hπ]; dsimp only [LocalGraphData.phiVec]; rw [hin.2.2.2]; ring
  · change S.D.psi p.1 + p.2.2 - S.D.psi (S.D.π_x (S.D.phiVec p)) = p.2.2
    rw [hπ]; ring

private lemma phiVec_psiMap (S : StraightenedBoxData F p₀ W₀ δ_max) {q : S3 × ℝ} (hq : q ∈ S.W₁) :
    S.D.phiVec (S.D.psiMap q) = (q.1 : R4) ∧
      S.D.psi (S.D.psiMap q).1 + (S.D.psiMap q).2.2 = q.2 := by
  have hnsq := orthonormalBasis_fin4_norm_sq S.D.B (q.1 : R4)
  rw [mem_sphere_zero_iff_norm.mp q.1.2, one_pow] at hnsq
  have hπ_norm : ‖S.D.π_x (q.1 : R4)‖ ^ 2 =
      ⟪(q.1 : R4), S.D.B 1⟫_ℝ ^ 2 + ⟪(q.1 : R4), S.D.B 2⟫_ℝ ^ 2 := by
    rw [euclideanSpace_fin2_norm_sq, S.D.hπx0, S.D.hπx1]
  have hsub : (S.D.psiMap q).2.1 + S.D.phi (S.D.psiMap q).1 = ⟪(q.1 : R4), S.D.B 3⟫_ℝ := by
    simp [LocalGraphData.psiMap]
  have hrad_eq : 1 - ‖(S.D.psiMap q).1‖ ^ 2 - ((S.D.psiMap q).2.1 + S.D.phi (S.D.psiMap q).1) ^ 2 =
      ⟪(q.1 : R4), S.D.B 0⟫_ℝ ^ 2 := by
    rw [hsub]
    change 1 - ‖S.D.π_x (q.1 : R4)‖ ^ 2 - ⟪(q.1 : R4), S.D.B 3⟫_ℝ ^ 2 =
      ⟪(q.1 : R4), S.D.B 0⟫_ℝ ^ 2
    linarith [hnsq, hπ_norm]
  refine ⟨?_, by simp [LocalGraphData.psiMap]⟩
  dsimp only [LocalGraphData.phiVec]
  rw [hrad_eq, hsub]
  dsimp only [LocalGraphData.psiMap]
  rw [S.D.hπx0 _, S.D.hπx1 _, Real.sqrt_sq (S.hW₁_pos q hq).le]
  exact (orthonormalBasis_fin4_expand S.D.B (q.1 : R4)).symm

private lemma mem_range_iff_psiMap_snd_eq_zero (S : StraightenedBoxData F p₀ W₀ δ_max)
    {q : S3 × ℝ} (hq : q ∈ S.W₁ ∩ S.D.psiMap ⁻¹' S.box) :
    q ∈ Set.range F ↔ (S.D.psiMap q).2 = (0, 0) := by
  let D := S.D; let γ := centeredChart p₀
  constructor
  · rintro ⟨p, rfl⟩
    have hp_emb : p ∈ F ⁻¹' S.W_emb := S.hW₁_sub_emb hq.1
    rw [S.hW_emb_pre] at hp_emb; rcases hp_emb with ⟨u, hu_O, rfl⟩
    have hqu : D.eα.symm (D.π_x ((F (γ.symm u)).1 : R4)) = u := by
      simpa [D.heα_coe u] using D.eα.left_inv (D.hO_u_sub_src hu_O)
    refine Prod.ext ?_ ?_
    · change ⟪((F (γ.symm u)).1 : R4), D.B 3⟫_ℝ - D.phi (D.π_x ((F (γ.symm u)).1 : R4)) = 0
      dsimp only [LocalGraphData.phi]; rw [hqu, sub_self]
    · change (F (γ.symm u)).2 - D.psi (D.π_x ((F (γ.symm u)).1 : R4)) = 0
      dsimp only [LocalGraphData.psi]; rw [hqu, F.height_def, sub_self]
  · intro hΨ2
    let x := (S.D.psiMap q).1
    have hx_ρ₀ : x ∈ Metric.ball 0 D.ρ₀ := (S.hBox_props (S.D.psiMap q) hq.2.1 hq.2.2.1 hq.2.2.2).1
    have hu_O : D.eα.symm x ∈ D.O_u := D.hρ₀_O_u x hx_ρ₀
    set y_u : R4 := ((F (γ.symm (D.eα.symm x))).1 : R4)
    have hαu : D.π_x y_u = x := by
      have h := D.eα.right_inv (D.hρ₀_tgt hx_ρ₀); rwa [D.heα_coe] at h
    have hq2_eq : (F (γ.symm (D.eα.symm x))).2 = q.2 := by
      rw [sub_eq_zero.mp (congrArg Prod.snd hΨ2)]; exact (F.height_def _).symm
    have hq1_eq : y_u = (q.1 : R4) := by
      have hb1 : ⟪y_u, D.B 1⟫_ℝ = ⟪(q.1 : R4), D.B 1⟫_ℝ :=
        (D.hπx0 y_u).symm.trans ((congrArg (fun v : R2 ↦ v 0) hαu).trans (S.D.hπx0 (q.1 : R4)))
      have hb2 : ⟪y_u, D.B 2⟫_ℝ = ⟪(q.1 : R4), D.B 2⟫_ℝ :=
        (D.hπx1 y_u).symm.trans ((congrArg (fun v : R2 ↦ v 1) hαu).trans (S.D.hπx1 (q.1 : R4)))
      have hb3 : ⟪y_u, D.B 3⟫_ℝ = ⟪(q.1 : R4), D.B 3⟫_ℝ :=
        (sub_eq_zero.mp (congrArg Prod.fst hΨ2)).symm
      have hn1 := orthonormalBasis_fin4_norm_sq D.B y_u
      have hn2 := orthonormalBasis_fin4_norm_sq D.B (q.1 : R4)
      rw [mem_sphere_zero_iff_norm.mp (F (γ.symm (D.eα.symm x))).1.2, one_pow] at hn1
      rw [mem_sphere_zero_iff_norm.mp q.1.2, one_pow] at hn2
      have hsq_eq : ⟪y_u, D.B 0⟫_ℝ ^ 2 = ⟪(q.1 : R4), D.B 0⟫_ℝ ^ 2 := by
        rw [hb1, hb2, hb3] at hn1; linarith
      have hb0 : ⟪y_u, D.B 0⟫_ℝ = ⟪(q.1 : R4), D.B 0⟫_ℝ := by
        nlinarith [D.hO_u_pos _ hu_O, S.hW₁_pos q hq.1, hsq_eq]
      rw [orthonormalBasis_fin4_expand D.B y_u, orthonormalBasis_fin4_expand D.B (q.1 : R4),
        hb0, hb1, hb2, hb3]
    exact ⟨γ.symm (D.eα.symm x), Prod.ext (Subtype.ext hq1_eq) hq2_eq⟩

private lemma exists_xstar_of_not_isLocalMax (S : StraightenedBoxData F p₀ W₀ δ_max)
    (hnotmax : ¬ IsLocalMax F.height p₀) :
    ∃ xstar ∈ Metric.ball (0 : R2) S.ρ, F.height p₀ < S.D.psi xstar := by
  by_contra hno; push Not at hno
  let D := S.D; let γ := centeredChart p₀
  let α_u : R2 → R2 := fun u ↦ D.π_x ((F (γ.symm u)).1 : R4)
  let O_loc : Set R2 := D.O_u ∩ α_u ⁻¹' Metric.ball 0 S.ρ
  have hO_loc_open : IsOpen O_loc :=
    ((D.π_x.continuous.comp (continuous_subtype_val.comp (continuous_fst.comp
      F.toSmoothEmbedding.isEmbedding.continuous))).comp_continuousOn
      (γ.symm.continuousOn.mono D.hO_u_sub_tgt)).isOpen_inter_preimage
      D.hO_u_open Metric.isOpen_ball
  have h0_O_loc : (0 : R2) ∈ O_loc := by
    refine ⟨D.h0_O_u, ?_⟩; rw [Set.mem_preimage]
    have hsym0 : γ.symm 0 = p₀ := centeredChart_symm_zero p₀
    have hα0 : α_u 0 = 0 := by dsimp only [α_u]; rw [hsym0, ← D.hB0, D.pi_x_B0]
    rw [hα0]; exact Metric.mem_ball_self S.hρ_pos
  have hU_loc_open : IsOpen (γ.symm '' O_loc) := by
    have hsub : O_loc ⊆ γ.target := fun _ hu ↦ D.hO_u_sub_tgt hu.1
    rw [γ.symm_image_eq_source_inter_preimage hsub]
    exact γ.continuousOn.isOpen_inter_preimage γ.open_source hO_loc_open
  have hmax : IsLocalMax F.height p₀ := by
    rw [IsLocalMax, IsMaxFilter]
    filter_upwards [hU_loc_open.mem_nhds ⟨0, h0_O_loc, centeredChart_symm_zero p₀⟩] with p hp
    rcases hp with ⟨u, ⟨hu_O, hu_α⟩, rfl⟩
    have hqu : D.eα.symm (α_u u) = u := by
      simpa [D.heα_coe u] using D.eα.left_inv (D.hO_u_sub_src hu_O)
    have hle : D.psi (α_u u) ≤ F.height p₀ := hno (α_u u) hu_α
    dsimp only [LocalGraphData.psi] at hle; rwa [hqu] at hle
  exact hnotmax hmax

end BoxHelpers

/-! ### 6. Main Theorem: Local Punctured Graph Chart -/

/-- Around any non-maximal critical point `p₀` of the height function `F.height` of a smooth
concordance `F : Concordance K₀ K₁` in `S³ × ℝ`, there exists a local punctured graph normal-form
chart on an open neighborhood `V ⊆ W₀` of `F p₀`. -/
theorem exists_criticalGraphChart
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (F : Concordance K₀ K₁) {p₀ : Circle × ℝ}
    (hcrit : p₀ ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height)
    (hnotmax : ¬ IsLocalMax F.height p₀)
    {W₀ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ)}
    (hW₀_open : IsOpen W₀) (hW₀_mem : F p₀ ∈ W₀)
    {δ_max : ℝ} (hδ_max : 0 < δ_max) :
    ∃ (ρ δ₀ : ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (V : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ))
      (e : ↥(V ∩ (Set.range F)ᶜ) ≃ₜ
        ↥({p : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) |
          p.1 ∈ Metric.ball 0 ρ ∧
            p.2.1 ∈ Set.Ioo (-δ₀) δ₀ ∧ p.2.2 ∈ Set.Ioo (-δ₀) δ₀ ∧ p.2 ≠ (0, 0)})),
      0 < ρ ∧ 0 < δ₀ ∧ δ₀ < δ_max ∧
        IsOpen V ∧ F p₀ ∈ V ∧ V ⊆ W₀ ∧
        (∀ q ∈ V, F.height p₀ - 2 * δ₀ < q.2 ∧ q.2 < F.height p₀ + 2 * δ₀) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ,
          |ψ x - F.height p₀| < δ₀ / 4) ∧
        (∃ xstar ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ, F.height p₀ < ψ xstar) ∧
        (∀ p : ↥(V ∩ (Set.range F)ᶜ), p.1.2 = ψ (e p).1.1 + (e p).1.2.2) := by
  obtain ⟨D₀⟩ := exists_localGraphData F hcrit
  obtain ⟨S⟩ := exists_straightenedBoxData F D₀ hW₀_open hW₀_mem hδ_max
  let B_punc : Set (R2 × (ℝ × ℝ)) :=
    {p | p.1 ∈ Metric.ball 0 S.ρ ∧ p.2.1 ∈ Ioo (-S.δ₀) S.δ₀ ∧
      p.2.2 ∈ Ioo (-S.δ₀) S.δ₀ ∧ p.2 ≠ (0, 0)}
  have hB_box_open : IsOpen S.box :=
    (Metric.isOpen_ball.preimage continuous_fst).inter
      ((isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)).inter
        (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)))
  have hcoe_cont : Continuous (fun q : S3 × ℝ ↦ (q.1 : R4)) :=
    continuous_subtype_val.comp continuous_fst
  have hcont := S.D.continuousOn_phi_psi
  have hΨ_contOn : ContinuousOn S.D.psiMap S.W₁ := by
    have h1 : ContinuousOn (fun q : S3 × ℝ ↦ S.D.π_x (q.1 : R4)) S.W₁ :=
      (S.D.π_x.continuous.comp hcoe_cont).continuousOn
    exact h1.prodMk
      (((hcoe_cont.inner continuous_const).continuousOn.sub (hcont.1.comp h1 S.hW₁_ball)).prodMk
        (continuous_snd.continuousOn.sub (hcont.2.comp h1 S.hW₁_ball)))
  have hΨ_Fp₀ : S.D.psiMap (F p₀) = (0, (0, 0)) := by
    have h03 : ⟪S.D.B 0, S.D.B 3⟫_ℝ = 0 := by
      have horth := orthonormal_iff_ite.mp S.D.B.orthonormal; simp [horth 0 3]
    dsimp only [LocalGraphData.psiMap]
    rw [← S.D.hB0, S.D.pi_x_B0, h03, S.D.phi_zero, S.D.psi_zero, ← F.height_def p₀]; simp
  let V : Set (S3 × ℝ) := S.W₁ ∩ S.D.psiMap ⁻¹' S.box
  have hV_open : IsOpen V := hΨ_contOn.isOpen_inter_preimage S.hW₁_open hB_box_open
  have hFp₀_V : F p₀ ∈ V := ⟨S.hFp₀_W₁, by
    change S.D.psiMap (F p₀) ∈ S.box; rw [hΨ_Fp₀]
    exact ⟨Metric.mem_ball_self S.hρ_pos, ⟨by linarith [S.hδ₀_pos], S.hδ₀_pos⟩,
      ⟨by linarith [S.hδ₀_pos], S.hδ₀_pos⟩⟩⟩
  have hΦ_contOn_B : ContinuousOn (fun p ↦ (S.D.phiVec p, S.D.psi p.1 + p.2.2)) S.box := by
    have hmaps : MapsTo Prod.fst S.box (Metric.ball 0 S.D.ρ₀) :=
      fun p hp ↦ (S.hBox_props p hp.1 hp.2.1 hp.2.2).1
    have hφ_B := hcont.1.comp continuous_fst.continuousOn hmaps
    have hψ_B := hcont.2.comp continuous_fst.continuousOn hmaps
    have hrad_B : ContinuousOn (fun p : R2 × (ℝ × ℝ) ↦
        Real.sqrt (1 - ‖p.1‖ ^ 2 - (p.2.1 + S.D.phi p.1) ^ 2)) S.box :=
      Real.continuous_sqrt.comp_continuousOn
        ((continuousOn_const.sub ((continuous_norm.comp continuous_fst).pow 2).continuousOn).sub
          (((continuous_fst.comp continuous_snd).continuousOn.add hφ_B).pow 2))
    exact (((((hrad_B.smul continuousOn_const).add
      (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_fst).smul
        continuous_const).continuousOn).add
      (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_fst).smul
        continuous_const).continuousOn).add
      (((continuous_fst.comp continuous_snd).continuousOn.add hφ_B).smul continuousOn_const))
      : ContinuousOn S.D.phiVec S.box).prodMk
      (hψ_B.add (continuous_snd.comp continuous_snd).continuousOn)
  let e : ↥(V ∩ (Set.range F)ᶜ) ≃ₜ ↥B_punc :=
    { toFun := fun p ↦ ⟨S.D.psiMap p.1,
        ⟨p.2.1.2.1, p.2.1.2.2.1, p.2.1.2.2.2,
          fun h0 ↦ p.2.2 ((mem_range_iff_psiMap_snd_eq_zero S p.2.1).mpr h0)⟩⟩
      invFun := fun p ↦
        have hp_box : p.1 ∈ S.box := ⟨p.2.1, p.2.2.1, p.2.2.2.1⟩
        let q : S3 × ℝ := (⟨S.D.phiVec p.1, phiVec_mem_sphere S hp_box⟩, S.D.psi p.1.1 + p.1.2.2)
        have hqV : q ∈ V := ⟨(S.hBox_props p.1 hp_box.1 hp_box.2.1 hp_box.2.2).2.2
          (phiVec_mem_sphere S hp_box), by
            change S.D.psiMap q ∈ S.box; rwa [psiMap_phiVec S hp_box]⟩
        ⟨q, ⟨hqV, fun hmem ↦ p.2.2.2.2 (by
          have h0 := (mem_range_iff_psiMap_snd_eq_zero S hqV).mp hmem
          rwa [psiMap_phiVec S hp_box] at h0)⟩⟩
      left_inv := fun p ↦ Subtype.ext (by
        have h := phiVec_psiMap S p.2.1.1; exact Prod.ext (Subtype.ext h.1) h.2)
      right_inv := fun p ↦ Subtype.ext (psiMap_phiVec S ⟨p.2.1, p.2.2.1, p.2.2.2.1⟩)
      continuous_toFun :=
        Continuous.subtype_mk
          (hΨ_contOn.comp_continuous continuous_subtype_val (fun p ↦ p.2.1.1)) _
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        have hcomp : Continuous (fun p : ↥B_punc ↦ (S.D.phiVec p.1, S.D.psi p.1.1 + p.1.2.2)) :=
          hΦ_contOn_B.comp_continuous continuous_subtype_val (fun p ↦ ⟨p.2.1, p.2.2.1, p.2.2.2.1⟩)
        exact Continuous.prodMk
          (Continuous.subtype_mk (continuous_fst.comp hcomp) _) (continuous_snd.comp hcomp) }
  refine ⟨S.ρ, S.δ₀, S.D.psi, V, e, S.hρ_pos, S.hδ₀_pos, S.hδ₀_lt_max, hV_open, hFp₀_V,
    fun _ hq ↦ S.hW₁_sub_W₀ hq.1, ?_, S.hψ_bound, exists_xstar_of_not_isLocalMax S hnotmax, ?_⟩
  · intro q hq
    have hx := S.hψ_bound (S.D.psiMap q).1 hq.2.1
    have hw := hq.2.2.2
    have hq2 : q.2 = S.D.psi (S.D.psiMap q).1 + (S.D.psiMap q).2.2 := by
      simp [LocalGraphData.psiMap]
    rw [abs_lt] at hx
    constructor <;> linarith [hw.1, hw.2, hx.1, hx.2, hq2]
  · intro p
    change p.1.2 = S.D.psi (S.D.psiMap p.1).1 + (S.D.psiMap p.1).2.2
    simp [LocalGraphData.psiMap]

end KnotTheory.Slice
