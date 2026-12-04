module

public import PaperLib.Dynamics.Surface.LambdaStaircaseSurface
public import PaperLib.Dynamics.Surface.AffineVeechSymmetry
import all PaperLib.Dynamics.Surface.AffineVeechSymmetry

import Mathlib.Topology.Connected.Basic

/-!
# Affine Homeomorphism Criterion for Hooper's `λ`-Staircase

This module proves subgroup closure of `oneFormPosAffineDerivSet` on any
`AnalyticTranslationSurface`, establishes a single-chart and affine-line-extension criterion for
`IsAffineOneFormHomeomorph`, and provides half-step and quotient-lifting criteria for constructing
orientation-preserving affine homeomorphisms of `lambdaStaircaseSurface lam hlam`.

## Main results

* `PaperLib.Dynamics.isAffineOneFormHomeomorph_of_single_chart`,
  `PaperLib.Dynamics.one_mem_oneFormPosAffineDerivSet`,
  `PaperLib.Dynamics.mul_mem_oneFormPosAffineDerivSet`,
  `PaperLib.Dynamics.inv_mem_oneFormPosAffineDerivSet`: single-chart criterion and subgroup
  structure of `oneFormPosAffineDerivSet`.
* `PaperLib.Dynamics.transportRegularHomeo`,
  `PaperLib.Dynamics.isAffine_transportRegularHomeo`,
  `PaperLib.Dynamics.isAffine_of_halfStep`: affine-chart verification criteria on
  `lambdaStaircaseSurface lam hlam`.

## References

* W. P. Hooper, P. Hubert, and B. Weiss, *Dynamics on the infinite staircase*,
  *Discrete Contin. Dyn. Syst.* **33** (2013), no. 9, 4341–4355,
  DOI `10.3934/dcds.2013.33.4341`.
* W. P. Hooper, *The invariant measures of some infinite interval exchange maps*,
  *Geom. Topol.* **19** (2015), 1895–2038, DOI `10.2140/gt.2015.19.1895`.
-/

public section
noncomputable section

open Complex Filter Function Set Topology TauCeti.RiemannSurface
open scoped ContDiff Manifold

namespace PaperLib.Dynamics
open _root_.Dynamics

private abbrev Spt := ℤ × Set.Icc (0 : ℝ) 2 × Set.Icc (0 : ℝ) 1

private lemma spt_ext {p q : Spt} (h1 : p.1 = q.1) (hx : p.2.1.1 = q.2.1.1)
    (hy : p.2.2.1 = q.2.2.1) : p = q :=
  Prod.ext h1 (Prod.ext (Subtype.ext hx) (Subtype.ext hy))

lemma mk_rel_reg {p q : StaircaseRegPt} (h : generalizedStaircaseRel p.1 q.1) :
    staircaseRegMk p = staircaseRegMk q :=
  staircaseRegMk_eq_iff.mpr (Or.inr (Or.inl h))

lemma regPt_cont_fst : Continuous (fun p : StaircaseRegPt ↦ p.1.1) :=
  continuous_fst.comp continuous_subtype_val

lemma regPt_cont_x : Continuous (fun p : StaircaseRegPt ↦ p.1.2.1.1) :=
  continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))

lemma regPt_cont_y : Continuous (fun p : StaircaseRegPt ↦ p.1.2.2.1) :=
  continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))

/-! ### 1. Affine Homeomorphism Algebra and Single-Chart Criterion -/

private lemma vecToComplex_complexToVec (z : ℂ) : vecToComplex (complexToVec z) = z := by
  apply Complex.ext <;> simp

private lemma complexToVec_vecToComplex (v : Fin 2 → ℝ) : complexToVec (vecToComplex v) = v := by
  ext i; fin_cases i <;> simp

private lemma complexToVec_add (z w : ℂ) :
    complexToVec (z + w) = complexToVec z + complexToVec w := by
  ext i; fin_cases i <;> simp

private lemma vecToComplex_add (u v : Fin 2 → ℝ) :
    vecToComplex (u + v) = vecToComplex u + vecToComplex v := by
  apply Complex.ext <;> simp

private lemma affineMap_add_const (A : GL (Fin 2) ℝ) (v : Fin 2 → ℝ) (z c : ℂ) :
    vecToComplex (A.val.mulVec (complexToVec (z + c)) + v) =
      vecToComplex (A.val.mulVec (complexToVec z) + (v + A.val.mulVec (complexToVec c))) := by
  rw [complexToVec_add, Matrix.mulVec_add]
  congr 1; abel

private lemma affineMap_comp (A₁ A₂ : GL (Fin 2) ℝ) (v₁ v₂ : Fin 2 → ℝ) (z : ℂ) :
    vecToComplex (A₂.val.mulVec (complexToVec (vecToComplex
      (A₁.val.mulVec (complexToVec z) + v₁))) + v₂) =
      vecToComplex ((A₂ * A₁).val.mulVec (complexToVec z) + (A₂.val.mulVec v₁ + v₂)) := by
  rw [complexToVec_vecToComplex, Matrix.mulVec_add, Units.val_mul, Matrix.mulVec_mulVec]
  congr 1; abel

private lemma affineMap_inv_left (A : GL (Fin 2) ℝ) (v : Fin 2 → ℝ) (z : ℂ) :
    vecToComplex (A⁻¹.val.mulVec (complexToVec (vecToComplex
      (A.val.mulVec (complexToVec z) + v))) + (-(A⁻¹.val.mulVec v))) = z := by
  rw [affineMap_comp, inv_mul_cancel, Units.val_one, Matrix.one_mulVec, add_neg_cancel,
    add_zero, vecToComplex_complexToVec]

/-- Single-chart criterion for `IsAffineOneFormHomeomorph`: if `f` preserves `oneFormZeroSet ωf`
and has linear derivative `A` in one pair of flat charts around every `(x, f x)` (`x` regular),
then `f` has linear derivative `A` in every pair of flat charts. -/
theorem isAffineOneFormHomeomorph_of_single_chart {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {ωf : OneForm X} {f : X ≃ₜ X} {A : GL (Fin 2) ℝ}
    (hzero : ∀ x : X, f x ∈ oneFormZeroSet ωf ↔ x ∈ oneFormZeroSet ωf)
    (hsingle : ∀ ⦃x : X⦄, x ∉ oneFormZeroSet ωf →
      ∃ (ψ₁ ψ₂ : OpenPartialHomeomorph X ℂ),
        isFlatChart ωf ψ₁ ∧ isFlatChart ωf ψ₂ ∧ x ∈ ψ₁.source ∧ f x ∈ ψ₂.source ∧
        ∃ v : Fin 2 → ℝ, (ψ₂ ∘ f ∘ ψ₁.symm) =ᶠ[𝓝 (ψ₁ x)]
          fun z ↦ vecToComplex (A.val.mulVec (complexToVec z) + v)) :
    IsAffineOneFormHomeomorph ωf f A := by
  refine ⟨hzero, fun x hx φ₁ φ₂ hφ₁ hφ₂ hx₁ hx₂ ↦ ?_⟩
  obtain ⟨ψ₁, ψ₂, hψ₁, hψ₂, hxψ₁, hfxψ₂, v, hv⟩ := hsingle hx
  have ht₁ := mem_translationGroupoid_iff.mp
    (flatChart_symm_trans_mem_translationGroupoid hφ₁ hψ₁)
    (φ₁ x) ⟨φ₁.map_source hx₁, by change φ₁.symm (φ₁ x) ∈ ψ₁.source; rwa [φ₁.left_inv hx₁]⟩
  obtain ⟨c₁, hc₁⟩ := ht₁
  have ht₂ := mem_translationGroupoid_iff.mp
    (flatChart_symm_trans_mem_translationGroupoid hψ₂ hφ₂)
    (ψ₂ (f x)) ⟨ψ₂.map_source hfxψ₂, by
      change ψ₂.symm (ψ₂ (f x)) ∈ φ₂.source; rwa [ψ₂.left_inv hfxψ₂]⟩
  obtain ⟨c₂, hc₂⟩ := ht₂
  have hcont₁ : ContinuousAt (fun z ↦ ψ₁ (φ₁.symm z)) (φ₁ x) :=
    (ψ₁.continuousOn.continuousAt (ψ₁.open_source.mem_nhds
      (by rwa [φ₁.left_inv hx₁]))).comp
      (φ₁.continuousOn_invFun.continuousAt (φ₁.open_target.mem_nhds (φ₁.map_source hx₁)))
  have hcont₂ : ContinuousAt (fun z ↦ ψ₂ (f (φ₁.symm z))) (φ₁ x) :=
    (ψ₂.continuousOn.continuousAt (ψ₂.open_source.mem_nhds
      (by rwa [φ₁.left_inv hx₁]))).comp
      (f.continuous.continuousAt.comp
        (φ₁.continuousOn_invFun.continuousAt (φ₁.open_target.mem_nhds (φ₁.map_source hx₁))))
  have htend₁ : Tendsto (fun z ↦ ψ₁ (φ₁.symm z)) (𝓝 (φ₁ x)) (𝓝 (ψ₁ x)) := by
    have := hcont₁.tendsto; rwa [φ₁.left_inv hx₁] at this
  have htend₂ : Tendsto (fun z ↦ ψ₂ (f (φ₁.symm z))) (𝓝 (φ₁ x)) (𝓝 (ψ₂ (f x))) := by
    have := hcont₂.tendsto; rwa [φ₁.left_inv hx₁] at this
  have hsrc₁ : ∀ᶠ z in 𝓝 (φ₁ x), φ₁.symm z ∈ ψ₁.source :=
    (φ₁.continuousOn_invFun.continuousAt
      (φ₁.open_target.mem_nhds (φ₁.map_source hx₁))).preimage_mem_nhds
      (show ψ₁.source ∈ 𝓝 (φ₁.symm (φ₁ x)) by
        rw [φ₁.left_inv hx₁]; exact ψ₁.open_source.mem_nhds hxψ₁)
  have hsrc₂ : ∀ᶠ z in 𝓝 (φ₁ x), f (φ₁.symm z) ∈ ψ₂.source :=
    (f.continuous.continuousAt.comp (φ₁.continuousOn_invFun.continuousAt
      (φ₁.open_target.mem_nhds (φ₁.map_source hx₁)))).preimage_mem_nhds
      (show ψ₂.source ∈ 𝓝 (f (φ₁.symm (φ₁ x))) by
        rw [φ₁.left_inv hx₁]; exact ψ₂.open_source.mem_nhds hfxψ₂)
  have hv_comp := hv.comp_tendsto htend₁
  have hc₂_comp := hc₂.comp_tendsto htend₂
  refine ⟨v + A.val.mulVec (complexToVec c₁) + complexToVec c₂, ?_⟩
  filter_upwards [hc₁, hsrc₁, hsrc₂, hv_comp, hc₂_comp] with z hz₁ hzs₁ hzs₂ hzv hz₂
  change φ₂ (f (φ₁.symm z)) = _
  have hz₁' : ψ₁ (φ₁.symm z) = z + c₁ := hz₁
  have hzv' : ψ₂ (f (ψ₁.symm (ψ₁ (φ₁.symm z)))) =
      vecToComplex (A.val.mulVec (complexToVec (ψ₁ (φ₁.symm z))) + v) := hzv
  have hz₂' : φ₂ (ψ₂.symm (ψ₂ (f (φ₁.symm z)))) = ψ₂ (f (φ₁.symm z)) + c₂ := hz₂
  rw [ψ₁.left_inv hzs₁, hz₁'] at hzv'
  rw [ψ₂.left_inv hzs₂, hzv'] at hz₂'
  rw [hz₂', affineMap_add_const]
  conv_lhs => rw [← vecToComplex_complexToVec c₂]
  rw [← vecToComplex_add]
  congr 1; abel

/-- The identity homeomorphism is affine with derivative `1`. -/
theorem isAffineOneFormHomeomorph_refl {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (ωf : OneForm X) : IsAffineOneFormHomeomorph ωf (Homeomorph.refl X) 1 := by
  refine ⟨fun _ ↦ Iff.rfl, fun x _ φ₁ φ₂ hφ₁ hφ₂ hx₁ hx₂ ↦ ?_⟩
  obtain ⟨c, hc⟩ := mem_translationGroupoid_iff.mp
    (flatChart_symm_trans_mem_translationGroupoid hφ₁ hφ₂)
    (φ₁ x) ⟨φ₁.map_source hx₁, by change φ₁.symm (φ₁ x) ∈ φ₂.source; rwa [φ₁.left_inv hx₁]⟩
  refine ⟨complexToVec c, ?_⟩
  filter_upwards [hc] with z hz
  change φ₂ (φ₁.symm z) = _
  rw [Units.val_one, Matrix.one_mulVec, vecToComplex_add, vecToComplex_complexToVec,
    vecToComplex_complexToVec]
  exact hz

/-- Composition of affine homeomorphisms on an `AnalyticTranslationSurface`. -/
theorem isAffineOneFormHomeomorph_trans {S : AnalyticTranslationSurface}
    {f₁ f₂ : S.Carrier ≃ₜ S.Carrier} {A₁ A₂ : GL (Fin 2) ℝ}
    (hf₁ : IsAffineOneFormHomeomorph S.form f₁ A₁)
    (hf₂ : IsAffineOneFormHomeomorph S.form f₂ A₂) :
    IsAffineOneFormHomeomorph S.form (f₁.trans f₂) (A₂ * A₁) := by
  refine isAffineOneFormHomeomorph_of_single_chart
    (fun x ↦ (hf₂.1 (f₁ x)).trans (hf₁.1 x)) fun x hx ↦ ?_
  have hfx₁ : f₁ x ∉ oneFormZeroSet S.form := (hf₁.1 x).not.mpr hx
  have hfx₂ : f₂ (f₁ x) ∉ oneFormZeroSet S.form := (hf₂.1 (f₁ x)).not.mpr hfx₁
  obtain ⟨φ₁, hφ₁, hx₁⟩ := exists_isFlatChart S.holomorphic hx
  obtain ⟨φ₂, hφ₂, hx₂⟩ := exists_isFlatChart S.holomorphic hfx₁
  obtain ⟨φ₃, hφ₃, hx₃⟩ := exists_isFlatChart S.holomorphic hfx₂
  obtain ⟨v₁, hv₁⟩ := hf₁.2 hx φ₁ φ₂ hφ₁ hφ₂ hx₁ hx₂
  obtain ⟨v₂, hv₂⟩ := hf₂.2 hfx₁ φ₂ φ₃ hφ₂ hφ₃ hx₂ hx₃
  refine ⟨φ₁, φ₃, hφ₁, hφ₃, hx₁, hx₃, A₂.val.mulVec v₁ + v₂, ?_⟩
  have hcont : ContinuousAt (fun z ↦ φ₂ (f₁ (φ₁.symm z))) (φ₁ x) :=
    (φ₂.continuousOn.continuousAt (φ₂.open_source.mem_nhds
      (by rwa [φ₁.left_inv hx₁]))).comp
      (f₁.continuous.continuousAt.comp
        (φ₁.continuousOn_invFun.continuousAt (φ₁.open_target.mem_nhds (φ₁.map_source hx₁))))
  have htend : Tendsto (fun z ↦ φ₂ (f₁ (φ₁.symm z))) (𝓝 (φ₁ x)) (𝓝 (φ₂ (f₁ x))) := by
    have := hcont.tendsto; rwa [φ₁.left_inv hx₁] at this
  have hsrc : ∀ᶠ z in 𝓝 (φ₁ x), f₁ (φ₁.symm z) ∈ φ₂.source :=
    (f₁.continuous.continuousAt.comp (φ₁.continuousOn_invFun.continuousAt
      (φ₁.open_target.mem_nhds (φ₁.map_source hx₁)))).preimage_mem_nhds
      (show φ₂.source ∈ 𝓝 (f₁ (φ₁.symm (φ₁ x))) by
        rw [φ₁.left_inv hx₁]; exact φ₂.open_source.mem_nhds hx₂)
  have hv₂_comp := hv₂.comp_tendsto htend
  filter_upwards [hv₁, hsrc, hv₂_comp] with z hz₁ hzs hz₂
  change φ₃ (f₂ (f₁ (φ₁.symm z))) = _
  have hz₂' : φ₃ (f₂ (φ₂.symm (φ₂ (f₁ (φ₁.symm z))))) =
      vecToComplex (A₂.val.mulVec (complexToVec (φ₂ (f₁ (φ₁.symm z)))) + v₂) := hz₂
  rw [φ₂.left_inv hzs] at hz₂'
  have hz₁' : φ₂ (f₁ (φ₁.symm z)) = vecToComplex (A₁.val.mulVec (complexToVec z) + v₁) := hz₁
  rw [hz₂', hz₁', affineMap_comp]

/-- Inverse of an affine homeomorphism. -/
theorem isAffineOneFormHomeomorph_symm {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {ωf : OneForm X} {f : X ≃ₜ X} {A : GL (Fin 2) ℝ}
    (hf : IsAffineOneFormHomeomorph ωf f A) :
    IsAffineOneFormHomeomorph ωf f.symm A⁻¹ := by
  refine ⟨fun y ↦ by simpa using (hf.1 (f.symm y)).symm, fun y hy φ₁ φ₂ hφ₁ hφ₂ hy₁ hy₂ ↦ ?_⟩
  have hx : f.symm y ∉ oneFormZeroSet ωf :=
    (hf.1 (f.symm y)).not.mp (by rwa [f.apply_symm_apply])
  have hfx₁ : f (f.symm y) ∈ φ₁.source := by simpa using hy₁
  obtain ⟨v, hv⟩ := hf.2 hx φ₂ φ₁ hφ₂ hφ₁ hy₂ hfx₁
  have hcont : ContinuousAt (fun z ↦ φ₂ (f.symm (φ₁.symm z))) (φ₁ y) :=
    (φ₂.continuousOn.continuousAt (φ₂.open_source.mem_nhds
      (by rwa [φ₁.left_inv hy₁]))).comp
      (f.symm.continuous.continuousAt.comp
        (φ₁.continuousOn_invFun.continuousAt (φ₁.open_target.mem_nhds (φ₁.map_source hy₁))))
  have htend : Tendsto (fun z ↦ φ₂ (f.symm (φ₁.symm z))) (𝓝 (φ₁ y)) (𝓝 (φ₂ (f.symm y))) := by
    have := hcont.tendsto; rwa [φ₁.left_inv hy₁] at this
  have hsrc₂ : ∀ᶠ z in 𝓝 (φ₁ y), f.symm (φ₁.symm z) ∈ φ₂.source :=
    (f.symm.continuous.continuousAt.comp (φ₁.continuousOn_invFun.continuousAt
      (φ₁.open_target.mem_nhds (φ₁.map_source hy₁)))).preimage_mem_nhds
      (show φ₂.source ∈ 𝓝 (f.symm (φ₁.symm (φ₁ y))) by
        rw [φ₁.left_inv hy₁]; exact φ₂.open_source.mem_nhds hy₂)
  have htgt₁ : ∀ᶠ z in 𝓝 (φ₁ y), z ∈ φ₁.target :=
    φ₁.open_target.mem_nhds (φ₁.map_source hy₁)
  have hv_comp := hv.comp_tendsto htend
  refine ⟨-(A⁻¹.val.mulVec v), ?_⟩
  filter_upwards [hv_comp, hsrc₂, htgt₁] with z hz hzs hzt
  have hz' : φ₁ (f (φ₂.symm (φ₂ (f.symm (φ₁.symm z))))) =
      vecToComplex (A.val.mulVec (complexToVec (φ₂ (f.symm (φ₁.symm z)))) + v) := hz
  rw [φ₂.left_inv hzs, f.apply_symm_apply, φ₁.right_inv hzt] at hz'
  change φ₂ (f.symm (φ₁.symm z)) = _
  conv_rhs => rw [hz']
  rw [affineMap_inv_left]

/-- `1 ∈ oneFormPosAffineDerivSet S.form`. -/
theorem one_mem_oneFormPosAffineDerivSet (S : AnalyticTranslationSurface) :
    (1 : GL (Fin 2) ℝ) ∈ oneFormPosAffineDerivSet S.form :=
  (mem_oneFormPosAffineDerivSet_iff _ _).mpr
    ⟨by simp, Homeomorph.refl S.Carrier, isAffineOneFormHomeomorph_refl S.form⟩

/-- `oneFormPosAffineDerivSet S.form` is closed under multiplication. -/
theorem mul_mem_oneFormPosAffineDerivSet {S : AnalyticTranslationSurface} {A B : GL (Fin 2) ℝ}
    (hA : A ∈ oneFormPosAffineDerivSet S.form) (hB : B ∈ oneFormPosAffineDerivSet S.form) :
    A * B ∈ oneFormPosAffineDerivSet S.form := by
  obtain ⟨hdA, fA, hfA⟩ := (mem_oneFormPosAffineDerivSet_iff _ _).mp hA
  obtain ⟨hdB, fB, hfB⟩ := (mem_oneFormPosAffineDerivSet_iff _ _).mp hB
  refine (mem_oneFormPosAffineDerivSet_iff _ _).mpr
    ⟨by rw [Units.val_mul, Matrix.det_mul]; exact mul_pos hdA hdB, fB.trans fA,
      isAffineOneFormHomeomorph_trans hfB hfA⟩

/-- `oneFormPosAffineDerivSet S.form` is closed under inversion. -/
theorem inv_mem_oneFormPosAffineDerivSet {S : AnalyticTranslationSurface} {A : GL (Fin 2) ℝ}
    (hA : A ∈ oneFormPosAffineDerivSet S.form) :
    A⁻¹ ∈ oneFormPosAffineDerivSet S.form := by
  obtain ⟨hdA, fA, hfA⟩ := (mem_oneFormPosAffineDerivSet_iff _ _).mp hA
  refine (mem_oneFormPosAffineDerivSet_iff _ _).mpr
    ⟨?_, fA.symm, isAffineOneFormHomeomorph_symm hfA⟩
  have hmul : A⁻¹.val.det * A.val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
  nlinarith

/-! ### 2. Extending Local Constancy Across Finitely Many Real Affine Lines -/

private lemma exists_avoiding_direction {m : ℕ} (L : Fin m → (ℂ →ₗ[ℝ] ℝ))
    (hne : ∀ i, ∃ u : ℂ, L i u ≠ 0) :
    ∃ u : ℂ, ∀ i, L i u ≠ 0 := by
  let bad : Set ℝ := ⋃ i : Fin m, {s : ℝ | L i (1 + (s : ℂ) * Complex.I) = 0}
  have hfin : bad.Finite := by
    refine Set.finite_iUnion fun i ↦ ?_
    by_cases hI : L i Complex.I = 0
    · have h1 : L i 1 ≠ 0 := by
        obtain ⟨u, hu⟩ := hne i
        intro h1
        have hu_eq : u = u.re • (1 : ℂ) + u.im • Complex.I := by
          apply Complex.ext <;> simp
        rw [hu_eq, map_add, map_smul, map_smul, h1, hI] at hu
        simp at hu
      have hempty : {s : ℝ | L i (1 + (s : ℂ) * Complex.I) = 0} = ∅ := by
        ext s; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        have hsm : (s : ℂ) * Complex.I = s • Complex.I := by simp [Complex.real_smul]
        rw [map_add, hsm, map_smul, hI, smul_zero, add_zero]
        exact h1
      rw [hempty]; exact Set.finite_empty
    · refine (Set.finite_singleton (-(L i 1) / L i Complex.I)).subset fun s hs ↦ ?_
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hs ⊢
      have hsm : (s : ℂ) * Complex.I = s • Complex.I := by simp [Complex.real_smul]
      rw [map_add, hsm, map_smul, smul_eq_mul] at hs
      exact eq_div_of_mul_eq hI (by linarith)
  obtain ⟨s, hs⟩ := (Set.infinite_univ.sdiff hfin).nonempty
  refine ⟨1 + (s : ℂ) * Complex.I, fun i hi ↦ hs.2 (Set.mem_iUnion.mpr ⟨i, hi⟩)⟩

private lemma eventuallyEq_const_of_locally_const_off_affine_lines {g : ℂ → ℂ} {z₀ : ℂ}
    {m : ℕ} (L : Fin m → (ℂ →ₗ[ℝ] ℝ)) (c : Fin m → ℝ)
    (hne : ∀ i, ∃ u : ℂ, L i u ≠ 0)
    (hcont : ∀ᶠ w in 𝓝 z₀, ContinuousAt g w)
    (hloc : ∀ᶠ w in 𝓝 z₀, (∀ i, L i w ≠ c i) → g =ᶠ[𝓝 w] fun _ ↦ g w) :
    g =ᶠ[𝓝 z₀] fun _ ↦ g z₀ := by
  have hall : ∀ᶠ w in 𝓝 z₀, ContinuousAt g w ∧
      ((∀ i, L i w ≠ c i) → g =ᶠ[𝓝 w] fun _ ↦ g w) ∧
      ∀ i, L i z₀ ≠ c i → L i w ≠ c i := by
    have havoid : ∀ᶠ w in 𝓝 z₀, ∀ i, L i z₀ ≠ c i → L i w ≠ c i := by
      rw [eventually_all]
      intro i
      by_cases hi : L i z₀ = c i
      · exact Eventually.of_forall fun _ h ↦ (h hi).elim
      · have hcontL : Continuous (L i) := LinearMap.continuous_of_finiteDimensional (L i)
        have hmem : L i ⁻¹' {y | y ≠ c i} ∈ 𝓝 z₀ := (isOpen_ne.preimage hcontL).mem_nhds hi
        exact Filter.eventually_of_mem hmem fun w hw _ ↦ hw
    filter_upwards [hcont, hloc, havoid] with w hw1 hw2 hw3 using ⟨hw1, hw2, hw3⟩
  obtain ⟨r, hr_pos, hball⟩ := Metric.eventually_nhds_iff_ball.mp hall
  have hgood : ∀ w ∈ Metric.ball z₀ r, (∀ i, L i w ≠ c i) → g w = g z₀ := by
    intro w hw hwnot
    let γ : ℝ → ℂ := fun t ↦ z₀ + t • (w - z₀)
    have hγ_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball z₀ r := by
      intro t ht
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      have hsub : γ t - z₀ = t • (w - z₀) := by simp [γ]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hw
    have hγ_loc : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (g ∘ γ) =ᶠ[𝓝 t] fun _ ↦ g (γ t) := by
      intro t ht
      have hmem := hγ_ball t ⟨ht.1.le, ht.2⟩
      have hnot : ∀ i, L i (γ t) ≠ c i := by
        intro i
        by_cases hi : L i z₀ = c i
        · have hval : L i (γ t) = c i + t * (L i w - c i) := by
            change L i (z₀ + t • (w - z₀)) = c i + t * (L i w - c i)
            rw [map_add, map_smul, map_sub, smul_eq_mul, hi]
          rw [hval]
          have hne' : L i w - c i ≠ 0 := sub_ne_zero.mpr (hwnot i)
          intro heq
          exact mul_ne_zero ht.1.ne' hne' (by linarith)
        · exact (hball (γ t) hmem).2.2 i hi
      have hcontγ : ContinuousAt γ t :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      exact ((hball (γ t) hmem).2.1 hnot).comp_tendsto hcontγ.tendsto
    have hconst_Ioc : ∀ t ∈ Set.Ioc (0 : ℝ) 1, g (γ t) = g w := by
      let A : Set ℝ := {t | g (γ t) = g w}
      let B : Set ℝ := {t | g (γ t) ≠ g w}
      have hA_open : ∀ t ∈ Set.Ioc (0 : ℝ) 1 ∩ A, A ∈ 𝓝 t := fun t ht ↦
        (hγ_loc t ht.1).mono fun s hs ↦ hs.trans ht.2
      have hB_open : ∀ t ∈ Set.Ioc (0 : ℝ) 1 ∩ B, B ∈ 𝓝 t := fun t ht ↦
        (hγ_loc t ht.1).mono fun s hs hsw ↦ ht.2 (hs.symm.trans hsw)
      intro t ht
      by_contra hne_gw
      have h1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
      have hγ1 : γ 1 = w := by simp [γ]
      have hconn : IsPreconnected (Set.Ioc (0 : ℝ) 1) := isPreconnected_Ioc
      let U : Set ℝ := interior A
      let V : Set ℝ := interior B
      have hcov : Set.Ioc (0 : ℝ) 1 ⊆ U ∪ V := fun s hs ↦ by
        by_cases hsg : g (γ s) = g w
        · exact Or.inl (mem_interior_iff_mem_nhds.mpr (hA_open s ⟨hs, hsg⟩))
        · exact Or.inr (mem_interior_iff_mem_nhds.mpr (hB_open s ⟨hs, hsg⟩))
      have hU_ne : (Set.Ioc (0 : ℝ) 1 ∩ U).Nonempty :=
        ⟨1, h1, mem_interior_iff_mem_nhds.mpr (hA_open 1 ⟨h1, by simp [A, hγ1]⟩)⟩
      have hV_ne : (Set.Ioc (0 : ℝ) 1 ∩ V).Nonempty :=
        ⟨t, ht, mem_interior_iff_mem_nhds.mpr (hB_open t ⟨ht, hne_gw⟩)⟩
      obtain ⟨s, _, hsU, hsV⟩ := hconn U V isOpen_interior isOpen_interior hcov hU_ne hV_ne
      exact interior_subset hsV (interior_subset hsU)
    have htend0 : Tendsto (fun t : ℝ ↦ g (γ t)) (𝓝[>] (0 : ℝ)) (𝓝 (g z₀)) := by
      have hγ0 : γ 0 = z₀ := by simp [γ]
      have hcg0 : ContinuousAt (fun t : ℝ ↦ g (γ t)) 0 := by
        have hg0 : ContinuousAt g (γ 0) := by
          rw [hγ0]; exact (hball z₀ (Metric.mem_ball_self hr_pos)).1
        exact hg0.comp (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
      have hlim := hcg0.continuousWithinAt.tendsto (s := Set.Ioi 0)
      rwa [hγ0] at hlim
    have htendw : Tendsto (fun t : ℝ ↦ g (γ t)) (𝓝[>] (0 : ℝ)) (𝓝 (g w)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht using (hconst_Ioc t ht).symm
    exact tendsto_nhds_unique htendw htend0
  obtain ⟨u, hu⟩ := exists_avoiding_direction L hne
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hr_pos) fun w hw ↦ ?_
  have hcw : ContinuousAt g w := (hball w hw).1
  by_contra hne_gz
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcw (dist (g w) (g z₀) / 2)
    (half_pos (dist_pos.mpr hne_gz))
  have hball_open : Metric.ball z₀ r ∈ 𝓝 w := Metric.isOpen_ball.mem_nhds hw
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhds_iff.mp hball_open
  have hnorm_pos : 0 < ‖u‖ + 1 := by positivity
  let ε : ℝ := min δ δ₂ / (‖u‖ + 1)
  have hε_pos : 0 < ε := div_pos (lt_min hδ_pos hδ₂_pos) hnorm_pos
  let badT : Set ℝ := ⋃ i : Fin m, {t : ℝ | L i (w + t • u) = c i}
  have hbadT_fin : badT.Finite := Set.finite_iUnion fun i ↦ by
    refine (Set.finite_singleton ((c i - L i w) / L i u)).subset fun t ht ↦ ?_
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at ht ⊢
    rw [map_add, map_smul, smul_eq_mul] at ht
    exact eq_div_of_mul_eq (hu i) (by linarith)
  obtain ⟨t, htIoo, ht_good⟩ := ((Set.Ioo_infinite hε_pos).sdiff hbadT_fin).nonempty
  have hdist : dist (w + t • u) w < min δ δ₂ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos htIoo.1]
    have hlt1 : t * ‖u‖ < ε * (‖u‖ + 1) := by
      have := htIoo.2
      nlinarith [norm_nonneg u]
    have hmul : ε * (‖u‖ + 1) = min δ δ₂ := div_mul_cancel₀ _ hnorm_pos.ne'
    linarith
  have hw'ball : w + t • u ∈ Metric.ball z₀ r := hδ₂ (hdist.trans_le (min_le_right _ _))
  have hw'not : ∀ i, L i (w + t • u) ≠ c i := fun i hi ↦ ht_good (Set.mem_iUnion.mpr ⟨i, hi⟩)
  have heq' : g (w + t • u) = g z₀ := hgood (w + t • u) hw'ball hw'not
  have hdg := hδ (hdist.trans_le (min_le_left _ _))
  rw [heq', dist_comm] at hdg
  linarith [dist_pos.mpr hne_gz]

/-! ### 3. Transporting Regular Homeomorphisms to `lambdaStaircaseSurface` -/

/-- Transport a homeomorphism of `InfiniteStaircaseRegular` to
`(lambdaStaircaseSurface lam hlam).Carrier`. -/
@[expose] def transportRegularHomeo (lam : ℝ) (hlam : 2 ≤ lam)
    (f : InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular) :
    (lambdaStaircaseSurface lam hlam).Carrier ≃ₜ (lambdaStaircaseSurface lam hlam).Carrier :=
  (LambdaStaircaseCarrier.homeoRegular lam hlam).trans
    (f.trans (LambdaStaircaseCarrier.homeoRegular lam hlam).symm)

private lemma isLocallyConst_sub_linear_of_other_chart {lam : ℝ} (hlam : 2 ≤ lam)
    (f : InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular) (A : GL (Fin 2) ℝ)
    {e₁ e₂ ψ₁ ψ₂ : OpenPartialHomeomorph InfiniteStaircaseRegular ℂ}
    (he₁ : isFlatChart (lambdaStaircaseSurface lam hlam).form
      ((LambdaStaircaseCarrier.homeoRegular lam hlam).transOpenPartialHomeomorph e₁))
    (he₂ : isFlatChart (lambdaStaircaseSurface lam hlam).form
      ((LambdaStaircaseCarrier.homeoRegular lam hlam).transOpenPartialHomeomorph e₂))
    (hψ₁ : isFlatChart (lambdaStaircaseSurface lam hlam).form
      ((LambdaStaircaseCarrier.homeoRegular lam hlam).transOpenPartialHomeomorph ψ₁))
    (hψ₂ : isFlatChart (lambdaStaircaseSurface lam hlam).form
      ((LambdaStaircaseCarrier.homeoRegular lam hlam).transOpenPartialHomeomorph ψ₂))
    {w : ℂ} (hw : w ∈ e₁.target) (hq : e₁.symm w ∈ ψ₁.source)
    (hfq : f (e₁.symm w) ∈ e₂.source) (hfqψ : f (e₁.symm w) ∈ ψ₂.source)
    (hψ : ∃ v : Fin 2 → ℝ, (ψ₂ ∘ f ∘ ψ₁.symm) =ᶠ[𝓝 (ψ₁ (e₁.symm w))]
      fun z ↦ vecToComplex (A.val.mulVec (complexToVec z) + v)) :
    (fun z ↦ e₂ (f (e₁.symm z)) - vecToComplex (A.val.mulVec (complexToVec z))) =ᶠ[𝓝 w]
      fun _ ↦ e₂ (f (e₁.symm w)) - vecToComplex (A.val.mulVec (complexToVec w)) := by
  let q := e₁.symm w
  have ht₁ := mem_translationGroupoid_iff.mp
    (flatChart_symm_trans_mem_translationGroupoid he₁ hψ₁) w
    ⟨hw, by change e₁.symm w ∈ ψ₁.source; exact hq⟩
  obtain ⟨c₁, hc₁⟩ := ht₁
  have ht₂ := mem_translationGroupoid_iff.mp
    (flatChart_symm_trans_mem_translationGroupoid hψ₂ he₂)
    (ψ₂ (f q)) ⟨ψ₂.map_source hfqψ, by
      change ψ₂.symm (ψ₂ (f q)) ∈ e₂.source; rwa [ψ₂.left_inv hfqψ]⟩
  obtain ⟨c₂, hc₂⟩ := ht₂
  obtain ⟨v, hv⟩ := hψ
  have he₁_inv : ContinuousAt e₁.symm w :=
    e₁.continuousOn_invFun.continuousAt (e₁.open_target.mem_nhds hw)
  have hf_e₁ : ContinuousAt (fun z ↦ f (e₁.symm z)) w :=
    (f.continuous.continuousAt (x := e₁.symm w)).comp he₁_inv
  have hcont₁ : ContinuousAt (fun z ↦ ψ₁ (e₁.symm z)) w :=
    (ψ₁.continuousOn.continuousAt (ψ₁.open_source.mem_nhds hq)).comp he₁_inv
  have hcont₂ : ContinuousAt (fun z ↦ ψ₂ (f (e₁.symm z))) w :=
    (ψ₂.continuousOn.continuousAt (ψ₂.open_source.mem_nhds hfqψ)).comp
      (f := fun z ↦ f (e₁.symm z)) hf_e₁
  have hsrc₁ : ∀ᶠ z in 𝓝 w, e₁.symm z ∈ ψ₁.source :=
    he₁_inv.preimage_mem_nhds (ψ₁.open_source.mem_nhds hq)
  have hsrc₂ : ∀ᶠ z in 𝓝 w, f (e₁.symm z) ∈ ψ₂.source :=
    hf_e₁.preimage_mem_nhds (ψ₂.open_source.mem_nhds hfqψ)
  have hv_comp := hv.comp_tendsto hcont₁.tendsto
  have hc₂_comp := hc₂.comp_tendsto hcont₂.tendsto
  have hval : ∀ᶠ z in 𝓝 w,
      e₂ (f (e₁.symm z)) - vecToComplex (A.val.mulVec (complexToVec z)) =
        vecToComplex (v + A.val.mulVec (complexToVec c₁) + complexToVec c₂) := by
    filter_upwards [hc₁, hsrc₁, hsrc₂, hv_comp, hc₂_comp] with z hz₁ hzs₁ hzs₂ hzv hz₂
    have hz₁' : ψ₁ (e₁.symm z) = z + c₁ := hz₁
    have hz₂' : e₂ (ψ₂.symm (ψ₂ (f (e₁.symm z)))) = ψ₂ (f (e₁.symm z)) + c₂ := hz₂
    have hzv' : ψ₂ (f (ψ₁.symm (ψ₁ (e₁.symm z)))) =
        vecToComplex (A.val.mulVec (complexToVec (ψ₁ (e₁.symm z))) + v) := hzv
    rw [ψ₂.left_inv hzs₂] at hz₂'
    rw [ψ₁.left_inv hzs₁, hz₁'] at hzv'
    rw [hz₂', hzv', affineMap_add_const]
    conv_lhs => rw [← vecToComplex_complexToVec c₂]
    rw [← vecToComplex_add]
    have hsplit : vecToComplex (A.val.mulVec (complexToVec z) +
        (v + A.val.mulVec (complexToVec c₁)) + complexToVec c₂) =
        vecToComplex (A.val.mulVec (complexToVec z)) +
        vecToComplex (v + A.val.mulVec (complexToVec c₁) + complexToVec c₂) := by
      rw [← vecToComplex_add]; congr 1; abel
    rw [hsplit]; ring
  have hw_eq := hval.self_of_nhds
  filter_upwards [hval] with z hz using hz.trans hw_eq.symm

theorem isAffine_transportRegularHomeo {lam : ℝ} (hlam : 2 ≤ lam)
    (f : InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular) (A : GL (Fin 2) ℝ)
    (hloc : ∀ (i₁ i₂ : ℤ × Fin 4) (q : InfiniteStaircaseRegular),
      q ∈ (lambdaChartIdx lam hlam i₁).source →
      f q ∈ (lambdaChartIdx lam hlam i₂).source →
      ∃ (m : ℕ) (L : Fin m → (ℂ →ₗ[ℝ] ℝ)) (c : Fin m → ℝ),
        (∀ j, ∃ u : ℂ, L j u ≠ 0) ∧
        ∀ᶠ w in 𝓝 (lambdaChartIdx lam hlam i₁ q), (∀ j, L j w ≠ c j) →
          ∃ (k₁ k₂ : ℤ × Fin 4) (v : Fin 2 → ℝ),
            (lambdaChartIdx lam hlam i₁).symm w ∈ (lambdaChartIdx lam hlam k₁).source ∧
            f ((lambdaChartIdx lam hlam i₁).symm w) ∈ (lambdaChartIdx lam hlam k₂).source ∧
            (lambdaChartIdx lam hlam k₂ ∘ f ∘ (lambdaChartIdx lam hlam k₁).symm)
              =ᶠ[𝓝 (lambdaChartIdx lam hlam k₁ ((lambdaChartIdx lam hlam i₁).symm w))]
              fun z ↦ vecToComplex (A.val.mulVec (complexToVec z) + v)) :
    IsAffineOneFormHomeomorph (lambdaStaircaseSurface lam hlam).form
      (transportRegularHomeo lam hlam f) A := by
  refine isAffineOneFormHomeomorph_of_single_chart
    (fun x ↦ by simp [oneFormZeroSet_lambdaStaircaseSurface hlam]) fun x _ ↦ ?_
  obtain ⟨i₁, hi₁⟩ := exists_lambdaChartIdx_mem_source lam hlam x.toRegular
  obtain ⟨i₂, hi₂⟩ := exists_lambdaChartIdx_mem_source lam hlam (f x.toRegular)
  refine ⟨lambdaCarrierChart lam hlam i₁, lambdaCarrierChart lam hlam i₂,
    isFlatChart_lambdaCarrierChart hlam i₁, isFlatChart_lambdaCarrierChart hlam i₂,
    hi₁, hi₂, ?_⟩
  let e₁ := lambdaChartIdx lam hlam i₁
  let e₂ := lambdaChartIdx lam hlam i₂
  let g : ℂ → ℂ := fun z ↦ e₂ (f (e₁.symm z)) - vecToComplex (A.val.mulVec (complexToVec z))
  obtain ⟨m, L, c, hne, hgood⟩ := hloc i₁ i₂ x.toRegular hi₁ hi₂
  have hlin_cont : Continuous (fun z : ℂ ↦ vecToComplex (A.val.mulVec (complexToVec z))) := by
    have hre : Continuous (fun z : ℂ ↦ A.val 0 0 * z.re + A.val 0 1 * z.im) :=
      (continuous_const.mul Complex.continuous_re).add (continuous_const.mul Complex.continuous_im)
    have him : Continuous (fun z : ℂ ↦ A.val 1 0 * z.re + A.val 1 1 * z.im) :=
      (continuous_const.mul Complex.continuous_re).add (continuous_const.mul Complex.continuous_im)
    have heq : (fun z : ℂ ↦ vecToComplex (A.val.mulVec (complexToVec z))) =
        fun z ↦ ((A.val 0 0 * z.re + A.val 0 1 * z.im : ℝ) : ℂ) +
          ((A.val 1 0 * z.re + A.val 1 1 * z.im : ℝ) : ℂ) * Complex.I := by
      funext z; apply Complex.ext <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq]
    exact (Complex.continuous_ofReal.comp hre).add
      ((Complex.continuous_ofReal.comp him).mul continuous_const)
  have hopenU : IsOpen (e₁.target ∩ (f ∘ e₁.symm) ⁻¹' e₂.source) :=
    e₁.continuousOn_invFun.isOpen_inter_preimage e₁.open_target
      (e₂.open_source.preimage f.continuous)
  have hxU : e₁ x.toRegular ∈ e₁.target ∩ (f ∘ e₁.symm) ⁻¹' e₂.source :=
    ⟨e₁.map_source hi₁, by change f (e₁.symm (e₁ x.toRegular)) ∈ e₂.source; rwa [e₁.left_inv hi₁]⟩
  have hcont_g : ∀ᶠ w in 𝓝 (e₁ x.toRegular), ContinuousAt g w := by
    refine Filter.eventually_of_mem (hopenU.mem_nhds hxU) fun w hw ↦ ?_
    have hc1 : ContinuousAt (fun z ↦ e₂ (f (e₁.symm z))) w :=
      (e₂.continuousOn.continuousAt (e₂.open_source.mem_nhds hw.2)).comp
        (f.continuous.continuousAt.comp
          (e₁.continuousOn_invFun.continuousAt (e₁.open_target.mem_nhds hw.1)))
    exact hc1.sub hlin_cont.continuousAt
  have hloc_g : ∀ᶠ w in 𝓝 (e₁ x.toRegular), (∀ j, L j w ≠ c j) → g =ᶠ[𝓝 w] fun _ ↦ g w := by
    filter_upwards [hopenU.mem_nhds hxU, hgood] with w hw hgw hnot
    obtain ⟨k₁, k₂, v, hk₁, hk₂, hψ⟩ := hgw hnot
    exact isLocallyConst_sub_linear_of_other_chart hlam f A
      (isFlatChart_lambdaCarrierChart hlam i₁) (isFlatChart_lambdaCarrierChart hlam i₂)
      (isFlatChart_lambdaCarrierChart hlam k₁) (isFlatChart_lambdaCarrierChart hlam k₂)
      hw.1 hk₁ hw.2 hk₂ ⟨v, hψ⟩
  have hconst := eventuallyEq_const_of_locally_const_off_affine_lines L c hne hcont_g hloc_g
  refine ⟨complexToVec (g (e₁ x.toRegular)), ?_⟩
  filter_upwards [hconst] with z hz
  change e₂ (f (e₁.symm z)) = _
  rw [vecToComplex_add, vecToComplex_complexToVec]
  have hz' : e₂ (f (e₁.symm z)) - vecToComplex (A.val.mulVec (complexToVec z)) =
      g (e₁ x.toRegular) := hz
  linear_combination hz'

/-! ### 4. Open Half-Steps and Coordinate Line Avoidance -/

/-- Open left half-step `x ∈ (0, 1), y ∈ (0, 1)` of step `n` in `InfiniteStaircaseRegular`. -/
@[expose] def halfStepL (n : ℤ) : Set InfiniteStaircaseRegular :=
  {q | ∃ p : StaircaseRegPt, staircaseRegMk p = q ∧
    p.1.1 = n ∧ p.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1}

/-- Open right half-step `x ∈ (1, 2), y ∈ (0, 1)` of step `n` in `InfiniteStaircaseRegular`. -/
@[expose] def halfStepR (n : ℤ) : Set InfiniteStaircaseRegular :=
  {q | ∃ p : StaircaseRegPt, staircaseRegMk p = q ∧
    p.1.1 = n ∧ p.1.2.1.1 ∈ Set.Ioo (1 : ℝ) 2 ∧ p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1}

theorem isOpen_halfStepL (n : ℤ) : IsOpen (halfStepL n) := by
  rw [isQuotientMap_staircaseRegMk.isOpen_preimage.symm]
  have hpre : staircaseRegMk ⁻¹' halfStepL n =
      {p : StaircaseRegPt | p.1.1 = n ∧ p.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 1 ∧
        p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1} := by
    ext p; constructor
    · rintro ⟨q, hqp, h1, hx, hy⟩
      rcases staircaseRegMk_eq_iff.mp hqp with heq | hr | hr
      · change p.1.1 = n ∧ p.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1
        rw [← heq]; exact ⟨h1, hx, hy⟩
      · rcases generalizedStaircaseRel_iff.mp hr with ⟨-, h0, -, -⟩ | ⟨hy1, -⟩ | ⟨hy1, -⟩ <;>
          linarith [hx.1, hy.2]
      · rcases generalizedStaircaseRel_iff.mp hr with ⟨-, -, h2, -⟩ | ⟨-, hy0, -⟩ | ⟨-, hy0, -⟩ <;>
          linarith [hx.2, hy.1]
    · exact fun h ↦ ⟨p, rfl, h⟩
  rw [hpre]
  exact ((isOpen_discrete ({n} : Set ℤ)).preimage regPt_cont_fst).inter
    ((isOpen_Ioo.preimage regPt_cont_x).inter (isOpen_Ioo.preimage regPt_cont_y))

theorem isOpen_halfStepR (n : ℤ) : IsOpen (halfStepR n) := by
  rw [isQuotientMap_staircaseRegMk.isOpen_preimage.symm]
  have hpre : staircaseRegMk ⁻¹' halfStepR n =
      {p : StaircaseRegPt | p.1.1 = n ∧ p.1.2.1.1 ∈ Set.Ioo (1 : ℝ) 2 ∧
        p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1} := by
    ext p; constructor
    · rintro ⟨q, hqp, h1, hx, hy⟩
      rcases staircaseRegMk_eq_iff.mp hqp with heq | hr | hr
      · change p.1.1 = n ∧ p.1.2.1.1 ∈ Set.Ioo (1 : ℝ) 2 ∧ p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1
        rw [← heq]; exact ⟨h1, hx, hy⟩
      · rcases generalizedStaircaseRel_iff.mp hr with ⟨-, h0, -, -⟩ | ⟨hy1, -⟩ | ⟨hy1, -⟩ <;>
          linarith [hx.1, hy.2]
      · rcases generalizedStaircaseRel_iff.mp hr with ⟨-, -, h2, -⟩ | ⟨-, hy0, -⟩ | ⟨-, hy0, -⟩ <;>
          linarith [hx.2, hy.1]
    · exact fun h ↦ ⟨p, rfl, h⟩
  rw [hpre]
  exact ((isOpen_discrete ({n} : Set ℤ)).preimage regPt_cont_fst).inter
    ((isOpen_Ioo.preimage regPt_cont_x).inter (isOpen_Ioo.preimage regPt_cont_y))

private lemma exists_line_avoiding_halfStep {lam : ℝ} (hlam : 2 ≤ lam) (i : ℤ × Fin 4) :
    ∃ (L : ℂ →ₗ[ℝ] ℝ) (c : ℝ), (∃ u : ℂ, L u ≠ 0) ∧
      ∀ w ∈ (lambdaChartIdx lam hlam i).target, L w ≠ c →
        ∃ n : ℤ, (lambdaChartIdx lam hlam i).symm w ∈ halfStepL n ∨
          (lambdaChartIdx lam hlam i).symm w ∈ halfStepR n := by
  obtain ⟨n, k⟩ := i
  fin_cases k
  · refine ⟨Complex.reLm, lambdaStaircaseRoot lam ^ (2 * n), ⟨1, by simp⟩, fun w hw hne ↦ ?_⟩
    have hsrc : (lambdaChartInt lam hlam n).symm w ∈ (lambdaChartInt lam hlam n).source :=
      (lambdaChartInt lam hlam n).map_target hw
    obtain ⟨p, hp⟩ := staircaseRegMk_surjective ((lambdaChartInt lam hlam n).symm w)
    rw [← hp, mem_lambdaChartInt_source_iff] at hsrc
    have hw_eq : w = lambdaChartInt lam hlam n (staircaseRegMk p) := by
      rw [hp, (lambdaChartInt lam hlam n).right_inv hw]
    rw [lambdaChartInt_apply_mk hlam n hsrc.1 hsrc.2.1 hsrc.2.2] at hw_eq
    have hre : w.re = lambdaStaircaseStepX lam n p.1.2.1.1 := by rw [hw_eq]; simp
    have hx1 : p.1.2.1.1 ≠ 1 := fun h1 ↦ by
      apply hne; simp [Complex.reLm, hre, lambdaStaircaseStepX_eq, h1]
    refine ⟨n, ?_⟩
    rcases lt_or_gt_of_ne hx1 with hlt | hgt
    · exact Or.inl ⟨p, hp, hsrc.1, ⟨hsrc.2.1.1, hlt⟩, hsrc.2.2⟩
    · exact Or.inr ⟨p, hp, hsrc.1, ⟨hgt, hsrc.2.1.2⟩, hsrc.2.2⟩
  · refine ⟨Complex.reLm, 0, ⟨1, by simp⟩, fun w hw hne ↦ ?_⟩
    have hsrc : (lambdaChartVert lam hlam n).symm w ∈ (lambdaChartVert lam hlam n).source :=
      (lambdaChartVert lam hlam n).map_target hw
    obtain ⟨p, hp⟩ := staircaseRegMk_surjective ((lambdaChartVert lam hlam n).symm w)
    rw [← hp, mem_lambdaChartVert_source_iff] at hsrc
    have hw_eq : w = lambdaChartVert lam hlam n (staircaseRegMk p) := by
      rw [hp, (lambdaChartVert lam hlam n).right_inv hw]
    rw [lambdaChartVert_apply_mk hlam n hsrc.1 hsrc.2.1 hsrc.2.2] at hw_eq
    have hx0 : p.1.2.1.1 ≠ 0 := fun h0 ↦ by
      apply hne; simp [Complex.reLm, hw_eq, h0]
    have hx2 : p.1.2.1.1 ≠ 2 := fun h2 ↦ by
      apply hne; simp [Complex.reLm, hw_eq, h2]
    refine ⟨n, ?_⟩
    rcases lt_or_gt_of_ne hsrc.2.1 with hlt | hgt
    · exact Or.inl ⟨p, hp, hsrc.1, ⟨lt_of_le_of_ne p.1.2.1.2.1 hx0.symm, hlt⟩, hsrc.2.2⟩
    · exact Or.inr ⟨p, hp, hsrc.1, ⟨hgt, lt_of_le_of_ne p.1.2.1.2.2 hx2⟩, hsrc.2.2⟩
  · refine ⟨Complex.imLm, 0, ⟨Complex.I, by simp⟩, fun w hw hne ↦ ?_⟩
    have hsrc : (lambdaChartHorizL lam hlam n).symm w ∈ (lambdaChartHorizL lam hlam n).source :=
      (lambdaChartHorizL lam hlam n).map_target hw
    obtain ⟨p, hp⟩ := staircaseRegMk_surjective ((lambdaChartHorizL lam hlam n).symm w)
    rw [← hp, mem_lambdaChartHorizL_source_iff] at hsrc
    have hw_eq : w = lambdaChartHorizL lam hlam n (staircaseRegMk p) := by
      rw [hp, (lambdaChartHorizL lam hlam n).right_inv hw]
    rw [lambdaChartHorizL_apply_mk hlam n hsrc] at hw_eq
    rcases hsrc with ⟨h1, hx, hy⟩ | ⟨h1, hx, hy⟩
    · have hy1 : p.1.2.2.1 ≠ 1 := fun h ↦ hne <| by
        rw [Complex.imLm_coe, hw_eq]
        simp only [h1, ↓reduceIte, h, sub_self, mul_zero, Complex.ofReal_zero, zero_mul, add_zero,
          Complex.ofReal_im]
      exact ⟨n, Or.inl ⟨p, hp, h1, hx, ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩⟩⟩
    · have hne1 : p.1.1 ≠ n := by omega
      have hy0 : p.1.2.2.1 ≠ 0 := fun h ↦ hne <| by
        rw [Complex.imLm_coe, hw_eq]
        simp only [hne1, ↓reduceIte, h, mul_zero, Complex.ofReal_zero, zero_mul, add_zero,
          Complex.ofReal_im]
      exact ⟨n + 1, Or.inr ⟨p, hp, h1, hx, ⟨lt_of_le_of_ne hy.1 hy0.symm, hy.2⟩⟩⟩
  · refine ⟨Complex.imLm, 0, ⟨Complex.I, by simp⟩, fun w hw hne ↦ ?_⟩
    have hsrc : (lambdaChartHorizR lam hlam n).symm w ∈ (lambdaChartHorizR lam hlam n).source :=
      (lambdaChartHorizR lam hlam n).map_target hw
    obtain ⟨p, hp⟩ := staircaseRegMk_surjective ((lambdaChartHorizR lam hlam n).symm w)
    rw [← hp, mem_lambdaChartHorizR_source_iff] at hsrc
    have hw_eq : w = lambdaChartHorizR lam hlam n (staircaseRegMk p) := by
      rw [hp, (lambdaChartHorizR lam hlam n).right_inv hw]
    rw [lambdaChartHorizR_apply_mk hlam n hsrc] at hw_eq
    rcases hsrc with ⟨h1, hx, hy⟩ | ⟨h1, hx, hy⟩
    · have hy1 : p.1.2.2.1 ≠ 1 := fun h ↦ hne <| by
        rw [Complex.imLm_coe, hw_eq]
        simp only [h1, ↓reduceIte, h, sub_self, mul_zero, Complex.ofReal_zero, zero_mul, add_zero,
          Complex.ofReal_im]
      exact ⟨n, Or.inr ⟨p, hp, h1, hx, ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩⟩⟩
    · have hne1 : p.1.1 ≠ n := by omega
      have hy0 : p.1.2.2.1 ≠ 0 := fun h ↦ hne <| by
        rw [Complex.imLm_coe, hw_eq]
        simp only [hne1, ↓reduceIte, h, mul_zero, Complex.ofReal_zero, zero_mul, add_zero,
          Complex.ofReal_im]
      exact ⟨n - 1, Or.inl ⟨p, hp, h1, hx, ⟨lt_of_le_of_ne hy.1 hy0.symm, hy.2⟩⟩⟩

theorem isAffine_of_halfStep {lam : ℝ} (hlam : 2 ≤ lam)
    (f : InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular) (A : GL (Fin 2) ℝ)
    (hL : ∀ n : ℤ, ∃ (m : ℤ) (v : Fin 2 → ℝ),
      f '' halfStepL n ⊆ (lambdaChartInt lam hlam m).source ∧
      ∀ (p : StaircaseRegPt), p.1.1 = n → p.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 1 →
        p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1 →
        lambdaChartInt lam hlam m (f (staircaseRegMk p)) =
          vecToComplex (A.val.mulVec (complexToVec
            (lambdaChartInt lam hlam n (staircaseRegMk p))) + v))
    (hR : ∀ n : ℤ, ∃ (m : ℤ) (v : Fin 2 → ℝ),
      f '' halfStepR n ⊆ (lambdaChartInt lam hlam m).source ∧
      ∀ (p : StaircaseRegPt), p.1.1 = n → p.1.2.1.1 ∈ Set.Ioo (1 : ℝ) 2 →
        p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1 →
        lambdaChartInt lam hlam m (f (staircaseRegMk p)) =
          vecToComplex (A.val.mulVec (complexToVec
            (lambdaChartInt lam hlam n (staircaseRegMk p))) + v)) :
    IsAffineOneFormHomeomorph (lambdaStaircaseSurface lam hlam).form
      (transportRegularHomeo lam hlam f) A := by
  refine isAffine_transportRegularHomeo hlam f A fun i₁ i₂ q hq hfq ↦ ?_
  obtain ⟨L, c, hne, havoid⟩ := exists_line_avoiding_halfStep hlam i₁
  refine ⟨1, fun _ ↦ L, fun _ ↦ c, fun _ ↦ hne, ?_⟩
  refine Filter.eventually_of_mem
    ((lambdaChartIdx lam hlam i₁).open_target.mem_nhds
      ((lambdaChartIdx lam hlam i₁).map_source hq)) fun w hw hnot ↦ ?_
  obtain ⟨n, hLR⟩ := havoid w hw (hnot 0)
  rcases hLR with hqL | hqR
  · obtain ⟨m, v, hsub, hform⟩ := hL n
    obtain ⟨p, hp, h1, hx, hy⟩ := hqL
    have hq_src : (lambdaChartIdx lam hlam i₁).symm w ∈ (lambdaChartInt lam hlam n).source := by
      rw [← hp, mem_lambdaChartInt_source_iff]; exact ⟨h1, ⟨hx.1, hx.2.trans one_lt_two⟩, hy⟩
    have hfq_src : f ((lambdaChartIdx lam hlam i₁).symm w) ∈ (lambdaChartInt lam hlam m).source :=
      hsub ⟨_, ⟨p, hp, h1, hx, hy⟩, rfl⟩
    refine ⟨(n, 0), (m, 0), v, hq_src, hfq_src, ?_⟩
    have hopen : IsOpen ((lambdaChartInt lam hlam n).target ∩
        (lambdaChartInt lam hlam n).symm ⁻¹' halfStepL n) :=
      (lambdaChartInt lam hlam n).continuousOn_invFun.isOpen_inter_preimage
        (lambdaChartInt lam hlam n).open_target (isOpen_halfStepL n)
    have hmem : lambdaChartInt lam hlam n ((lambdaChartIdx lam hlam i₁).symm w) ∈
        (lambdaChartInt lam hlam n).target ∩
          (lambdaChartInt lam hlam n).symm ⁻¹' halfStepL n :=
      ⟨(lambdaChartInt lam hlam n).map_source hq_src, by
        change (lambdaChartInt lam hlam n).symm _ ∈ halfStepL n
        rw [(lambdaChartInt lam hlam n).left_inv hq_src]
        exact ⟨p, hp, h1, hx, hy⟩⟩
    refine Filter.eventually_of_mem (hopen.mem_nhds hmem) fun z hz ↦ ?_
    obtain ⟨p', hp', h1', hx', hy'⟩ := hz.2
    have hz_eq : lambdaChartInt lam hlam n (staircaseRegMk p') = z := by
      rw [hp', (lambdaChartInt lam hlam n).right_inv hz.1]
    change lambdaChartInt lam hlam m (f ((lambdaChartInt lam hlam n).symm z)) = _
    rw [← hp', hform p' h1' hx' hy', hz_eq]
  · obtain ⟨m, v, hsub, hform⟩ := hR n
    obtain ⟨p, hp, h1, hx, hy⟩ := hqR
    have hq_src : (lambdaChartIdx lam hlam i₁).symm w ∈ (lambdaChartInt lam hlam n).source := by
      rw [← hp, mem_lambdaChartInt_source_iff]; exact ⟨h1, ⟨zero_lt_one.trans hx.1, hx.2⟩, hy⟩
    have hfq_src : f ((lambdaChartIdx lam hlam i₁).symm w) ∈ (lambdaChartInt lam hlam m).source :=
      hsub ⟨_, ⟨p, hp, h1, hx, hy⟩, rfl⟩
    refine ⟨(n, 0), (m, 0), v, hq_src, hfq_src, ?_⟩
    have hopen : IsOpen ((lambdaChartInt lam hlam n).target ∩
        (lambdaChartInt lam hlam n).symm ⁻¹' halfStepR n) :=
      (lambdaChartInt lam hlam n).continuousOn_invFun.isOpen_inter_preimage
        (lambdaChartInt lam hlam n).open_target (isOpen_halfStepR n)
    have hmem : lambdaChartInt lam hlam n ((lambdaChartIdx lam hlam i₁).symm w) ∈
        (lambdaChartInt lam hlam n).target ∩
          (lambdaChartInt lam hlam n).symm ⁻¹' halfStepR n :=
      ⟨(lambdaChartInt lam hlam n).map_source hq_src, by
        change (lambdaChartInt lam hlam n).symm _ ∈ halfStepR n
        rw [(lambdaChartInt lam hlam n).left_inv hq_src]
        exact ⟨p, hp, h1, hx, hy⟩⟩
    refine Filter.eventually_of_mem (hopen.mem_nhds hmem) fun z hz ↦ ?_
    obtain ⟨p', hp', h1', hx', hy'⟩ := hz.2
    have hz_eq : lambdaChartInt lam hlam n (staircaseRegMk p') = z := by
      rw [hp', (lambdaChartInt lam hlam n).right_inv hz.1]
    change lambdaChartInt lam hlam m (f ((lambdaChartInt lam hlam n).symm z)) = _
    rw [← hp', hform p' h1' hx' hy', hz_eq]

/-! ### 5. Helper: Continuity and Quotient Lifting -/

lemma continuous_of_closed_le_ge {f : StaircaseRegPt → InfiniteStaircaseRegular}
    {φ ψ : StaircaseRegPt → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hle : Continuous (fun p : {p : StaircaseRegPt // φ p ≤ ψ p} ↦ f p.1))
    (hge : Continuous (fun p : {p : StaircaseRegPt // ψ p ≤ φ p} ↦ f p.1)) :
    Continuous f := by
  rw [← continuousOn_univ, show (Set.univ : Set StaircaseRegPt) =
    {p | φ p ≤ ψ p} ∪ {p | ψ p ≤ φ p} from by ext p; simp [le_total]]
  exact ContinuousOn.union_of_isClosed (continuousOn_iff_continuous_domRestrict.mpr hle)
    (continuousOn_iff_continuous_domRestrict.mpr hge) (isClosed_le hφ hψ) (isClosed_le hψ hφ)

/-- Lift a pair of inverse quotient-respecting continuous maps on `StaircaseRegPt` to a
self-homeomorphism of `InfiniteStaircaseRegular`. -/
def liftRegHomeo (f g : StaircaseRegPt → StaircaseRegPt)
    (hf_eq : ∀ {p q}, staircaseRegMk p = staircaseRegMk q →
      staircaseRegMk (f p) = staircaseRegMk (f q))
    (hg_eq : ∀ {p q}, staircaseRegMk p = staircaseRegMk q →
      staircaseRegMk (g p) = staircaseRegMk (g q))
    (hf_cont : Continuous (fun p ↦ staircaseRegMk (f p)))
    (hg_cont : Continuous (fun p ↦ staircaseRegMk (g p)))
    (hleft : ∀ p, staircaseRegMk (g (f p)) = staircaseRegMk p)
    (hright : ∀ p, staircaseRegMk (f (g p)) = staircaseRegMk p) :
    InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular where
  toFun q := staircaseRegMk (f (staircaseRegMk_surjective q).choose)
  invFun q := staircaseRegMk (g (staircaseRegMk_surjective q).choose)
  left_inv q := by
    obtain ⟨p, rfl⟩ := staircaseRegMk_surjective q
    have h1 := hf_eq (staircaseRegMk_surjective (staircaseRegMk p)).choose_spec
    have h2 := hg_eq ((staircaseRegMk_surjective _).choose_spec.trans h1)
    exact h2.trans (hleft p)
  right_inv q := by
    obtain ⟨p, rfl⟩ := staircaseRegMk_surjective q
    have h1 := hg_eq (staircaseRegMk_surjective (staircaseRegMk p)).choose_spec
    have h2 := hf_eq ((staircaseRegMk_surjective _).choose_spec.trans h1)
    exact h2.trans (hright p)
  continuous_toFun := by
    rw [isQuotientMap_staircaseRegMk.continuous_iff]
    have hcomp : ((fun q ↦ staircaseRegMk (f (staircaseRegMk_surjective q).choose)) ∘
        staircaseRegMk) = fun p ↦ staircaseRegMk (f p) :=
      funext fun p ↦ hf_eq (staircaseRegMk_surjective (staircaseRegMk p)).choose_spec
    rwa [hcomp]
  continuous_invFun := by
    rw [isQuotientMap_staircaseRegMk.continuous_iff]
    have hcomp : ((fun q ↦ staircaseRegMk (g (staircaseRegMk_surjective q).choose)) ∘
        staircaseRegMk) = fun p ↦ staircaseRegMk (g p) :=
      funext fun p ↦ hg_eq (staircaseRegMk_surjective (staircaseRegMk p)).choose_spec
    rwa [hcomp]

@[simp] theorem liftRegHomeo_apply_mk {f g : StaircaseRegPt → StaircaseRegPt}
    {hf_eq hg_eq hf_cont hg_cont hleft hright} (p : StaircaseRegPt) :
    liftRegHomeo f g hf_eq hg_eq hf_cont hg_cont hleft hright (staircaseRegMk p) =
      staircaseRegMk (f p) :=
  hf_eq (staircaseRegMk_surjective (staircaseRegMk p)).choose_spec

lemma continuous_regPt_mk {α : Type*} [TopologicalSpace α]
    {fn : α → ℤ} {fx fy : α → ℝ}
    (hfn : Continuous fn) (hfx : Continuous fx) (hfy : Continuous fy)
    (hxmem : ∀ a, fx a ∈ Set.Icc (0 : ℝ) 2) (hymem : ∀ a, fy a ∈ Set.Icc (0 : ℝ) 1)
    (hnv : ∀ a, ¬ isStaircaseVertexPt (fn a, ⟨fx a, hxmem a⟩, ⟨fy a, hymem a⟩)) :
    Continuous (fun a ↦ staircaseRegMk
      ⟨(fn a, ⟨fx a, hxmem a⟩, ⟨fy a, hymem a⟩), hnv a⟩) :=
  isQuotientMap_staircaseRegMk.continuous.comp
    ((hfn.prodMk ((hfx.subtype_mk hxmem).prodMk (hfy.subtype_mk hymem))).subtype_mk hnv)

lemma mk_rel_reg' {p q : StaircaseRegPt}
    (h : (p.1.1 = q.1.1 ∧ p.1.2.1.1 = 0 ∧ q.1.2.1.1 = 2 ∧ p.1.2.2 = q.1.2.2) ∨
      (p.1.2.2.1 = 1 ∧ q.1.2.2.1 = 0 ∧ p.1.2.1.1 ≤ 1 ∧ q.1.1 = p.1.1 + 1 ∧
        q.1.2.1.1 = p.1.2.1.1 + 1) ∨
      (p.1.2.2.1 = 1 ∧ q.1.2.2.1 = 0 ∧ 1 ≤ p.1.2.1.1 ∧ q.1.1 = p.1.1 - 1 ∧
        q.1.2.1.1 = p.1.2.1.1 - 1)) :
    staircaseRegMk p = staircaseRegMk q :=
  mk_rel_reg (generalizedStaircaseRel_iff.mpr h)

/-! ### 6. Generator 1: Central Involution (`-I₂`) -/

private def negOneRaw (p : StaircaseRegPt) : StaircaseRegPt :=
  if h : p.1.2.1.1 ≤ 1 then
    ⟨(p.1.1, ⟨1 - p.1.2.1.1, by linarith [p.1.2.1.2.1], by linarith [p.1.2.1.2.1]⟩,
      ⟨1 - p.1.2.2.1, by linarith [p.1.2.2.2.2], by linarith [p.1.2.2.2.1]⟩),
      fun ⟨hx, hy⟩ ↦ p.2 ⟨by
        rcases hx with h1 | h1 | h1
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inl (by linarith)
        · linarith [p.1.2.1.2.1],
        by rcases hy with h1 | h1
           · exact Or.inr (by linarith)
           · exact Or.inl (by linarith)⟩⟩
  else
    ⟨(p.1.1, ⟨3 - p.1.2.1.1, by linarith [p.1.2.1.2.2], by linarith⟩,
      ⟨1 - p.1.2.2.1, by linarith [p.1.2.2.2.2], by linarith [p.1.2.2.2.1]⟩),
      fun ⟨hx, hy⟩ ↦ p.2 ⟨by
        rcases hx with h1 | h1 | h1
        · linarith [p.1.2.1.2.2]
        · exact Or.inr (Or.inr (by linarith))
        · exact Or.inr (Or.inl (by linarith)),
        by rcases hy with h1 | h1
           · exact Or.inr (by linarith)
           · exact Or.inl (by linarith)⟩⟩

private lemma negOneRaw_mk_eq {p q : StaircaseRegPt} (h : staircaseRegMk p = staircaseRegMk q) :
    staircaseRegMk (negOneRaw p) = staircaseRegMk (negOneRaw q) := by
  have hrel : ∀ {a b : StaircaseRegPt}, generalizedStaircaseRel a.1 b.1 →
      staircaseRegMk (negOneRaw a) = staircaseRegMk (negOneRaw b) := by
    intro a b hr
    rcases generalizedStaircaseRel_iff.mp hr with
      ⟨h1, h0, h2, hy⟩ | ⟨ha1, hb0, hxle, h1, hx⟩ | ⟨ha1, hb0, hxge, h1, hx⟩
    · have hy' := congrArg Subtype.val hy
      unfold negOneRaw; split_ifs with ha hb
      · linarith
      · congr 1; apply Subtype.ext
        exact spt_ext h1 (by dsimp only; linarith) (by dsimp only; linarith)
      · linarith
      · linarith
    · have hxa : a.1.2.1.1 ≠ 0 := fun h0 ↦ a.2 ⟨Or.inl h0, Or.inr ha1⟩
      have hxb : a.1.2.1.1 ≠ 1 := fun h1' ↦ a.2 ⟨Or.inr (Or.inl h1'), Or.inr ha1⟩
      have hagt : 0 < a.1.2.1.1 := lt_of_le_of_ne a.1.2.1.2.1 hxa.symm
      unfold negOneRaw; split_ifs with ha hb
      · linarith
      · symm
        exact mk_rel_reg' (Or.inr (Or.inr ⟨by dsimp only; linarith, by dsimp only; linarith,
          by dsimp only; linarith, by dsimp only; omega, by dsimp only; linarith⟩))
      · linarith
      · linarith
    · have hxa : a.1.2.1.1 ≠ 1 := fun h1' ↦ a.2 ⟨Or.inr (Or.inl h1'), Or.inr ha1⟩
      have hagt : 1 < a.1.2.1.1 := lt_of_le_of_ne hxge hxa.symm
      unfold negOneRaw; split_ifs with ha hb
      · linarith
      · linarith
      · symm
        exact mk_rel_reg' (Or.inr (Or.inl ⟨by dsimp only; linarith, by dsimp only; linarith,
          by dsimp only; linarith, by dsimp only; omega, by dsimp only; linarith⟩))
      · linarith [a.1.2.1.2.2]
  rcases staircaseRegMk_eq_iff.mp h with heq | hr | hr
  · rw [Subtype.ext heq]
  · exact hrel hr
  · exact (hrel hr).symm

private lemma continuous_negOneRaw_mk : Continuous (fun p : StaircaseRegPt ↦
    staircaseRegMk (negOneRaw p)) := by
  refine continuous_of_closed_le_ge (ψ := fun _ ↦ (1 : ℝ)) regPt_cont_x continuous_const ?_ ?_
  · have heq : (fun p : {p : StaircaseRegPt // p.1.2.1.1 ≤ 1} ↦
        staircaseRegMk (negOneRaw p.1)) = fun p ↦ staircaseRegMk
        ⟨(p.1.1.1, ⟨1 - p.1.1.2.1.1, by linarith [p.2], by linarith [p.1.1.2.1.2.1]⟩,
          ⟨1 - p.1.1.2.2.1, by linarith [p.1.1.2.2.2.2], by linarith [p.1.1.2.2.2.1]⟩),
          fun ⟨hx, hy⟩ ↦ p.1.2 ⟨by
            rcases hx with h | h | h
            · exact Or.inr (Or.inl (by linarith))
            · exact Or.inl (by linarith)
            · linarith [p.1.1.2.1.2.1],
            by rcases hy with h | h
               · exact Or.inr (by linarith)
               · exact Or.inl (by linarith)⟩⟩ := by
      ext p; unfold negOneRaw; split_ifs with h
      · rfl
      · exact absurd p.2 h
    rw [heq]
    exact continuous_regPt_mk (regPt_cont_fst.comp continuous_subtype_val)
      (continuous_const.sub (regPt_cont_x.comp continuous_subtype_val))
      (continuous_const.sub (regPt_cont_y.comp continuous_subtype_val)) _ _ _
  · have heq : (fun p : {p : StaircaseRegPt // 1 ≤ p.1.2.1.1} ↦
        staircaseRegMk (negOneRaw p.1)) = fun p ↦ staircaseRegMk
        ⟨(p.1.1.1, ⟨3 - p.1.1.2.1.1, by linarith [p.1.1.2.1.2.2], by linarith [p.2]⟩,
          ⟨1 - p.1.1.2.2.1, by linarith [p.1.1.2.2.2.2], by linarith [p.1.1.2.2.2.1]⟩),
          fun ⟨hx, hy⟩ ↦ p.1.2 ⟨by
            rcases hx with h | h | h
            · linarith [p.1.1.2.1.2.2]
            · exact Or.inr (Or.inr (by linarith))
            · exact Or.inr (Or.inl (by linarith)),
            by rcases hy with h | h
               · exact Or.inr (by linarith)
               · exact Or.inl (by linarith)⟩⟩ := by
      funext p; unfold negOneRaw; split_ifs with h
      · exact mk_rel_reg' (Or.inl ⟨rfl, by dsimp only; linarith [p.2],
          by dsimp only; linarith [p.2], rfl⟩)
      · rfl
    rw [heq]
    exact continuous_regPt_mk (regPt_cont_fst.comp continuous_subtype_val)
      (continuous_const.sub (regPt_cont_x.comp continuous_subtype_val))
      (continuous_const.sub (regPt_cont_y.comp continuous_subtype_val)) _ _ _

private lemma negOneRaw_invol (p : StaircaseRegPt) :
    staircaseRegMk (negOneRaw (negOneRaw p)) = staircaseRegMk p := by
  unfold negOneRaw; split_ifs with h1 h2 h3
  · congr 1; apply Subtype.ext
    exact spt_ext rfl (by dsimp only; linarith) (by dsimp only; linarith)
  · dsimp only at h2; linarith [p.1.2.1.2.1]
  · dsimp only at h3
    have hx2 : p.1.2.1.1 = 2 := by linarith [p.1.2.1.2.2]
    exact mk_rel_reg' (Or.inl ⟨rfl, by dsimp only; linarith, hx2,
      Subtype.ext (by dsimp only; linarith)⟩)
  · congr 1; apply Subtype.ext
    exact spt_ext rfl (by dsimp only; linarith) (by dsimp only; linarith)

/-- Central involution homeomorphism on `InfiniteStaircaseRegular` with linear derivative `-I₂`.
-/
def hooperNegOneHomeo : InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular :=
  liftRegHomeo negOneRaw negOneRaw negOneRaw_mk_eq negOneRaw_mk_eq
    continuous_negOneRaw_mk continuous_negOneRaw_mk negOneRaw_invol negOneRaw_invol

private lemma hooperNegOneHomeo_apply_mk (p : StaircaseRegPt) :
    hooperNegOneHomeo (staircaseRegMk p) = staircaseRegMk (negOneRaw p) :=
  liftRegHomeo_apply_mk p

theorem hooperNegOneHomeo_apply_mk_left {n : ℤ} {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hreg1 : ¬ ((x = 0 ∨ x = 1 ∨ x = 2) ∧ (y = 0 ∨ y = 1)))
    (hreg2 : ¬ ((1 - x = 0 ∨ 1 - x = 1 ∨ 1 - x = 2) ∧ (1 - y = 0 ∨ 1 - y = 1))) :
    hooperNegOneHomeo (staircaseRegMk ⟨(n, ⟨x, hx.1, hx.2.trans (by norm_num)⟩, ⟨y, hy⟩), hreg1⟩) =
      staircaseRegMk ⟨(n, ⟨1 - x, by linarith [hx.2], by linarith [hx.1]⟩,
        ⟨1 - y, by linarith [hy.2], by linarith [hy.1]⟩), hreg2⟩ := by
  rw [hooperNegOneHomeo_apply_mk]
  congr 1; apply Subtype.ext
  simp [negOneRaw, hx.2]

@[simp] theorem hooperNegOneHomeo_invol (q : InfiniteStaircaseRegular) :
    hooperNegOneHomeo (hooperNegOneHomeo q) = q := by
  obtain ⟨p, rfl⟩ := staircaseRegMk_surjective q
  rw [hooperNegOneHomeo_apply_mk, hooperNegOneHomeo_apply_mk, negOneRaw_invol]

theorem hooperNegOneHomeo_mem_hSeam_iff (q : InfiniteStaircaseRegular) :
    hooperNegOneHomeo q ∈ staircaseHSeam ↔ q ∈ staircaseHSeam := by
  have hfwd : ∀ r : InfiniteStaircaseRegular, r ∈ staircaseHSeam →
      hooperNegOneHomeo r ∈ staircaseHSeam := by
    rintro _ ⟨p, rfl, hy⟩
    refine ⟨negOneRaw p, (hooperNegOneHomeo_apply_mk p).symm, ?_⟩
    unfold negOneRaw; split_ifs <;>
      (rcases hy with h | h; · exact Or.inr (by dsimp only; linarith)
       · exact Or.inl (by dsimp only; linarith))
  exact ⟨fun h ↦ by simpa [hooperNegOneHomeo_invol] using hfwd _ h, hfwd q⟩

theorem isAffine_hooperNegOneHomeo {lam : ℝ} (hlam : 2 ≤ lam) :
    IsAffineOneFormHomeomorph (lambdaStaircaseSurface lam hlam).form
      (transportRegularHomeo lam hlam hooperNegOneHomeo)
      (Matrix.SpecialLinearGroup.mapGL ℝ (-1 : Matrix.SpecialLinearGroup (Fin 2) ℝ)) := by
  let r := lambdaStaircaseRoot lam
  have hM : (Matrix.SpecialLinearGroup.mapGL ℝ (-1 : Matrix.SpecialLinearGroup (Fin 2) ℝ)).val =
      Matrix.of ![![-1, 0], ![0, -1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine isAffine_of_halfStep hlam hooperNegOneHomeo _ (fun n ↦ ?_) (fun n ↦ ?_)
  · refine ⟨n, ![r ^ (2 * n), lambdaStepHeight lam n], ?_, fun p h1 hx hy ↦ ?_⟩
    · rintro _ ⟨_, ⟨p, rfl, h1, hx, hy⟩, rfl⟩
      rw [hooperNegOneHomeo_apply_mk, mem_lambdaChartInt_source_iff]
      unfold negOneRaw; split_ifs with h
      · exact ⟨h1, ⟨by dsimp only; linarith [hx.2], by dsimp only; linarith [hx.1]⟩,
          ⟨by dsimp only; linarith [hy.2], by dsimp only; linarith [hy.1]⟩⟩
      · linarith [hx.2]
    · rw [hooperNegOneHomeo_apply_mk]
      have hle : p.1.2.1.1 ≤ 1 := hx.2.le
      have h1' : (negOneRaw p).1.1 = n := by simp only [negOneRaw, hle, ↓reduceDIte]; exact h1
      have hx' : (negOneRaw p).1.2.1.1 ∈ Set.Ioo (0 : ℝ) 2 := by
        simp only [negOneRaw, hle, ↓reduceDIte]
        exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hy' : (negOneRaw p).1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1 := by
        simp only [negOneRaw, hle, ↓reduceDIte]
        exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [lambdaChartInt_apply_mk hlam n h1' hx' hy',
        lambdaChartInt_apply_mk hlam n h1 ⟨hx.1, hx.2.trans one_lt_two⟩ hy]
      have hxval : (negOneRaw p).1.2.1.1 = 1 - p.1.2.1.1 := by
        simp only [negOneRaw, hle, ↓reduceDIte]
      have hyval : (negOneRaw p).1.2.2.1 = 1 - p.1.2.2.1 := by
        simp only [negOneRaw, hle, ↓reduceDIte]
      rw [hxval, hyval, hM]
      apply Complex.ext
      · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero, vecToComplex_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          complexToVec_apply, lambdaStaircaseStepX_eq, r]
        split_ifs <;> linarith [hx.1, hx.2]
      · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
          zero_add, vecToComplex_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, complexToVec_apply]
        ring
  · refine ⟨n, ![2 * r ^ (2 * n) + r ^ (2 * n - 2), lambdaStepHeight lam n], ?_,
        fun p h1 hx hy ↦ ?_⟩
    · rintro _ ⟨_, ⟨p, rfl, h1, hx, hy⟩, rfl⟩
      rw [hooperNegOneHomeo_apply_mk, mem_lambdaChartInt_source_iff]
      unfold negOneRaw; split_ifs with h
      · linarith [hx.1]
      · exact ⟨h1, ⟨by dsimp only; linarith [hx.2], by dsimp only; linarith [hx.1]⟩,
          ⟨by dsimp only; linarith [hy.2], by dsimp only; linarith [hy.1]⟩⟩
    · rw [hooperNegOneHomeo_apply_mk]
      have hgt : ¬ p.1.2.1.1 ≤ 1 := not_le.mpr hx.1
      have h1' : (negOneRaw p).1.1 = n := by simp only [negOneRaw, hgt, ↓reduceDIte]; exact h1
      have hx' : (negOneRaw p).1.2.1.1 ∈ Set.Ioo (0 : ℝ) 2 := by
        simp only [negOneRaw, hgt, ↓reduceDIte]
        exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hy' : (negOneRaw p).1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1 := by
        simp only [negOneRaw, hgt, ↓reduceDIte]
        exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [lambdaChartInt_apply_mk hlam n h1' hx' hy',
        lambdaChartInt_apply_mk hlam n h1 ⟨zero_lt_one.trans hx.1, hx.2⟩ hy]
      have hxval : (negOneRaw p).1.2.1.1 = 3 - p.1.2.1.1 := by
        simp only [negOneRaw, hgt, ↓reduceDIte]
      have hyval : (negOneRaw p).1.2.2.1 = 1 - p.1.2.2.1 := by
        simp only [negOneRaw, hgt, ↓reduceDIte]
      rw [hxval, hyval, hM]
      apply Complex.ext
      · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero, vecToComplex_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          complexToVec_apply, lambdaStaircaseStepX_eq, r]
        split_ifs <;> linarith [hx.1, hx.2]
      · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
          zero_add, vecToComplex_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, complexToVec_apply]
        ring

end PaperLib.Dynamics
