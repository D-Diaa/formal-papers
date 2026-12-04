/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.IntrinsicVolume.SubmersionFiber
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# Riemannian Submersion Coarea / Fubini Integration Formula

Establishes the block-triangular Riemannian Jacobian factorization in adapted submersion product
charts and proves the Riemannian submersion coarea / Fubini integration formula
`∫_M φ dV_M = ∫_B (∫_{Z_b} φ dV_{Z_b}) dV_B` for lower Lebesgue integrals and Bochner integrals
of continuous functions under standard Lean axioms.

## Main declarations

- `PaperLib.IsRiemannianSubmersion.lintegral_eq_lintegral_fiber`: Riemannian submersion coarea /
  Fubini formula `∫⁻ x, ψ x dV_M = ∫⁻ b, (∫⁻ z : Z_b, ψ z dV_{Z_b}) dV_B` for measurable functions
  `ψ : M → ℝ≥0∞`.
- `PaperLib.IsRiemannianSubmersion.integral_eq_integral_fiber`: Riemannian submersion coarea /
  Fubini formula `∫ x, φ x dV_M = ∫ b, (∫ z : Z_b, φ z dV_{Z_b}) dV_B` for continuous functions
  `φ : M → ℝ`.
-/

public section

noncomputable section

open Bundle (ContMDiffRiemannianMetric RiemannianBundle)
open FiberBundle Filter MeasureTheory Module Set TauCeti Topology
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold Matrix

namespace PaperLib.IsRiemannianSubmersion

section CoareaIntegration

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [hT2M : T2Space M]
  [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B] [CompactSpace B] [T2Space B]
  [MeasurableSpace B] [BorelSpace B]
  [IsManifold J ∞ B]
  [RiemannianBundle (fun y : B ↦ TangentSpace J y)]
  [hRiemB : IsContMDiffRiemannianBundle J ∞ F (fun y : B ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle F (fun y : B ↦ TangentSpace J y)]
  {p : M → B}

/-- Product of standard coordinate Haar measures on `(Fin N → ℝ) × (Fin m → ℝ)` equals the Haar
measure of the direct-sum basis `(Pi.basisFun ℝ (Fin N)).prod (Pi.basisFun ℝ (Fin m))`. -/
private theorem prod_addHaar_pi_basisFun (N m : ℕ) :
    (Pi.basisFun ℝ (Fin N)).addHaar.prod (Pi.basisFun ℝ (Fin m)).addHaar =
      ((Pi.basisFun ℝ (Fin N)).prod (Pi.basisFun ℝ (Fin m))).addHaar := by
  let bV := Pi.basisFun ℝ (Fin N)
  let bH := Pi.basisFun ℝ (Fin m)
  let bVH := bV.prod bH
  symm
  change bVH.addHaar = bV.addHaar.prod bH.addHaar
  rw [Module.Basis.addHaar_eq_iff bVH]
  have hpar : (bVH.parallelepiped : Set ((Fin N → ℝ) × (Fin m → ℝ))) =
      (bV.parallelepiped : Set (Fin N → ℝ)) ×ˢ (bH.parallelepiped : Set (Fin m → ℝ)) := by
    ext ⟨w, u⟩
    simp only [Module.Basis.coe_parallelepiped, mem_parallelepiped_iff, bVH, Set.mem_prod]
    constructor
    · rintro ⟨t, ht, hwu⟩
      rw [Fintype.sum_sum_type] at hwu
      simp only [Module.Basis.prod_apply, LinearMap.coe_inl, LinearMap.coe_inr,
        Prod.smul_def] at hwu
      refine ⟨⟨fun i ↦ t (Sum.inl i), ⟨fun i ↦ ht.1 _, fun i ↦ ht.2 _⟩, ?_⟩,
        ⟨fun α ↦ t (Sum.inr α), ⟨fun α ↦ ht.1 _, fun α ↦ ht.2 _⟩, ?_⟩⟩
      · simpa [Prod.fst_sum] using congrArg Prod.fst hwu
      · simpa [Prod.snd_sum] using congrArg Prod.snd hwu
    · rintro ⟨⟨t₁, ht₁, rfl⟩, ⟨t₂, ht₂, rfl⟩⟩
      refine ⟨Sum.elim t₁ t₂, ⟨Sum.rec ht₁.1 ht₂.1, Sum.rec ht₁.2 ht₂.2⟩, ?_⟩
      rw [Fintype.sum_sum_type]
      apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  simp [hpar, Measure.prod_prod, bV.addHaar_self, bH.addHaar_self]

omit [CompactSpace M] hT2M [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B] hRiemB
  [IsContinuousRiemannianBundle F (fun y : B ↦ TangentSpace J y)] in
/-- Block-triangular Gram determinant factorization for a submersion chart map `Φ` whose vertical
columns factor through the fiber inclusion `Z_b ↪ M` and whose horizontal columns project under
`dp` to the base chart columns. -/
private theorem riemannianJacobian_submersionChart (h : IsRiemannianSubmersion I J p)
    {b₀ : B} {U : TopologicalSpace.Opens B}
    (Ψ : let _ := fiberChartedSpace h b₀
      ({y : M // p y = b₀} × U) ≃ₘ^∞⟮(𝓘(ℝ,
        Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)).prod J, I⟯
        (⟨{y : M | p y ∈ U}, U.2.preimage h.isSubmersion.contMDiff.continuous⟩ :
          TopologicalSpace.Opens M))
    (hΨp : ∀ (z : {y : M // p y = b₀}) (b : U), p (Ψ (z, b)).1 = b.1)
    (eV : let _ := fiberChartedSpace h b₀
      PartialDiffeomorph
        (𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ))
        (𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ))
        (Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)
        {y : M // p y = b₀} 1)
    (eH : PartialDiffeomorph (𝓘(ℝ, Fin (Module.finrank ℝ F) → ℝ)) J
      (Fin (Module.finrank ℝ F) → ℝ) B 1)
    (heHU : eH.target ⊆ U.1)
    (Φ : PartialDiffeomorph
      (𝓘(ℝ, (Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ) ×
        (Fin (Module.finrank ℝ F) → ℝ))) I
      ((Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ) × (Fin (Module.finrank ℝ F) → ℝ)) M 1)
    (hΦ_src : Φ.source = eV.source ×ˢ eH.source)
    (hΦ_eq : ∀ w ∈ eV.source, ∀ (u : Fin (Module.finrank ℝ F) → ℝ) (hu : u ∈ eH.source),
      Φ (w, u) = (Ψ (eV w, ⟨eH u, heHU (eH.map_source hu)⟩)).1)
    {w : Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ} (hw : w ∈ eV.source)
    {u : Fin (Module.finrank ℝ F) → ℝ} (hu : u ∈ eH.source) :
    let _ := fiberChartedSpace h (eH u)
    let _ := isManifold_fiber h (eH u)
    let K := 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)
    let bV := Pi.basisFun ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ F))
    let bH := Pi.basisFun ℝ (Fin (Module.finrank ℝ F))
    let bVH := bV.prod bH
    let ΦV : (Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ) → {y : M // p y = eH u} :=
      fun w' ↦ ⟨(Ψ (eV w', ⟨eH u, heHU (eH.map_source hu)⟩)).1, hΨp _ _⟩
    TauCeti.riemannianJacobian (I := I) bVH Φ (w, u) =
      TauCeti.riemannianJacobian (I := K) bV
        (TauCeti.WithMetric.toWithMetric (fiberMetric h (eH u)) ∘ ΦV) w *
      TauCeti.riemannianJacobian (I := J) bH eH u := by
  dsimp only
  let _ := fiberChartedSpace h b₀
  have _ := isManifold_fiber h b₀
  let _ := fiberChartedSpace h (eH u)
  have _ := isManifold_fiber h (eH u)
  let K := 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)
  let N := Module.finrank ℝ E - Module.finrank ℝ F
  let m := Module.finrank ℝ F
  let bV := Pi.basisFun ℝ (Fin N)
  let bH := Pi.basisFun ℝ (Fin m)
  let bVH := bV.prod bH
  let b : B := eH u
  let hbU : b ∈ U := heHU (eH.map_source hu)
  let ΦV : (Fin N → ℝ) → {y : M // p y = b} :=
    fun w' ↦ ⟨(Ψ (eV w', ⟨b, hbU⟩)).1, hΨp _ _⟩
  let x : M := Φ (w, u)
  have hx_eq : x = (ΦV w).1 := hΦ_eq w hw u hu
  have hΦ_src_mem : (w, u) ∈ Φ.source := hΦ_src ▸ ⟨hw, hu⟩
  have hΦ_md : MDifferentiableAt (𝓘(ℝ, (Fin N → ℝ) × (Fin m → ℝ))) I Φ (w, u) :=
    (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hΦ_src_mem)).mdifferentiableAt
      one_ne_zero
  have hΦV_contMDiffAt : ContMDiffAt K K 1 ΦV w := by
    have himm := ((isSmoothEmbedding_fiberVal h b).of_le
      (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).isImmersion
    have h1 : ContMDiffAt (K.prod J) I 1
        (fun q : {y : M // p y = b₀} × U ↦ (Ψ q).1) (eV w, ⟨b, hbU⟩) :=
      ((contMDiff_subtype_val.comp Ψ.contMDiff).of_le
        (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).contMDiffAt
    have h2 : ContMDiffAt K (K.prod J) 1 (fun w' : Fin N → ℝ ↦ (eV w', (⟨b, hbU⟩ : U))) w :=
      (eV.contMDiffOn_toFun.contMDiffAt (eV.open_source.mem_nhds hw)).prodMk contMDiffAt_const
    have hcomp := h1.comp w h2
    exact (ContMDiffAt.iff_comp_isImmersionAtOfComplement (n := 1)
      (himm.isImmersionOfComplement_complement.isImmersionAt (ΦV w))).2
        ⟨((isSmoothEmbedding_fiberVal h b).isEmbedding.continuousAt_iff).2 hcomp.continuousAt,
          hcomp⟩
  have hΦV_md : MDifferentiableAt K K ΦV w := hΦV_contMDiffAt.mdifferentiableAt one_ne_zero
  -- Vertical tangent columns factor through `Subtype.val : Z_b → M`
  have hcol_V (i : Fin N) :
      mfderiv (𝓘(ℝ, (Fin N → ℝ) × (Fin m → ℝ))) I Φ (w, u) (bVH (Sum.inl i)) =
        mfderiv K I (Subtype.val : {y : M // p y = b} → M) (ΦV w)
          (mfderiv K K ΦV w (bV i)) := by
    have hslice : (fun w' : Fin N → ℝ ↦ Φ (w', u)) =ᶠ[𝓝 w]
        (Subtype.val : {y : M // p y = b} → M) ∘ ΦV := by
      filter_upwards [eV.open_source.mem_nhds hw] with w' hw'
      exact hΦ_eq w' hw' u hu
    have hleft : mfderiv (𝓘(ℝ, (Fin N → ℝ) × (Fin m → ℝ))) I Φ (w, u) (bVH (Sum.inl i)) =
        mfderiv K I (fun w' : Fin N → ℝ ↦ Φ (w', u)) w (bV i) := by
      have hinl : HasMFDerivAt K (𝓘(ℝ, (Fin N → ℝ) × (Fin m → ℝ)))
          (fun w' : Fin N → ℝ ↦ (w', u)) w
          (ContinuousLinearMap.inl ℝ (Fin N → ℝ) (Fin m → ℝ)) := by
        have h1 := ((hasFDerivAt_id (𝕜 := ℝ) w).prodMk (hasFDerivAt_const u w)).hasMFDerivAt
        have h2 : (ContinuousLinearMap.id ℝ (Fin N → ℝ)).prod 0 =
            ContinuousLinearMap.inl ℝ (Fin N → ℝ) (Fin m → ℝ) := by
          ext <;> simp
        exact h2 ▸ h1
      have hcomp_mf : mfderiv K I (fun w' : Fin N → ℝ ↦ Φ (w', u)) w =
          (mfderiv (𝓘(ℝ, (Fin N → ℝ) × (Fin m → ℝ))) I Φ (w, u)).comp
            (ContinuousLinearMap.inl ℝ (Fin N → ℝ) (Fin m → ℝ)) :=
        (hΦ_md.hasMFDerivAt.comp w hinl).mfderiv
      have hval_bVH : (bVH (Sum.inl i) : (Fin N → ℝ) × (Fin m → ℝ)) =
          ContinuousLinearMap.inl ℝ (Fin N → ℝ) (Fin m → ℝ) (bV i) := by
        simp [bVH]
      rw [hval_bVH]
      exact (congrArg (fun L ↦ L (bV i)) hcomp_mf).symm
    rw [hleft, hslice.mfderiv_eq]
    have hval_md : MDifferentiableAt K I (Subtype.val : {y : M // p y = b} → M) (ΦV w) :=
      ((isSmoothEmbedding_fiberVal h b).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
    exact congrArg (fun L ↦ L (bV i)) (mfderiv_comp w hval_md hΦV_md)
  -- Horizontal tangent columns project under `dp` onto the base chart columns
  have hcol_H (α : Fin m) :
      mfderiv I J p x (mfderiv (𝓘(ℝ, (Fin N → ℝ) × (Fin m → ℝ))) I Φ (w, u)
        (bVH (Sum.inr α))) = mfderiv (𝓘(ℝ, Fin m → ℝ)) J eH u (bH α) := by
    have hproj : (fun u' : Fin m → ℝ ↦ p (Φ (w, u'))) =ᶠ[𝓝 u] eH := by
      filter_upwards [eH.open_source.mem_nhds hu] with u' hu'
      rw [hΦ_eq w hw u' hu', hΨp]
    have hinr : HasMFDerivAt (𝓘(ℝ, Fin m → ℝ)) (𝓘(ℝ, (Fin N → ℝ) × (Fin m → ℝ)))
        (fun u' : Fin m → ℝ ↦ (w, u')) u
        (ContinuousLinearMap.inr ℝ (Fin N → ℝ) (Fin m → ℝ)) := by
      have h1 := ((hasFDerivAt_const w u).prodMk (hasFDerivAt_id (𝕜 := ℝ) u)).hasMFDerivAt
      have h2 : (0 : (Fin m → ℝ) →L[ℝ] (Fin N → ℝ)).prod
          (ContinuousLinearMap.id ℝ (Fin m → ℝ)) =
          ContinuousLinearMap.inr ℝ (Fin N → ℝ) (Fin m → ℝ) := by
        ext <;> simp
      exact h2 ▸ h1
    have hright : mfderiv (𝓘(ℝ, (Fin N → ℝ) × (Fin m → ℝ))) I Φ (w, u) (bVH (Sum.inr α)) =
        mfderiv (𝓘(ℝ, Fin m → ℝ)) I (fun u' : Fin m → ℝ ↦ Φ (w, u')) u (bH α) := by
      have hcomp_mf : mfderiv (𝓘(ℝ, Fin m → ℝ)) I (fun u' : Fin m → ℝ ↦ Φ (w, u')) u =
          (mfderiv (𝓘(ℝ, (Fin N → ℝ) × (Fin m → ℝ))) I Φ (w, u)).comp
            (ContinuousLinearMap.inr ℝ (Fin N → ℝ) (Fin m → ℝ)) :=
        (hΦ_md.hasMFDerivAt.comp u hinr).mfderiv
      have hval_bVH : (bVH (Sum.inr α) : (Fin N → ℝ) × (Fin m → ℝ)) =
          ContinuousLinearMap.inr ℝ (Fin N → ℝ) (Fin m → ℝ) (bH α) := by
        simp [bVH]
      rw [hval_bVH]
      exact (congrArg (fun L ↦ L (bH α)) hcomp_mf).symm
    have hproj_mf : mfderiv (𝓘(ℝ, Fin m → ℝ)) J (fun u' : Fin m → ℝ ↦ p (Φ (w, u'))) u =
        mfderiv (𝓘(ℝ, Fin m → ℝ)) J eH u := hproj.mfderiv_eq
    have hcomp_md : MDifferentiableAt (𝓘(ℝ, Fin m → ℝ)) I (fun u' : Fin m → ℝ ↦ Φ (w, u')) u :=
      hΦ_md.comp u hinr.mdifferentiableAt
    rw [hright, ← hproj_mf]
    have hcomp_chain := congrArg (fun L ↦ L (bH α))
      (mfderiv_comp u (h.isSubmersion.contMDiff.mdifferentiable (by simp) _) hcomp_md)
    exact hcomp_chain.symm
  -- Vertical columns form a basis of `ker (dp_x)`
  have hV_lin : LinearIndependent ℝ
      (fun i : Fin N ↦ mfderiv (𝓘(ℝ, (Fin N → ℝ) × (Fin m → ℝ))) I Φ (w, u)
        (bVH (Sum.inl i))) := by
    have hΦ_inj : Function.Injective
        (mfderiv (𝓘(ℝ, (Fin N → ℝ) × (Fin m → ℝ))) I Φ (w, u)) :=
      ((Φ.isLocalDiffeomorphAt (𝓘(ℝ, (Fin N → ℝ) × (Fin m → ℝ))) I 1 hΦ_src_mem
        ).isInvertible_mfderiv one_ne_zero).injective
    exact (bVH.linearIndependent.comp Sum.inl Sum.inl_injective).map' _
      (LinearMap.ker_eq_bot.mpr hΦ_inj)
  have hV_mem_ker (i : Fin N) :
      mfderiv (𝓘(ℝ, (Fin N → ℝ) × (Fin m → ℝ))) I Φ (w, u) (bVH (Sum.inl i)) ∈
        (mfderiv I J p x).ker := by
    rw [hcol_V i, hx_eq, ← range_mfderiv_fiberVal h b (ΦV w)]
    exact ⟨mfderiv K K ΦV w (bV i), rfl⟩
  have hdim_ker : Module.finrank ℝ (mfderiv I J p x).ker = N := by
    have hsurj : Function.Surjective (mfderiv I J p x) :=
      h.isSubmersion.surjective_mfderiv (by simp) x
    have hrk := LinearMap.finrank_range_add_finrank_ker (mfderiv I J p x).toLinearMap
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrk
    have hF : Module.finrank ℝ (TangentSpace J (p x)) = m := rfl
    have hE : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
    omega
  let vKer : Fin N → (mfderiv I J p x).ker := fun i ↦
    ⟨mfderiv (𝓘(ℝ, (Fin N → ℝ) × (Fin m → ℝ))) I Φ (w, u) (bVH (Sum.inl i)), hV_mem_ker i⟩
  have hvKer_lin : LinearIndependent ℝ vKer :=
    (LinearIndependent.of_comp (mfderiv I J p x).ker.subtype hV_lin)
  let bKer : Module.Basis (Fin N) ℝ (mfderiv I J p x).ker :=
    Module.Basis.mk hvKer_lin
      (Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card hvKer_lin, Fintype.card_fin, hdim_ker])).ge
  -- Horizontal lifts of base chart columns
  have hpx_eq : p x = b := by rw [hx_eq, (ΦV w).2]
  let ξ : Fin m → TangentSpace I x := fun α ↦
    h.horizontalLift x (hpx_eq ▸ mfderiv (𝓘(ℝ, Fin m → ℝ)) J eH u (bH α))
  -- Each horizontal column differs from `ξ α` by an element of `ker (dp_x)`
  have hdiff_ker (α : Fin m) :
      mfderiv (𝓘(ℝ, (Fin N → ℝ) × (Fin m → ℝ))) I Φ (w, u) (bVH (Sum.inr α)) - ξ α ∈
        (mfderiv I J p x).ker := by
    change (mfderiv I J p x)
      (mfderiv (𝓘(ℝ, (Fin N → ℝ) × (Fin m → ℝ))) I Φ (w, u) (bVH (Sum.inr α)) - ξ α) = 0
    rw [map_sub]
    have hc := hcol_H α
    have hL := h.mfderiv_horizontalLift x (hpx_eq ▸ mfderiv (𝓘(ℝ, Fin m → ℝ)) J eH u (bH α))
    dsimp only [ξ]
    rw [hc, hL]
    have heq_vec : (hpx_eq ▸ mfderiv (𝓘(ℝ, Fin m → ℝ)) J eH u (bH α) : TangentSpace J (p x)) =
        mfderiv (𝓘(ℝ, Fin m → ℝ)) J eH u (bH α) := by
      clear ξ hL hc
      revert hpx_eq
      generalize b = b'
      rintro rfl
      rfl
    exact sub_eq_zero.mpr heq_vec.symm
  let C : Matrix (Fin N) (Fin m) ℝ := Matrix.of fun i α ↦
    bKer.repr ⟨mfderiv (𝓘(ℝ, (Fin N → ℝ) × (Fin m → ℝ))) I Φ (w, u) (bVH (Sum.inr α)) - ξ α,
      hdiff_ker α⟩ i
  have hcol_H_exp (α : Fin m) :
      mfderiv (𝓘(ℝ, (Fin N → ℝ) × (Fin m → ℝ))) I Φ (w, u) (bVH (Sum.inr α)) =
        ξ α + ∑ i : Fin N, C i α •
          mfderiv (𝓘(ℝ, (Fin N → ℝ) × (Fin m → ℝ))) I Φ (w, u) (bVH (Sum.inl i)) := by
    have hrepr := bKer.sum_repr
      ⟨mfderiv (𝓘(ℝ, (Fin N → ℝ) × (Fin m → ℝ))) I Φ (w, u) (bVH (Sum.inr α)) - ξ α,
        hdiff_ker α⟩
    have hval := congrArg Subtype.val hrepr
    simp only [Submodule.coe_sum, Submodule.coe_smul, bKer, Module.Basis.coe_mk] at hval
    exact eq_add_of_sub_eq' hval.symm
  -- Gram matrix factorization via upper-unitriangular change of basis
  let A : Matrix (Fin N) (Fin N) ℝ := Matrix.gram ℝ (fun i : Fin N ↦
    mfderiv K K (TauCeti.WithMetric.toWithMetric (fiberMetric h b) ∘ ΦV) w (bV i))
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.gram ℝ (fun α : Fin m ↦
    mfderiv (𝓘(ℝ, Fin m → ℝ)) J eH u (bH α))
  let U_mat : Matrix (Fin N ⊕ Fin m) (Fin N ⊕ Fin m) ℝ := Matrix.fromBlocks 1 C 0 1
  have hA_eq (i j : Fin N) :
      ⟪mfderiv (𝓘(ℝ, (Fin N → ℝ) × (Fin m → ℝ))) I Φ (w, u) (bVH (Sum.inl i)),
        mfderiv (𝓘(ℝ, (Fin N → ℝ) × (Fin m → ℝ))) I Φ (w, u) (bVH (Sum.inl j))⟫_ℝ = A i j := by
    rw [hcol_V i, hcol_V j]
    have hcomp1 : mfderiv K K (TauCeti.WithMetric.toWithMetric (fiberMetric h b) ∘ ΦV) w =
        mfderiv K K ΦV w := by
      have h1 := mfderiv_comp w
        (TauCeti.WithMetric.hasMFDerivAt_toWithMetric
          (g := fiberMetric h b) (ΦV w)).mdifferentiableAt
        hΦV_md
      rw [TauCeti.WithMetric.mfderiv_toWithMetric] at h1
      ext v
      exact congrArg (fun L ↦ L v) h1
    simp only [A, Matrix.gram_apply, hcomp1, TauCeti.WithMetric.inner_def,
      TauCeti.WithMetric.mfderiv_ofWithMetric, Function.comp_apply]
    rw [fiberMetric_inner h b (ΦV w)]
    have hx_inner : ∀ {y₁ y₂ : M} (_ : y₁ = y₂) (v₁ v₂ : TangentSpace I y₂),
        @inner ℝ (TangentSpace I y₁) _ v₁ v₂ = @inner ℝ (TangentSpace I y₂) _ v₁ v₂ := by
      rintro y₁ _ rfl v₁ v₂; rfl
    exact hx_inner hx_eq _ _
  have hD_eq (α β : Fin m) : ⟪ξ α, ξ β⟫_ℝ = D α β := by
    dsimp only [ξ, D, Matrix.gram_apply]
    rw [(h.horizontalLift x).inner_map_map]
    have heq_inner : ∀ {b₁ b₂ : B} (hb : b₁ = b₂) (v₁ v₂ : TangentSpace J b₁),
        ⟪(hb ▸ v₁ : TangentSpace J b₂), (hb ▸ v₂ : TangentSpace J b₂)⟫_ℝ = ⟪v₁, v₂⟫_ℝ := by
      rintro b₁ _ rfl v₁ v₂; rfl
    exact heq_inner hpx_eq.symm _ _
  have hgram_fac :
      Matrix.gram ℝ (fun q ↦ mfderiv (𝓘(ℝ, (Fin N → ℝ) × (Fin m → ℝ))) I Φ (w, u) (bVH q)) =
        (U_mat)ᵀ * Matrix.fromBlocks A 0 0 D * U_mat := by
    have hRHS_blocks :
        (U_mat)ᵀ * Matrix.fromBlocks A 0 0 D * U_mat =
          Matrix.fromBlocks A (A * C) (Cᵀ * A) (Cᵀ * A * C + D) := by
      simp only [U_mat, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
        Matrix.transpose_one, Matrix.transpose_zero, Matrix.one_mul, Matrix.mul_one,
        Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    have horthR (i : Fin N) (β : Fin m) :
        ⟪mfderiv (𝓘(ℝ, (Fin N → ℝ) × (Fin m → ℝ))) I Φ (w, u) (bVH (Sum.inl i)), ξ β⟫_ℝ = 0 :=
      (mfderiv I J p x).ker.inner_right_of_mem_orthogonal (hV_mem_ker i)
        (h.horizontalLift_mem_orthogonal_ker x _)
    have horthL (α : Fin m) (j : Fin N) :
        ⟪ξ α, mfderiv (𝓘(ℝ, (Fin N → ℝ) × (Fin m → ℝ))) I Φ (w, u) (bVH (Sum.inl j))⟫_ℝ = 0 :=
      (mfderiv I J p x).ker.inner_left_of_mem_orthogonal (hV_mem_ker j)
        (h.horizontalLift_mem_orthogonal_ker x _)
    rw [hRHS_blocks]
    ext (i | α) (j | β)
    · simp [Matrix.gram_apply, hA_eq]
    · simp only [Matrix.gram_apply, Matrix.fromBlocks_apply₁₂, hcol_H_exp β, inner_add_right,
        inner_sum, real_inner_smul_right, horthR, hA_eq, zero_add, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    · simp only [Matrix.gram_apply, Matrix.fromBlocks_apply₂₁, hcol_H_exp α, inner_add_left,
        sum_inner, real_inner_smul_left, horthL, hA_eq, zero_add, Matrix.mul_apply,
        Matrix.transpose_apply]
    · simp only [Matrix.gram_apply, Matrix.fromBlocks_apply₂₂, Matrix.add_apply,
        hcol_H_exp α, hcol_H_exp β, inner_add_left, inner_add_right, sum_inner, inner_sum,
        real_inner_smul_left, real_inner_smul_right, horthR, horthL, hD_eq, hA_eq,
        mul_zero, add_zero, zero_add, Finset.sum_const_zero]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [add_comm (D α β)]
      refine congrArg (· + D α β) (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_)
      ring
  have hU_det : U_mat.det = 1 := by
    simp [U_mat]
  rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram, TauCeti.riemannianJacobian_eq_sqrt_det_gram,
    TauCeti.riemannianJacobian_eq_sqrt_det_gram, hgram_fac]
  simp only [Matrix.det_mul, Matrix.det_transpose, hU_det, one_mul, mul_one,
    Matrix.det_fromBlocks_zero₂₁]
  exact Real.sqrt_mul (Matrix.posSemidef_gram (𝕜 := ℝ) _).det_nonneg _

/-- Local coarea identity on the image of a submersion product chart around any point `x₀ : M`. -/
private theorem exists_isOpen_lintegral_indicator_eq (h : IsRiemannianSubmersion I J p) (x₀ : M) :
    ∃ V : Set M, IsOpen V ∧ x₀ ∈ V ∧ ∀ {ψ : M → ℝ≥0∞}, Measurable ψ →
      Measurable (fun b : B ↦
        ∫⁻ z : {y : M // p y = b}, (V.indicator ψ) z.1 ∂fiberVolume h b) ∧
      ∫⁻ x, V.indicator ψ x ∂TauCeti.riemannianVolume I M =
        ∫⁻ b, (∫⁻ z : {y : M // p y = b}, (V.indicator ψ) z.1 ∂fiberVolume h b)
          ∂TauCeti.riemannianVolume J B := by
  classical
  let b₀ := p x₀
  let _ := fiberChartedSpace h b₀
  have _ := isManifold_fiber h b₀
  let K := 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)
  let _ : K.Boundaryless := modelWithCornersSelf_boundaryless ℝ (Fin _ → ℝ)
  let N := Module.finrank ℝ E - Module.finrank ℝ F
  let m := Module.finrank ℝ F
  let bV := Pi.basisFun ℝ (Fin N)
  let bH := Pi.basisFun ℝ (Fin m)
  let bVH := bV.prod bH
  obtain ⟨U, hb₀U, Ψ, hΨp, hΨ0⟩ := exists_localTrivialization h b₀
  let _ : ChartedSpace G U := TopologicalSpace.Opens.instChartedSpace U
  let z₀ : {y : M // p y = b₀} := ⟨x₀, rfl⟩
  let eV : PartialDiffeomorph K K (Fin N → ℝ) {y : M // p y = b₀} 1 :=
    (TauCeti.extChartPartialDiffeomorph K 1 z₀).symm
  let A_F : (Fin m → ℝ) ≃L[ℝ] F := (Module.finBasis ℝ F).equivFun.symm.toContinuousLinearEquiv
  let eH_chart : PartialDiffeomorph J (𝓘(ℝ, Fin m → ℝ)) B (Fin m → ℝ) 1 :=
    ((TauCeti.extChartPartialDiffeomorph J 1 b₀).restrOpen U.1 U.2).trans
      (A_F.symm.toPartialDiffeomorph (n := 1))
  let eH : PartialDiffeomorph (𝓘(ℝ, Fin m → ℝ)) J (Fin m → ℝ) B 1 := eH_chart.symm
  have heHU : eH.target ⊆ U.1 := fun b hb ↦ by
    change b ∈ eH_chart.source at hb
    dsimp only [eH_chart] at hb
    rw [PartialDiffeomorph.trans_toPartialEquiv, OpenPartialHomeomorph.trans_source] at hb
    have h1 : b ∈ ((TauCeti.extChartPartialDiffeomorph J 1 b₀).restrOpen U.1 U.2).source := hb.1
    rw [PartialDiffeomorph.restrOpen_source] at h1
    exact h1.2
  have hz₀_eV : z₀ ∈ eV.target :=
    (TauCeti.mem_extChartPartialDiffeomorph_source (I := K) 1 z₀).mpr (by
      simp [ModelWithCorners.IsInteriorPoint, K.range_eq_univ])
  have hb₀_eH : b₀ ∈ eH.target := by
    change b₀ ∈ eH_chart.source
    dsimp only [eH_chart]
    rw [PartialDiffeomorph.trans_toPartialEquiv, OpenPartialHomeomorph.trans_source]
    refine ⟨?_, ?_⟩
    · change b₀ ∈ ((TauCeti.extChartPartialDiffeomorph J 1 b₀).restrOpen U.1 U.2).source
      rw [PartialDiffeomorph.restrOpen_source]
      refine ⟨(TauCeti.mem_extChartPartialDiffeomorph_source (I := J) 1 b₀).mpr ?_, hb₀U⟩
      simp [ModelWithCorners.IsInteriorPoint, J.range_eq_univ]
    · change _ ∈ A_F.symm.toPartialDiffeomorph.toPartialEquiv.source
      rw [ContinuousLinearEquiv.toPartialDiffeomorph_toPartialEquiv]
      trivial
  let U_M : TopologicalSpace.Opens M :=
    ⟨{y : M | p y ∈ U}, U.2.preimage h.isSubmersion.contMDiff.continuous⟩
  have hx₀_UM : x₀ ∈ U_M := hb₀U
  let fwd : (Fin N → ℝ) × (Fin m → ℝ) → M := fun q ↦
    if hq : q.2 ∈ eH.source then
      (Ψ (eV q.1, ⟨eH q.2, heHU (eH.map_source hq)⟩)).1
    else x₀
  let inv : M → (Fin N → ℝ) × (Fin m → ℝ) := fun y ↦
    if hy : y ∈ U_M then
      (eV.symm (Ψ.symm ⟨y, hy⟩).1, eH.symm (Ψ.symm ⟨y, hy⟩).2.1)
    else (0, 0)
  let tgt : Set M :=
    Subtype.val '' (Ψ '' (eV.target ×ˢ {b : U | b.1 ∈ eH.target}))
  have htgt_sub : tgt ⊆ U_M := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  have htgt_open : IsOpen tgt :=
    U_M.isOpenEmbedding'.isOpenMap _
      (Ψ.toHomeomorph.isOpenMap _
        (eV.open_target.prod (eH.open_target.preimage continuous_subtype_val)))
  let Φ₀ : PartialDiffeomorph
      (K.prod 𝓘(ℝ, Fin m → ℝ)) I ((Fin N → ℝ) × (Fin m → ℝ)) M 1 :=
    { toFun := fwd
      invFun := inv
      source := eV.source ×ˢ eH.source
      target := tgt
      map_source' := by
        rintro ⟨w, u⟩ ⟨hw, hu⟩
        dsimp only [fwd]
        rw [dite_eq_left hu]
        exact ⟨_, ⟨(eV w, ⟨eH u, heHU (eH.map_source hu)⟩),
          ⟨eV.map_source hw, eH.map_source hu⟩, rfl⟩, rfl⟩
      map_target' := by
        rintro _ ⟨_, ⟨⟨z, b⟩, ⟨hz, hb⟩, rfl⟩, rfl⟩
        dsimp only [inv]
        rw [dite_eq_left (Ψ (z, b)).2, Subtype.coe_eta, Ψ.symm_apply_apply]
        exact ⟨eV.map_target hz, eH.map_target hb⟩
      left_inv' := by
        rintro ⟨w, u⟩ ⟨hw, hu⟩
        dsimp only [fwd, inv]
        rw [dite_eq_left hu]
        have hyU : (Ψ (eV w, ⟨eH u, heHU (eH.map_source hu)⟩)).1 ∈ U_M :=
          (Ψ (eV w, ⟨eH u, heHU (eH.map_source hu)⟩)).2
        rw [dite_eq_left hyU, Subtype.coe_eta, Ψ.symm_apply_apply]
        exact Prod.ext (eV.left_inv hw) (eH.left_inv hu)
      right_inv' := by
        rintro _ ⟨_, ⟨⟨z, b⟩, ⟨hz, hb⟩, rfl⟩, rfl⟩
        have hz' : z ∈ eV.target := hz
        have hb' : b.1 ∈ eH.target := hb
        have hq : eH.symm b.1 ∈ eH.source := eH.map_target hb'
        dsimp only [fwd, inv]
        rw [dite_eq_left (Ψ (z, b)).2, Subtype.coe_eta, Ψ.symm_apply_apply]
        simp only [hq, ↓reduceDIte]
        have hz_eq : eV (eV.symm z) = z := eV.right_inv hz'
        have hb_eq : (⟨eH (eH.symm b.1), heHU (eH.map_source (eH.map_target hb'))⟩ : U) = b :=
          Subtype.ext (eH.right_inv hb')
        rw [hz_eq, hb_eq]
      open_source := eV.open_source.prod eH.open_source
      open_target := htgt_open
      contMDiffOn_toFun := by
        intro ⟨w, u⟩ hwu
        let liftB : B → U := fun b' ↦ if hb' : b' ∈ U then ⟨b', hb'⟩ else ⟨b₀, hb₀U⟩
        have hlift_eu : liftB (eH u) = ⟨eH u, heHU (eH.map_source hwu.2)⟩ := by
          ext
          have hb_mem : eH u ∈ U := heHU (eH.map_source hwu.2)
          dsimp only [liftB]
          rw [dite_eq_left hb_mem]
        have h1 : ContMDiffAt (K.prod J) I 1
            (fun q : {y : M // p y = b₀} × U ↦ (Ψ q).1)
            (eV w, liftB (eH u)) := by
          rw [hlift_eu]
          exact ((contMDiff_subtype_val.comp Ψ.contMDiff).of_le
            (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).contMDiffAt
        have hliftB_md : ContMDiffAt J J 1 liftB (eH u) := by
          refine ((ContMDiffAt.subtypeVal_comp_iff U liftB (eH u)).mp ?_).of_le
            (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
          exact contMDiffAt_id.congr_of_eventuallyEq (by
            filter_upwards [U.2.mem_nhds (heHU (eH.map_source hwu.2))] with b' hb'
            have hb'_mem : b' ∈ U := hb'
            dsimp only [Function.comp_apply, id_eq, liftB]
            rw [dite_eq_left hb'_mem])
        have h3 : ContMDiffAt (K.prod 𝓘(ℝ, Fin m → ℝ)) (K.prod J) 1
            (fun q : (Fin N → ℝ) × (Fin m → ℝ) ↦ (eV q.1, liftB (eH q.2))) (w, u) :=
          ((eV.contMDiffOn_toFun.contMDiffAt (eV.open_source.mem_nhds hwu.1)).comp (w, u)
            contMDiffAt_fst).prodMk
            (hliftB_md.comp (w, u) ((eH.contMDiffOn_toFun.contMDiffAt
              (eH.open_source.mem_nhds hwu.2)).comp (w, u) contMDiffAt_snd))
        exact ((h1.comp (w, u) h3).congr_of_eventuallyEq (by
          filter_upwards [(eV.open_source.prod eH.open_source).mem_nhds hwu] with q hq
          dsimp only [fwd, liftB, Function.comp_apply]
          rw [dite_eq_left hq.2]
          have hqU : eH q.2 ∈ U := heHU (eH.map_source hq.2)
          rw [dite_eq_left hqU])).contMDiffWithinAt (s := eV.source ×ˢ eH.source)
      contMDiffOn_invFun := by
        intro y hy
        have hyU : y ∈ U_M := htgt_sub hy
        let liftU : M → U_M := fun y' ↦ if hy' : y' ∈ U_M then ⟨y', hy'⟩ else ⟨x₀, hx₀_UM⟩
        have hlift_md : ContMDiffAt I I 1 liftU y := by
          refine ((ContMDiffAt.subtypeVal_comp_iff U_M liftU y).mp ?_).of_le
            (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
          exact contMDiffAt_id.congr_of_eventuallyEq (by
            filter_upwards [U_M.2.mem_nhds hyU] with y' hy'
            have hy'_mem : y' ∈ U_M := hy'
            dsimp only [Function.comp_apply, id_eq, liftU]
            rw [dite_eq_left hy'_mem])
        have hΨinv_md : ContMDiffAt I (K.prod J) 1 (fun y' : M ↦ Ψ.symm (liftU y')) y :=
          ((Ψ.symm.contMDiff.of_le
            (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).contMDiffAt).comp y hlift_md
        have hq_mem : ((Ψ.symm ⟨y, hyU⟩).1, (Ψ.symm ⟨y, hyU⟩).2.1) ∈
            eV.target ×ˢ eH.target := by
          obtain ⟨y', ⟨⟨z, b⟩, ⟨hz, hb⟩, rfl⟩, rfl⟩ := hy
          rw [Subtype.coe_eta, Ψ.symm_apply_apply]
          exact ⟨hz, hb⟩
        have hlift_y : liftU y = ⟨y, hyU⟩ := by simp [liftU, hyU]
        have hV_md : ContMDiffAt I K 1 (fun y' : M ↦ eV.symm (Ψ.symm (liftU y')).1) y :=
          (eV.contMDiffOn_invFun.contMDiffAt
            (eV.open_target.mem_nhds (hlift_y ▸ hq_mem.1))).comp y
            (contMDiffAt_fst.comp y hΨinv_md)
        have hH_md : ContMDiffAt I (𝓘(ℝ, Fin m → ℝ)) 1
            (fun y' : M ↦ eH.symm (Ψ.symm (liftU y')).2.1) y := by
          refine (eH.contMDiffOn_invFun.contMDiffAt
            (eH.open_target.mem_nhds (hlift_y ▸ hq_mem.2))).comp y ?_
          exact ((contMDiff_subtype_val.of_le
            (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).contMDiffAt).comp _
            (contMDiffAt_snd.comp y hΨinv_md)
        exact ((hV_md.prodMk hH_md).congr_of_eventuallyEq (by
          filter_upwards [U_M.2.mem_nhds hyU] with y' hy'
          have hy'_mem : y' ∈ U_M := hy'
          simp only [inv, liftU, hy'_mem, ↓reduceDIte])).contMDiffWithinAt (s := tgt) }
  let idProd : PartialDiffeomorph
      (𝓘(ℝ, (Fin N → ℝ) × (Fin m → ℝ))) (K.prod 𝓘(ℝ, Fin m → ℝ))
      ((Fin N → ℝ) × (Fin m → ℝ)) ((Fin N → ℝ) × (Fin m → ℝ)) 1 :=
    { toFun := id
      invFun := id
      source := Set.univ
      target := Set.univ
      map_source' := fun _ _ ↦ trivial
      map_target' := fun _ _ ↦ trivial
      left_inv' := fun _ _ ↦ rfl
      right_inv' := fun _ _ ↦ rfl
      open_source := isOpen_univ
      open_target := isOpen_univ
      contMDiffOn_toFun := fun _ _ ↦
        (((ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin m → ℝ)).contMDiff.contMDiffAt).prodMk
          ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin m → ℝ)).contMDiff.contMDiffAt)
        ).contMDiffWithinAt
      contMDiffOn_invFun := fun q _ ↦ by
        have h1 : ContMDiffAt (K.prod 𝓘(ℝ, Fin m → ℝ))
            (𝓘(ℝ, (Fin N → ℝ) × (Fin m → ℝ))) 1
            (fun x : (Fin N → ℝ) × (Fin m → ℝ) ↦
              (x.1, (0 : Fin m → ℝ)) + ((0 : Fin N → ℝ), x.2)) q :=
          (((ContinuousLinearMap.inl ℝ (Fin N → ℝ) (Fin m → ℝ)).contMDiff.contMDiffAt).comp q
            contMDiffAt_fst).add
            (((ContinuousLinearMap.inr ℝ (Fin N → ℝ) (Fin m → ℝ)).contMDiff.contMDiffAt).comp q
              contMDiffAt_snd)
        exact (h1.congr_of_eventuallyEq (.of_forall fun x ↦ by simp)).contMDiffWithinAt }
  let Φ : PartialDiffeomorph
      (𝓘(ℝ, (Fin N → ℝ) × (Fin m → ℝ))) I ((Fin N → ℝ) × (Fin m → ℝ)) M 1 :=
    idProd.trans Φ₀
  have hΦ_src : Φ.source = eV.source ×ˢ eH.source := by
    ext q
    simp [Φ, Φ₀, idProd, PartialDiffeomorph.trans_toPartialEquiv]
  have hΦ_tgt : Φ.target = tgt := by
    ext y
    simp [Φ, Φ₀, idProd, PartialDiffeomorph.trans_toPartialEquiv]
  have hΦ_apply (q : (Fin N → ℝ) × (Fin m → ℝ)) : Φ q = Φ₀ q := rfl
  have hx₀_V : x₀ ∈ Φ.target := by
    rw [hΦ_tgt]
    exact ⟨Ψ (z₀, ⟨b₀, hb₀U⟩), ⟨(z₀, ⟨b₀, hb₀U⟩), ⟨hz₀_eV, hb₀_eH⟩, rfl⟩, hΨ0 z₀⟩
  have hV_meas : MeasurableSet Φ.target := Φ.open_target.measurableSet
  have hLHS_eq (ψ : M → ℝ≥0∞) (hψ : Measurable ψ) :
      ∫⁻ x, Φ.target.indicator ψ x ∂TauCeti.riemannianVolume I M =
        ∫⁻ u in eH.source, (∫⁻ w in eV.source,
          ENNReal.ofReal (TauCeti.riemannianJacobian (I := I) bVH Φ (w, u)) * ψ (Φ (w, u))
          ∂bV.addHaar) ∂bH.addHaar := by
    have haemeas : AEMeasurable
        (fun q : (Fin N → ℝ) × (Fin m → ℝ) ↦
          ENNReal.ofReal (TauCeti.riemannianJacobian (I := I) bVH Φ q) * ψ (Φ q))
        ((bV.addHaar.prod bH.addHaar).restrict Φ.source) :=
      ((ENNReal.continuous_ofReal.comp_continuousOn
        (TauCeti.continuousOn_riemannianJacobian bVH Φ.contMDiffOn_toFun Φ.open_source)
        ).aemeasurable Φ.open_source.measurableSet).mul
        (hψ.comp_aemeasurable
          (Φ.contMDiffOn_toFun.continuousOn.aemeasurable Φ.open_source.measurableSet))
    rw [hΦ_src] at haemeas
    have haemeas_prod : AEMeasurable
        (fun q : (Fin N → ℝ) × (Fin m → ℝ) ↦
          ENNReal.ofReal (TauCeti.riemannianJacobian (I := I) bVH Φ q) * ψ (Φ q))
        ((bV.addHaar.restrict eV.source).prod (bH.addHaar.restrict eH.source)) := by
      rwa [Measure.prod_restrict]
    rw [lintegral_indicator hV_meas ψ,
      Φ.setLIntegral_riemannianVolume_eq one_ne_zero bVH ψ,
      ← prod_addHaar_pi_basisFun N m, hΦ_src,
      MeasureTheory.setLIntegral_prod _ haemeas,
      MeasureTheory.lintegral_lintegral_swap haemeas_prod]
  -- Right-hand side via change of variables on `eH` and fiberwise change of variables
  have h_inner (ψ : M → ℝ≥0∞) (hψ : Measurable ψ) (u : Fin m → ℝ) (hu : u ∈ eH.source) :
      let _ := fiberChartedSpace h (eH u)
      let _ := isManifold_fiber h (eH u)
      (∫⁻ w in eV.source,
        ENNReal.ofReal (TauCeti.riemannianJacobian (I := I) bVH Φ (w, u)) * ψ (Φ (w, u))
        ∂bV.addHaar) =
      ENNReal.ofReal (TauCeti.riemannianJacobian (I := J) bH eH u) *
        ∫⁻ z : {y : M // p y = eH u}, (Φ.target.indicator ψ) z.1 ∂fiberVolume h (eH u) := by
    dsimp only
    let _ := fiberChartedSpace h (eH u)
    have _ := isManifold_fiber h (eH u)
    let b : B := eH u
    have _ := t2Space_fiber h b
    have _ := compactSpace_fiber h b
    let hbU : b ∈ U := heHU (eH.map_source hu)
    let ΦV : (Fin N → ℝ) → {y : M // p y = b} :=
      fun w' ↦ ⟨(Ψ (eV w', ⟨b, hbU⟩)).1, hΨp _ _⟩
    let gZ := fiberMetric h b
    have hz_mem (z : {y : M // p y = b}) : z.1 ∈ U_M := by
      change p z.1 ∈ U
      rw [z.2]
      exact hbU
    have hEmb_b : Manifold.IsSmoothEmbedding K I ∞ (Subtype.val : {y : M // p y = b} → M) :=
      isSmoothEmbedding_fiberVal h b
    have hincl_sm : ContMDiff K I ∞ (fun x : {y : M // p y = b} ↦ (⟨x.1, hz_mem x⟩ : U_M)) :=
      (ContMDiff.subtypeVal_comp_iff U_M (fun x : {y : M // p y = b} ↦ (⟨x.1, hz_mem x⟩ : U_M))).mp
        hEmb_b.contMDiff
    let Ψ_b_inf : {y : M // p y = b₀} ≃ₘ⟮K, K⟯ {y : M // p y = b} :=
      { toFun := fun z ↦ ⟨(Ψ (z, ⟨b, hbU⟩)).1, hΨp z ⟨b, hbU⟩⟩
        invFun := fun z ↦ (Ψ.symm ⟨z.1, hz_mem z⟩).1
        left_inv := fun z ↦ by
          dsimp only
          have h1 : (⟨(Ψ (z, ⟨b, hbU⟩)).1, hz_mem ⟨(Ψ (z, ⟨b, hbU⟩)).1, hΨp z ⟨b, hbU⟩⟩⟩ : U_M) =
              Ψ (z, ⟨b, hbU⟩) := Subtype.ext rfl
          rw [h1, Ψ.symm_apply_apply]
        right_inv := fun z ↦ by
          dsimp only
          set q := Ψ.symm ⟨z.1, hz_mem z⟩
          have hq : Ψ q = ⟨z.1, hz_mem z⟩ := Ψ.apply_symm_apply _
          have hq2 : q.2 = ⟨b, hbU⟩ := Subtype.ext ((hΨp q.1 q.2).symm.trans
            ((congrArg p (congrArg Subtype.val hq)).trans z.2))
          ext
          have hq1 : (Ψ (q.1, ⟨b, hbU⟩)).1 = z.1 := by rw [← hq2]; exact congrArg Subtype.val hq
          exact hq1
        contMDiff_toFun := by
          rw [hEmb_b.contMDiff_iff_comp]
          exact (contMDiff_subtype_val.comp Ψ.contMDiff).comp
            (contMDiff_id.prodMk contMDiff_const)
        contMDiff_invFun := contMDiff_fst.comp (Ψ.symm.contMDiff.comp hincl_sm) }
    let Ψ_b : {y : M // p y = b₀} ≃ₘ^(1 : ℕ∞ω)⟮K, K⟯ {y : M // p y = b} :=
      { toEquiv := Ψ_b_inf.toEquiv
        contMDiff_toFun :=
          Ψ_b_inf.contMDiff_toFun.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
        contMDiff_invFun :=
          Ψ_b_inf.contMDiff_invFun.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)) }
    let ΦZ : PartialDiffeomorph K K (Fin N → ℝ) (TauCeti.WithMetric gZ) 1 :=
      (eV.trans Ψ_b.toPartialDiffeomorph).trans
        (TauCeti.WithMetric.diffeomorph gZ 1).symm.toPartialDiffeomorph
    have hΦZ_src : ΦZ.source = eV.source := by
      simp [ΦZ, PartialDiffeomorph.trans_toPartialEquiv, OpenPartialHomeomorph.trans_toPartialEquiv]
    have hΦZ_fun : ⇑ΦZ = TauCeti.WithMetric.toWithMetric gZ ∘ ΦV := by
      ext w'
      simp [ΦZ, PartialDiffeomorph.trans_toPartialEquiv, OpenPartialHomeomorph.trans_toPartialEquiv,
        PartialDiffeomorph.toOpenPartialHomeomorph,
        Diffeomorph.toPartialDiffeomorph_toPartialEquiv]
      rfl
    have htgt_iff (z : TauCeti.WithMetric gZ) : z.ofWithMetric.1 ∈ Φ.target ↔ z ∈ ΦZ.target := by
      rw [hΦ_tgt]
      constructor
      · rintro ⟨_, ⟨⟨z', b'⟩, ⟨hz', hb'⟩, hΨeq⟩, hy⟩
        have hb'_eq : b' = ⟨b, hbU⟩ := Subtype.ext (by
          have hpb := congrArg p ((congrArg Subtype.val hΨeq).trans hy)
          rw [z.ofWithMetric.2, hΨp] at hpb
          exact hpb)
        subst hb'_eq
        have hz_eq : Ψ_b z' = z.ofWithMetric :=
          Subtype.ext ((congrArg Subtype.val hΨeq).trans hy)
        have hw'_src : eV.symm z' ∈ ΦZ.source := hΦZ_src ▸ eV.map_target hz'
        have hΦZ_w' : ΦZ (eV.symm z') = z := by
          rw [hΦZ_fun]
          dsimp only [Function.comp_apply, ΦV]
          have heV_z : eV (eV.symm z') = z' := eV.right_inv hz'
          rw [heV_z]
          exact congrArg (TauCeti.WithMetric.toWithMetric gZ) hz_eq
        exact hΦZ_w' ▸ ΦZ.map_source hw'_src
      · intro hz
        have hw'_src : ΦZ.symm z ∈ eV.source := hΦZ_src ▸ ΦZ.map_target hz
        have hΦZ_w' : ΦZ (ΦZ.symm z) = z := ΦZ.right_inv hz
        rw [hΦZ_fun] at hΦZ_w'
        have hz_of : z.ofWithMetric = ΦV (ΦZ.symm z) :=
          congrArg TauCeti.WithMetric.ofWithMetric hΦZ_w'.symm
        have hmem : Φ (ΦZ.symm z, u) ∈ Φ.target := Φ.map_source (hΦ_src ▸ ⟨hw'_src, hu⟩)
        have hval : Φ (ΦZ.symm z, u) = z.ofWithMetric.1 := by
          rw [hΦ_apply]
          dsimp only [Φ₀, fwd]
          rw [dite_eq_left hu]
          exact congrArg Subtype.val hz_of.symm
        rw [← hval, ← hΦ_tgt]
        exact hmem
    have hfib_int :
        (∫⁻ z : {y : M // p y = eH u}, (Φ.target.indicator ψ) z.1 ∂fiberVolume h (eH u)) =
        ∫⁻ z : {y : M // p y = b},
          ((Φ.target.indicator ψ) ∘ Subtype.val) z ∂fiberVolume h b := rfl
    rw [hfib_int,
      lintegral_fiberVolume h b (hψ.indicator hV_meas |>.comp continuous_subtype_val.measurable)]
    have hind_congr :
        (∫⁻ z : TauCeti.WithMetric gZ,
          ((Φ.target.indicator ψ) ∘ Subtype.val) z.ofWithMetric
          ∂TauCeti.riemannianVolume K (TauCeti.WithMetric gZ)) =
        ∫⁻ z : TauCeti.WithMetric gZ,
          ΦZ.target.indicator (fun y : TauCeti.WithMetric gZ ↦ ψ y.ofWithMetric.1) z
          ∂TauCeti.riemannianVolume K (TauCeti.WithMetric gZ) := by
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ ΦZ.target
      · have hz' : z.ofWithMetric.1 ∈ Φ.target := (htgt_iff z).mpr hz
        simp [Set.indicator_of_mem hz, Set.indicator_of_mem hz']
      · have hz' : z.ofWithMetric.1 ∉ Φ.target := fun h1 ↦ hz ((htgt_iff z).mp h1)
        simp [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz']
    rw [hind_congr, lintegral_indicator ΦZ.open_target.measurableSet,
      ΦZ.setLIntegral_riemannianVolume_eq one_ne_zero bV
        (fun y : TauCeti.WithMetric gZ ↦ ψ y.ofWithMetric.1),
      hΦZ_src, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun eV.open_source.measurableSet fun w' hw' ↦ ?_
    have hjac := riemannianJacobian_submersionChart h Ψ hΨp eV eH heHU Φ hΦ_src
      (fun w'' _ u'' hu'' ↦ by rw [hΦ_apply]; simp [Φ₀, fwd, hu'']) hw' hu
    dsimp only at hjac
    rw [hjac, ENNReal.ofReal_mul (TauCeti.riemannianJacobian_nonneg _ _ _), mul_assoc,
      mul_left_comm (ENNReal.ofReal (TauCeti.riemannianJacobian (I := J) bH eH u))]
    congr 2
    · rw [hΦZ_fun]
    · rw [hΦ_apply]
      simp [Φ₀, fwd, hu, hΦZ_fun, ΦV]
      rfl
  have hRHS (ψ : M → ℝ≥0∞) (hψ : Measurable ψ) :
      (∫⁻ b, (∫⁻ z : {y : M // p y = b}, (Φ.target.indicator ψ) z.1 ∂fiberVolume h b)
        ∂TauCeti.riemannianVolume J B) =
      ∫⁻ b in eH.target, (∫⁻ z : {y : M // p y = b}, (Φ.target.indicator ψ) z.1 ∂fiberVolume h b)
        ∂TauCeti.riemannianVolume J B := by
    rw [← lintegral_indicator eH.open_target.measurableSet]
    refine lintegral_congr fun b ↦ ?_
    by_cases hb : b ∈ eH.target
    · simp [Set.indicator_of_mem hb]
    · simp only [Set.indicator_of_notMem hb]
      refine lintegral_eq_zero_iff' ?_ |>.mpr (.of_forall fun z ↦ ?_)
      · exact ((hψ.indicator hV_meas).comp continuous_subtype_val.measurable).aemeasurable
      · have hnot : z.1 ∉ Φ.target := by
          rw [hΦ_tgt]
          rintro ⟨_, ⟨⟨z', b'⟩, ⟨_, hb'⟩, hΨeq⟩, hy⟩
          have hpb : p z.1 = b'.1 := by
            rw [← hy, ← congrArg Subtype.val hΨeq]
            exact hΨp z' b'
          rw [z.2] at hpb
          exact hb (hpb ▸ hb')
        simp [Set.indicator_of_notMem hnot]
  have hmeas_int (ψ : M → ℝ≥0∞) (hψ : Measurable ψ) :
      Measurable (fun b : B ↦
        ∫⁻ z : {y : M // p y = b}, (Φ.target.indicator ψ) z.1 ∂fiberVolume h b) := by
    let J_ext : (Fin N → ℝ) × (Fin m → ℝ) → ℝ≥0∞ :=
      fun q ↦ if _ : q ∈ Φ.source then
        ENNReal.ofReal (TauCeti.riemannianJacobian (I := I) bVH Φ q) * ψ (Φ q)
      else 0
    have hJ_meas : Measurable J_ext := by
      have hJ_cont : ContinuousOn
          (fun q ↦ ENNReal.ofReal (TauCeti.riemannianJacobian (I := I) bVH Φ q)) Φ.source :=
        ENNReal.continuous_ofReal.comp_continuousOn
          (TauCeti.continuousOn_riemannianJacobian bVH Φ.contMDiffOn_toFun Φ.open_source)
      have hψΦ_meas : Measurable (fun q : Φ.source ↦ ψ (Φ q.1)) :=
        hψ.comp
          (continuousOn_iff_continuous_domRestrict.mp Φ.contMDiffOn_toFun.continuousOn).measurable
      exact Measurable.dite
        ((continuousOn_iff_continuous_domRestrict.mp hJ_cont).measurable.mul hψΦ_meas)
        measurable_const Φ.open_source.measurableSet
    let g_u : (Fin m → ℝ) → ℝ≥0∞ := fun u ↦ ∫⁻ w : Fin N → ℝ, J_ext (w, u) ∂bV.addHaar
    have hg_meas : Measurable g_u :=
      (hJ_meas.comp (measurable_snd.prodMk measurable_fst)).lintegral_prod_right'
    have hgu_eq {u : Fin m → ℝ} (hu : u ∈ eH.source) :
        g_u u = ∫⁻ w in eV.source,
          ENNReal.ofReal (TauCeti.riemannianJacobian (I := I) bVH Φ (w, u)) * ψ (Φ (w, u))
          ∂bV.addHaar := by
      dsimp only [g_u]
      rw [← lintegral_indicator eV.open_source.measurableSet]
      refine lintegral_congr fun w ↦ ?_
      by_cases hw : w ∈ eV.source <;> simp [J_ext, hΦ_src, hw, hu]
    have hfun_eq : (fun b : B ↦
        ∫⁻ z : {y : M // p y = b}, (Φ.target.indicator ψ) z.1 ∂fiberVolume h b) =
        fun b : B ↦ if _ : b ∈ eH.target then
          (ENNReal.ofReal (TauCeti.riemannianJacobian (I := J) bH eH (eH.symm b)))⁻¹ *
            g_u (eH.symm b) else 0 := by
      ext b
      by_cases hb : b ∈ eH.target
      · simp only [hb, ↓reduceDIte]
        have hu : eH.symm b ∈ eH.source := eH.map_target hb
        have h1 := h_inner ψ hψ (eH.symm b) hu
        have hb_eq : eH (eH.symm b) = b := eH.right_inv hb
        rw [hb_eq] at h1
        have hpos : 0 < TauCeti.riemannianJacobian (I := J) bH eH (eH.symm b) := by
          rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram, Real.sqrt_pos]
          have heH_inj : Function.Injective (mfderiv (𝓘(ℝ, Fin m → ℝ)) J eH (eH.symm b)) :=
            ((eH.isLocalDiffeomorphAt (𝓘(ℝ, Fin m → ℝ)) J 1
              (x := eH.symm b) hu).isInvertible_mfderiv one_ne_zero).injective
          exact (Matrix.posDef_gram_of_linearIndependent
            (bH.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr heH_inj))).det_pos
        rw [hgu_eq hu, h1, ← mul_assoc,
          ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hpos)) ENNReal.ofReal_ne_top,
          one_mul]
      · simp only [hb, ↓reduceDIte]
        refine lintegral_eq_zero_iff'
          (((hψ.indicator hV_meas).comp continuous_subtype_val.measurable).aemeasurable) |>.mpr
          (.of_forall fun z ↦ ?_)
        have hnot : z.1 ∉ Φ.target := by
          rw [hΦ_tgt]
          rintro ⟨_, ⟨⟨z', b'⟩, ⟨_, hb'⟩, hΨeq⟩, hy⟩
          have hpb : p z.1 = b'.1 := by
            rw [← hy, ← congrArg Subtype.val hΨeq]
            exact hΨp z' b'
          rw [z.2] at hpb
          exact hb (hpb ▸ hb')
        simp [Set.indicator_of_notMem hnot]
    rw [hfun_eq]
    have hsymm_meas : Measurable (fun b : eH.target ↦ eH.symm b.1) :=
      (continuousOn_iff_continuous_domRestrict.mp eH.contMDiffOn_invFun.continuousOn).measurable
    have hsymm_src :
        Measurable (fun b : eH.target ↦ (⟨eH.symm b.1, eH.map_target b.2⟩ : eH.source)) :=
      hsymm_meas.subtype_mk
    have hf_meas : Measurable (fun b : eH.target ↦
        (ENNReal.ofReal (TauCeti.riemannianJacobian (I := J) bH eH (eH.symm b.1)))⁻¹ *
          g_u (eH.symm b.1)) := by
      refine Measurable.mul ?_ (hg_meas.comp hsymm_meas)
      exact Measurable.inv (ENNReal.measurable_ofReal.comp
        ((continuousOn_iff_continuous_domRestrict.mp
          (TauCeti.continuousOn_riemannianJacobian bH eH.contMDiffOn_toFun eH.open_source)
          ).measurable.comp hsymm_src))
    exact Measurable.dite hf_meas measurable_const eH.open_target.measurableSet
  refine ⟨Φ.target, Φ.open_target, hx₀_V, fun {ψ} hψ ↦ ⟨hmeas_int ψ hψ, ?_⟩⟩
  rw [hLHS_eq ψ hψ, hRHS ψ hψ,
    eH.setLIntegral_riemannianVolume_eq one_ne_zero bH _]
  refine setLIntegral_congr_fun eH.open_source.measurableSet fun u hu ↦ ?_
  exact h_inner ψ hψ u hu

private theorem lintegral_finset_sum_aemeasurable {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [lintegral_add_left' (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Measurability of `b ↦ ∫⁻ z : {x : M // p x = b}, ψ z.1 ∂fiberVolume h b` together with the
Riemannian submersion coarea identity. -/
private theorem lintegral_eq_lintegral_fiber_and_measurable (h : IsRiemannianSubmersion I J p)
    {ψ : M → ℝ≥0∞} (hψ : Measurable ψ) :
    Measurable (fun b : B ↦ ∫⁻ z : {x : M // p x = b}, ψ z.1 ∂fiberVolume h b) ∧
      ∫⁻ x, ψ x ∂TauCeti.riemannianVolume I M =
        ∫⁻ b, (∫⁻ z : {x : M // p x = b}, ψ z.1 ∂fiberVolume h b)
          ∂TauCeti.riemannianVolume J B := by
  classical
  rcases isEmpty_or_nonempty M with hE | _
  · have hM0 : TauCeti.riemannianVolume I M = 0 := Measure.eq_zero_of_isEmpty _
    have hzero :
        (fun b : B ↦ ∫⁻ z : {x : M // p x = b}, ψ z.1 ∂fiberVolume h b) = fun _ ↦ 0 := by
      ext b; have : IsEmpty {x : M // p x = b} := ⟨fun z ↦ hE.false z.1⟩; simp
    rw [hM0, lintegral_zero_measure, hzero, lintegral_zero]
    exact ⟨measurable_const, rfl⟩
  have hex : ∀ x : M, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ ∀ {φ : M → ℝ≥0∞}, Measurable φ →
      Measurable (fun b : B ↦
        ∫⁻ z : {y : M // p y = b}, (V.indicator φ) z.1 ∂fiberVolume h b) ∧
        ∫⁻ y, V.indicator φ y ∂TauCeti.riemannianVolume I M =
          ∫⁻ b, (∫⁻ z : {y : M // p y = b}, (V.indicator φ) z.1 ∂fiberVolume h b)
            ∂TauCeti.riemannianVolume J B :=
    fun x ↦ exists_isOpen_lintegral_indicator_eq h x
  let V : M → Set M := fun x ↦ (hex x).choose
  have hV_open : ∀ x, IsOpen (V x) := fun x ↦ (hex x).choose_spec.1
  have hxV : ∀ x, x ∈ V x := fun x ↦ (hex x).choose_spec.2.1
  have hV_spec : ∀ x {φ : M → ℝ≥0∞}, Measurable φ →
      Measurable (fun b : B ↦
        ∫⁻ z : {y : M // p y = b}, ((V x).indicator φ) z.1 ∂fiberVolume h b) ∧
      ∫⁻ y, (V x).indicator φ y ∂TauCeti.riemannianVolume I M =
        ∫⁻ b, (∫⁻ z : {y : M // p y = b}, ((V x).indicator φ) z.1 ∂fiberVolume h b)
          ∂TauCeti.riemannianVolume J B :=
    fun x {φ} hφ ↦ (hex x).choose_spec.2.2 (φ := φ) hφ
  obtain ⟨s, hs⟩ :=
    isCompact_univ.elim_finite_subcover V hV_open fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxV x⟩
  let k := s.card
  let e : Fin k ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let U_fin : Fin k → Set M := fun j ↦ V (e j).1
  let D : Fin k → Set M := fun j ↦ U_fin j \ ⋃ l < j, U_fin l
  have hD_meas : ∀ j : Fin k, MeasurableSet (D j) := fun j ↦
    (hV_open (e j).1).measurableSet.diff
      (MeasurableSet.iUnion fun l ↦ MeasurableSet.iUnion fun _ ↦ (hV_open (e l).1).measurableSet)
  have hD_sub : ∀ j : Fin k, D j ⊆ U_fin j := fun _ ↦ Set.sdiff_subset
  have hD_disj : Pairwise fun i j ↦ Disjoint (D i) (D j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hxj.2 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hlt, hxi.1⟩⟩)
    · exact hxi.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hgt, hxj.1⟩⟩)
  have hD_union : (⋃ j : Fin k, D j) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hex_nat : ∃ m : ℕ, ∃ hlt : m < k, x ∈ U_fin ⟨m, hlt⟩ := by
      obtain ⟨y, hys, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
      let j := e.symm ⟨y, hys⟩
      exact ⟨j.1, j.2, by simpa [U_fin, j] using hxy⟩
    let j₀ := Nat.find hex_nat
    have hj₀ : ∃ hlt : j₀ < k, x ∈ U_fin ⟨j₀, hlt⟩ := Nat.find_spec hex_nat
    refine ⟨⟨j₀, hj₀.1⟩, hj₀.2, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    intro l hlt hxl
    exact Nat.find_min hex_nat (show l.1 < j₀ from hlt) ⟨l.2, hxl⟩
  have hψ_sum (y : M) : ψ y = ∑ j : Fin k, (D j).indicator ψ y := by
    have hex_j : ∃ j : Fin k, y ∈ D j := Set.mem_iUnion.mp (hD_union ▸ Set.mem_univ y)
    obtain ⟨j₀, hj₀⟩ := hex_j
    rw [Finset.sum_eq_single j₀]
    · exact (Set.indicator_of_mem hj₀ ψ).symm
    · intro j _ hjne
      exact Set.indicator_of_notMem (fun hmem ↦ Set.disjoint_left.mp (hD_disj hjne) hmem hj₀) ψ
    · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
  have hstep (j : Fin k) :
      Measurable (fun b : B ↦
        ∫⁻ z : {y : M // p y = b}, ((D j).indicator ψ) z.1 ∂fiberVolume h b) ∧
      ∫⁻ y, (D j).indicator ψ y ∂TauCeti.riemannianVolume I M =
        ∫⁻ b, (∫⁻ z : {y : M // p y = b}, ((D j).indicator ψ) z.1 ∂fiberVolume h b)
          ∂TauCeti.riemannianVolume J B := by
    have hind_eq : (D j).indicator ψ = (U_fin j).indicator ((D j).indicator ψ) := by
      ext y
      by_cases hy : y ∈ D j
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hD_sub j hy), Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]
        by_cases hyU : y ∈ U_fin j
        · rw [Set.indicator_of_mem hyU, Set.indicator_of_notMem hy]
        · rw [Set.indicator_of_notMem hyU]
    rw [hind_eq]
    exact hV_spec (e j).1 (hψ.indicator (hD_meas j))
  have hfib_sum (b : B) :
      (∫⁻ z : {x : M // p x = b}, ψ z.1 ∂fiberVolume h b) =
        ∑ j : Fin k,
          (∫⁻ z : {y : M // p y = b}, ((D j).indicator ψ) z.1 ∂fiberVolume h b) := by
    rw [← lintegral_finset_sum_aemeasurable (fiberVolume h b) Finset.univ
      (fun j (z : {x : M // p x = b}) ↦ ((D j).indicator ψ) z.1) fun j _ ↦
      ((hψ.indicator (hD_meas j)).comp continuous_subtype_val.measurable).aemeasurable]
    exact lintegral_congr fun z ↦ hψ_sum z.1
  refine ⟨?_, ?_⟩
  · have hfun : (fun b : B ↦ ∫⁻ z : {x : M // p x = b}, ψ z.1 ∂fiberVolume h b) =
        fun b ↦ ∑ j : Fin k,
          (∫⁻ z : {y : M // p y = b}, ((D j).indicator ψ) z.1 ∂fiberVolume h b) :=
      funext hfib_sum
    rw [hfun]
    exact Finset.measurable_sum Finset.univ fun j _ ↦ (hstep j).1
  · calc ∫⁻ x, ψ x ∂TauCeti.riemannianVolume I M
        = ∫⁻ x, ∑ j : Fin k, (D j).indicator ψ x ∂TauCeti.riemannianVolume I M :=
          lintegral_congr hψ_sum
      _ = ∑ j : Fin k, ∫⁻ x, (D j).indicator ψ x ∂TauCeti.riemannianVolume I M :=
          lintegral_finset_sum_aemeasurable _ Finset.univ _ fun j _ ↦
            (hψ.indicator (hD_meas j)).aemeasurable
      _ = ∑ j : Fin k,
            ∫⁻ b, (∫⁻ z : {y : M // p y = b}, ((D j).indicator ψ) z.1 ∂fiberVolume h b)
              ∂TauCeti.riemannianVolume J B :=
          Finset.sum_congr rfl fun j _ ↦ (hstep j).2
      _ = ∫⁻ b,
            ∑ j : Fin k, (∫⁻ z : {y : M // p y = b}, ((D j).indicator ψ) z.1 ∂fiberVolume h b)
              ∂TauCeti.riemannianVolume J B :=
          (lintegral_finset_sum_aemeasurable _ Finset.univ _ fun j _ ↦
            (hstep j).1.aemeasurable).symm
      _ = ∫⁻ b, (∫⁻ z : {x : M // p x = b}, ψ z.1 ∂fiberVolume h b)
            ∂TauCeti.riemannianVolume J B :=
          lintegral_congr fun b ↦ (hfib_sum b).symm

/-- **Riemannian submersion coarea / Fubini formula (lower Lebesgue integral)**: for every
measurable function `ψ : M → ℝ≥0∞`, integrating `ψ` over `M` equals integrating the fiber
integrals `∫⁻ z : Z_b, ψ z dV_{Z_b}` over `B`. -/
theorem lintegral_eq_lintegral_fiber (h : IsRiemannianSubmersion I J p)
    {ψ : M → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ x, ψ x ∂TauCeti.riemannianVolume I M =
      ∫⁻ b, (∫⁻ z : {x : M // p x = b}, ψ z.1 ∂fiberVolume h b)
        ∂TauCeti.riemannianVolume J B :=
  (lintegral_eq_lintegral_fiber_and_measurable h hψ).2

/-- **Riemannian submersion coarea / Fubini formula (Bochner integral)**: for every continuous
function `φ : M → ℝ`, `∫_M φ dV_M = ∫_B (∫_{Z_b} φ dV_{Z_b}) dV_B`. -/
theorem integral_eq_integral_fiber (h : IsRiemannianSubmersion I J p)
    {φ : M → ℝ} (hφ : Continuous φ) :
    ∫ x, φ x ∂TauCeti.riemannianVolume I M =
      ∫ b, (∫ z : {x : M // p x = b}, φ z.1 ∂fiberVolume h b)
        ∂TauCeti.riemannianVolume J B := by
  have hint_M : Integrable φ (TauCeti.riemannianVolume I M) :=
    hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)
  have hvol_fin (b : B) : fiberVolume h b Set.univ ≠ ⊤ := by
    let _ := fiberChartedSpace h b
    have _ := isManifold_fiber h b
    have _ := compactSpace_fiber h b
    have _ : IsManifold (𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)) 1
        {x : M // p x = b} := (isManifold_fiber h b).of_le (by simp)
    rw [fiberVolume_def, Measure.map_apply TauCeti.WithMetric.continuous_ofWithMetric.measurable
      MeasurableSet.univ, Set.preimage_univ]
    exact measure_ne_top _ _
  have hint_Z (b : B) :
      Integrable (fun z : {x : M // p x = b} ↦ φ z.1) (fiberVolume h b) := by
    let _ := fiberChartedSpace h b
    have _ := isManifold_fiber h b
    have _ := compactSpace_fiber h b
    have _ : IsFiniteMeasure (fiberVolume h b) := ⟨lt_top_iff_ne_top.mpr (hvol_fin b)⟩
    exact (hφ.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpos_spec := lintegral_eq_lintegral_fiber_and_measurable h
    (ENNReal.measurable_ofReal.comp hφ.measurable)
  have hneg_spec := lintegral_eq_lintegral_fiber_and_measurable h
    (ENNReal.measurable_ofReal.comp hφ.neg.measurable)
  have h1_spec := lintegral_eq_lintegral_fiber_and_measurable h
    (ψ := fun _ ↦ 1) measurable_const
  dsimp only [Function.comp_def, Pi.neg_apply] at hpos_spec hneg_spec
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint_M, hpos_spec.2, hneg_spec.2]
  have hfib_eq (b : B) :
      ∫ z : {x : M // p x = b}, φ z.1 ∂fiberVolume h b =
        (∫⁻ z : {x : M // p x = b}, ENNReal.ofReal (φ z.1) ∂fiberVolume h b).toReal -
          (∫⁻ z : {x : M // p x = b}, ENNReal.ofReal (-φ z.1) ∂fiberVolume h b).toReal :=
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hint_Z b)
  simp_rw [hfib_eq]
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  let C' : ℝ := max C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right C 0
  have hvol_meas : Measurable (fun b : B ↦ (fiberVolume h b Set.univ).toReal) := by
    have heq : (fun b : B ↦ (fiberVolume h b Set.univ).toReal) =
        fun b ↦ (∫⁻ z : {x : M // p x = b}, (1 : M → ℝ≥0∞) z.1 ∂fiberVolume h b).toReal := by
      ext b; simp
    rw [heq]
    exact ENNReal.measurable_toReal.comp h1_spec.1
  have hvol_int : Integrable (fun b : B ↦ (fiberVolume h b Set.univ).toReal)
      (TauCeti.riemannianVolume J B) := by
    refine ⟨hvol_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_congr fun b ↦ ?_]
    · have h1 := h1_spec.2
      simp only [lintegral_one] at h1
      rw [← h1]
      exact measure_lt_top (TauCeti.riemannianVolume I M) Set.univ
    · rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hvol_fin b)]
  have hint_part (g : M → ℝ) (hg_meas : Measurable g) (hg_bound : ∀ x, g x ≤ C') :
      Integrable (fun b : B ↦
        (∫⁻ z : {x : M // p x = b}, ENNReal.ofReal (g z.1) ∂fiberVolume h b).toReal)
        (TauCeti.riemannianVolume J B) := by
    refine (hvol_int.const_mul C').mono' ?_ (.of_forall fun b ↦ ?_)
    · exact (ENNReal.measurable_toReal.comp
        (lintegral_eq_lintegral_fiber_and_measurable h
          (ENNReal.measurable_ofReal.comp hg_meas)).1).aestronglyMeasurable
    · rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      have hle : (∫⁻ z : {x : M // p x = b}, ENNReal.ofReal (g z.1) ∂fiberVolume h b) ≤
          ENNReal.ofReal C' * fiberVolume h b Set.univ := by
        calc (∫⁻ z : {x : M // p x = b}, ENNReal.ofReal (g z.1) ∂fiberVolume h b)
            ≤ ∫⁻ _ : {x : M // p x = b}, ENNReal.ofReal C' ∂fiberVolume h b :=
              lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hg_bound z.1)
          _ = ENNReal.ofReal C' * fiberVolume h b Set.univ := lintegral_const _
      calc (∫⁻ z : {x : M // p x = b}, ENNReal.ofReal (g z.1) ∂fiberVolume h b).toReal
          ≤ (ENNReal.ofReal C' * fiberVolume h b Set.univ).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hvol_fin b)) hle
        _ = C' * (fiberVolume h b Set.univ).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC'_nonneg]
  have htoReal_eq (g : M → ℝ) (hg_meas : Measurable g) (hg_bound : ∀ x, g x ≤ C') :
      (∫⁻ b, (∫⁻ z : {x : M // p x = b}, ENNReal.ofReal (g z.1) ∂fiberVolume h b)
        ∂TauCeti.riemannianVolume J B).toReal =
      ∫ b, (∫⁻ z : {x : M // p x = b}, ENNReal.ofReal (g z.1) ∂fiberVolume h b).toReal
        ∂TauCeti.riemannianVolume J B := by
    have hof := MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (hint_part g hg_meas hg_bound) (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    have hcongr :
        (∫⁻ b, ENNReal.ofReal
          ((∫⁻ z : {x : M // p x = b}, ENNReal.ofReal (g z.1) ∂fiberVolume h b).toReal)
          ∂TauCeti.riemannianVolume J B) =
        ∫⁻ b, (∫⁻ z : {x : M // p x = b}, ENNReal.ofReal (g z.1) ∂fiberVolume h b)
          ∂TauCeti.riemannianVolume J B := by
      refine lintegral_congr fun b ↦ ENNReal.ofReal_toReal ?_
      have hle : (∫⁻ z : {x : M // p x = b}, ENNReal.ofReal (g z.1) ∂fiberVolume h b) ≤
          ENNReal.ofReal C' * fiberVolume h b Set.univ :=
        (lintegral_mono fun (z : {x : M // p x = b}) ↦
          ENNReal.ofReal_le_ofReal (hg_bound z.1)).trans_eq (lintegral_const _)
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hvol_fin b)) hle
    rw [hcongr] at hof
    rw [← hof, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)]
  rw [htoReal_eq φ hφ.measurable fun x ↦ (le_abs_self (φ x)).trans
        ((Real.norm_eq_abs (φ x) ▸ hC x (Set.mem_univ x)).trans (le_max_left C 0)),
      htoReal_eq (fun x ↦ -φ x) hφ.neg.measurable fun x ↦ (neg_le_abs (φ x)).trans
        ((Real.norm_eq_abs (φ x) ▸ hC x (Set.mem_univ x)).trans (le_max_left C 0)),
      integral_sub
        (hint_part φ hφ.measurable fun x ↦ (le_abs_self (φ x)).trans
          ((Real.norm_eq_abs (φ x) ▸ hC x (Set.mem_univ x)).trans (le_max_left C 0)))
        (hint_part (fun x ↦ -φ x) hφ.neg.measurable fun x ↦ (neg_le_abs (φ x)).trans
          ((Real.norm_eq_abs (φ x) ▸ hC x (Set.mem_univ x)).trans (le_max_left C 0)))]

end CoareaIntegration

end PaperLib.IsRiemannianSubmersion
