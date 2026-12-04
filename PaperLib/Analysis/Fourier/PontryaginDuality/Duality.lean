module

public import PaperLib.Analysis.Fourier.PontryaginDuality.Basic
public import PaperLib.Analysis.Fourier.PontryaginDuality.Plancherel

import PaperLib.Analysis.MaximalDuality.ConvolutionLCA
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Function.StronglyMeasurable.InnerRegular
import TauCeti.MeasureTheory.Group.TypeTags

/-!
# General LCA Pontryagin Duality and Closed-Subgroup Duality

This module proves the general **Pontryagin Duality Theorem** for every locally compact Hausdorff
abelian (LCA) topological group `G`, without second countability or compactness assumptions,
together with closed-subgroup / quotient-group duality:

1. **Dual annihilator closedness**: `PontryaginDual.dualAnnihilator_isClosed` and
   `PontryaginDual.isClosed_addDualAnnihilator`.
2. **Evaluation homeomorphic embedding and closed range**:
   using Fourier inversion on compactly supported convolutions `u * ~u`,
   `PontryaginDual.isInducing_evalHom` proves that
   `mulEvalHom : G →ₜ* PontryaginDual (PontryaginDual G)` is a topological embedding
   (`PontryaginDual.isEmbedding_evalHom`) with closed image
   (`PontryaginDual.isClosed_range_evalHom`).
3. **Surjectivity of `mulEvalHom` and Pontryagin equivalence**:
   via the $L^2$ Plancherel unitary equivalence `MeasureTheory.plancherelEquiv` and
   Fourier–Stieltjes annihilation `MeasureTheory.eq_zero_ae_of_forall_integral_mul_eq_zero`,
   `PontryaginDual.evalHom_surjective` establishes surjectivity, yielding the canonical topological
   group isomorphism `PontryaginDual.evalMulEquiv : G ≃ₜ* PontryaginDual (PontryaginDual G)` and
   its additive counterpart `PontryaginDual.addEvalEquiv`.
4. **Closed-subgroup duality**: `PontryaginDual.dualQuotientEquivAnnihilator` identifies
   `PontryaginDual (G ⧸ H)` with `dualAnnihilator H`, `PontryaginDual.doubleDualAnnihilator_eq`
   establishes $(H^\perp)^\perp = H$, `PontryaginDual.quotientDualAnnihilatorEquiv` gives
   `(PontryaginDual G ⧸ dualAnnihilator H) ≃ₜ* PontryaginDual H`, and
   `PontryaginDual.restrictHom_surjective` proves that every continuous character on a closed
   subgroup `H ≤ G` extends to `G` (with additive counterparts `addQuotientDualAnnihilatorEquiv`
   and `addRestrictHom_surjective`).

## Main declarations

* `PontryaginDual.dualAnnihilator_isClosed`, `PontryaginDual.isClosed_addDualAnnihilator`
* `PontryaginDual.isInducing_evalHom`, `PontryaginDual.isEmbedding_evalHom`,
  `PontryaginDual.isClosed_range_evalHom`, `PontryaginDual.evalHom_surjective`
* `PontryaginDual.evalMulEquiv`, `PontryaginDual.addEvalEquiv`
* `PontryaginDual.dualQuotientEquivAnnihilator`, `PontryaginDual.doubleDualAnnihilator_eq`,
  `PontryaginDual.restrictHom`, `PontryaginDual.quotientDualAnnihilatorEquiv`,
  `PontryaginDual.restrictHom_surjective`, `PontryaginDual.addRestrictHom`,
  `PontryaginDual.addQuotientDualAnnihilatorEquiv`, `PontryaginDual.addRestrictHom_surjective`
* `PontryaginDual.evalMulEquiv_circle_witness`,
  `PontryaginDual.zmultiples_real_closed_subgroup_witness`
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory PontryaginDual Set Topology
open scoped CompactlySupported ENNReal InnerProductSpace NNReal Pointwise

namespace PontryaginDual

/-! ### 1. Closedness of Dual Annihilators -/

section Annihilator

/-- The dual annihilator `dualAnnihilator H` of any subgroup `H ≤ G` is closed in
`PontryaginDual G`. -/
theorem dualAnnihilator_isClosed {G : Type*} [CommGroup G] [TopologicalSpace G] (H : Subgroup G) :
    IsClosed (dualAnnihilator H : Set (PontryaginDual G)) := by
  have heq : (dualAnnihilator H : Set (PontryaginDual G)) =
      ⋂ x ∈ H, (fun χ : PontryaginDual G ↦ χ x) ⁻¹' {(1 : Circle)} := by
    ext χ
    simp [Set.mem_iInter, mem_dualAnnihilator_iff]
  rw [heq]
  exact isClosed_biInter fun x _ ↦
    isClosed_singleton.preimage (continuous_eval_const (F := G →ₜ* Circle) x)

/-- Additive-group version of `dualAnnihilator_isClosed`. -/
theorem isClosed_addDualAnnihilator {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (H : AddSubgroup G) :
    IsClosed (dualAnnihilator (H.toSubgroup) : Set (PontryaginDual (Multiplicative G))) := by
  have heq : (dualAnnihilator (H.toSubgroup) : Set (PontryaginDual (Multiplicative G))) =
      ⋂ x ∈ H, (fun χ : PontryaginDual (Multiplicative G) ↦ χ (.ofAdd x)) ⁻¹' {(1 : Circle)} := by
    ext χ
    simp [Set.mem_iInter, mem_dualAnnihilator_iff]
  rw [heq]
  exact isClosed_biInter fun x _ ↦
    isClosed_singleton.preimage
      (continuous_eval_const (F := Multiplicative G →ₜ* Circle) (Multiplicative.ofAdd x))

end Annihilator

/-! ### 2. Evaluation Map as a Closed Topological Embedding -/

section Embedding

private lemma isInducing_of_nhds_one {A B : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    {f : A →* B} (hf : Continuous f)
    (h1 : ∀ U ∈ 𝓝 (1 : A), ∃ W ∈ 𝓝 (1 : B), f ⁻¹' W ⊆ U) :
    Topology.IsInducing f := by
  rw [Topology.isInducing_iff_nhds]
  intro a
  refine le_antisymm hf.continuousAt.le_comap ?_
  intro s hs
  have hs1 : (fun y ↦ a * y) ⁻¹' s ∈ 𝓝 (1 : A) :=
    (continuous_const_mul a).continuousAt.preimage_mem_nhds (by simpa using hs)
  obtain ⟨W, hW, hWf⟩ := h1 _ hs1
  have hW' : (fun z ↦ (f a)⁻¹ * z) ⁻¹' W ∈ 𝓝 (f a) :=
    (continuous_const_mul (f a)⁻¹).continuousAt.preimage_mem_nhds (by simpa using hW)
  refine Filter.mem_comap.mpr ⟨_, hW', fun x hx ↦ ?_⟩
  have hfx : f (a⁻¹ * x) ∈ W := by simpa [map_mul, map_inv] using hx
  have hax : a⁻¹ * x ∈ (fun y ↦ a * y) ⁻¹' s := hWf hfx
  simpa [mul_inv_cancel_left] using hax

/-- For any LCA Hausdorff additive group `G`, the evaluation homomorphism `mulEvalHom` on
`Multiplicative G` is topologically inducing. -/
theorem isInducing_evalHom_multiplicative {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] :
    Topology.IsInducing (mulEvalHom (G := Multiplicative G)) := by
  refine isInducing_of_nhds_one (mulEvalHom (G := Multiplicative G)).continuous fun U hU ↦ ?_
  let U₀ : Set G := Multiplicative.ofAdd ⁻¹' U
  have hU₀ : U₀ ∈ 𝓝 (0 : G) := hU
  have hsub_cont : Continuous (fun p : G × G ↦ p.1 - p.2) := continuous_fst.sub continuous_snd
  have hpre : (fun p : G × G ↦ p.1 - p.2) ⁻¹' U₀ ∈ 𝓝 (0 : G) ×ˢ 𝓝 (0 : G) := by
    rw [← nhds_prod_eq]
    exact (hsub_cont.continuousAt (x := (0, 0))).preimage_mem_nhds (by simpa using hU₀)
  obtain ⟨V₁, hV₁, V₂, hV₂, hV₁₂⟩ := Filter.mem_prod_iff.mp hpre
  let V := V₁ ∩ V₂
  have hV_mem : V ∈ 𝓝 (0 : G) := Filter.inter_mem hV₁ hV₂
  have hVU : V ×ˢ V ⊆ (fun p : G × G ↦ p.1 - p.2) ⁻¹' U₀ := fun p hp ↦
    hV₁₂ (Set.mk_mem_prod hp.1.1 hp.2.2)
  obtain ⟨V₀, hV₀V, hV₀_open, h0V₀⟩ := mem_nhds_iff.mp hV_mem
  obtain ⟨K, hK_comp, hK_nhds, hKV₀⟩ := exists_compact_subset hV₀_open h0V₀
  obtain ⟨u, hu0, huK, hu_supp, _⟩ :=
    exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (0 : G)))
      isOpen_interior.isClosed_compl
      (Set.disjoint_compl_right_iff_subset.mpr (Set.singleton_subset_iff.mpr hK_nhds))
  let uC : C_c(G, ℂ) :=
    ⟨⟨fun x ↦ (u x : ℂ), Complex.continuous_ofReal.comp u.continuous⟩,
      HasCompactSupport.intro' hu_supp hu_supp.isClosed fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport hx]⟩
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let GD := PontryaginDual (Multiplicative G)
  let _ : MeasurableSpace GD := borel GD
  have _ : BorelSpace GD := ⟨rfl⟩
  let m : Measure G := Measure.addHaar
  let f : G → ℂ := addConv m uC (starReflect uC)
  let F_ext : PontryaginDual GD → ℂ := fun Φ ↦
    ∫ χ, addL1FourierTransform m f χ * (Φ χ : ℂ) ∂(dualHaarMeasure m)
  have hf_int : Integrable (addL1FourierTransform m f) (dualHaarMeasure m) :=
    integrable_addL1FourierTransform_addConv_starReflect m uC uC
  have hF_cont : Continuous F_ext := by
    have : T2Space GD := inferInstance
    have hcont_l1 : Continuous (l1FourierTransform (dualHaarMeasure m)
        (addL1FourierTransform m f)) :=
      continuous_l1FourierTransform hf_int
    have h_eq : F_ext = fun Φ ↦
        l1FourierTransform (dualHaarMeasure m) (addL1FourierTransform m f) Φ⁻¹ := by
      ext Φ
      rw [l1FourierTransform_apply]
      refine integral_congr_ae (.of_forall fun χ ↦ ?_)
      have hinv : (Φ χ : ℂ) = star (Φ⁻¹ χ : ℂ) := by
        change ((Φ χ : Circle) : ℂ) = star (((Φ χ)⁻¹ : Circle) : ℂ)
        rw [Circle.coe_inv_eq_conj, ← RCLike.star_def, star_star]
      dsimp only
      rw [hinv]
    rw [h_eq]
    exact hcont_l1.comp continuous_inv
  have hF_eval : ∀ x : G, F_ext (mulEvalHom (.ofAdd x)) = f x := fun x ↦ by
    change ∫ χ, addL1FourierTransform m f χ * (χ (.ofAdd x) : ℂ) ∂(dualHaarMeasure m) = f x
    exact (addConv_starReflect_eq_integral_addL1FourierTransform m uC uC x).symm
  have hf0_ne : f 0 ≠ 0 := by
    have hf0 : f 0 = ((∫ y, u y * u y ∂m : ℝ) : ℂ) := by
      have hreal : Complex.ofRealCLM (∫ y, (u y * u y : ℝ) ∂m) =
          ∫ y, Complex.ofRealCLM (u y * u y : ℝ) ∂m :=
        (Complex.ofRealCLM.integral_comp_comm
          ((u.continuous.mul u.continuous).integrable_of_hasCompactSupport
            hu_supp.mul_left)).symm
      change ∫ y, uC y * starReflect uC (0 - y) ∂m = Complex.ofRealCLM (∫ y, (u y * u y : ℝ) ∂m)
      rw [hreal]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp [uC, starReflect_apply, RCLike.star_def]
    have hpos : 0 < ∫ y, u y * u y ∂m :=
      (u.continuous.mul u.continuous).integral_pos_of_hasCompactSupport_nonneg_ne_zero
        hu_supp.mul_left (fun y ↦ mul_self_nonneg _) (x := 0)
        (by simp [hu0 (Set.mem_singleton 0)])
    rw [hf0]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hf_supp : ∀ x : G, f x ≠ 0 → x ∈ U₀ := by
    intro x hfx
    by_contra hxU
    apply hfx
    refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ interior K
    · have hyx : y - x ∉ interior K := by
        intro hmem
        have h1 : y ∈ V := hV₀V (hKV₀ (interior_subset hy))
        have h2 : y - x ∈ V := hV₀V (hKV₀ (interior_subset hmem))
        have hsub : y - (y - x) ∈ U₀ := hVU (Set.mk_mem_prod h1 h2)
        rw [sub_sub_cancel] at hsub
        exact hxU hsub
      have huyx : u (y - x) = 0 := huK hyx
      simp [uC, starReflect_apply, huyx]
    · have huy : u y = 0 := huK hy
      simp [uC, huy]
  refine ⟨F_ext ⁻¹' {0}ᶜ, ?_, fun x hx ↦ ?_⟩
  · exact isClosed_singleton.isOpen_compl.preimage hF_cont |>.mem_nhds (by
      change F_ext 1 ≠ 0
      have h1 : (1 : PontryaginDual GD) = mulEvalHom (.ofAdd (0 : G)) := by simp
      rw [h1, hF_eval 0]
      exact hf0_ne)
  · have hfx : f x.toAdd ≠ 0 := by
      have : F_ext (mulEvalHom x) ≠ 0 := hx
      rwa [← ofAdd_toAdd x, hF_eval x.toAdd] at this
    exact hf_supp x.toAdd hfx

private def mulAddContinuousEquiv (G : Type*) [CommGroup G] [TopologicalSpace G] :
    G ≃ₜ* Multiplicative (Additive G) where
  toFun := Multiplicative.ofAdd ∘ Additive.ofMul
  invFun := Additive.toMul ∘ Multiplicative.toAdd
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

private def addMulContinuousEquiv (G : Type*) [CommGroup G] [TopologicalSpace G] :
    Multiplicative (Additive G) ≃ₜ* G :=
  (mulAddContinuousEquiv G).symm

/-- For any LCA Hausdorff topological group `G`, the evaluation homomorphism `mulEvalHom` is
topologically inducing. -/
theorem isInducing_evalHom {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] :
    Topology.IsInducing (mulEvalHom (G := G)) := by
  have : T2Space (Additive G) := ‹T2Space G›
  let e := mulAddContinuousEquiv G
  have hind : Topology.IsInducing (mulEvalHom (G := Multiplicative (Additive G))) :=
    isInducing_evalHom_multiplicative (G := Additive G)
  let e1 : PontryaginDual (Multiplicative (Additive G)) ≃ₜ* PontryaginDual G :=
    PontryaginDual.dualCongr e
  let e2 : PontryaginDual (PontryaginDual G) ≃ₜ*
      PontryaginDual (PontryaginDual (Multiplicative (Additive G))) :=
    PontryaginDual.dualCongr e1
  have hcomp : ⇑(mulEvalHom (G := G)) =
      ⇑e2.symm ∘ ⇑(mulEvalHom (G := Multiplicative (Additive G))) ∘ ⇑e := by
    ext x χ
    rfl
  rw [hcomp]
  exact (e2.symm.toHomeomorph.isInducing.comp hind).comp e.toHomeomorph.isInducing

/-- For any LCA Hausdorff group `G`, `mulEvalHom : G →ₜ* PontryaginDual (PontryaginDual G)` is a
topological embedding. -/
theorem isEmbedding_evalHom {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] :
    Topology.IsEmbedding (mulEvalHom (G := G)) :=
  ⟨isInducing_evalHom, evalHom_injective⟩

/-- For any LCA Hausdorff group `G`, the image `Set.range (mulEvalHom (G := G))` is closed in
`PontryaginDual (PontryaginDual G)`. -/
theorem isClosed_range_evalHom {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] :
    IsClosed (Set.range (mulEvalHom (G := G))) := by
  let H : Subgroup (PontryaginDual (PontryaginDual G)) := (mulEvalHom (G := G)).toMonoidHom.range
  change IsClosed (H : Set (PontryaginDual (PontryaginDual G)))
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : G)
  have hnhd1 : 𝓝 (1 : G) = comap (mulEvalHom (G := G)) (𝓝 1) := by
    simpa [map_one] using isInducing_evalHom.nhds_eq_comap (1 : G)
  have hK_comap : K ∈ comap (mulEvalHom (G := G)) (𝓝 1) := hnhd1 ▸ hK_nhds
  obtain ⟨V₁, hV₁_mem, hV₁K⟩ := Filter.mem_comap.mp hK_comap
  obtain ⟨V₀, hV₀V₁, hV₀_open, h1V₀⟩ := mem_nhds_iff.mp hV₁_mem
  let V : Set (PontryaginDual (PontryaginDual G)) := V₀ ∩ (·⁻¹) ⁻¹' V₀
  have hV_open : IsOpen V := hV₀_open.inter (hV₀_open.preimage continuous_inv)
  have h1V : (1 : PontryaginDual (PontryaginDual G)) ∈ V := ⟨h1V₀, by simpa using h1V₀⟩
  have hV_symm : ∀ z ∈ V, z⁻¹ ∈ V := fun z ⟨hz1, hz2⟩ ↦ ⟨hz2, by simpa using hz1⟩
  have hVH : V ∩ H ⊆ mulEvalHom '' K := by
    rintro _ ⟨⟨hz0, _⟩, ⟨x, rfl⟩⟩
    exact ⟨x, hV₁K (hV₀V₁ hz0), rfl⟩
  have hC_closed : IsClosed (mulEvalHom '' K) :=
    (hK_comp.image (mulEvalHom (G := G)).continuous).isClosed
  rw [← closure_eq_iff_isClosed]
  refine subset_antisymm (fun y hy ↦ ?_) subset_closure
  have hy_nhd : (fun z ↦ z * y⁻¹) ⁻¹' V ∈ 𝓝 y :=
    (hV_open.preimage (continuous_mul_const y⁻¹)).mem_nhds (by simp [h1V])
  obtain ⟨h₀, hh₀_mem, hh₀H⟩ := mem_closure_iff_nhds.mp hy _ hy_nhd
  let y₀ := y * h₀⁻¹
  have hy₀V : y₀ ∈ V := by
    have : h₀ * y⁻¹ ∈ V := hh₀_mem
    simpa [y₀, mul_inv_rev] using hV_symm (h₀ * y⁻¹) this
  have hy₀_clos : y₀ ∈ closure (H : Set (PontryaginDual (PontryaginDual G))) := by
    rw [mem_closure_iff_nhds]
    intro N hN
    have hN' : (fun z ↦ z * h₀⁻¹) ⁻¹' N ∈ 𝓝 y :=
      (continuous_mul_const h₀⁻¹).continuousAt.preimage_mem_nhds hN
    obtain ⟨h, hhN, hhH⟩ := mem_closure_iff_nhds.mp hy _ hN'
    exact ⟨h * h₀⁻¹, hhN, H.mul_mem hhH (H.inv_mem hh₀H)⟩
  have hy₀C : y₀ ∈ mulEvalHom '' K := by
    rw [← hC_closed.closure_eq, mem_closure_iff_nhds]
    intro M hM
    obtain ⟨h, hhMV, hhH⟩ := mem_closure_iff_nhds.mp hy₀_clos _ (Filter.inter_mem hM
      (hV_open.mem_nhds hy₀V))
    exact ⟨h, hhMV.1, hVH ⟨hhMV.2, hhH⟩⟩
  obtain ⟨x, _, hx_eq⟩ := hy₀C
  have hy₀H : y₀ ∈ H := ⟨x, hx_eq⟩
  have hy_eq : y = y₀ * h₀ := by simp [y₀]
  exact hy_eq ▸ H.mul_mem hy₀H hh₀H

end Embedding

/-! ### 3. Surjectivity of `mulEvalHom` and Full Pontryagin Duality -/

section Duality

private def mulTranslateLp {E : Type*} [Group E] [MeasurableSpace E] [MeasurableMul E]
    (ν : Measure E) [ν.IsMulRightInvariant] (h : E) : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 ν :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_mul_right ν h)
    (measurePreserving_mul_right ν h⁻¹) (Filter.EventuallyEq.of_eq (funext fun x ↦ by simp))

private lemma coeFn_mulTranslateLp {E : Type*} [Group E] [MeasurableSpace E] [MeasurableMul E]
    (ν : Measure E) [ν.IsMulRightInvariant] (h : E) (f : Lp ℂ 2 ν) :
    ⇑(mulTranslateLp ν h f) =ᵐ[ν] ⇑f ∘ (· * h) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ _ _ _ f

private lemma memLp_mul_unit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {φ : X → ℂ} (hφ : Measurable φ) (hbd : ∀ x, ‖φ x‖ ≤ 1) (u : Lp ℂ 2 μ) :
    MemLp (fun x ↦ φ x * u x) 2 μ := by
  have hasm : AEStronglyMeasurable (fun x ↦ φ x * u x) μ :=
    hφ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)
  refine (Lp.memLp u).mono hasm (.of_forall fun x ↦ ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hbd x)

private def modLp {X : Type*} [MeasurableSpace X] (μ : Measure X) {φ : X → ℂ}
    (hφ : Measurable φ) (hbd : ∀ x, ‖φ x‖ ≤ 1) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_mul_unit hφ hbd u).toLp (fun x ↦ φ x * u x)
      map_add' := fun u v ↦ Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp (memLp_mul_unit hφ hbd (u + v)),
          Lp.coeFn_add ((memLp_mul_unit hφ hbd u).toLp _)
            ((memLp_mul_unit hφ hbd v).toLp _),
          MemLp.coeFn_toLp (memLp_mul_unit hφ hbd u),
          MemLp.coeFn_toLp (memLp_mul_unit hφ hbd v),
          Lp.coeFn_add u v] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c u ↦ Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp (memLp_mul_unit hφ hbd (c • u)),
          Lp.coeFn_smul c ((memLp_mul_unit hφ hbd u).toLp _),
          MemLp.coeFn_toLp (memLp_mul_unit hφ hbd u), Lp.coeFn_smul c u] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Pi.smul_apply,
          smul_eq_mul]
        ring }
    1 fun u ↦ by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) ?_
      change eLpNorm (⇑((memLp_mul_unit hφ hbd u).toLp _)) 2 μ ≤ eLpNorm (⇑u) 2 μ
      refine (eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_mul_unit hφ hbd u))).trans_le ?_
      exact eLpNorm_mono (memLp_mul_unit hφ hbd u).aestronglyMeasurable fun x ↦ by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hbd x)

private lemma coeFn_modLp {X : Type*} [MeasurableSpace X] (μ : Measure X) {φ : X → ℂ}
    (hφ : Measurable φ) (hbd : ∀ x, ‖φ x‖ ≤ 1) (u : Lp ℂ 2 μ) :
    ⇑(modLp μ hφ hbd u) =ᵐ[μ] fun x ↦ φ x * u x :=
  MemLp.coeFn_toLp (memLp_mul_unit hφ hbd u)

private lemma continuous_dual_eval_star {A : Type*} [AddCommGroup A] [TopologicalSpace A] (x : A) :
    Continuous (fun Ψ : PontryaginDual (Multiplicative A) ↦ star (Ψ (.ofAdd x) : ℂ)) :=
  continuous_star.comp (continuous_subtype_val.comp
    (continuous_eval_const (F := Multiplicative A →ₜ* Circle) (Multiplicative.ofAdd x)))

private lemma plancherelEquiv_translateLp {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [LocallyCompactSpace A] [T2Space A] [MeasurableSpace A]
    [BorelSpace A] (mA : Measure A) [mA.IsAddHaarMeasure] [mA.Regular]
    [MeasurableSpace (PontryaginDual (Multiplicative A))]
    [BorelSpace (PontryaginDual (Multiplicative A))]
    (γ : A) (u : Lp ℂ 2 mA) :
    plancherelEquiv mA (mA.translateLp 2 (-γ) u) =
      modLp (dualHaarMeasure mA) (continuous_dual_eval_star γ).measurable
        (fun Ψ ↦ by simp [Circle.norm_coe])
        (plancherelEquiv mA u) := by
  have hφ_m : Measurable (fun Ψ : PontryaginDual (Multiplicative A) ↦
      star (Ψ (.ofAdd γ) : ℂ)) := (continuous_dual_eval_star γ).measurable
  have hφ_bd : ∀ Ψ : PontryaginDual (Multiplicative A), ‖star (Ψ (.ofAdd γ) : ℂ)‖ ≤ 1 :=
    fun _ ↦ by simp [Circle.norm_coe]
  let g₁ : Lp ℂ 2 mA → Lp ℂ 2 (dualHaarMeasure mA) :=
    fun v ↦ plancherelEquiv mA (mA.translateLp 2 (-γ) v)
  let g₂ : Lp ℂ 2 mA → Lp ℂ 2 (dualHaarMeasure mA) :=
    fun v ↦ modLp (dualHaarMeasure mA) hφ_m hφ_bd (plancherelEquiv mA v)
  have hg₁ : Continuous g₁ :=
    (plancherelEquiv mA).continuous.comp (mA.translateLp 2 (-γ)).continuous
  have hg₂ : Continuous g₂ :=
    (modLp (dualHaarMeasure mA) hφ_m hφ_bd).continuous.comp (plancherelEquiv mA).continuous
  have heq : g₁ = g₂ := (denseRange_ccToLp mA).equalizer hg₁ hg₂ <| funext fun f ↦ by
    let fx : C_c(A, ℂ) :=
      { toFun := fun y ↦ f (y - γ)
        continuous_toFun := f.continuous.comp (continuous_id.sub continuous_const)
        hasCompactSupport' :=
          f.hasCompactSupport.comp_homeomorph (Homeomorph.subRight γ) }
    have hfx : mA.translateLp 2 (-γ) (ccToLp mA f) = ccToLp mA fx := Lp.ext <| by
      filter_upwards [coeFn_ccToLp mA fx, mA.coeFn_translateLp (-γ) (ccToLp mA f),
        (measurePreserving_add_right mA (-γ)).quasiMeasurePreserving.ae_eq_comp
          (coeFn_ccToLp mA f)] with y hy1 hy2 hy3
      have htr : (mA.translateLp 2 (-γ) (ccToLp mA f)) y = f (y - γ) := by
        simpa [Function.comp_apply, sub_eq_add_neg] using hy2.trans hy3
      rw [htr]; exact hy1.symm
    change plancherelEquiv mA (mA.translateLp 2 (-γ) (ccToLp mA f)) =
      modLp (dualHaarMeasure mA) hφ_m hφ_bd (plancherelEquiv mA (ccToLp mA f))
    rw [hfx, plancherelEquiv_ccToLp, plancherelEquiv_ccToLp]
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_addL1FourierTransform mA fx),
      coeFn_modLp (dualHaarMeasure mA) hφ_m hφ_bd _,
      MemLp.coeFn_toLp (memLp_addL1FourierTransform mA f)] with Ψ h1 h2 h3
    rw [h1, h2, h3]
    exact addL1FourierTransform_translate_neg mA f γ Ψ
  exact congrArg (fun T : Lp ℂ 2 mA → Lp ℂ 2 (dualHaarMeasure mA) ↦ T u) heq

private lemma plancherelEquiv_modLp {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [LocallyCompactSpace A] [T2Space A] [MeasurableSpace A]
    [BorelSpace A] (mA : Measure A) [mA.IsAddHaarMeasure] [mA.Regular]
    [MeasurableSpace (PontryaginDual (Multiplicative A))]
    [BorelSpace (PontryaginDual (Multiplicative A))]
    (η : PontryaginDual (Multiplicative A)) (u : Lp ℂ 2 mA) :
    plancherelEquiv mA (modLp mA
      (continuous_subtype_val.comp (η.continuous.comp continuous_ofAdd)).measurable
      (fun y ↦ by change ‖(η (.ofAdd y) : ℂ)‖ ≤ 1; simp [Circle.norm_coe]) u) =
      mulTranslateLp (dualHaarMeasure mA) η⁻¹ (plancherelEquiv mA u) := by
  have hφ_m : Measurable (fun y : A ↦ (η (.ofAdd y) : ℂ)) :=
    (continuous_subtype_val.comp (η.continuous.comp continuous_ofAdd)).measurable
  have hφ_bd : ∀ y : A, ‖(η (.ofAdd y) : ℂ)‖ ≤ 1 := fun _ ↦ by simp [Circle.norm_coe]
  let g₁ : Lp ℂ 2 mA → Lp ℂ 2 (dualHaarMeasure mA) :=
    fun v ↦ plancherelEquiv mA (modLp mA hφ_m hφ_bd v)
  let g₂ : Lp ℂ 2 mA → Lp ℂ 2 (dualHaarMeasure mA) :=
    fun v ↦ mulTranslateLp (dualHaarMeasure mA) η⁻¹ (plancherelEquiv mA v)
  have hg₁ : Continuous g₁ := (plancherelEquiv mA).continuous.comp (modLp mA hφ_m hφ_bd).continuous
  have hg₂ : Continuous g₂ :=
    (mulTranslateLp (dualHaarMeasure mA) η⁻¹).continuous.comp (plancherelEquiv mA).continuous
  have heq : g₁ = g₂ := (denseRange_ccToLp mA).equalizer hg₁ hg₂ <| funext fun f ↦ by
    let mf : C_c(A, ℂ) :=
      { toFun := fun y ↦ (η (.ofAdd y) : ℂ) * f y
        continuous_toFun :=
          (continuous_subtype_val.comp (η.continuous.comp continuous_ofAdd)).mul f.continuous
        hasCompactSupport' := f.hasCompactSupport.mul_left }
    have hmf : modLp mA hφ_m hφ_bd (ccToLp mA f) = ccToLp mA mf := Lp.ext <| by
      filter_upwards [coeFn_modLp mA hφ_m hφ_bd (ccToLp mA f), coeFn_ccToLp mA f,
        coeFn_ccToLp mA mf] with y h1 h2 h3
      rw [h1, h2, h3]; rfl
    change plancherelEquiv mA (modLp mA hφ_m hφ_bd (ccToLp mA f)) =
      mulTranslateLp (dualHaarMeasure mA) η⁻¹ (plancherelEquiv mA (ccToLp mA f))
    rw [hmf, plancherelEquiv_ccToLp, plancherelEquiv_ccToLp]
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_addL1FourierTransform mA mf),
      coeFn_mulTranslateLp (dualHaarMeasure mA) η⁻¹ _,
      (measurePreserving_mul_right (dualHaarMeasure mA) η⁻¹).quasiMeasurePreserving.ae_eq_comp
        (MemLp.coeFn_toLp (memLp_addL1FourierTransform mA f))] with Ψ h1 h2 h3
    rw [h1, h2, h3, Function.comp_apply]
    rw [addL1FourierTransform_apply, addL1FourierTransform_apply]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    change (η (.ofAdd y) : ℂ) * f y * star (Ψ (.ofAdd y) : ℂ) =
      f y * star ((Ψ * η⁻¹) (.ofAdd y) : ℂ)
    have hmul : ((Ψ * η⁻¹) (.ofAdd y) : ℂ) =
        (Ψ (.ofAdd y) : ℂ) * star (η (.ofAdd y) : ℂ) := by
      change ((Ψ (.ofAdd y) * (η (.ofAdd y))⁻¹ : Circle) : ℂ) = _
      rw [Circle.coe_mul, Circle.coe_inv_eq_conj, RCLike.star_def]
    rw [hmul, star_mul', star_star]; ring
  exact congrArg (fun T : Lp ℂ 2 mA → Lp ℂ 2 (dualHaarMeasure mA) ↦ T u) heq

private lemma ortho_dual_vanish {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    [T2Space (Additive (PontryaginDual (Multiplicative G)))]
    [MeasurableSpace (Additive (PontryaginDual (Multiplicative G)))]
    [BorelSpace (Additive (PontryaginDual (Multiplicative G)))]
    [MeasurableSpace
      (PontryaginDual (Multiplicative (Additive (PontryaginDual (Multiplicative G)))))]
    [BorelSpace
      (PontryaginDual (Multiplicative (Additive (PontryaginDual (Multiplicative G)))))]
    (mA : Measure (Additive (PontryaginDual (Multiplicative G))))
    [mA.IsAddHaarMeasure] [mA.Regular]
    (eA : PontryaginDual (Multiplicative (Additive (PontryaginDual (Multiplicative G)))) ≃ₜ*
      PontryaginDual (PontryaginDual (Multiplicative G)))
    (heA_eval : ∀ x : G, ∀ Ψ,
      eA (Ψ * (eA.symm (mulEvalHom (.ofAdd x)))⁻¹) * (eA Ψ)⁻¹ =
        (mulEvalHom (G := Multiplicative G) (.ofAdd x))⁻¹)
    (heA_apply : ∀ x : G, ∀ χ : Additive (PontryaginDual (Multiplicative G)),
      ((eA.symm (mulEvalHom (.ofAdd x))) (.ofAdd χ) : ℂ) = (χ.toMul (.ofAdd x) : ℂ))
    (V W K₁ K₂ : Set (PontryaginDual (PontryaginDual (Multiplicative G))))
    (hK₁V : interior K₁ ⊆ V) (hK₂W : interior K₂ ⊆ W)
    (hVW : ∀ a ∈ V, ∀ b ∈ W, a * b⁻¹ ∉ Set.range (mulEvalHom (G := Multiplicative G)))
    (φ₁ φ₂ : C(PontryaginDual (PontryaginDual (Multiplicative G)), ℝ))
    (hφ₁_0 : EqOn (⇑φ₁) 0 (interior K₁)ᶜ) (hφ₂_0 : EqOn (⇑φ₂) 0 (interior K₂)ᶜ)
    (Ψ₁ Ψ₂ : C_c(PontryaginDual (Multiplicative (Additive (PontryaginDual (Multiplicative G)))), ℂ))
    (hΨ₁ : ∀ Ψ, Ψ₁ Ψ = (φ₁ (eA Ψ) : ℂ)) (hΨ₂ : ∀ Ψ, Ψ₂ Ψ = (φ₂ (eA Ψ) : ℂ))
    (v₁ v₂ : Lp ℂ 2 (dualHaarMeasure mA))
    (hv1_ae : ⇑v₁ =ᵐ[dualHaarMeasure mA] ⇑Ψ₁) (hv2_ae : ⇑v₂ =ᵐ[dualHaarMeasure mA] ⇑Ψ₂)
    (u₁ u₂ : Lp ℂ 2 mA) (hu₁ : u₁ = (plancherelEquiv mA).symm v₁)
    (hu₂ : u₂ = (plancherelEquiv mA).symm v₂)
    (γ : Additive (PontryaginDual (Multiplicative G))) :
    (fun χ : Additive (PontryaginDual (Multiplicative G)) ↦
      (mA.translateLp 2 (-γ) u₁) χ * star (u₂ χ)) =ᵐ[mA] 0 := by
  let GD := PontryaginDual (Multiplicative G)
  let A := Additive GD
  let Ad := PontryaginDual (Multiplicative A)
  let ν := dualHaarMeasure mA
  let e_add : A ≃ₜ GD :=
    { toEquiv := Additive.toMul
      continuous_toFun := continuous_id
      continuous_invFun := continuous_id }
  let e_meas : A ≃ᵐ GD :=
    ⟨e_add.toEquiv, e_add.continuous.measurable, e_add.symm.continuous.measurable⟩
  let νGD : Measure GD := mA.map e_add
  have : νGD.Regular := Measure.Regular.map e_add
  have hint : Integrable (fun χ : A ↦ (mA.translateLp 2 (-γ) u₁) χ * star (u₂ χ)) mA := by
    refine (L2.integrable_inner u₂ (mA.translateLp 2 (-γ) u₁)).congr ?_
    filter_upwards with χ; rw [RCLike.inner_apply, ← RCLike.star_def, mul_comm]
  have hint_GD : Integrable (fun χ : GD ↦
      (mA.translateLp 2 (-γ) u₁) (e_add.symm χ) * star (u₂ (e_add.symm χ))) νGD := by
    have hcomp_eq : (fun χ : A ↦ (mA.translateLp 2 (-γ) u₁) (e_add.symm (e_meas χ)) *
          star (u₂ (e_add.symm (e_meas χ)))) =
        fun χ : A ↦ (mA.translateLp 2 (-γ) u₁) χ * star (u₂ χ) :=
      funext fun _ ↦ rfl
    rw [← hcomp_eq] at hint
    exact e_meas.measurableEmbedding.integrable_map_iff.mpr hint
  have hae_GD := eq_zero_ae_of_forall_integral_mul_eq_zero G hint_GD fun x ↦ by
    let αx : Ad := eA.symm (mulEvalHom (.ofAdd x))
    have hα_apply : ∀ χ : A, (αx (.ofAdd χ) : ℂ) = (χ.toMul (.ofAdd x) : ℂ) := heA_apply x
    have hφ_α_m : Measurable (fun χ : A ↦ (αx (.ofAdd χ) : ℂ)) :=
      (continuous_subtype_val.comp (αx.continuous.comp continuous_ofAdd)).measurable
    have hφ_α_bd : ∀ χ : A, ‖(αx (.ofAdd χ) : ℂ)‖ ≤ 1 := fun _ ↦ by simp [Circle.norm_coe]
    let w := modLp mA hφ_α_m hφ_α_bd (mA.translateLp 2 (-γ) u₁)
    have hinner_lhs :
        ∫ χ : GD, (χ (.ofAdd x) : ℂ) *
            ((mA.translateLp 2 (-γ) u₁) (e_add.symm χ) * star (u₂ (e_add.symm χ))) ∂νGD =
          ⟪u₂, w⟫_ℂ := by
      have hasm : AEStronglyMeasurable (fun χ : GD ↦ (χ (.ofAdd x) : ℂ) *
          ((mA.translateLp 2 (-γ) u₁) (e_add.symm χ) * star (u₂ (e_add.symm χ)))) νGD := by
        have hc : Continuous (fun χ : GD ↦ (χ (.ofAdd x) : ℂ)) :=
          continuous_subtype_val.comp (continuous_eval_const (F := Multiplicative G →ₜ* Circle)
            (Multiplicative.ofAdd x))
        exact hc.aestronglyMeasurable.mul hint_GD.aestronglyMeasurable
      rw [integral_map e_add.continuous.measurable.aemeasurable hasm, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_modLp mA hφ_α_m hφ_α_bd (mA.translateLp 2 (-γ) u₁)] with χ hχ
      rw [RCLike.inner_apply, hχ, hα_apply, ← RCLike.star_def]
      change ((Additive.toMul χ) (.ofAdd x) : ℂ) *
        ((mA.translateLp 2 (-γ) u₁) χ * star (u₂ χ)) = _
      ring
    have hinner_rhs : ⟪u₂, w⟫_ℂ = 0 := by
      rw [← (plancherelEquiv mA).inner_map_map u₂ w]
      have hγ_m : Measurable (fun Ψ : Ad ↦ star (Ψ (.ofAdd γ) : ℂ)) :=
        (continuous_dual_eval_star γ).measurable
      have hγ_bd : ∀ Ψ : Ad, ‖star (Ψ (.ofAdd γ) : ℂ)‖ ≤ 1 :=
        fun _ ↦ by simp [Circle.norm_coe]
      have heq1 := plancherelEquiv_modLp mA αx (mA.translateLp 2 (-γ) u₁)
      have heq2 := plancherelEquiv_translateLp mA γ u₁
      have hw_eq : plancherelEquiv mA w = mulTranslateLp ν αx⁻¹ (modLp ν hγ_m hγ_bd v₁) := by
        have hw0 : w = modLp mA
            (continuous_subtype_val.comp (αx.continuous.comp continuous_ofAdd)).measurable
            (fun y ↦ by change ‖(αx (.ofAdd y) : ℂ)‖ ≤ 1; simp [Circle.norm_coe])
            (mA.translateLp 2 (-γ) u₁) := rfl
        rw [hw0, heq1, heq2, hu₁, (plancherelEquiv mA).apply_symm_apply]
      have hv₂_eq : plancherelEquiv mA u₂ = v₂ := by rw [hu₂, (plancherelEquiv mA).apply_symm_apply]
      rw [hv₂_eq, hw_eq, L2.inner_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [coeFn_mulTranslateLp ν αx⁻¹ _,
        (measurePreserving_mul_right ν αx⁻¹).quasiMeasurePreserving.ae_eq_comp
          (coeFn_modLp ν hγ_m hγ_bd v₁),
        (measurePreserving_mul_right ν αx⁻¹).quasiMeasurePreserving.ae_eq_comp hv1_ae,
        hv2_ae] with Ψ h1 h2 h3 h4
      dsimp only [Function.comp_apply] at h1 h2 h3
      rw [RCLike.inner_apply, h1, h2, h3, h4]
      by_cases h₂ : eA Ψ ∈ interior K₂
      · by_cases h₁ : eA (Ψ * αx⁻¹) ∈ interior K₁
        · exfalso
          have hnot_mem := hVW _ (hK₁V h₁) _ (hK₂W h₂)
          exact hnot_mem ⟨(.ofAdd x)⁻¹, by rw [_root_.map_inv]; exact (heA_eval x Ψ).symm⟩
        · rw [hΨ₁ (Ψ * αx⁻¹), hφ₁_0 h₁]; simp
      · rw [hΨ₂ Ψ, hφ₂_0 h₂]; simp
    exact hinner_lhs.trans hinner_rhs
  exact (ae_of_ae_map e_add.continuous.measurable.aemeasurable hae_GD).mono fun _ h ↦ h

/-- For any LCA Hausdorff additive group `G`, `mulEvalHom` on `Multiplicative G` is surjective. -/
theorem evalHom_surjective_multiplicative {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] :
    Function.Surjective (mulEvalHom (G := Multiplicative G)) := by
  have : T2Space (Multiplicative G) := ‹T2Space G›
  by_contra hnot
  obtain ⟨Φ₀, hΦ₀⟩ := not_forall.mp hnot
  let GD := PontryaginDual (Multiplicative G)
  let GG := PontryaginDual GD
  let H : Set GG := Set.range (mulEvalHom (G := Multiplicative G))
  have hH_closed : IsClosed H := isClosed_range_evalHom (G := Multiplicative G)
  have hΦ₀_open : Hᶜ ∈ 𝓝 Φ₀ := hH_closed.isOpen_compl.mem_nhds hΦ₀
  have hcont_div : Continuous (fun p : GG × GG ↦ p.1 * p.2⁻¹) :=
    continuous_fst.mul (continuous_inv.comp continuous_snd)
  have hpre : (fun p : GG × GG ↦ p.1 * p.2⁻¹) ⁻¹' Hᶜ ∈ 𝓝 Φ₀ ×ˢ 𝓝 (1 : GG) := by
    rw [← nhds_prod_eq]
    exact (hcont_div.continuousAt (x := (Φ₀, 1))).preimage_mem_nhds (by simpa using hΦ₀_open)
  obtain ⟨V, hV_mem, W, hW_mem, hVW⟩ := Filter.mem_prod_iff.mp hpre
  obtain ⟨V₀, hV₀V, hV₀_open, hΦ₀V₀⟩ := mem_nhds_iff.mp hV_mem
  obtain ⟨W₀, hW₀W, hW₀_open, h1W₀⟩ := mem_nhds_iff.mp hW_mem
  obtain ⟨K₁, hK₁_comp, hK₁_nhds, hK₁V₀⟩ := exists_compact_subset hV₀_open hΦ₀V₀
  obtain ⟨K₂, hK₂_comp, hK₂_nhds, hK₂W₀⟩ := exists_compact_subset hW₀_open h1W₀
  obtain ⟨φ₁, hφ₁_1, hφ₁_0, hφ₁_supp, _⟩ :=
    exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := Φ₀))
      isOpen_interior.isClosed_compl
      (Set.disjoint_compl_right_iff_subset.mpr (Set.singleton_subset_iff.mpr hK₁_nhds))
  obtain ⟨φ₂, hφ₂_1, hφ₂_0, hφ₂_supp, _⟩ :=
    exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (1 : GG)))
      isOpen_interior.isClosed_compl
      (Set.disjoint_compl_right_iff_subset.mpr (Set.singleton_subset_iff.mpr hK₂_nhds))
  let _ : MeasurableSpace GD := borel GD
  have _ : BorelSpace GD := ⟨rfl⟩
  let A := Additive GD
  have : T2Space A := (inferInstance : T2Space GD)
  let _ : MeasurableSpace A := borel A
  have _ : BorelSpace A := ⟨rfl⟩
  let Ad := PontryaginDual (Multiplicative A)
  let _ : MeasurableSpace Ad := borel Ad
  have _ : BorelSpace Ad := ⟨rfl⟩
  let mA : Measure A := Measure.addHaar
  let eM : Multiplicative A ≃ₜ* GD := addMulContinuousEquiv GD
  let eA : Ad ≃ₜ* GG := (PontryaginDual.dualCongr eM).symm
  let Ψ₁ : C_c(Ad, ℂ) :=
    ⟨⟨fun Ψ ↦ (φ₁ (eA Ψ) : ℂ), Complex.continuous_ofReal.comp (φ₁.continuous.comp eA.continuous)⟩,
      (hφ₁_supp.comp_homeomorph eA.toHomeomorph).comp_left Complex.ofReal_zero⟩
  let Ψ₂ : C_c(Ad, ℂ) :=
    ⟨⟨fun Ψ ↦ (φ₂ (eA Ψ) : ℂ), Complex.continuous_ofReal.comp (φ₂.continuous.comp eA.continuous)⟩,
      (hφ₂_supp.comp_homeomorph eA.toHomeomorph).comp_left Complex.ofReal_zero⟩
  let ν := dualHaarMeasure mA
  let v₁ : Lp ℂ 2 ν := (Ψ₁.continuous.memLp_of_hasCompactSupport Ψ₁.hasCompactSupport).toLp Ψ₁
  let v₂ : Lp ℂ 2 ν := (Ψ₂.continuous.memLp_of_hasCompactSupport Ψ₂.hasCompactSupport).toLp Ψ₂
  let u₁ : Lp ℂ 2 mA := (plancherelEquiv mA).symm v₁
  let u₂ : Lp ℂ 2 mA := (plancherelEquiv mA).symm v₂
  have hv1_ae : ⇑v₁ =ᵐ[ν] ⇑Ψ₁ :=
    (Ψ₁.continuous.memLp_of_hasCompactSupport Ψ₁.hasCompactSupport).coeFn_toLp
  have hv2_ae : ⇑v₂ =ᵐ[ν] ⇑Ψ₂ :=
    (Ψ₂.continuous.memLp_of_hasCompactSupport Ψ₂.hasCompactSupport).coeFn_toLp
  have hv₁_ne : v₁ ≠ 0 := by
    intro h0
    have hae : ∀ᵐ Ψ ∂ν, Ψ₁ Ψ = 0 := by
      filter_upwards [hv1_ae, Lp.coeFn_zero ℂ 2 ν] with Ψ h1 h2
      rw [← h1, h0, h2]; rfl
    have hopen : IsOpen {Ψ : Ad | Ψ₁ Ψ ≠ 0} :=
      isClosed_singleton.isOpen_compl.preimage Ψ₁.continuous
    have hpos : 0 < ν {Ψ : Ad | Ψ₁ Ψ ≠ 0} :=
      hopen.measure_pos ν ⟨eA.symm Φ₀, by
        change (φ₁ (eA (eA.symm Φ₀)) : ℂ) ≠ 0
        rw [eA.apply_symm_apply, hφ₁_1 (Set.mem_singleton Φ₀)]
        simp⟩
    exact hpos.ne' (ae_iff.mp hae)
  have hv₂_ne : v₂ ≠ 0 := by
    intro h0
    have hae : ∀ᵐ Ψ ∂ν, Ψ₂ Ψ = 0 := by
      filter_upwards [hv2_ae, Lp.coeFn_zero ℂ 2 ν] with Ψ h1 h2
      rw [← h1, h0, h2]; rfl
    have hopen : IsOpen {Ψ : Ad | Ψ₂ Ψ ≠ 0} :=
      isClosed_singleton.isOpen_compl.preimage Ψ₂.continuous
    have hpos : 0 < ν {Ψ : Ad | Ψ₂ Ψ ≠ 0} :=
      hopen.measure_pos ν ⟨1, by
        change (φ₂ (eA 1) : ℂ) ≠ 0
        rw [_root_.map_one, hφ₂_1 (Set.mem_singleton (1 : GG))]
        simp⟩
    exact hpos.ne' (ae_iff.mp hae)
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ hv₁_ne (by simpa [u₁] using congrArg (plancherelEquiv mA) h0)
  have hu₂_ne : u₂ ≠ 0 := fun h0 ↦ hv₂_ne (by simpa [u₂] using congrArg (plancherelEquiv mA) h0)
  have heA_eval : ∀ x : G, ∀ Ψ : Ad,
      eA (Ψ * (eA.symm (mulEvalHom (.ofAdd x)))⁻¹) * (eA Ψ)⁻¹ =
        (mulEvalHom (G := Multiplicative G) (.ofAdd x))⁻¹ := fun x Ψ ↦ by
    rw [_root_.map_mul, _root_.map_inv, mul_right_comm, mul_inv_cancel, one_mul,
      eA.apply_symm_apply]
  have hvanish : ∀ γ : A, (fun χ : A ↦
      (mA.translateLp 2 (-γ) u₁) χ * star (u₂ χ)) =ᵐ[mA] 0 :=
    ortho_dual_vanish mA eA heA_eval (fun _ _ ↦ rfl) V W K₁ K₂
      (fun _ hz ↦ hV₀V (hK₁V₀ (interior_subset hz)))
      (fun _ hz ↦ hW₀W (hK₂W₀ (interior_subset hz)))
      (fun a ha b hb ↦ hVW (Set.mk_mem_prod ha hb))
      φ₁ φ₂ hφ₁_0 hφ₂_0 Ψ₁ Ψ₂ (fun _ ↦ rfl) (fun _ ↦ rfl)
      v₁ v₂ hv1_ae hv2_ae u₁ u₂ rfl rfl
  let u₁₀ := (Lp.aestronglyMeasurable u₁).mk (⇑u₁)
  let u₂₀ := (Lp.aestronglyMeasurable u₂).mk (⇑u₂)
  have hu₁_ae : (⇑u₁ : A → ℂ) =ᵐ[mA] u₁₀ := (Lp.aestronglyMeasurable u₁).ae_eq_mk
  have hu₂_ae : (⇑u₂ : A → ℂ) =ᵐ[mA] u₂₀ := (Lp.aestronglyMeasurable u₂).ae_eq_mk
  have extract_core : ∀ (u : Lp ℂ 2 mA) (u₀ : A → ℂ), u ≠ 0 → (⇑u =ᵐ[mA] u₀) →
      Measurable u₀ → ∃ (C : Set A) (δ : ℝ), 0 < δ ∧ IsCompact C ∧ 0 < mA C ∧
        ∀ χ ∈ C, δ ≤ ‖u₀ χ‖ := by
    intro u u₀ hu_ne hu_ae hu_m
    have hnot : ¬ ∀ n : ℕ, mA {χ | (1 : ℝ) / ((n : ℝ) + 1) ≤ ‖u₀ χ‖} = 0 := by
      intro hall
      apply hu_ne
      apply Lp.ext
      filter_upwards [hu_ae, Lp.coeFn_zero ℂ 2 mA,
        ae_iff.mpr (show mA {χ | ¬ u₀ χ = 0} = 0 from
          measure_mono_null (fun χ hχ ↦ by
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hχ)
            exact Set.mem_iUnion.mpr ⟨n, hn.le⟩) (measure_iUnion_null hall))] with χ h1 h2 h3
      rw [h1, h3, h2, Pi.zero_apply]
    obtain ⟨n, hn0⟩ := not_forall.mp hnot
    let E := {χ : A | (1 : ℝ) / ((n : ℝ) + 1) ≤ ‖u₀ χ‖}
    have hE_m : MeasurableSet E := (continuous_norm.measurable.comp hu_m) measurableSet_Ici
    have hE_fin : mA E < ∞ := by
      have hu_mem : MemLp u₀ 2 mA := (Lp.memLp u).ae_eq hu_ae
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ 2) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      have h1 : ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ 2) * mA E ≤
          ∫⁻ χ, ‖u₀ χ‖ₑ ^ (2 : ℝ) ∂mA := by
        rw [← setLIntegral_const]
        refine (setLIntegral_mono' hE_m fun χ hx ↦ ?_).trans (setLIntegral_le_lintegral _ _)
        rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hx 2)
      have hlt : ∫⁻ χ, ‖u₀ χ‖ₑ ^ (2 : ℝ) ∂mA < ∞ := by
        have h_eq := hu_mem.eLpNorm_lt_top
        rwa [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
          hu_mem.aestronglyMeasurable] at h_eq
      calc mA E ≤ (ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ 2))⁻¹ *
              ∫⁻ χ, ‖u₀ χ‖ₑ ^ (2 : ℝ) ∂mA := by
            rw [← ENNReal.mul_le_iff_le_inv hpos.ne' ENNReal.ofReal_ne_top]; exact h1
        _ < ⊤ := ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hpos) hlt
    have hE_pos : 0 < mA E := pos_iff_ne_zero.mpr hn0
    rw [hE_m.measure_eq_iSup_isCompact_of_ne_top hE_fin.ne] at hE_pos
    rcases lt_iSup_iff.mp hE_pos with ⟨C, hC⟩
    rcases lt_iSup_iff.mp hC with ⟨hCE, hC2⟩
    rcases lt_iSup_iff.mp hC2 with ⟨hC_comp, hC_pos⟩
    exact ⟨C, 1 / ((n : ℝ) + 1), by positivity, hC_comp, hC_pos, fun χ hχ ↦ hCE hχ⟩
  obtain ⟨C₁, δ₁, hδ₁, hC₁_comp, hC₁_pos, hC₁_bd⟩ := extract_core u₁ u₁₀ hu₁_ne hu₁_ae
    (Lp.aestronglyMeasurable u₁).stronglyMeasurable_mk.measurable
  obtain ⟨C₂, δ₂, hδ₂, hC₂_comp, hC₂_pos, hC₂_bd⟩ := extract_core u₂ u₂₀ hu₂_ne hu₂_ae
    (Lp.aestronglyMeasurable u₂).stronglyMeasurable_mk.measurable
  obtain ⟨L₁, hL₁_comp, hC₁L₁⟩ := exists_compact_superset hC₁_comp
  obtain ⟨L₂, hL₂_comp, hC₂L₂⟩ := exists_compact_superset hC₂_comp
  let K := L₂ - L₁
  have hK_comp : IsCompact K := by
    have hK_eq : K = (fun p : A × A ↦ p.1 - p.2) '' (L₂ ×ˢ L₁) := by
      ext x; simp [K, Set.mem_sub]
    rw [hK_eq]
    exact (hL₂_comp.prod hL₁_comp).image (continuous_fst.sub continuous_snd)
  have hC₁_fin : mA C₁ ≠ ∞ := hC₁_comp.measure_lt_top.ne
  have hC₂_fin : mA C₂ ≠ ∞ := hC₂_comp.measure_lt_top.ne
  have hc_pos : 0 < mA.real C₁ * mA.real C₂ :=
    mul_pos (ENNReal.toReal_pos hC₁_pos.ne' hC₁_fin) (ENNReal.toReal_pos hC₂_pos.ne' hC₂_fin)
  let M : ℝ := mA.real K + mA.real C₁ + mA.real C₂ + 1
  have hM_pos : 0 < M := by positivity
  let ε : ℝ := (mA.real C₁ * mA.real C₂) / (3 * M)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨V₁, hC₁V₁, hV₁_open, hV₁_fin, hV₁_lt⟩ :=
    hC₁_comp.isClosed.measurableSet.exists_isOpen_sdiff_lt hC₁_fin
      (ENNReal.ofReal_pos.mpr hε_pos).ne'
  obtain ⟨V₂, hC₂V₂, hV₂_open, hV₂_fin, hV₂_lt⟩ :=
    hC₂_comp.isClosed.measurableSet.exists_isOpen_sdiff_lt hC₂_fin
      (ENNReal.ofReal_pos.mpr hε_pos).ne'
  let U₁ := V₁ ∩ interior L₁
  let U₂ := V₂ ∩ interior L₂
  have hU₁_open : IsOpen U₁ := hV₁_open.inter isOpen_interior
  have hU₂_open : IsOpen U₂ := hV₂_open.inter isOpen_interior
  have hC₁U₁ : C₁ ⊆ U₁ := Set.subset_inter hC₁V₁ hC₁L₁
  have hC₂U₂ : C₂ ⊆ U₂ := Set.subset_inter hC₂V₂ hC₂L₂
  obtain ⟨ψ₁, hψ₁_1, hψ₁_0, hψ₁_supp, hψ₁_range⟩ :=
    exists_continuous_one_zero_of_isCompact hC₁_comp hU₁_open.isClosed_compl
      (Set.disjoint_compl_right_iff_subset.mpr hC₁U₁)
  obtain ⟨ψ₂, hψ₂_1, hψ₂_0, hψ₂_supp, hψ₂_range⟩ :=
    exists_continuous_one_zero_of_isCompact hC₂_comp hU₂_open.isClosed_compl
      (Set.disjoint_compl_right_iff_subset.mpr hC₂U₂)
  have hts₁ : tsupport ψ₁ ⊆ L₁ :=
    closure_minimal (fun x hx ↦ by
      by_contra hxn; exact hx (hψ₁_0 (fun h ↦ hxn (interior_subset h.2)))) hL₁_comp.isClosed
  have hts₂ : tsupport ψ₂ ⊆ L₂ :=
    closure_minimal (fun x hx ↦ by
      by_contra hxn; exact hx (hψ₂_0 (fun h ↦ hxn (interior_subset h.2)))) hL₂_comp.isClosed
  have h_lower : mA.real C₁ * mA.real C₂ ≤
      ∫ γ, ∫ χ, ψ₁ (χ - γ) * ψ₂ χ ∂mA ∂mA := by
    have hF_supp : HasCompactSupport (fun p : A × A ↦ ψ₁ (p.2 - p.1) * ψ₂ p.2) := by
      refine HasCompactSupport.intro' (hK_comp.prod hL₂_comp) (hK_comp.prod hL₂_comp).isClosed
        fun p hp ↦ ?_
      by_cases hp2 : p.2 ∈ tsupport ψ₂
      · have hp1 : p.2 - p.1 ∉ tsupport ψ₁ := fun hmem ↦
          hp ⟨Set.mem_sub.mpr ⟨p.2, hts₂ hp2, p.2 - p.1, hts₁ hmem, by abel⟩, hts₂ hp2⟩
        simp [image_eq_zero_of_notMem_tsupport hp1]
      · simp [image_eq_zero_of_notMem_tsupport hp2]
    have hswap := integral_integral_swap_of_hasCompactSupport (μ := mA) (ν := mA)
      (f := fun γ χ ↦ ψ₁ (χ - γ) * ψ₂ χ)
      ((ψ₁.continuous.comp (continuous_snd.sub continuous_fst)).mul
        (ψ₂.continuous.comp continuous_snd)) hF_supp
    rw [hswap]
    have hinner : ∀ χ : A, (∫ γ, ψ₁ (χ - γ) * ψ₂ χ ∂mA) = (∫ y, ψ₁ y ∂mA) * ψ₂ χ := fun χ ↦ by
      rw [integral_mul_const, ← integral_sub_left_eq_self (μ := mA) (⇑ψ₁) χ]
    simp_rw [hinner, integral_const_mul]
    have h1 : mA.real C₁ ≤ ∫ y, ψ₁ y ∂mA := by
      rw [← integral_indicator_one hC₁_comp.isClosed.measurableSet]
      refine integral_mono
        ((integrableOn_const (C := (1 : ℝ)) (μ := mA) (s := C₁) hC₁_fin).integrable_indicator
          hC₁_comp.isClosed.measurableSet)
        (ψ₁.continuous.integrable_of_hasCompactSupport hψ₁_supp) fun x ↦ ?_
      by_cases hx : x ∈ C₁
      · simp [hx, hψ₁_1 hx]
      · simp [hx, (hψ₁_range x).1]
    have h2 : mA.real C₂ ≤ ∫ χ, ψ₂ χ ∂mA := by
      rw [← integral_indicator_one hC₂_comp.isClosed.measurableSet]
      refine integral_mono
        ((integrableOn_const (C := (1 : ℝ)) (μ := mA) (s := C₂) hC₂_fin).integrable_indicator
          hC₂_comp.isClosed.measurableSet)
        (ψ₂.continuous.integrable_of_hasCompactSupport hψ₂_supp) fun x ↦ ?_
      by_cases hx : x ∈ C₂
      · simp [hx, hψ₂_1 hx]
      · simp [hx, (hψ₂_range x).1]
    exact mul_le_mul h1 h2 ENNReal.toReal_nonneg (le_trans ENNReal.toReal_nonneg h1)
  have h_upper_pt : ∀ γ : A, ∫ χ, ψ₁ (χ - γ) * ψ₂ χ ∂mA ≤ 2 * ε := by
    intro γ
    have hnull : ∀ᵐ χ ∂mA, ¬ (χ - γ ∈ C₁ ∧ χ ∈ C₂) := by
      filter_upwards [hvanish γ, mA.coeFn_translateLp (-γ) u₁,
        (measurePreserving_add_right mA (-γ)).quasiMeasurePreserving.ae_eq_comp hu₁_ae,
        hu₂_ae] with χ hχ1 hχ2 hχ3 hχ4 ⟨h1, h2⟩
      have htr : (mA.translateLp 2 (-γ) u₁) χ = u₁₀ (χ - γ) := by
        simpa [Function.comp_apply, sub_eq_add_neg] using hχ2.trans hχ3
      have hmul0 : u₁₀ (χ - γ) * star (u₂₀ χ) = 0 := by rwa [← htr, ← hχ4]
      rcases mul_eq_zero.mp hmul0 with h0 | h0
      · have := hC₁_bd (χ - γ) h1; simp [h0] at this; linarith
      · have := hC₂_bd χ h2; simp [star_eq_zero.mp h0] at this; linarith
    have hle_ae : (fun χ ↦ ψ₁ (χ - γ) * ψ₂ χ) ≤ᵐ[mA]
        fun χ ↦ (V₁ \ C₁).indicator (fun _ ↦ (1 : ℝ)) (χ - γ) +
          (V₂ \ C₂).indicator (fun _ ↦ (1 : ℝ)) χ := by
      filter_upwards [hnull] with χ hχ
      by_cases h1 : χ - γ ∈ C₁
      · have h2 : χ ∉ C₂ := fun h2' ↦ hχ ⟨h1, h2'⟩
        by_cases hV2 : χ ∈ V₂
        · have h2' : χ ∈ V₂ \ C₂ := ⟨hV2, h2⟩
          simp only [Set.indicator_of_mem h2']
          calc ψ₁ (χ - γ) * ψ₂ χ ≤ 1 * 1 :=
                mul_le_mul (hψ₁_range _).2 (hψ₂_range _).2 (hψ₂_range _).1 zero_le_one
            _ ≤ (V₁ \ C₁).indicator (fun _ ↦ (1 : ℝ)) (χ - γ) + 1 := by
                linarith [Set.indicator_nonneg (s := V₁ \ C₁) (f := fun _ ↦ (1 : ℝ))
                  (fun _ _ ↦ zero_le_one) (χ - γ)]
        · have hU2 : χ ∉ U₂ := fun h ↦ hV2 h.1
          rw [hψ₂_0 hU2, Pi.zero_apply, mul_zero]
          exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      · by_cases hV1 : χ - γ ∈ V₁
        · have h1' : χ - γ ∈ V₁ \ C₁ := ⟨hV1, h1⟩
          simp only [Set.indicator_of_mem h1']
          calc ψ₁ (χ - γ) * ψ₂ χ ≤ 1 * 1 :=
                mul_le_mul (hψ₁_range _).2 (hψ₂_range _).2 (hψ₂_range _).1 zero_le_one
            _ ≤ 1 + (V₂ \ C₂).indicator (fun _ ↦ (1 : ℝ)) χ := by
                linarith [Set.indicator_nonneg (s := V₂ \ C₂) (f := fun _ ↦ (1 : ℝ))
                  (fun _ _ ↦ zero_le_one) χ]
        · have hU1 : χ - γ ∉ U₁ := fun h ↦ hV1 h.1
          rw [hψ₁_0 hU1, Pi.zero_apply, zero_mul]
          exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    have hV₁_meas : MeasurableSet (V₁ \ C₁) :=
      hV₁_open.measurableSet.diff hC₁_comp.isClosed.measurableSet
    have hV₂_meas : MeasurableSet (V₂ \ C₂) :=
      hV₂_open.measurableSet.diff hC₂_comp.isClosed.measurableSet
    have hint1 : Integrable (fun χ ↦ (V₁ \ C₁).indicator (fun _ ↦ (1 : ℝ)) (χ - γ)) mA := by
      have hi : Integrable ((V₁ \ C₁).indicator (fun _ ↦ (1 : ℝ))) mA :=
        (integrableOn_const (C := (1 : ℝ)) (μ := mA) (s := V₁ \ C₁)
          ((measure_mono Set.sdiff_subset).trans_lt hV₁_fin).ne).integrable_indicator hV₁_meas
      have hcomp_eq : (fun χ ↦ (V₁ \ C₁).indicator (fun _ ↦ (1 : ℝ)) (χ - γ)) =
          ((V₁ \ C₁).indicator (fun _ ↦ (1 : ℝ))) ∘ (· + (-γ)) := by
        ext χ; simp [sub_eq_add_neg]
      rw [hcomp_eq]
      exact ((measurePreserving_add_right mA (-γ)).integrable_comp_emb
        (MeasurableEquiv.addRight (-γ)).measurableEmbedding).mpr hi
    have hint2 : Integrable (fun χ ↦ (V₂ \ C₂).indicator (fun _ ↦ (1 : ℝ)) χ) mA :=
      (integrableOn_const (C := (1 : ℝ)) (μ := mA) (s := V₂ \ C₂)
        ((measure_mono Set.sdiff_subset).trans_lt hV₂_fin).ne).integrable_indicator hV₂_meas
    have hint_lhs : Integrable (fun χ ↦ ψ₁ (χ - γ) * ψ₂ χ) mA :=
      ((ψ₁.continuous.comp (continuous_id.sub continuous_const)).mul
        ψ₂.continuous).integrable_of_hasCompactSupport hψ₂_supp.mul_left
    calc ∫ χ, ψ₁ (χ - γ) * ψ₂ χ ∂mA
        ≤ ∫ χ, ((V₁ \ C₁).indicator (fun _ ↦ (1 : ℝ)) (χ - γ) +
            (V₂ \ C₂).indicator (fun _ ↦ (1 : ℝ)) χ) ∂mA :=
          integral_mono_ae hint_lhs (hint1.add hint2) hle_ae
      _ = (∫ χ, (V₁ \ C₁).indicator (fun _ ↦ (1 : ℝ)) (χ - γ) ∂mA) +
            (∫ χ, (V₂ \ C₂).indicator (fun _ ↦ (1 : ℝ)) χ ∂mA) :=
          integral_add hint1 hint2
      _ = mA.real (V₁ \ C₁) + mA.real (V₂ \ C₂) := by
          rw [integral_sub_right_eq_self (μ := mA) _ γ,
            show (V₁ \ C₁).indicator (fun _ ↦ (1 : ℝ)) = (V₁ \ C₁).indicator 1 from rfl,
            show (V₂ \ C₂).indicator (fun _ ↦ (1 : ℝ)) = (V₂ \ C₂).indicator 1 from rfl,
            integral_indicator_one hV₁_meas, integral_indicator_one hV₂_meas]
      _ ≤ ε + ε := add_le_add ((ENNReal.toReal_le_of_le_ofReal hε_pos.le hV₁_lt.le))
            ((ENNReal.toReal_le_of_le_ofReal hε_pos.le hV₂_lt.le))
      _ = 2 * ε := by ring
  have h_upper : ∫ γ, ∫ χ, ψ₁ (χ - γ) * ψ₂ χ ∂mA ∂mA ≤ mA.real K * (2 * ε) := by
    have hK_zero : ∀ γ ∉ K, (∫ χ, ψ₁ (χ - γ) * ψ₂ χ ∂mA) = 0 := fun γ hγ ↦
      integral_eq_zero_of_ae (.of_forall fun χ ↦ by
        by_cases hχ2 : χ ∈ tsupport ψ₂
        · have hχ1 : χ - γ ∉ tsupport ψ₁ := fun hmem ↦
            hγ (Set.mem_sub.mpr ⟨χ, hts₂ hχ2, χ - γ, hts₁ hmem, by abel⟩)
          simp [image_eq_zero_of_notMem_tsupport hχ1]
        · simp [image_eq_zero_of_notMem_tsupport hχ2])
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hK_zero]
    have hcont_g : Continuous (fun γ ↦ ∫ χ, ψ₁ (χ - γ) * ψ₂ χ ∂mA) := by
      rw [continuous_iff_continuousAt]
      intro γ₀
      obtain ⟨T, _, hT_nhds⟩ := exists_compact_mem_nhds γ₀
      have hcontOn : ContinuousOn (fun γ ↦ ∫ χ, ψ₁ (χ - γ) * ψ₂ χ ∂mA) T := by
        refine continuousOn_integral_of_compact_support hψ₂_supp
          ((ψ₁.continuous.comp (continuous_snd.sub continuous_fst)).mul
            (ψ₂.continuous.comp continuous_snd)).continuousOn ?_
        intro _ χ _ hχ; simp [image_eq_zero_of_notMem_tsupport hχ]
      exact hcontOn.continuousAt hT_nhds
    calc ∫ γ in K, (∫ χ, ψ₁ (χ - γ) * ψ₂ χ ∂mA) ∂mA
        ≤ ∫ _ in K, (2 * ε) ∂mA :=
          setIntegral_mono_on (hcont_g.continuousOn.integrableOn_compact hK_comp)
            (integrableOn_const hK_comp.measure_lt_top.ne) hK_comp.isClosed.measurableSet
            fun γ _ ↦ h_upper_pt γ
      _ = mA.real K * (2 * ε) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  have h_contra : mA.real C₁ * mA.real C₂ ≤ mA.real K * (2 * ε) := h_lower.trans h_upper
  have h_lt : mA.real K * (2 * ε) < mA.real C₁ * mA.real C₂ := by
    dsimp only [ε]
    have h1 : 0 ≤ mA.real C₁ := ENNReal.toReal_nonneg
    have h2 : 0 ≤ mA.real C₂ := ENNReal.toReal_nonneg
    have hle1 : mA.real K < M := by linarith
    calc mA.real K * (2 * ((mA.real C₁ * mA.real C₂) / (3 * M)))
        = (2 * mA.real K / (3 * M)) * (mA.real C₁ * mA.real C₂) := by ring
      _ < 1 * (mA.real C₁ * mA.real C₂) := by
          refine mul_lt_mul_of_pos_right ?_ hc_pos
          rw [div_lt_one (by positivity)]; linarith
      _ = mA.real C₁ * mA.real C₂ := one_mul _
  linarith

/-- For every LCA Hausdorff topological group `G`,
`mulEvalHom : G →ₜ* PontryaginDual (PontryaginDual G)` is surjective. -/
theorem evalHom_surjective {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] :
    Function.Surjective (mulEvalHom (G := G)) := by
  have : T2Space (Additive G) := ‹T2Space G›
  let e := mulAddContinuousEquiv G
  have hsurj : Function.Surjective (mulEvalHom (G := Multiplicative (Additive G))) :=
    evalHom_surjective_multiplicative (G := Additive G)
  let e1 : PontryaginDual (Multiplicative (Additive G)) ≃ₜ* PontryaginDual G :=
    PontryaginDual.dualCongr e
  let e2 : PontryaginDual (PontryaginDual G) ≃ₜ*
      PontryaginDual (PontryaginDual (Multiplicative (Additive G))) :=
    PontryaginDual.dualCongr e1
  have hcomp : ⇑(mulEvalHom (G := G)) =
      ⇑e2.symm ∘ ⇑(mulEvalHom (G := Multiplicative (Additive G))) ∘ ⇑e := by
    ext x χ; rfl
  rw [hcomp]
  exact (e2.symm.surjective).comp (hsurj.comp e.surjective)

/-- **Pontryagin Duality Theorem (multiplicative)**: every LCA Hausdorff topological group `G`
is canonically isomorphic as a topological group to its double Pontryagin dual via `mulEvalHom`. -/
@[expose]
def evalMulEquiv (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] :
    G ≃ₜ* PontryaginDual (PontryaginDual G) :=
  let e := MulEquiv.ofBijective (mulEvalHom (G := G)).toMonoidHom
    ⟨evalHom_injective, evalHom_surjective⟩
  { toFun := mulEvalHom (G := G)
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_mul' := (mulEvalHom (G := G)).map_mul
    continuous_toFun := (mulEvalHom (G := G)).continuous
    continuous_invFun := isInducing_evalHom.continuous_iff.mpr (by
      have hcomp : ⇑(mulEvalHom (G := G)) ∘ ⇑e.symm = id := funext e.right_inv
      simpa [hcomp] using continuous_id) }

/-- Evaluation formula for `evalMulEquiv`. -/
@[simp, grind =]
theorem evalMulEquiv_apply {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (x : G) (χ : PontryaginDual G) :
    evalMulEquiv G x χ = χ x :=
  rfl

/-- **Pontryagin Duality Theorem (additive)**: every additive LCA Hausdorff group `G` is
canonically isomorphic as a topological group to
`Additive (PontryaginDual (PontryaginDual (Multiplicative G)))`. -/
@[expose]
def addEvalEquiv (G : Type*) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [LocallyCompactSpace G] [T2Space G] :
    G ≃ₜ+ Additive (PontryaginDual (PontryaginDual (Multiplicative G))) :=
  have _ : T2Space (Multiplicative G) := ‹T2Space G›
  { toFun := fun x ↦
      Additive.ofMul (@evalMulEquiv (Multiplicative G) _ _ _ _ ‹T2Space G› (.ofAdd x))
    invFun := fun Φ ↦
      Multiplicative.toAdd ((@evalMulEquiv (Multiplicative G) _ _ _ _ ‹T2Space G›).symm Φ.toMul)
    left_inv := fun x ↦ congrArg Multiplicative.toAdd
      ((@evalMulEquiv (Multiplicative G) _ _ _ _ ‹T2Space G›).left_inv (.ofAdd x))
    right_inv := fun Φ ↦ congrArg Additive.ofMul
      ((@evalMulEquiv (Multiplicative G) _ _ _ _ ‹T2Space G›).right_inv Φ.toMul)
    map_add' := fun x y ↦ by simp [ofAdd_add]
    continuous_toFun :=
      (@evalMulEquiv (Multiplicative G) _ _ _ _ ‹T2Space G›).continuous.comp continuous_ofAdd
    continuous_invFun := continuous_toAdd.comp
      (@evalMulEquiv (Multiplicative G) _ _ _ _ ‹T2Space G›).symm.continuous }

@[simp, grind =]
theorem addEvalEquiv_apply {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] (x : G) :
    addEvalEquiv G x =
      Additive.ofMul (@evalMulEquiv (Multiplicative G) _ _ _ _ ‹T2Space G› (.ofAdd x)) :=
  rfl

end Duality

/-! ### 4. Closed-Subgroup Duality -/

section SubgroupDuality

/-- For any subgroup `H` of an LCA Hausdorff abelian group `G`, the quotient dual
`PontryaginDual (G ⧸ H)` is continuously isomorphic to `dualAnnihilator H`. -/
@[expose]
def dualQuotientEquivAnnihilator {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (H : Subgroup G) :
    PontryaginDual (G ⧸ H) ≃ₜ* dualAnnihilator H where
  toFun χ :=
    ⟨χ.comp (ContinuousMonoidHom.mk (QuotientGroup.mk' H) QuotientGroup.continuous_mk), by
      intro x hx
      change χ (QuotientGroup.mk x) = 1
      simp [(QuotientGroup.eq_one_iff x).mpr hx]⟩
  invFun χ :=
    ⟨QuotientGroup.lift H χ.1.toMonoidHom fun x hx ↦ χ.2 x hx,
      (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr χ.1.continuous⟩
  left_inv χ := ContinuousMonoidHom.ext fun q ↦ QuotientGroup.induction_on q fun _ ↦ rfl
  right_inv _ := Subtype.ext (ContinuousMonoidHom.ext fun _ ↦ rfl)
  map_mul' _ _ := Subtype.ext (ContinuousMonoidHom.ext fun _ ↦ rfl)
  continuous_toFun := Continuous.subtype_mk
    (ContinuousMonoidHom.continuous_comp_left
      (ContinuousMonoidHom.mk (QuotientGroup.mk' H) QuotientGroup.continuous_mk)) _
  continuous_invFun := ContinuousMonoidHom.continuous_of_continuous_uncurry _ <| by
    have : LocallyCompactSpace (dualAnnihilator H) :=
      (dualAnnihilator_isClosed H).locallyCompactSpace
    have hsub : Continuous (fun χ : dualAnnihilator H ↦ (χ : PontryaginDual G)) :=
      continuous_subtype_val
    have hcoe : Continuous (fun χ : PontryaginDual G ↦ (χ : C(G, Circle))) :=
      (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).continuous
    have hcont_un : Continuous (fun p : dualAnnihilator H × G ↦ (p.1 : PontryaginDual G) p.2) :=
      (continuous_eval : Continuous fun p : C(G, Circle) × G ↦ p.1 p.2).comp
        ((hcoe.comp (hsub.comp continuous_fst)).prodMk continuous_snd)
    exact (QuotientGroup.isQuotientMap_mk H).continuous_lift_prod_right hcont_un

@[simp, grind =]
theorem dualQuotientEquivAnnihilator_apply {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (H : Subgroup G)
    (χ : PontryaginDual (G ⧸ H)) (x : G) :
    (dualQuotientEquivAnnihilator H χ : PontryaginDual G) x = χ (QuotientGroup.mk x) :=
  rfl

/-- **Double-annihilator theorem**: for every closed subgroup `H` of an LCA Hausdorff group `G`,
the preimage of `dualAnnihilator (dualAnnihilator H)` under `mulEvalHom` equals `H`. -/
theorem doubleDualAnnihilator_eq {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    (dualAnnihilator (dualAnnihilator H)).comap (mulEvalHom (G := G)).toMonoidHom = H := by
  ext x
  constructor
  · intro hx
    by_contra hxH
    have : T2Space (G ⧸ H) := @QuotientGroup.instT2Space G _ _ _ H hH
    let qx : G ⧸ H := QuotientGroup.mk x
    have hqx : qx ≠ 1 := fun h1 ↦ hxH ((QuotientGroup.eq_one_iff x).mp h1)
    have hqx_ev : mulEvalHom (G := G ⧸ H) qx ≠ 1 := fun h1 ↦
      hqx (evalHom_injective (by simpa [map_one] using h1))
    obtain ⟨χq, hχq⟩ : ∃ χq : PontryaginDual (G ⧸ H), χq qx ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hqx_ev
      exact PontryaginDual.ext fun χq ↦ hall χq
    let χ : PontryaginDual G := (dualQuotientEquivAnnihilator H χq).1
    have hχ_mem : χ ∈ dualAnnihilator H := (dualQuotientEquivAnnihilator H χq).2
    have hx_eval : χ x = 1 := hx χ hχ_mem
    exact hχq (by simpa [χ, qx] using hx_eval)
  · intro hx χ hχ
    exact hχ x hx

/-- Restriction homomorphism `PontryaginDual G →ₜ* PontryaginDual H` for a subgroup `H ≤ G`. -/
@[expose]
def restrictHom {G : Type*} [CommGroup G] [TopologicalSpace G] (H : Subgroup G) :
    PontryaginDual G →ₜ* PontryaginDual H where
  toFun χ := χ.comp ⟨H.subtype, continuous_subtype_val⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun :=
    ContinuousMonoidHom.continuous_comp_left ⟨H.subtype, continuous_subtype_val⟩

/-- Evaluation formula for `PontryaginDual.restrictHom`. -/
@[simp, grind =]
theorem restrictHom_apply {G : Type*} [CommGroup G] [TopologicalSpace G]
    (H : Subgroup G) (χ : PontryaginDual G) (h : H) :
    restrictHom H χ h = χ h.1 :=
  rfl

/-- Topological group isomorphism `H ≃ₜ* dualAnnihilator (dualAnnihilator H)` obtained by
restricting `evalMulEquiv G` to a closed subgroup `H ≤ G`. -/
@[expose]
def evalSubgroupEquivDoubleAnnihilator {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    H ≃ₜ* dualAnnihilator (dualAnnihilator H) where
  toFun h :=
    ⟨evalMulEquiv G h.1, fun χ hχ ↦ by
      simpa [evalMulEquiv_apply] using hχ h.1 h.2⟩
  invFun Φ :=
    ⟨(evalMulEquiv G).symm Φ.1, by
      have hmem : (evalMulEquiv G).symm Φ.1 ∈
          (dualAnnihilator (dualAnnihilator H)).comap (mulEvalHom (G := G)).toMonoidHom := by
        change mulEvalHom (G := G) ((evalMulEquiv G).symm Φ.1) ∈ dualAnnihilator (dualAnnihilator H)
        have h_ev : mulEvalHom (G := G) ((evalMulEquiv G).symm Φ.1) = Φ.1 :=
          (evalMulEquiv G).apply_symm_apply Φ.1
        rw [h_ev]
        exact Φ.2
      rwa [doubleDualAnnihilator_eq H hH] at hmem⟩
  left_inv h := Subtype.ext ((evalMulEquiv G).left_inv h.1)
  right_inv Φ := Subtype.ext ((evalMulEquiv G).right_inv Φ.1)
  map_mul' h₁ h₂ := Subtype.ext ((evalMulEquiv G).map_mul h₁.1 h₂.1)
  continuous_toFun := ((evalMulEquiv G).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((evalMulEquiv G).symm.continuous.comp continuous_subtype_val).subtype_mk _

@[simp, grind =]
theorem evalSubgroupEquivDoubleAnnihilator_apply {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    {H : Subgroup G} (hH : IsClosed (H : Set G)) (h : H) :
    (evalSubgroupEquivDoubleAnnihilator hH h : PontryaginDual (PontryaginDual G)) =
      evalMulEquiv G h.1 :=
  rfl

/-- **Closed-subgroup quotient duality**: for any closed subgroup `H` of an LCA Hausdorff abelian
group `G`, `(PontryaginDual G ⧸ dualAnnihilator H) ≃ₜ* PontryaginDual H`. -/
def quotientDualAnnihilatorEquiv {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    (PontryaginDual G ⧸ dualAnnihilator H) ≃ₜ* PontryaginDual H :=
  let K := dualAnnihilator H
  have hK : IsClosed (K : Set (PontryaginDual G)) := dualAnnihilator_isClosed H
  have : T2Space (PontryaginDual G ⧸ K) := @QuotientGroup.instT2Space _ _ _ _ K hK
  let e₁ : H ≃ₜ* dualAnnihilator K := evalSubgroupEquivDoubleAnnihilator hH
  let e₂ : dualAnnihilator K ≃ₜ* PontryaginDual (PontryaginDual G ⧸ K) :=
    (quotientEquivAnnihilator hK).symm
  let e₃ : PontryaginDual (PontryaginDual (PontryaginDual G ⧸ K)) ≃ₜ* PontryaginDual H :=
    PontryaginDual.dualCongr (e₁.trans e₂)
  (evalMulEquiv (PontryaginDual G ⧸ K)).trans e₃

/-- Evaluation formula for `quotientDualAnnihilatorEquiv` on coset classes. -/
@[simp, grind =]
theorem quotientDualAnnihilatorEquiv_mk {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    {H : Subgroup G} (hH : IsClosed (H : Set G)) (χ : PontryaginDual G) (h : H) :
    quotientDualAnnihilatorEquiv hH (QuotientGroup.mk χ) h = χ h.1 := by
  change (quotientEquivAnnihilator (dualAnnihilator_isClosed H)).symm
    (evalSubgroupEquivDoubleAnnihilator hH h) (QuotientGroup.mk χ) = χ h.1
  rw [quotientEquivAnnihilator_symm_apply, evalSubgroupEquivDoubleAnnihilator_apply,
    evalMulEquiv_apply]

/-- **Character extension theorem**: every continuous character on a closed subgroup `H ≤ G` of an
LCA Hausdorff abelian group `G` extends to a continuous character on `G`. -/
theorem restrictHom_surjective {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    Function.Surjective (restrictHom H) := fun ψ ↦ by
  obtain ⟨χ, hχ⟩ := QuotientGroup.mk_surjective ((quotientDualAnnihilatorEquiv hH).symm ψ)
  refine ⟨χ, PontryaginDual.ext fun h ↦ ?_⟩
  rw [restrictHom_apply, ← quotientDualAnnihilatorEquiv_mk hH χ h, hχ,
    (quotientDualAnnihilatorEquiv hH).apply_symm_apply]

private def multAddSubgroupEquiv {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (H : AddSubgroup G) : Multiplicative H ≃ₜ* H.toSubgroup where
  toFun x := ⟨.ofAdd x.toAdd.1, x.toAdd.2⟩
  invFun y := .ofAdd ⟨y.1.toAdd, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- Additive-group restriction of characters on `G` to an additive subgroup `H ≤ G`. -/
@[expose]
def addRestrictHom {G : Type*} [AddCommGroup G] [TopologicalSpace G] (H : AddSubgroup G) :
    PontryaginDual (Multiplicative G) →ₜ* PontryaginDual (Multiplicative H) :=
  let inc : Multiplicative H →ₜ* Multiplicative G :=
    { toFun := fun x ↦ .ofAdd x.toAdd.1
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_subtype_val }
  { toFun := fun χ ↦ χ.comp inc
    map_one' := rfl
    map_mul' := fun _ _ ↦ rfl
    continuous_toFun := ContinuousMonoidHom.continuous_comp_left inc }

/-- Evaluation formula for `PontryaginDual.addRestrictHom`. -/
@[simp, grind =]
theorem addRestrictHom_apply {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (H : AddSubgroup G) (χ : PontryaginDual (Multiplicative G)) (h : H) :
    addRestrictHom H χ (.ofAdd h) = χ (.ofAdd h.1) :=
  rfl

/-- Additive-group closed-subgroup quotient duality: for a closed additive subgroup `H ≤ G`,
`(PontryaginDual (Multiplicative G) ⧸ dualAnnihilator H.toSubgroup) ≃ₜ*
PontryaginDual (Multiplicative H)`. -/
def addQuotientDualAnnihilatorEquiv {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G]
    {H : AddSubgroup G} (hH : IsClosed (H : Set G)) :
    (PontryaginDual (Multiplicative G) ⧸ dualAnnihilator H.toSubgroup) ≃ₜ*
      PontryaginDual (Multiplicative H) :=
  have _ : T2Space (Multiplicative G) := ‹T2Space G›
  (quotientDualAnnihilatorEquiv (H := H.toSubgroup) hH).trans
    (PontryaginDual.dualCongr (multAddSubgroupEquiv H))

/-- Evaluation formula for `addQuotientDualAnnihilatorEquiv` on coset classes. -/
@[simp, grind =]
theorem addQuotientDualAnnihilatorEquiv_mk {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G]
    {H : AddSubgroup G} (hH : IsClosed (H : Set G))
    (χ : PontryaginDual (Multiplicative G)) (h : H) :
    addQuotientDualAnnihilatorEquiv hH (QuotientGroup.mk χ) (.ofAdd h) = χ (.ofAdd h.1) := by
  have _ : T2Space (Multiplicative G) := ‹T2Space G›
  dsimp only [addQuotientDualAnnihilatorEquiv]
  rw [ContinuousMulEquiv.trans_apply, dualCongr_apply]
  exact quotientDualAnnihilatorEquiv_mk (H := H.toSubgroup) hH χ ⟨.ofAdd h.1, h.2⟩

/-- **Additive character extension theorem**: every continuous character on a closed additive
subgroup `H ≤ G` of an LCA Hausdorff additive group `G` extends to `G`. -/
theorem addRestrictHom_surjective {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G]
    {H : AddSubgroup G} (hH : IsClosed (H : Set G)) :
    Function.Surjective (addRestrictHom H) := by
  have _ : T2Space (Multiplicative G) := ‹T2Space G›
  intro ψ
  obtain ⟨χ, hχ⟩ := restrictHom_surjective (H := H.toSubgroup) hH
    ((PontryaginDual.dualCongr (multAddSubgroupEquiv H)).symm ψ)
  refine ⟨χ, PontryaginDual.ext fun x ↦ ?_⟩
  have h1 : addRestrictHom H χ x = restrictHom H.toSubgroup χ (multAddSubgroupEquiv H x) := rfl
  rw [h1, hχ, dualCongr_symm_apply]
  exact congrArg ψ ((multAddSubgroupEquiv H).left_inv x)

end SubgroupDuality

/-! ### 5. Nontrivial Witnesses -/

section Witnesses

/-- Nontrivial witness for Pontryagin duality on `Circle`: `evalMulEquiv Circle` is a
topological group isomorphism `Circle ≃ₜ* PontryaginDual (PontryaginDual Circle)` separating
`-1` from `1`. -/
theorem evalMulEquiv_circle_witness :
    evalMulEquiv Circle (-1) ≠ 1 ∧
      Function.Bijective (evalMulEquiv Circle) := by
  refine ⟨fun h ↦ ?_, (evalMulEquiv Circle).bijective⟩
  have h1 : evalMulEquiv Circle (-1) (ContinuousMonoidHom.id Circle) =
      (1 : PontryaginDual (PontryaginDual Circle)) (ContinuousMonoidHom.id Circle) :=
    congrArg (fun Φ ↦ Φ (ContinuousMonoidHom.id Circle)) h
  have h2 := congrArg (Subtype.val : Circle → ℂ) h1
  change ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) at h2
  norm_num at h2

/-- Nontrivial closed-subgroup duality witness for `AddSubgroup.zmultiples (1 : ℝ)` in `ℝ`:
the quotient `ℝ̂ / (ℤ·1)⊥` is isomorphic to `(ℤ·1)̂`, and a nontrivial character on `ℤ·1`
extends to `ℝ`. -/
theorem zmultiples_real_closed_subgroup_witness :
    let H := AddSubgroup.zmultiples (1 : ℝ)
    IsClosed (H : Set ℝ) ∧
      ∃ e : (PontryaginDual (Multiplicative ℝ) ⧸ dualAnnihilator H.toSubgroup) ≃ₜ*
          PontryaginDual (Multiplicative H),
        Function.Bijective e ∧
        ∃ χ : PontryaginDual (Multiplicative ℝ), χ (.ofAdd (1 : ℝ)) ≠ 1 := by
  let H := AddSubgroup.zmultiples (1 : ℝ)
  have h_range : (H : Set ℝ) = Set.range ((↑) : ℤ → ℝ) := by
    ext x
    simp [H, AddSubgroup.mem_zmultiples_iff]
  have hH : IsClosed (H : Set ℝ) := h_range ▸ Int.isClosedEmbedding_coe_real.isClosed_range
  let x₁ : H := ⟨1, AddSubgroup.mem_zmultiples 1⟩
  have hx₁ : x₁ ≠ 0 := by simp [x₁]
  obtain ⟨ψ, hψ⟩ := exists_apply_ne_of_ne_add (G := H) hx₁
  rw [ofAdd_zero, _root_.map_one] at hψ
  obtain ⟨χ, hχ⟩ := addRestrictHom_surjective hH ψ
  refine ⟨hH, addQuotientDualAnnihilatorEquiv hH,
    (addQuotientDualAnnihilatorEquiv hH).bijective, χ, ?_⟩
  have h1 : addRestrictHom H χ (.ofAdd x₁) = ψ (.ofAdd x₁) :=
    congrArg (fun f : PontryaginDual (Multiplicative H) ↦ f (.ofAdd x₁)) hχ
  rw [addRestrictHom_apply] at h1
  exact h1 ▸ hψ

end Witnesses

end PontryaginDual

end
