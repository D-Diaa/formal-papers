module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.HodgeLaplacian

import PaperLib.Analysis.SeveralComplexVariablesDbar.CompactSupport
import PaperLib.Analysis.SeveralComplexVariablesDbar.LaplacianBootstrap
import PaperLib.Analysis.SeveralComplexVariablesDbar.SmoothExhaustion
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.Analysis.Complex.Wirtinger.LeviForm
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Hodge–Laplacian Interior `C¹` Regularity for Minimal-Norm `∂̄`-Solutions

This module transports the coupled distributional Hodge–Laplacian system from
`Complex.weak_hodge_laplacian_identity` to real Euclidean space `EuclideanSpace ℝ (Fin n ⊕ Fin n)`,
applies the Calderón–Zygmund/Sobolev–Morrey bootstrap
(`Complex.exists_contDiffOn_one_ae_eq_of_weak_laplacian_system`), and upgrades any weighted
`L²(ρ)` distributional `∂̄`-solution (with continuous `ρ` and `C¹` `v`) to a classical `C¹`
solution `Complex.IsDbarSolutionOn D v u` losing at most a factor of `2` in weighted `L²(ρ)` energy.

## Main declarations

* `Complex.exists_contDiffOn_one_ae_eq_of_hodge_system`: elliptic `C¹` interior regularity for
  Kohn minimal-norm `∂̄`-solutions with smooth weight `φ ∈ C^∞(U, ℝ)` when `1 ≤ n`.
* `Complex.exists_c1_dbar_solution_of_weak_l2`: upgrades a weighted `L²(ρ)` weak `∂̄`-solution on
  open `D ⊆ EuclideanSpace ℂ (Fin n)` to a classical `C¹` solution `IsDbarSolutionOn D v u`.
-/

@[expose] public section

open ComplexConjugate ContinuousLinearMap Filter Finset InnerProductSpace Laplacian MeasureTheory
  Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace Complex

/-! ### Transport to Real Euclidean Space and Elliptic `C¹` Regularity -/

section EuclideanTransport

private lemma laplacian_comp_complexToRealEuclidean {ι : Type*} [Fintype ι] [DecidableEq ι]
    {η : EuclideanSpace ℝ (ι ⊕ ι) → ℝ} (hη : ContDiff ℝ 2 η) (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    (Δ η x : ℂ) = 4 * ∑ j : ι,
      dbarC (wderivC (fun y : ι → ℂ ↦ (η (TauCeti.complexToRealEuclidean ι y) : ℂ)) j) j
        ((TauCeti.complexToRealEuclidean ι).symm x) := by
  let e := TauCeti.complexToRealEuclidean ι
  let f : (ι → ℂ) → ℝ := η ∘ e
  set z := e.symm x
  have hfx : ContDiffAt ℝ 2 f z := (hη.comp e.contDiff).contDiffAt
  have hex : e.toContinuousLinearMap z = x := e.apply_symm_apply x
  change (Δ η x : ℂ) = 4 * ∑ j : ι,
    TauCeti.conjWirtingerDeriv
      (fun w : ι → ℂ ↦ TauCeti.wirtingerDeriv (fun y : ι → ℂ ↦ (f y : ℂ)) w (Pi.single j 1))
      z (Pi.single j 1)
  simp_rw [fun j ↦ TauCeti.conjWirtingerDeriv_wirtingerDeriv_eq_leviForm hfx
      (Pi.single j 1) (Pi.single j 1),
    fun j ↦ TauCeti.leviForm_apply_self hfx (Pi.single j 1)]
  have hiter : ∀ v : ι → ℂ, TauCeti.hessianQuadraticForm f z v =
      iteratedFDeriv ℝ 2 η x ![e v, e v] := fun v ↦ by
    rw [TauCeti.hessianQuadraticForm_apply,
      ← show iteratedFDeriv ℝ 2 f z ![v, v] = fderiv ℝ (fderiv ℝ f) z v v by
        simp [iteratedFDeriv_two_apply]]
    have hcomp := e.toContinuousLinearMap.iteratedFDeriv_comp_right hη z (i := 2) le_rfl
    change iteratedFDeriv ℝ 2 (η ∘ ⇑e.toContinuousLinearMap) z ![v, v] = _
    rw [hcomp, hex, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1; funext m; fin_cases m <;> rfl
  let b := EuclideanSpace.basisFun (ι ⊕ ι) ℝ
  have hb_inl : ∀ j : ι, e (Pi.single j 1) = b (Sum.inl j) := fun j ↦ by
    ext (i | i) <;> by_cases h : i = j <;>
      simp [e, b, EuclideanSpace.basisFun_apply, Pi.single_apply, h]
  have hb_inr : ∀ j : ι, e (Complex.I • Pi.single j 1) = b (Sum.inr j) := fun j ↦ by
    ext (i | i) <;> by_cases h : i = j <;>
      simp [e, b, EuclideanSpace.basisFun_apply, Pi.single_apply, h]
  simp_rw [hiter, hb_inl, hb_inr]
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis η b) x, Fintype.sum_sum_type]
  push_cast; rw [← Finset.sum_add_distrib]; simp only [Finset.mul_sum]
  exact (Finset.sum_congr rfl fun _ _ ↦ by ring).symm

private lemma continuousOn_wderivC_of_contDiffOn_one {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {f : (Fin n → ℂ) → ℂ} (hf : ContDiffOn ℝ 1 f U) (j : Fin n) :
    ContinuousOn (wderivC f j) U := by
  have hdf := hf.fderiv_of_isOpen hU (m := 0) (by norm_num)
  have heq : wderivC f j = fun z ↦
      (2 : ℂ)⁻¹ • (fderiv ℝ f z (Pi.single j 1) -
        Complex.I • fderiv ℝ f z (Complex.I • Pi.single j 1)) :=
    funext fun z ↦ by rw [wderivC_def, wirtingerDeriv_apply]
  rw [heq]
  exact (((hdf.continuousOn.clm_apply continuousOn_const).sub
    ((hdf.continuousOn.clm_apply continuousOn_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)

private lemma memLp_restrict_compact_of_weighted_local {n : ℕ} {U L : Set (Fin n → ℂ)}
    (hU : IsOpen U) (hL : IsCompact L) (hLU : L ⊆ U) {φ : (Fin n → ℂ) → ℝ} (hφ : ContinuousOn φ U)
    {f : (Fin n → ℂ) → ℂ}
    (hf : MemLp f 2 (expWeightMeasure ((piMeasure n).restrict U) (U.indicator φ))) :
    MemLp f 2 ((piMeasure n).restrict L) := by
  have hφ_meas : Measurable (U.indicator φ) := measurable_indicator_of_continuousOn_open hU hφ
  obtain ⟨hmeas, hint_ind⟩ := (memLp_two_expWeightMeasure_iff hφ_meas).1 hf
  have hint_U : IntegrableOn (fun z ↦ ‖f z‖ ^ 2 * Real.exp (-φ z)) U (piMeasure n) :=
    (integrableOn_exp_neg_iff_indicator_open hU).2 hint_ind
  have hmeas_L : AEStronglyMeasurable f ((piMeasure n).restrict L) :=
    hmeas.mono_measure (Measure.restrict_mono hLU le_rfl)
  rw [memLp_two_iff_integrable_sq_norm hmeas_L]
  rcases L.eq_empty_or_nonempty with rfl | hLne
  · simp
  · obtain ⟨z₀, _, hmax⟩ := hL.exists_isMaxOn hLne (hφ.mono hLU)
    refine ((hint_U.mono_set hLU).const_mul (Real.exp (φ z₀))).mono' (hmeas_L.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem hL.measurableSet] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : φ z ≤ φ z₀ := hmax hz
    have hexp : 1 ≤ Real.exp (φ z₀) * Real.exp (-φ z) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    calc ‖f z‖ ^ 2 = ‖f z‖ ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖f z‖ ^ 2 * (Real.exp (φ z₀) * Real.exp (-φ z)) :=
        mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
      _ = Real.exp (φ z₀) * (‖f z‖ ^ 2 * Real.exp (-φ z)) := by ring

private lemma complexToRealEuclidean_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) :
    TauCeti.complexToRealEuclidean ι (Pi.single j 1) =
      EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl j) := by
  ext (i | i) <;> by_cases h : i = j <;>
    simp [EuclideanSpace.basisFun_apply, Pi.single_apply, h]

private lemma complexToRealEuclidean_single_I {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) :
    TauCeti.complexToRealEuclidean ι (Complex.I • Pi.single j 1) =
      EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr j) := by
  ext (i | i) <;> by_cases h : i = j <;>
    simp [EuclideanSpace.basisFun_apply, Pi.single_apply, h]

private lemma part_mul_split (tag : Bool) (α u : ℂ) :
    (if tag then (α * u).im else (α * u).re) =
      (if tag then α.im else α.re) * u.re + (if tag then α.re else -α.im) * u.im := by
  cases tag <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

private lemma part_mul_wb_split (tag : Bool) (α w wb : ℂ) :
    (if tag then (α * wb).im else (α * wb).re) =
      (w + wb).re * (if tag then α.im / 2 else α.re / 2) +
      (w + wb).im * (if tag then α.re / 2 else -α.im / 2) +
      (Complex.I * (w - wb)).re * (if tag then α.re / 2 else -α.im / 2) +
      (Complex.I * (w - wb)).im * (if tag then -α.im / 2 else -α.re / 2) := by
  cases tag <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

private lemma continuous_mul_of_continuousOn_tsupport_subset {E : Type*} [TopologicalSpace E]
    {U : Set E} (hU : IsOpen U) {f g : E → ℂ} (hf : ContinuousOn f U)
    (hg : Continuous g) (hsub : tsupport g ⊆ U) : Continuous fun x ↦ f x * g x := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · exact (hf.continuousAt (hU.mem_nhds hx)).mul hg.continuousAt
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    have h0 : g =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h' ↦ hx (hsub h')
    filter_upwards [h0] with y hy; simp [hy]

private lemma lineDeriv_comp_continuous_compactSupport {n : ℕ} {U : Set (Fin n → ℂ)}
    {ψ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ (TauCeti.complexToRealEuclidean (Fin n)).symm ⁻¹' U)
    (v : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    Continuous (fun z : Fin n → ℂ ↦
      ((lineDeriv ℝ ψ (TauCeti.complexToRealEuclidean (Fin n) z) v : ℝ) : ℂ)) ∧
    HasCompactSupport (fun z : Fin n → ℂ ↦
      ((lineDeriv ℝ ψ (TauCeti.complexToRealEuclidean (Fin n) z) v : ℝ) : ℂ)) ∧
    tsupport (fun z : Fin n → ℂ ↦
      ((lineDeriv ℝ ψ (TauCeti.complexToRealEuclidean (Fin n) z) v : ℝ) : ℂ)) ⊆ U := by
  let e := TauCeti.complexToRealEuclidean (Fin n)
  let ξ : (Fin n → ℂ) → ℝ := ψ ∘ e
  have hξ_cpt : HasCompactSupport ξ := hψc.comp_homeomorph e.toHomeomorph
  have hξ_sub : tsupport ξ ⊆ U := fun z hz ↦ by
    simpa [e] using hψs (tsupport_comp_subset_preimage ψ e.continuous hz)
  have hts_le :
      tsupport (fun z : Fin n → ℂ ↦ ((lineDeriv ℝ ψ (e z) v : ℝ) : ℂ)) ⊆ tsupport ξ := by
    refine closure_minimal (fun z hz ↦ by_contra fun hz0 ↦ hz ?_) (isClosed_tsupport ξ)
    have h0 : ψ =ᶠ[𝓝 (e z)] 0 := by
      have h0' : ξ =ᶠ[𝓝 (e.symm (e z))] 0 := by
        rw [e.symm_apply_apply]; exact notMem_tsupport_iff_eventuallyEq.1 hz0
      exact (h0'.comp_tendsto (e.symm.continuous.tendsto (e z))).mono fun x hx ↦ by
        simpa [ξ] using hx
    have hld0 : lineDeriv ℝ ψ (e z) v = 0 := by rw [h0.lineDeriv_eq]; simp
    simp [hld0]
  have hc_r : Continuous fun z : Fin n → ℂ ↦ lineDeriv ℝ ψ (e z) v :=
    (((hψ.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const).comp
      e.continuous).congr fun z ↦ ((hψ.differentiable (by simp) (e z)).lineDeriv_eq_fderiv).symm
  exact ⟨Complex.continuous_ofReal.comp hc_r,
    hξ_cpt.of_isClosed_subset (isClosed_tsupport _) hts_le, hts_le.trans hξ_sub⟩

/-- **Elliptic `C¹` interior regularity for Kohn minimal-norm `∂̄`-solutions**: for `1 ≤ n`, any
distributional solution `u ∈ L²(U, φ)` of `∂̄ u = v` (`v ∈ C¹(U)`) with `ϑ_φ u = 0` for a smooth
weight `φ ∈ C^∞(U, ℝ)` (when `q ≥ 1`) agrees `piMeasure n`-a.e. on `U` with a `C¹` form `ũ`. -/
theorem exists_contDiffOn_one_ae_eq_of_hodge_system {n q : ℕ} (hn : 1 ≤ n)
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) {φ : (Fin n → ℂ) → ℝ} (hφ : ContDiffOn ℝ ∞ φ U)
    {u v : Finset (Fin n) → (Fin n → ℂ) → ℂ}
    (hu_mem : ∀ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
      MemLp (u K) 2 (expWeightMeasure ((piMeasure n).restrict U) (U.indicator φ)))
    (hv_c1 : ∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ContDiffOn ℝ 1 (v I) U)
    (hu_weak : HasWeakDelBarFormOn (piMeasure n) U q u v)
    (hu_adj : ∀ q' : ℕ, q = q' + 1 → HasWeakDelBarAdjOn (piMeasure n) U φ q' u 0) :
    ∃ u_c1 : Finset (Fin n) → (Fin n → ℂ) → ℂ,
      ∀ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        ContDiffOn ℝ 1 (u_c1 K) U ∧ u K =ᵐ[(piMeasure n).restrict U] u_c1 K := by
  classical
  let μ := piMeasure n
  have hφ2 : ContDiffOn ℝ 2 φ U := hφ.of_le (by simp)
  have hφC_sm : ContDiffOn ℝ ∞ (fun z ↦ (φ z : ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hφ
  obtain ⟨wb, w, hH1⟩ := exists_weak_wirtinger_h1_loc_of_dbar_and_adj hU hφ2 hu_mem
    (fun I hI ↦ (hv_c1 I hI).continuousOn) hu_weak hu_adj
  -- Transport via `e : (Fin n → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n)`.
  let E := EuclideanSpace ℝ (Fin n ⊕ Fin n)
  let e : (Fin n → ℂ) ≃L[ℝ] E := TauCeti.complexToRealEuclidean (Fin n)
  let hme : (Fin n → ℂ) ≃ᵐ E := e.toHomeomorph.toMeasurableEquiv
  have hcoe : (hme : (Fin n → ℂ) → E) = e := funext fun _ ↦ rfl
  let ΩE : Opens E := ⟨e.symm ⁻¹' U, hU.preimage e.symm.continuous⟩
  let ν : Measure E := μ.map e
  have hν_eq : ν = μ.map hme := by rw [hcoe]
  have hν_haar : ν.IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  have hν_vol : ν = Measure.addHaarScalarFactor ν (volume : Measure E) • (volume : Measure E) :=
    Measure.isAddLeftInvariant_eq_smul ν volume
  set cν : ℝ≥0 := Measure.addHaarScalarFactor ν (volume : Measure E)
  have hcν_pos : 0 < cν := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ν volume
  have hcν_ne0 : (cν : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hcν_pos.ne'
  have hNontriv : Nontrivial E := by
    let b0 := EuclideanSpace.basisFun (Fin n ⊕ Fin n) ℝ
    exact ⟨⟨b0 (Sum.inl ⟨0, hn⟩), 0, fun h ↦ by
      have := b0.orthonormal.1 (Sum.inl ⟨0, hn⟩)
      simp [h] at this⟩⟩
  let b := EuclideanSpace.basisFun (Fin n ⊕ Fin n) ℝ
  have hb_inl (j : Fin n) : e (Pi.single j 1) = b (Sum.inl j) :=
    complexToRealEuclidean_single_one j
  have hb_inr (j : Fin n) : e (Complex.I • Pi.single j 1) = b (Sum.inr j) :=
    complexToRealEuclidean_single_I j
  -- Split complex components into real/imaginary parts indexed by `Idx = FormIdx × Bool`.
  let FormIdx := {S : Finset (Fin n) // S ∈ powersetCard q (Finset.univ : Finset (Fin n))}
  let Idx := FormIdx × Bool
  let part (tag : Bool) (z : ℂ) : ℝ := if tag then z.im else z.re
  let uE : Idx → E → ℝ := fun a x ↦ part a.2 (u a.1.1 (e.symm x))
  let gE : Idx → E → E := fun a x ↦
    WithLp.toLp 2 fun s : Fin n ⊕ Fin n ↦
      match s with
      | Sum.inl j => part a.2 (w a.1.1 j (e.symm x) + wb a.1.1 j (e.symm x))
      | Sum.inr j => part a.2 (Complex.I * (w a.1.1 j (e.symm x) - wb a.1.1 j (e.symm x)))
  -- Forcing `F`, zero-order `c`, and first-order `B` for `Δ u_a = F_a + ∑ c u + ∑ ⟪B, g⟫`.
  let F_C : FormIdx → (Fin n → ℂ) → ℂ := fun K z ↦
    (4 : ℂ) * ∑ j ∈ Finset.univ \ K.1, (-1 : ℂ) ^ #{i ∈ K.1 | i < j} *
      wderivC (v (insert j K.1)) j z
  let F_E : Idx → E → ℝ := fun a x ↦ part a.2 (F_C a.1 (e.symm x))
  let coeffC : FormIdx → FormIdx → (Fin n → ℂ) → ℂ := fun K I z ↦
    (4 : ℂ) * ∑ k ∈ K.1, (-1 : ℂ) ^ #{i ∈ K.1 | i < k} *
      ∑ m ∈ Finset.univ \ (K.1.erase k),
        if insert m (K.1.erase k) = I.1 then
          (-1 : ℂ) ^ #{i ∈ K.1.erase k | i < m} *
            dbarC (wderivC (fun t ↦ (φ t : ℂ)) m) k z
        else 0
  let cE : Idx → Idx → E → ℝ := fun a b0 x ↦
    let α := coeffC a.1 b0.1 (e.symm x)
    match a.2, b0.2 with
    | false, false => α.re
    | false, true => -α.im
    | true, false => α.im
    | true, true => α.re
  let coeffB : FormIdx → FormIdx → Fin n → (Fin n → ℂ) → ℂ := fun K I k z ↦
    if k ∈ K.1 then
      (4 : ℂ) * (-1 : ℂ) ^ #{i ∈ K.1 | i < k} *
        ∑ m ∈ Finset.univ \ (K.1.erase k),
          if insert m (K.1.erase k) = I.1 then
            (-1 : ℂ) ^ #{i ∈ K.1.erase k | i < m} * wderivC (fun t ↦ (φ t : ℂ)) m z
          else 0
    else 0
  let BE : Idx → Idx → E → E := fun a b0 x ↦
    WithLp.toLp 2 fun s : Fin n ⊕ Fin n ↦
      match s with
      | Sum.inl k =>
        let α := coeffB a.1 b0.1 k (e.symm x)
        match a.2, b0.2 with
        | false, false => α.re / 2
        | false, true => -α.im / 2
        | true, false => α.im / 2
        | true, true => α.re / 2
      | Sum.inr k =>
        let α := coeffB a.1 b0.1 k (e.symm x)
        match a.2, b0.2 with
        | false, false => -α.im / 2
        | false, true => -α.re / 2
        | true, false => α.re / 2
        | true, true => -α.im / 2
  -- Verify continuity of `F_E`, `cE`, `BE` on `ΩE`.
  have hmap_symm : MapsTo e.symm (ΩE : Set E) U := fun _ hx ↦ hx
  have hpart_cont (tag : Bool) : Continuous (part tag) := by
    cases tag <;> simp only [part]
    · exact Complex.continuous_re
    · exact Complex.continuous_im
  have hFC_cont (K : FormIdx) : ContinuousOn (F_C K) U := by
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun j hj ↦ ?_)
    have hI : insert j K.1 ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
      Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
        rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
          (Finset.mem_powersetCard.1 K.2).2]⟩
    exact continuousOn_const.mul (continuousOn_wderivC_of_contDiffOn_one hU (hv_c1 _ hI) j)
  have hF_cont (a : Idx) : ContinuousOn (F_E a) ΩE :=
    (hpart_cont a.2).comp_continuousOn
      ((hFC_cont a.1).comp e.symm.continuous.continuousOn hmap_symm)
  have hcoeffC_cont (K I : FormIdx) : ContinuousOn (coeffC K I) U := by
    refine continuousOn_const.mul (continuousOn_finsetSum K.1 fun k _ ↦ ?_)
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun m _ ↦ ?_)
    by_cases h : insert m (K.1.erase k) = I.1
    · simp only [h, ↓reduceIte]
      exact continuousOn_const.mul (contDiffOn_dbarC_of_contDiffOn hU
        (contDiffOn_wderivC_of_contDiffOn hU hφC_sm m) k).continuousOn
    · simp only [h, ↓reduceIte]; exact continuousOn_const
  have hc_cont (a b0 : Idx) : ContinuousOn (cE a b0) ΩE := by
    have hα := (hcoeffC_cont a.1 b0.1).comp e.symm.continuous.continuousOn hmap_symm
    cases ha : a.2 <;> cases hb : b0.2 <;> simp only [cE, ha, hb]
    · exact Complex.continuous_re.comp_continuousOn hα
    · exact (Complex.continuous_im.comp_continuousOn hα).neg
    · exact Complex.continuous_im.comp_continuousOn hα
    · exact Complex.continuous_re.comp_continuousOn hα
  have hcoeffB_cont (K I : FormIdx) (k : Fin n) : ContinuousOn (coeffB K I k) U := by
    by_cases hk : k ∈ K.1
    · simp only [coeffB, hk, ↓reduceIte]
      refine continuousOn_const.mul (continuousOn_finsetSum _ fun m _ ↦ ?_)
      by_cases h : insert m (K.1.erase k) = I.1
      · simp only [h, ↓reduceIte]
        exact continuousOn_const.mul (contDiffOn_wderivC_of_contDiffOn hU hφC_sm m).continuousOn
      · simp only [h, ↓reduceIte]; exact continuousOn_const
    · simp only [coeffB, hk, ↓reduceIte]; exact continuousOn_const
  have hB_cont (a b0 : Idx) : ContinuousOn (BE a b0) ΩE := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin n ⊕ Fin n ↦ ℝ)).comp_continuousOn ?_
    rw [continuousOn_pi]
    rintro (k | k)
    · have hα := (hcoeffB_cont a.1 b0.1 k).comp e.symm.continuous.continuousOn hmap_symm
      cases a.2 <;> cases b0.2 <;> dsimp only
      · exact (Complex.continuous_re.comp_continuousOn hα).div_const 2
      · exact ((Complex.continuous_im.comp_continuousOn hα).neg).div_const 2
      · exact (Complex.continuous_im.comp_continuousOn hα).div_const 2
      · exact (Complex.continuous_re.comp_continuousOn hα).div_const 2
    · have hα := (hcoeffB_cont a.1 b0.1 k).comp e.symm.continuous.continuousOn hmap_symm
      cases a.2 <;> cases b0.2 <;> dsimp only
      · exact ((Complex.continuous_im.comp_continuousOn hα).neg).div_const 2
      · exact ((Complex.continuous_re.comp_continuousOn hα).neg).div_const 2
      · exact (Complex.continuous_re.comp_continuousOn hα).div_const 2
      · exact ((Complex.continuous_im.comp_continuousOn hα).neg).div_const 2
  -- Helper: transport `MemLp` from `μ.restrict L` on `Fin n → ℂ` to `volume.restrict K` on `E`.
  have hmemLp_transport {f : (Fin n → ℂ) → ℂ} {K : Set E} (hK : IsCompact K)
      (hf : MemLp f 2 (μ.restrict (e.symm '' K))) :
      MemLp (fun x ↦ f (e.symm x)) 2 (volume.restrict K) := by
    have hmp : MeasurePreserving hme.symm ν μ :=
      MeasurePreserving.symm hme ⟨hme.measurable, hν_eq.symm⟩
    have hK_img_meas : MeasurableSet (e.symm '' K) :=
      (hK.image e.symm.continuous).isClosed.measurableSet
    have himg : hme.symm ⁻¹' (e.symm '' K) = K := by
      ext x; simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ (e.symm.injective hxy) ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    have hmap_K : (ν.restrict K).map hme.symm = μ.restrict (e.symm '' K) := by
      rw [← hmp.map_eq, Measure.restrict_map hme.symm.measurable hK_img_meas, himg]
    have hmem_ν : MemLp (fun x ↦ f (e.symm x)) 2 (ν.restrict K) :=
      hf.comp_measurePreserving ⟨hme.symm.measurable, hmap_K⟩
    have hvolK : volume.restrict K = cν⁻¹ • ν.restrict K := by
      rw [hν_vol, Measure.restrict_smul, smul_smul, inv_mul_cancel₀ hcν_pos.ne', one_smul]
    rw [hvolK]
    exact hmem_ν.smul_measure_nnreal
  -- Verify `H¹_loc`: `uE a, gE a ∈ L²(volume.restrict K)` for compact `K ⊆ ΩE`.
  have hH1_loc (a : Idx) (K : Set E) (hK : IsCompact K) (hKΩ : K ⊆ ΩE) :
      MemLp (uE a) 2 (volume.restrict K) ∧ MemLp (gE a) 2 (volume.restrict K) := by
    have hL_cpt : IsCompact (e.symm '' K) := hK.image e.symm.continuous
    have hL_sub : e.symm '' K ⊆ U := by rintro _ ⟨x, hx, rfl⟩; exact hKΩ hx
    have hu_L : MemLp (u a.1.1) 2 (μ.restrict (e.symm '' K)) :=
      memLp_restrict_compact_of_weighted_local hU hL_cpt hL_sub hφ.continuousOn (hu_mem a.1.1 a.1.2)
    have hpart_clm (tag : Bool) : ∃ L : ℂ →L[ℝ] ℝ, ∀ z, L z = part tag z := by
      cases tag
      · exact ⟨Complex.reCLM, fun _ ↦ rfl⟩
      · exact ⟨Complex.imCLM, fun _ ↦ rfl⟩
    obtain ⟨L, hL⟩ := hpart_cont a.2 |> fun _ ↦ hpart_clm a.2
    have huE_mem : MemLp (uE a) 2 (volume.restrict K) := by
      have heq : uE a = fun x ↦ L (u a.1.1 (e.symm x)) := funext fun x ↦ (hL _).symm
      rw [heq]
      exact L.comp_memLp' (hmemLp_transport hK hu_L)
    have hgE_mem : MemLp (gE a) 2 (volume.restrict K) := by
      have hcoord (s : Fin n ⊕ Fin n) :
          MemLp (fun x ↦ gE a x s) 2 (volume.restrict K) := by
        rcases s with j | j
        · have hw_L := (hH1 a.1.1 a.1.2 j).1 (e.symm '' K) hL_cpt hL_sub
          have hsum := hmemLp_transport hK (hw_L.2.add hw_L.1)
          have heq : (fun x ↦ gE a x (Sum.inl j)) =
              fun x ↦ L (w a.1.1 j (e.symm x) + wb a.1.1 j (e.symm x)) :=
            funext fun x ↦ (hL _).symm
          rw [heq]; exact L.comp_memLp' hsum
        · have hw_L := (hH1 a.1.1 a.1.2 j).1 (e.symm '' K) hL_cpt hL_sub
          have hsub := hmemLp_transport hK ((hw_L.2.sub hw_L.1).const_smul Complex.I)
          have heq : (fun x ↦ gE a x (Sum.inr j)) =
              fun x ↦ L (Complex.I * (w a.1.1 j (e.symm x) - wb a.1.1 j (e.symm x))) :=
            funext fun x ↦ (hL _).symm
          rw [heq]; exact L.comp_memLp' hsub
      have hsum_eq : gE a = fun x ↦ ∑ s : Fin n ⊕ Fin n, gE a x s • b s := by
        funext x
        exact (b.sum_repr (gE a x)).symm.trans
          (Finset.sum_congr rfl fun s _ ↦ by simp [b])
      rw [hsum_eq]
      exact memLp_finsetSum Finset.univ fun s _ ↦
        ContinuousLinearMap.comp_memLp' (ContinuousLinearMap.smulRight (.id ℝ ℝ) (b s)) (hcoord s)
    exact ⟨huE_mem, hgE_mem⟩
  -- Helper: locally integrable on `ΩE` w.r.t. `volume` from `L²` on compacts.
  have hloc_of_H1 {f : E → ℝ}
      (hf : ∀ K : Set E, IsCompact K → K ⊆ ΩE → MemLp f 2 (volume.restrict K)) :
      LocallyIntegrableOn f ΩE volume := fun x hx ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ΩE.isOpen x hx
    have hcl : closedBall x (r / 2) ⊆ ΩE :=
      (closedBall_subset_ball (half_lt_self hr)).trans hball
    have : IsFiniteMeasure (volume.restrict (closedBall x (r / 2))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    exact ⟨closedBall x (r / 2), nhdsWithin_le_nhds (closedBall_mem_nhds x (half_pos hr)),
      (hf _ (isCompact_closedBall x (r / 2)) hcl).integrable one_le_two⟩
  -- Verify weak Euclidean gradient `HasWeakFDerivOn volume ΩE (uE a) (fun x ↦ innerSL ℝ (gE a x))`.
  have hu_weak_grad (a : Idx) :
      HasWeakFDerivOn volume ΩE (uE a) (fun x ↦ innerSL ℝ (gE a x)) := by
    rw [hasWeakFDerivOn_iff]
    intro v0
    have hu_loc : LocallyIntegrableOn (uE a) ΩE volume :=
      hloc_of_H1 fun K hK hKΩ ↦ (hH1_loc a K hK hKΩ).1
    have hgv_loc : LocallyIntegrableOn (fun x ↦ innerSL ℝ (gE a x) v0) ΩE volume := by
      refine hloc_of_H1 fun K hK hKΩ ↦ ?_
      have heq : (fun x ↦ innerSL ℝ (gE a x) v0) = fun x ↦ innerSL ℝ v0 (gE a x) := by
        ext x; simp [innerSL_apply_apply, real_inner_comm]
      rw [heq]; exact (innerSL ℝ v0).comp_memLp' (hH1_loc a K hK hKΩ).2
    rw [hasWeakLineDerivOn_iff hu_loc hgv_loc]
    intro ψ hψ hψc hψs
    -- Reduce to `ν`-integrals by multiplying by `cν > 0`, then transport via `hme`.
    suffices hν_id : ∫ x, lineDeriv ℝ ψ x v0 • uE a x ∂ν =
        -∫ x, ψ x • innerSL ℝ (gE a x) v0 ∂ν by
      rw [hν_vol, integral_smul_nnreal_measure, integral_smul_nnreal_measure, ← smul_neg] at hν_id
      exact smul_right_injective ℝ (NNReal.coe_ne_zero.2 hcν_pos.ne') hν_id
    let ξ : (Fin n → ℂ) → ℝ := ψ ∘ e
    let ξC : (Fin n → ℂ) → ℂ := fun z ↦ (ξ z : ℂ)
    have hξ_sm : ContDiff ℝ ∞ ξ := hψ.comp e.contDiff
    have hξC_sm : ContDiff ℝ ∞ ξC := Complex.ofRealCLM.contDiff.comp hξ_sm
    have hξ_cpt : HasCompactSupport ξ := hψc.comp_homeomorph e.toHomeomorph
    have hξC_cpt : HasCompactSupport ξC := hξ_cpt.comp_left Complex.ofReal_zero
    have hξ_sub : tsupport ξ ⊆ U := fun z hz ↦ by
      simpa [ΩE] using hψs (tsupport_comp_subset_preimage ψ e.continuous hz)
    have hξC_sub : tsupport ξC ⊆ U := (tsupport_comp_subset Complex.ofReal_zero ξ).trans hξ_sub
    -- Complex weak directional identity for each basis vector `b s`.
    have hbasis_c (s : Fin n ⊕ Fin n) :
        ∫ z, ((lineDeriv ℝ ψ (e z) (b s) : ℝ) : ℂ) * u a.1.1 z ∂μ =
          -∫ z, ξC z *
            (match s with
            | Sum.inl j => w a.1.1 j z + wb a.1.1 j z
            | Sum.inr j => Complex.I * (w a.1.1 j z - wb a.1.1 j z)) ∂μ := by
      have hfd_ξ (z : Fin n → ℂ) (d : Fin n → ℂ) :
          (fderiv ℝ ξ z d : ℂ) = fderiv ℝ ξC z d := by
        have h1 : HasFDerivAt ξC (Complex.ofRealCLM.comp (fderiv ℝ ξ z)) z :=
          Complex.ofRealCLM.hasFDerivAt.comp z (hξ_sm.differentiable (by simp) z).hasFDerivAt
        simp [h1.fderiv]
      have hld_e (z : Fin n → ℂ) (d : Fin n → ℂ) :
          lineDeriv ℝ ψ (e z) (e d) = fderiv ℝ ξ z d := by
        have h1 : HasFDerivAt ξ ((fderiv ℝ ψ (e z)).comp (e : (Fin n → ℂ) →L[ℝ] E)) z :=
          (hψ.differentiable (by simp) (e z)).hasFDerivAt.comp z e.hasFDerivAt
        rw [(hψ.differentiable (by simp) (e z)).lineDeriv_eq_fderiv, h1.fderiv]
        rfl
      rcases s with j | j
      · have hpt_l (z : Fin n → ℂ) :
            ((lineDeriv ℝ ψ (e z) (b (Sum.inl j)) : ℝ) : ℂ) * u a.1.1 z =
              u a.1.1 z * wderivC ξC j z + u a.1.1 z * dbarC ξC j z := by
          rw [← hb_inl j, hld_e z (Pi.single j 1), hfd_ξ z (Pi.single j 1)]
          rw [wderivC_def, dbarC_def, wirtingerDeriv_apply, conjWirtingerDeriv_apply]; ring
        have hpt_r (z : Fin n → ℂ) :
            ξC z * (w a.1.1 j z + wb a.1.1 j z) =
              w a.1.1 j z * ξC z + wb a.1.1 j z * ξC z := by ring
        have hi_w := locallyIntegrableOn_integrable_mul_right (hu_weak.1 a.1.1 a.1.2)
          (continuous_wirtingerDeriv_c1 (hξC_sm.of_le (by simp)) (Pi.single j 1))
          (hasCompactSupport_wirtingerDeriv' hξC_cpt (Pi.single j 1))
          ((tsupport_wirtingerDeriv_subset' ξC (Pi.single j 1)).trans hξC_sub)
        have hi_b := locallyIntegrableOn_integrable_mul_right (hu_weak.1 a.1.1 a.1.2)
          (continuous_conjWirtingerDeriv_c1 (hξC_sm.of_le (by simp)) (Pi.single j 1))
          (hasCompactSupport_conjWirtingerDeriv' hξC_cpt (Pi.single j 1))
          ((tsupport_conjWirtingerDeriv_subset' ξC (Pi.single j 1)).trans hξC_sub)
        have hi_rw := locallyIntegrableOn_integrable_mul_right (hH1 a.1.1 a.1.2 j).2.2.1
          hξC_sm.continuous hξC_cpt hξC_sub
        have hi_rb := locallyIntegrableOn_integrable_mul_right (hH1 a.1.1 a.1.2 j).2.1
          hξC_sm.continuous hξC_cpt hξC_sub
        simp_rw [← wderivC_def] at hi_w
        simp_rw [← dbarC_def] at hi_b
        simp_rw [hpt_l, hpt_r]
        rw [integral_add hi_w hi_b, integral_add hi_rw hi_rb,
          (hH1 a.1.1 a.1.2 j).2.2.2.2 ξC hξC_sm hξC_cpt hξC_sub,
          (hH1 a.1.1 a.1.2 j).2.2.2.1 ξC hξC_sm hξC_cpt hξC_sub]; ring
      · have hpt_l (z : Fin n → ℂ) :
            ((lineDeriv ℝ ψ (e z) (b (Sum.inr j)) : ℝ) : ℂ) * u a.1.1 z =
              Complex.I * (u a.1.1 z * wderivC ξC j z) -
                Complex.I * (u a.1.1 z * dbarC ξC j z) := by
          rw [← hb_inr j, hld_e z (Complex.I • Pi.single j 1),
            hfd_ξ z (Complex.I • Pi.single j 1)]
          rw [wderivC_def, dbarC_def, wirtingerDeriv_apply, conjWirtingerDeriv_apply]
          linear_combination ((fderiv ℝ ξC z) (Complex.I • Pi.single j 1) * u a.1.1 z) *
            Complex.I_sq
        have hpt_r (z : Fin n → ℂ) :
            ξC z * (Complex.I * (w a.1.1 j z - wb a.1.1 j z)) =
              Complex.I * (w a.1.1 j z * ξC z) - Complex.I * (wb a.1.1 j z * ξC z) := by ring
        have hi_w := (locallyIntegrableOn_integrable_mul_right (hu_weak.1 a.1.1 a.1.2)
          (continuous_wirtingerDeriv_c1 (hξC_sm.of_le (by simp)) (Pi.single j 1))
          (hasCompactSupport_wirtingerDeriv' hξC_cpt (Pi.single j 1))
          ((tsupport_wirtingerDeriv_subset' ξC (Pi.single j 1)).trans hξC_sub)).const_mul
            Complex.I
        have hi_b := (locallyIntegrableOn_integrable_mul_right (hu_weak.1 a.1.1 a.1.2)
          (continuous_conjWirtingerDeriv_c1 (hξC_sm.of_le (by simp)) (Pi.single j 1))
          (hasCompactSupport_conjWirtingerDeriv' hξC_cpt (Pi.single j 1))
          ((tsupport_conjWirtingerDeriv_subset' ξC (Pi.single j 1)).trans hξC_sub)).const_mul
            Complex.I
        have hi_rw := (locallyIntegrableOn_integrable_mul_right (hH1 a.1.1 a.1.2 j).2.2.1
          hξC_sm.continuous hξC_cpt hξC_sub).const_mul Complex.I
        have hi_rb := (locallyIntegrableOn_integrable_mul_right (hH1 a.1.1 a.1.2 j).2.1
          hξC_sm.continuous hξC_cpt hξC_sub).const_mul Complex.I
        simp_rw [← wderivC_def] at hi_w
        simp_rw [← dbarC_def] at hi_b
        simp_rw [hpt_l, hpt_r]
        rw [integral_sub hi_w hi_b, integral_sub hi_rw hi_rb,
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
          (hH1 a.1.1 a.1.2 j).2.2.2.2 ξC hξC_sm hξC_cpt hξC_sub,
          (hH1 a.1.1 a.1.2 j).2.2.2.1 ξC hξC_sm hξC_cpt hξC_sub]; ring
    -- Apply `Re` or `Im` (`L`) to `hbasis_c s` and sum against coordinates `v0 s`.
    obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℝ, ∀ z, L z = part a.2 z := by
      cases a.2
      · exact ⟨Complex.reCLM, fun _ ↦ rfl⟩
      · exact ⟨Complex.imCLM, fun _ ↦ rfl⟩
    have hbasis_r (s : Fin n ⊕ Fin n) :
        ∫ z, lineDeriv ℝ ψ (e z) (b s) * uE a (e z) ∂μ =
          -∫ z, ψ (e z) * gE a (e z) s ∂μ := by
      have hi_l : Integrable
          (fun z ↦ ((lineDeriv ℝ ψ (e z) (b s) : ℝ) : ℂ) * u a.1.1 z) μ := by
        obtain ⟨hc, hcpt, hts⟩ := lineDeriv_comp_continuous_compactSupport hψ hψc hψs (b s)
        exact locallyIntegrableOn_integrable_mul_left (hu_weak.1 a.1.1 a.1.2) hc hcpt hts
      have hL_real (r : ℝ) (z : ℂ) : L ((r : ℂ) * z) = r * L z := by
        rw [← Complex.real_smul, map_smul, smul_eq_mul]
      have hLHS : (fun z ↦ L (((lineDeriv ℝ ψ (e z) (b s) : ℝ) : ℂ) * u a.1.1 z)) =
          fun z ↦ lineDeriv ℝ ψ (e z) (b s) * uE a (e z) := by
        ext z; rw [hL_real, hL]; simp [uE]
      have hL_id := congrArg L (hbasis_c s)
      rcases s with j | j
      · have hi_r : Integrable (fun z ↦ ξC z * (w a.1.1 j z + wb a.1.1 j z)) μ :=
          locallyIntegrableOn_integrable_mul_left
            ((hH1 a.1.1 a.1.2 j).2.2.1.add (hH1 a.1.1 a.1.2 j).2.1)
            hξC_sm.continuous hξC_cpt hξC_sub
        rw [map_neg, ← L.integral_comp_comm hi_l, ← L.integral_comp_comm hi_r] at hL_id
        have hRHS : (fun z ↦ L (ξC z * (w a.1.1 j z + wb a.1.1 j z))) =
            fun z ↦ ψ (e z) * gE a (e z) (Sum.inl j) := by
          ext z; rw [hL_real, hL]; simp [gE, ξ]
        rw [hLHS, hRHS] at hL_id
        exact hL_id
      · have hi_r : Integrable
            (fun z ↦ ξC z * (Complex.I * (w a.1.1 j z - wb a.1.1 j z))) μ :=
          locallyIntegrableOn_integrable_mul_left
            (((hH1 a.1.1 a.1.2 j).2.2.1.sub (hH1 a.1.1 a.1.2 j).2.1).smul Complex.I)
            hξC_sm.continuous hξC_cpt hξC_sub
        rw [map_neg, ← L.integral_comp_comm hi_l, ← L.integral_comp_comm hi_r] at hL_id
        have hRHS : (fun z ↦ L (ξC z * (Complex.I * (w a.1.1 j z - wb a.1.1 j z)))) =
            fun z ↦ ψ (e z) * gE a (e z) (Sum.inr j) := by
          ext z; rw [hL_real, hL]; simp [gE, ξ]
        rw [hLHS, hRHS] at hL_id
        exact hL_id
    -- Transport both sides of `hν_id` via `hme` and expand `v0 = ∑ s, v0 s • b s`.
    rw [hν_eq, integral_map_equiv hme (μ := μ), integral_map_equiv hme (μ := μ)]
    simp_rw [hcoe]
    have hv0_eq : v0 = ∑ s : Fin n ⊕ Fin n, v0 s • b s :=
      (b.sum_repr v0).symm.trans (Finset.sum_congr rfl fun s _ ↦ by simp [b])
    have hpt_L (z : Fin n → ℂ) :
        lineDeriv ℝ ψ (e z) v0 • uE a (e z) =
          ∑ s : Fin n ⊕ Fin n, v0 s * (lineDeriv ℝ ψ (e z) (b s) * uE a (e z)) := by
      have hld : lineDeriv ℝ ψ (e z) v0 =
          ∑ s : Fin n ⊕ Fin n, v0 s * lineDeriv ℝ ψ (e z) (b s) := by
        rw [(hψ.differentiable (by simp) (e z)).lineDeriv_eq_fderiv]
        conv_lhs => rw [hv0_eq]
        rw [map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by
          rw [map_smul, (hψ.differentiable (by simp) (e z)).lineDeriv_eq_fderiv, smul_eq_mul]
      rw [smul_eq_mul, hld, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    have hpt_R (z : Fin n → ℂ) :
        ψ (e z) • innerSL ℝ (gE a (e z)) v0 =
          ∑ s : Fin n ⊕ Fin n, v0 s * (ψ (e z) * gE a (e z) s) := by
      rw [smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ by simp [RCLike.inner_apply]; ring
    have hint_L (s : Fin n ⊕ Fin n) :
        Integrable (fun z ↦ v0 s * (lineDeriv ℝ ψ (e z) (b s) * uE a (e z))) μ := by
      obtain ⟨hc, hcpt, hts⟩ := lineDeriv_comp_continuous_compactSupport hψ hψc hψs (b s)
      have hi_c := locallyIntegrableOn_integrable_mul_left (hu_weak.1 a.1.1 a.1.2) hc hcpt hts
      have hi_r := L.integrable_comp hi_c
      have heq : (fun z ↦ L (((lineDeriv ℝ ψ (e z) (b s) : ℝ) : ℂ) * u a.1.1 z)) =
          fun z ↦ lineDeriv ℝ ψ (e z) (b s) * uE a (e z) := by
        ext z; rw [← Complex.real_smul, map_smul, smul_eq_mul, hL]; simp [uE]
      rw [heq] at hi_r
      exact hi_r.const_mul (v0 s)
    have hint_R (s : Fin n ⊕ Fin n) :
        Integrable (fun z ↦ v0 s * (ψ (e z) * gE a (e z) s)) μ := by
      rcases s with j | j
      · have hi_c := locallyIntegrableOn_integrable_mul_left
          ((hH1 a.1.1 a.1.2 j).2.2.1.add (hH1 a.1.1 a.1.2 j).2.1)
          hξC_sm.continuous hξC_cpt hξC_sub
        have hi_r : Integrable (fun z ↦ ψ (e z) * gE a (e z) (Sum.inl j)) μ :=
          (L.integrable_comp hi_c).congr (.of_forall fun z ↦ by
            dsimp only [Pi.add_apply]
            rw [← Complex.real_smul, map_smul, smul_eq_mul, hL]; simp [gE, ξ])
        exact hi_r.const_mul (v0 (Sum.inl j))
      · have hi_c := locallyIntegrableOn_integrable_mul_left
          (((hH1 a.1.1 a.1.2 j).2.2.1.sub (hH1 a.1.1 a.1.2 j).2.1).smul Complex.I)
          hξC_sm.continuous hξC_cpt hξC_sub
        have hi_r : Integrable (fun z ↦ ψ (e z) * gE a (e z) (Sum.inr j)) μ :=
          (L.integrable_comp hi_c).congr (.of_forall fun z ↦ by
            dsimp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
            rw [← Complex.real_smul, map_smul, smul_eq_mul, hL]; simp [gE, ξ])
        exact hi_r.const_mul (v0 (Sum.inr j))
    simp_rw [hpt_L, hpt_R]
    rw [integral_finsetSum Finset.univ fun s _ ↦ hint_L s,
      integral_finsetSum Finset.univ fun s _ ↦ hint_R s, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ by
      rw [integral_const_mul, integral_const_mul, hbasis_r s, mul_neg]
  -- Verify distributional Laplacian system for `(uE, gE, F_E, cE, BE)`.
  have hu_lap (a : Idx) (ψ : 𝓓(ΩE, ℝ)) :
      ∫ x, Δ (ψ : E → ℝ) x • uE a x ∂volume =
        ∫ x, (ψ : E → ℝ) x •
          (F_E a x + ∑ b0 : Idx, cE a b0 x * uE b0 x +
            ∑ b0 : Idx, ⟪BE a b0 x, gE b0 x⟫_ℝ) ∂volume := by
    suffices hν_id :
        ∫ x, Δ (ψ : E → ℝ) x • uE a x ∂ν =
          ∫ x, (ψ : E → ℝ) x •
            (F_E a x + ∑ b0 : Idx, cE a b0 x * uE b0 x +
              ∑ b0 : Idx, ⟪BE a b0 x, gE b0 x⟫_ℝ) ∂ν by
      rw [hν_vol, integral_smul_nnreal_measure, integral_smul_nnreal_measure] at hν_id
      exact smul_right_injective ℝ (NNReal.coe_ne_zero.2 hcν_pos.ne') hν_id
    let ξ : (Fin n → ℂ) → ℝ := (ψ : E → ℝ) ∘ e
    let ξC : (Fin n → ℂ) → ℂ := fun z ↦ (ξ z : ℂ)
    have hξ_sm : ContDiff ℝ ∞ ξ := ψ.contDiff.comp e.contDiff
    have hξ_cpt : HasCompactSupport ξ := ψ.hasCompactSupport.comp_homeomorph e.toHomeomorph
    have hξ_sub : tsupport ξ ⊆ U := fun z hz ↦ by
      simpa [ΩE] using ψ.tsupport_subset (tsupport_comp_subset_preimage (ψ : E → ℝ) e.continuous hz)
    have hξC_sm : ContDiff ℝ ∞ ξC := Complex.ofRealCLM.contDiff.comp hξ_sm
    have hξC_cpt : HasCompactSupport ξC := hξ_cpt.comp_left Complex.ofReal_zero
    have hξC_sub : tsupport ξC ⊆ U := (tsupport_comp_subset Complex.ofReal_zero ξ).trans hξ_sub
    have hψ_c2 : ContDiff ℝ 2 (ψ : E → ℝ) := ψ.contDiff.of_le (by simp)
    -- Apply `weak_hodge_laplacian_identity` and multiply by `4`.
    have hid := congrArg ((4 : ℂ) * ·) (weak_hodge_laplacian_identity hU hφ hv_c1 hu_weak hu_adj
      (fun K hK j ↦ (hH1 K hK j).2.1) (fun K hK j ↦ (hH1 K hK j).2.2.2.1) a.1.2
      hξ_sm hξ_cpt hξ_sub)
    -- Rewrite LHS of `hid` into `∫ z, (Δ ψ (e z) : ℂ) * u a.1.1 z ∂μ`.
    have hi_lap_j (j : Fin n) :
        Integrable (fun z ↦ u a.1.1 z * dbarC (wderivC ξC j) j z) μ := by
      have hw_sm := contDiff_wderivC_of_contDiff hξC_sm j
      have hd_sm := contDiff_dbarC_of_contDiff hw_sm j
      have hd_cpt := hasCompactSupport_conjWirtingerDeriv'
        (hasCompactSupport_wirtingerDeriv' hξC_cpt (Pi.single j 1)) (Pi.single j 1)
      have hd_sub := ((tsupport_conjWirtingerDeriv_subset' _ (Pi.single j 1)).trans
        (tsupport_wirtingerDeriv_subset' ξC (Pi.single j 1))).trans hξC_sub
      exact locallyIntegrableOn_integrable_mul_right (hu_weak.1 a.1.1 a.1.2) hd_sm.continuous
        hd_cpt hd_sub
    have hLHS_c :
        (4 : ℂ) * ∑ j : Fin n, ∫ z, u a.1.1 z * dbarC (wderivC ξC j) j z ∂μ =
          ∫ z, (Δ (ψ : E → ℝ) (e z) : ℂ) * u a.1.1 z ∂μ := by
      rw [← integral_finsetSum Finset.univ fun j _ ↦ hi_lap_j j, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      have hlap := laplacian_comp_complexToRealEuclidean hψ_c2 (e z)
      rw [show (TauCeti.complexToRealEuclidean (Fin n)).symm (e z) = z from e.symm_apply_apply z]
        at hlap
      rw [hlap, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [ξC, ξ, Function.comp_apply, e]
      ring
    -- Combine RHS of `hid` into a single integral `∫ z, ξC z * rhsC z ∂μ`.
    let rhsC : (Fin n → ℂ) → ℂ := fun z ↦
      F_C a.1 z + ∑ I : FormIdx, coeffC a.1 I z * u I.1 z +
        ∑ I : FormIdx, ∑ k : Fin n, coeffB a.1 I k z * wb I.1 k z
    have hRHS_int_F : Integrable (fun z ↦ ξC z * F_C a.1 z) μ :=
      locallyIntegrableOn_integrable_mul_left ((hFC_cont a.1).locallyIntegrableOn hU.measurableSet)
        hξC_sm.continuous hξC_cpt hξC_sub
    have hRHS_int_c (I : FormIdx) :
        Integrable (fun z ↦ ξC z * (coeffC a.1 I z * u I.1 z)) μ := by
      have hc_mul : Continuous fun z ↦ coeffC a.1 I z * ξC z :=
        continuous_mul_of_continuousOn_tsupport_subset hU (hcoeffC_cont a.1 I) hξC_sm.continuous
          hξC_sub
      have h1 := locallyIntegrableOn_integrable_mul_left (hu_weak.1 I.1 I.2) hc_mul
        hξC_cpt.mul_left (tsupport_mul_subset_right.trans hξC_sub)
      exact h1.congr (.of_forall fun z ↦ by ring)
    have hRHS_int_B (I : FormIdx) (k : Fin n) :
        Integrable (fun z ↦ ξC z * (coeffB a.1 I k z * wb I.1 k z)) μ := by
      have hc_mul : Continuous fun z ↦ coeffB a.1 I k z * ξC z :=
        continuous_mul_of_continuousOn_tsupport_subset hU (hcoeffB_cont a.1 I k) hξC_sm.continuous
          hξC_sub
      have h1 := locallyIntegrableOn_integrable_mul_left (hH1 I.1 I.2 k).2.1 hc_mul
        hξC_cpt.mul_left (tsupport_mul_subset_right.trans hξC_sub)
      exact h1.congr (.of_forall fun z ↦ by ring)
    have hRHS_int : Integrable (fun z ↦ ξC z * rhsC z) μ := by
      have hpt (z : Fin n → ℂ) : ξC z * rhsC z =
          ξC z * F_C a.1 z + ∑ I : FormIdx, ξC z * (coeffC a.1 I z * u I.1 z) +
            ∑ I : FormIdx, ∑ k : Fin n, ξC z * (coeffB a.1 I k z * wb I.1 k z) := by
        simp only [rhsC, mul_add, Finset.mul_sum]
      simp_rw [hpt]
      exact (hRHS_int_F.add (integrable_finsetSum _ fun I _ ↦ hRHS_int_c I)).add
        (integrable_finsetSum _ fun I _ ↦ integrable_finsetSum _ fun k _ ↦ hRHS_int_B I k)
    have hRHS_c :
        (4 : ℂ) * (∑ j ∈ Finset.univ \ a.1.1, (-1 : ℂ) ^ #{i ∈ a.1.1 | i < j} *
            ∫ z, wderivC (v (insert j a.1.1)) j z * ξC z ∂μ +
          ∑ k ∈ a.1.1, (-1 : ℂ) ^ #{i ∈ a.1.1 | i < k} *
            ∑ m ∈ Finset.univ \ (a.1.1.erase k), (-1 : ℂ) ^ #{i ∈ a.1.1.erase k | i < m} *
              ∫ z, (dbarC (wderivC (fun t ↦ (φ t : ℂ)) m) k z * u (insert m (a.1.1.erase k)) z +
                wderivC (fun t ↦ (φ t : ℂ)) m z * wb (insert m (a.1.1.erase k)) k z) * ξC z ∂μ) =
          ∫ z, ξC z * rhsC z ∂μ := by
      have hterm1 :
          (4 : ℂ) * ∑ j ∈ Finset.univ \ a.1.1, (-1 : ℂ) ^ #{i ∈ a.1.1 | i < j} *
              ∫ z, wderivC (v (insert j a.1.1)) j z * ξC z ∂μ =
            ∫ z, ξC z * F_C a.1 z ∂μ := by
        have hint_j (j : Fin n) (hj : j ∈ Finset.univ \ a.1.1) :
            Integrable (fun z ↦ (-1 : ℂ) ^ #{i ∈ a.1.1 | i < j} *
              (wderivC (v (insert j a.1.1)) j z * ξC z)) μ := by
          have hI : insert j a.1.1 ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
            Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
              rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
                (Finset.mem_powersetCard.1 a.1.2).2]⟩
          have hw_c : ContinuousOn (wderivC (v (insert j a.1.1)) j) U :=
            continuousOn_wderivC_of_contDiffOn_one hU (hv_c1 _ hI) j
          exact (locallyIntegrableOn_integrable_mul_right
            (hw_c.locallyIntegrableOn hU.measurableSet) hξC_sm.continuous hξC_cpt hξC_sub).const_mul
              _
        simp_rw [← integral_const_mul]
        rw [← integral_finsetSum _ hint_j, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        simp only [F_C, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hterm2 :
          (4 : ℂ) * ∑ k ∈ a.1.1, (-1 : ℂ) ^ #{i ∈ a.1.1 | i < k} *
              ∑ m ∈ Finset.univ \ (a.1.1.erase k), (-1 : ℂ) ^ #{i ∈ a.1.1.erase k | i < m} *
                ∫ z, (dbarC (wderivC (fun t ↦ (φ t : ℂ)) m) k z * u (insert m (a.1.1.erase k)) z +
                  wderivC (fun t ↦ (φ t : ℂ)) m z * wb (insert m (a.1.1.erase k)) k z) * ξC z ∂μ =
            ∫ z, (∑ I : FormIdx, ξC z * (coeffC a.1 I z * u I.1 z) +
              ∑ I : FormIdx, ∑ k : Fin n, ξC z * (coeffB a.1 I k z * wb I.1 k z)) ∂μ := by
        have hI_mem (k : Fin n) (hk : k ∈ a.1.1) (m : Fin n)
            (hm : m ∈ Finset.univ \ (a.1.1.erase k)) :
            insert m (a.1.1.erase k) ∈ powersetCard q (Finset.univ : Finset (Fin n)) :=
          Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
            have hq_pos : 1 ≤ q :=
              (Finset.mem_powersetCard.1 a.1.2).2 ▸ Finset.card_pos.2 ⟨k, hk⟩
            rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hm).2,
              Finset.card_erase_of_mem hk, (Finset.mem_powersetCard.1 a.1.2).2]
            exact Nat.sub_add_cancel hq_pos⟩
        have hint_km (k : Fin n) (hk : k ∈ a.1.1) (m : Fin n)
            (hm : m ∈ Finset.univ \ (a.1.1.erase k)) :
            Integrable (fun z ↦ (-1 : ℂ) ^ #{i ∈ a.1.1.erase k | i < m} *
              ((dbarC (wderivC (fun t ↦ (φ t : ℂ)) m) k z * u (insert m (a.1.1.erase k)) z +
                wderivC (fun t ↦ (φ t : ℂ)) m z * wb (insert m (a.1.1.erase k)) k z) *
                  ξC z)) μ := by
          have hI := hI_mem k hk m hm
          have hc1 : Continuous fun z ↦ dbarC (wderivC (fun t ↦ (φ t : ℂ)) m) k z * ξC z :=
            continuous_mul_of_continuousOn_tsupport_subset hU
              (contDiffOn_dbarC_of_contDiffOn hU
                (contDiffOn_wderivC_of_contDiffOn hU hφC_sm m) k).continuousOn
              hξC_sm.continuous hξC_sub
          have hc2 : Continuous fun z ↦ wderivC (fun t ↦ (φ t : ℂ)) m z * ξC z :=
            continuous_mul_of_continuousOn_tsupport_subset hU
              (contDiffOn_wderivC_of_contDiffOn hU hφC_sm m).continuousOn
              hξC_sm.continuous hξC_sub
          have hi1 := (locallyIntegrableOn_integrable_mul_left (hu_weak.1 _ hI) hc1 hξC_cpt.mul_left
            (tsupport_mul_subset_right.trans hξC_sub))
          have hi2 := (locallyIntegrableOn_integrable_mul_left (hH1 _ hI k).2.1 hc2 hξC_cpt.mul_left
            (tsupport_mul_subset_right.trans hξC_sub))
          exact ((hi1.add hi2).congr (.of_forall fun z ↦ by
            dsimp only [Pi.add_apply]; ring)).const_mul _
        have hpull :
            (4 : ℂ) * ∑ k ∈ a.1.1, (-1 : ℂ) ^ #{i ∈ a.1.1 | i < k} *
                ∑ m ∈ Finset.univ \ (a.1.1.erase k), (-1 : ℂ) ^ #{i ∈ a.1.1.erase k | i < m} *
                  ∫ z, (dbarC (wderivC (fun t ↦ (φ t : ℂ)) m) k z * u (insert m (a.1.1.erase k)) z +
                    wderivC (fun t ↦ (φ t : ℂ)) m z * wb (insert m (a.1.1.erase k)) k z) * ξC z ∂μ =
              ∫ z, (4 : ℂ) * ∑ k ∈ a.1.1, (-1 : ℂ) ^ #{i ∈ a.1.1 | i < k} *
                ∑ m ∈ Finset.univ \ (a.1.1.erase k), (-1 : ℂ) ^ #{i ∈ a.1.1.erase k | i < m} *
                  ((dbarC (wderivC (fun t ↦ (φ t : ℂ)) m) k z * u (insert m (a.1.1.erase k)) z +
                    wderivC (fun t ↦ (φ t : ℂ)) m z * wb (insert m (a.1.1.erase k)) k z) *
                      ξC z) ∂μ := by
          have hk_pull (k : Fin n) (hk : k ∈ a.1.1) :
              (-1 : ℂ) ^ #{i ∈ a.1.1 | i < k} *
                  ∑ m ∈ Finset.univ \ (a.1.1.erase k), (-1 : ℂ) ^ #{i ∈ a.1.1.erase k | i < m} *
                    ∫ z, (dbarC (wderivC (fun t ↦ (φ t : ℂ)) m) k z *
                      u (insert m (a.1.1.erase k)) z +
                      wderivC (fun t ↦ (φ t : ℂ)) m z * wb (insert m (a.1.1.erase k)) k z) *
                        ξC z ∂μ =
                ∫ z, (-1 : ℂ) ^ #{i ∈ a.1.1 | i < k} *
                  ∑ m ∈ Finset.univ \ (a.1.1.erase k), (-1 : ℂ) ^ #{i ∈ a.1.1.erase k | i < m} *
                    ((dbarC (wderivC (fun t ↦ (φ t : ℂ)) m) k z * u (insert m (a.1.1.erase k)) z +
                      wderivC (fun t ↦ (φ t : ℂ)) m z * wb (insert m (a.1.1.erase k)) k z) *
                        ξC z) ∂μ := by
            simp_rw [← integral_const_mul]
            rw [← integral_finsetSum _ (hint_km k hk), ← integral_const_mul]
          rw [Finset.sum_congr rfl hk_pull,
            ← integral_finsetSum a.1.1 fun k hk ↦
              (integrable_finsetSum _ (hint_km k hk)).const_mul _,
            ← integral_const_mul]
        rw [hpull]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only
        -- Group by `I = insert m (a.1.1.erase k) : FormIdx` pointwise!
        have hgroup_u :
            ∑ I : FormIdx, ξC z * (coeffC a.1 I z * u I.1 z) =
              (4 : ℂ) * ∑ k ∈ a.1.1, (-1 : ℂ) ^ #{i ∈ a.1.1 | i < k} *
                ∑ m ∈ Finset.univ \ (a.1.1.erase k), (-1 : ℂ) ^ #{i ∈ a.1.1.erase k | i < m} *
                  (dbarC (wderivC (fun t ↦ (φ t : ℂ)) m) k z * u (insert m (a.1.1.erase k)) z *
                    ξC z) := by
          simp only [coeffC, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          let I₀ : FormIdx := ⟨insert m (a.1.1.erase k), hI_mem k hk m hm⟩
          rw [Finset.sum_eq_single I₀]
          · simp only [I₀, ↓reduceIte]; ring
          · intro I _ hne
            have hne' : insert m (a.1.1.erase k) ≠ I.1 := fun h ↦ hne (Subtype.ext h.symm)
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ I₀) h
        have hgroup_wb :
            ∑ I : FormIdx, ∑ k : Fin n, ξC z * (coeffB a.1 I k z * wb I.1 k z) =
              (4 : ℂ) * ∑ k ∈ a.1.1, (-1 : ℂ) ^ #{i ∈ a.1.1 | i < k} *
                ∑ m ∈ Finset.univ \ (a.1.1.erase k), (-1 : ℂ) ^ #{i ∈ a.1.1.erase k | i < m} *
                  (wderivC (fun t ↦ (φ t : ℂ)) m z * wb (insert m (a.1.1.erase k)) k z *
                    ξC z) := by
          rw [Finset.sum_comm]
          calc ∑ k : Fin n, ∑ I : FormIdx, ξC z * (coeffB a.1 I k z * wb I.1 k z)
              = ∑ k ∈ a.1.1, ∑ I : FormIdx, ξC z * (coeffB a.1 I k z * wb I.1 k z) := by
                symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
                exact Finset.sum_eq_zero fun I _ ↦ by simp [coeffB, hk]
            _ = (4 : ℂ) * ∑ k ∈ a.1.1, (-1 : ℂ) ^ #{i ∈ a.1.1 | i < k} *
                  ∑ m ∈ Finset.univ \ (a.1.1.erase k), (-1 : ℂ) ^ #{i ∈ a.1.1.erase k | i < m} *
                    (wderivC (fun t ↦ (φ t : ℂ)) m z * wb (insert m (a.1.1.erase k)) k z *
                      ξC z) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k hk ↦ ?_
                simp only [coeffB, hk, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun m hm ↦ ?_
                let I₀ : FormIdx := ⟨insert m (a.1.1.erase k), hI_mem k hk m hm⟩
                rw [Finset.sum_eq_single I₀]
                · simp only [I₀, ↓reduceIte]; ring
                · intro I _ hne
                  have hne' : insert m (a.1.1.erase k) ≠ I.1 := fun h ↦ hne (Subtype.ext h.symm)
                  simp [hne']
                · intro h; exact absurd (Finset.mem_univ I₀) h
        rw [hgroup_u, hgroup_wb, ← mul_add, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun m _ ↦ by ring
      have hterm2_int : Integrable (fun z ↦
          ∑ I : FormIdx, ξC z * (coeffC a.1 I z * u I.1 z) +
            ∑ I : FormIdx, ∑ k : Fin n, ξC z * (coeffB a.1 I k z * wb I.1 k z)) μ :=
        (integrable_finsetSum _ fun I _ ↦ hRHS_int_c I).add
          (integrable_finsetSum _ fun I _ ↦ integrable_finsetSum _ fun k _ ↦ hRHS_int_B I k)
      rw [mul_add, hterm1, hterm2, ← integral_add hRHS_int_F hterm2_int]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      simp only [rhsC, mul_add, Finset.mul_sum, add_assoc]
    rw [hLHS_c, hRHS_c] at hid
    -- Apply `L` (`Re` or `Im`) to `hid` and check pointwise matching with `(F_E, cE, BE)`.
    obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℝ, ∀ z, L z = part a.2 z := by
      cases a.2
      · exact ⟨Complex.reCLM, fun _ ↦ rfl⟩
      · exact ⟨Complex.imCLM, fun _ ↦ rfl⟩
    have hLHS_int : Integrable (fun z ↦ (Δ (ψ : E → ℝ) (e z) : ℂ) * u a.1.1 z) μ := by
      have heq : (fun z ↦ (Δ (ψ : E → ℝ) (e z) : ℂ) * u a.1.1 z) =
          fun z ↦ (4 : ℂ) * ∑ j : Fin n, u a.1.1 z * dbarC (wderivC ξC j) j z := by
        ext z
        have hlap := laplacian_comp_complexToRealEuclidean hψ_c2 (e z)
        rw [show (TauCeti.complexToRealEuclidean (Fin n)).symm (e z) = z from e.symm_apply_apply z]
          at hlap
        rw [hlap, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [ξC, ξ, Function.comp_apply, e]
        ring
      rw [heq]
      exact (integrable_finsetSum Finset.univ fun j _ ↦ hi_lap_j j).const_mul (4 : ℂ)
    have hL_id := congrArg L hid
    rw [← L.integral_comp_comm hLHS_int, ← L.integral_comp_comm hRHS_int] at hL_id
    have hL_real (r : ℝ) (z : ℂ) : L ((r : ℂ) * z) = r * L z := by
      rw [← Complex.real_smul, map_smul, smul_eq_mul]
    -- Pointwise real/imaginary decomposition of `rhsC z`!
    have hpt_rhs (z : Fin n → ℂ) :
        part a.2 (rhsC z) =
          F_E a (e z) + ∑ b0 : Idx, cE a b0 (e z) * uE b0 (e z) +
            ∑ b0 : Idx, ⟪BE a b0 (e z), gE b0 (e z)⟫_ℝ := by
      have hc_sum :
          part a.2 (∑ I : FormIdx, coeffC a.1 I z * u I.1 z) =
            ∑ b0 : Idx, cE a b0 (e z) * uE b0 (e z) := by
        rw [show ∑ b0 : Idx, cE a b0 (e z) * uE b0 (e z) =
            ∑ I : FormIdx, (cE a (I, false) (e z) * uE (I, false) (e z) +
              cE a (I, true) (e z) * uE (I, true) (e z)) by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun I _ ↦ by rw [Fintype.sum_bool, add_comm]]
        rw [← hL, map_sum]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [hL]
        cases ha : a.2
        · simpa only [part, cE, uE, ha, e.symm_apply_apply, Bool.false_eq_true, ↓reduceIte]
            using part_mul_split false (coeffC a.1 I z) (u I.1 z)
        · simpa only [part, cE, uE, ha, e.symm_apply_apply, Bool.false_eq_true, ↓reduceIte]
            using part_mul_split true (coeffC a.1 I z) (u I.1 z)
      have hB_sum :
          part a.2 (∑ I : FormIdx, ∑ k : Fin n, coeffB a.1 I k z * wb I.1 k z) =
            ∑ b0 : Idx, ⟪BE a b0 (e z), gE b0 (e z)⟫_ℝ := by
        rw [show ∑ b0 : Idx, ⟪BE a b0 (e z), gE b0 (e z)⟫_ℝ =
            ∑ I : FormIdx, (⟪BE a (I, false) (e z), gE (I, false) (e z)⟫_ℝ +
              ⟪BE a (I, true) (e z), gE (I, true) (e z)⟫_ℝ) by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun I _ ↦ by rw [Fintype.sum_bool, add_comm]]
        rw [← hL, map_sum]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [map_sum, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sum_type,
          Fintype.sum_sum_type]
        have hpair :
            (∑ k : Fin n, (gE (I, false) (e z) (Sum.inl k) * BE a (I, false) (e z) (Sum.inl k) +
                gE (I, true) (e z) (Sum.inl k) * BE a (I, true) (e z) (Sum.inl k))) +
              (∑ k : Fin n, (gE (I, false) (e z) (Sum.inr k) * BE a (I, false) (e z) (Sum.inr k) +
                gE (I, true) (e z) (Sum.inr k) * BE a (I, true) (e z) (Sum.inr k))) =
              ∑ k : Fin n,
                (gE (I, false) (e z) (Sum.inl k) * BE a (I, false) (e z) (Sum.inl k) +
                  gE (I, true) (e z) (Sum.inl k) * BE a (I, true) (e z) (Sum.inl k) +
                  gE (I, false) (e z) (Sum.inr k) * BE a (I, false) (e z) (Sum.inr k) +
                  gE (I, true) (e z) (Sum.inr k) * BE a (I, true) (e z) (Sum.inr k)) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        have hinner_split :
            (∑ k : Fin n, gE (I, false) (e z) (Sum.inl k) * BE a (I, false) (e z) (Sum.inl k) +
              ∑ k : Fin n, gE (I, false) (e z) (Sum.inr k) * BE a (I, false) (e z) (Sum.inr k)) +
            (∑ k : Fin n, gE (I, true) (e z) (Sum.inl k) * BE a (I, true) (e z) (Sum.inl k) +
              ∑ k : Fin n, gE (I, true) (e z) (Sum.inr k) * BE a (I, true) (e z) (Sum.inr k)) =
              ∑ k : Fin n,
                (gE (I, false) (e z) (Sum.inl k) * BE a (I, false) (e z) (Sum.inl k) +
                  gE (I, true) (e z) (Sum.inl k) * BE a (I, true) (e z) (Sum.inl k) +
                  gE (I, false) (e z) (Sum.inr k) * BE a (I, false) (e z) (Sum.inr k) +
                  gE (I, true) (e z) (Sum.inr k) * BE a (I, true) (e z) (Sum.inr k)) := by
          rw [← hpair, Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
        simp only [RCLike.inner_apply, conj_trivial]
        rw [hinner_split]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hL]
        cases ha : a.2
        · simpa only [part, BE, gE, ha, e.symm_apply_apply, WithLp.ofLp_toLp, Bool.false_eq_true,
              ↓reduceIte]
            using part_mul_wb_split false (coeffB a.1 I k z) (w I.1 k z) (wb I.1 k z)
        · simpa only [part, BE, gE, ha, e.symm_apply_apply, WithLp.ofLp_toLp, Bool.false_eq_true,
              ↓reduceIte]
            using part_mul_wb_split true (coeffB a.1 I k z) (w I.1 k z) (wb I.1 k z)
      rw [← hL, show rhsC z = F_C a.1 z + (∑ I : FormIdx, coeffC a.1 I z * u I.1 z) +
        (∑ I : FormIdx, ∑ k : Fin n, coeffB a.1 I k z * wb I.1 k z) from rfl,
        map_add, map_add, hL, hL, hL, hc_sum, hB_sum]
      simp [F_E]
    rw [hν_eq, integral_map_equiv hme (μ := μ), integral_map_equiv hme (μ := μ)]
    simp_rw [hcoe]
    have hL_eq : (fun z ↦ Δ (ψ : E → ℝ) (e z) • uE a (e z)) =
        fun z ↦ L ((Δ (ψ : E → ℝ) (e z) : ℂ) * u a.1.1 z) := by
      ext z; rw [hL_real, hL]; simp [uE, smul_eq_mul]
    have hR_eq : (fun z ↦ (ψ : E → ℝ) (e z) •
        (F_E a (e z) + ∑ b0 : Idx, cE a b0 (e z) * uE b0 (e z) +
          ∑ b0 : Idx, ⟪BE a b0 (e z), gE b0 (e z)⟫_ℝ)) =
        fun z ↦ L (ξC z * rhsC z) := by
      ext z; rw [hL_real, hL, hpt_rhs z]; simp [ξ, smul_eq_mul]
    rw [hL_eq, hR_eq]
    exact hL_id
  -- Apply the Calderón–Zygmund / Sobolev–Morrey elliptic `C¹` regularity bootstrap!
  obtain ⟨uE_c1, huE_c1⟩ := exists_contDiffOn_one_ae_eq_of_weak_laplacian_system
    hF_cont hc_cont hB_cont hH1_loc hu_weak_grad hu_lap
  -- Pull back `uE_c1` to a complex `C¹` form `u_c1` on `U`.
  let u_c1 : Finset (Fin n) → (Fin n → ℂ) → ℂ := fun K z ↦
    if hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n)) then
      (uE_c1 (⟨K, hK⟩, false) (e z) : ℂ) + (uE_c1 (⟨K, hK⟩, true) (e z) : ℂ) * Complex.I
    else 0
  refine ⟨u_c1, fun K hK ↦ ?_⟩
  have hmap_e : MapsTo e U (ΩE : Set E) := fun z hz ↦ by simpa [ΩE] using hz
  have hc1_re : ContDiffOn ℝ 1 (fun z ↦ uE_c1 (⟨K, hK⟩, false) (e z)) U :=
    (huE_c1 (⟨K, hK⟩, false)).1.comp e.contDiff.contDiffOn hmap_e
  have hc1_im : ContDiffOn ℝ 1 (fun z ↦ uE_c1 (⟨K, hK⟩, true) (e z)) U :=
    (huE_c1 (⟨K, hK⟩, true)).1.comp e.contDiff.contDiffOn hmap_e
  have hc1_K : ContDiffOn ℝ 1 (u_c1 K) U := by
    have heq : u_c1 K = fun z ↦
        (uE_c1 (⟨K, hK⟩, false) (e z) : ℂ) + (uE_c1 (⟨K, hK⟩, true) (e z) : ℂ) * Complex.I := by
      ext z; simp only [u_c1, hK, ↓reduceDIte]
    rw [heq]
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hc1_re).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn hc1_im).mul contDiffOn_const)
  have hae_part (tag : Bool) :
      (fun z ↦ part tag (u K z)) =ᵐ[μ.restrict U] fun z ↦ uE_c1 (⟨K, hK⟩, tag) (e z) := by
    have h0 : volume.restrict (ΩE : Set E)
        {x | ¬ uE (⟨K, hK⟩, tag) x = uE_c1 (⟨K, hK⟩, tag) x} = 0 :=
      ae_iff.1 (huE_c1 (⟨K, hK⟩, tag)).2
    have h1 : uE (⟨K, hK⟩, tag) =ᵐ[ν.restrict (ΩE : Set E)] uE_c1 (⟨K, hK⟩, tag) := by
      rw [EventuallyEq, ae_iff, hν_vol, Measure.restrict_smul]
      simp [h0]
    have hae := ae_imp_of_ae_restrict h1
    rw [ae_iff, hν_eq, hme.measurableEmbedding.map_apply μ _] at hae
    rw [EventuallyEq, ae_restrict_iff' hU.measurableSet, ae_iff]
    refine measure_mono_null ?_ hae
    intro z hz h_imp
    exact hz fun hzU ↦ by
      have := h_imp (by simpa [ΩE, hcoe] using hzU)
      simpa [uE, hcoe] using this
  refine ⟨hc1_K, ?_⟩
  filter_upwards [hae_part false, hae_part true] with z hre him
  simp only [part, Bool.false_eq_true, ↓reduceIte] at hre him
  simp only [u_c1, hK, ↓reduceDIte]
  rw [← hre, ← him, Complex.re_add_im]

end EuclideanTransport

/-! ### Classical `C¹` `∂̄`-Solution Upgrade with Weighted `L²` Bound -/

section ClassicalSolutionUpgrade

/-- **Classical `C¹` upgrade for weighted `L²` weak `∂̄`-solutions**: given `1 ≤ n`, an open set
`D ⊆ EuclideanSpace ℂ (Fin n)`, a continuous real weight `ρ` on `D`, a `C¹` `∂̄`-closed
`(0, q + 1)`-form `v`, and any distributional solution `u₀` of `∂̄ u₀ = liftDolbeaultForm v` on
`U = piEquiv n '' D` with weighted `L²(ρ)` energy at most `M`, there exists a classical `C¹`
solution `u : DolbeaultForm n q` (`IsDbarSolutionOn D v u`) with weighted `L²(ρ)` energy at most
`2 * M`. -/
theorem exists_c1_dbar_solution_of_weak_l2 {n q : ℕ} (hn : 1 ≤ n)
    {D : Set (EuclideanSpace ℂ (Fin n))} (hD : IsOpen D)
    {ρ : EuclideanSpace ℂ (Fin n) → ℝ} (hρ : ContinuousOn ρ D)
    {v : DolbeaultForm n (q + 1)} (hv : IsClosedDolbeaultFormOn D v)
    {u₀ : Finset (Fin n) → (Fin n → ℂ) → ℂ} {M : ℝ}
    (hu₀_weak : HasWeakDelBarFormOn (piMeasure n) (piEquiv n '' D) q u₀ (liftDolbeaultForm v))
    (hu₀_int : IntegrableOn (fun w ↦
        (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u₀ K w‖ ^ 2) *
          Real.exp (-ρ ((piEquiv n).symm w))) (piEquiv n '' D) (piMeasure n))
    (hu₀_le : ∫ w in piEquiv n '' D,
        (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u₀ K w‖ ^ 2) *
          Real.exp (-ρ ((piEquiv n).symm w)) ∂(piMeasure n) ≤ M) :
    ∃ u : DolbeaultForm n q,
      IsDbarSolutionOn D v u ∧
      IntegrableOn (weightedL2Density ρ u) D volume ∧
      ∫ z in D, weightedL2Density ρ u z ≤ 2 * M := by
  classical
  let μ := piMeasure n
  let U : Set (Fin n → ℂ) := piEquiv n '' D
  let ρt : (Fin n → ℂ) → ℝ := ρ ∘ (piEquiv n).symm
  have hU : IsOpen U := (piEquiv n).toHomeomorph.isOpenMap D hD
  have hmap_symm : MapsTo (piEquiv n).symm U D := by rintro z ⟨w, hw, rfl⟩; simpa using hw
  have hmap_fwd : MapsTo (piEquiv n) D U := fun z hz ↦ ⟨z, hz, rfl⟩
  -- Step 1: Smooth weight `φ ∈ C^∞(D)` with `ρ ≤ φ ≤ ρ + log 2` on `D`.
  obtain ⟨φ, hφ_sm, hφ_sand⟩ := exists_smooth_weight_between hD hρ
  let φt : (Fin n → ℂ) → ℝ := φ ∘ (piEquiv n).symm
  have hφt_sm : ContDiffOn ℝ ∞ φt U :=
    hφ_sm.comp ((piEquiv n).symm.contDiff.restrict_scalars ℝ).contDiffOn hmap_symm
  have hφt_c2 : ContDiffOn ℝ 2 φt U := hφt_sm.of_le (by simp)
  have hφt_meas : Measurable (U.indicator φt) :=
    measurable_indicator_of_continuousOn_open hU hφt_sm.continuousOn
  have hexp_le_ρ (w : Fin n → ℂ) (hw : w ∈ U) : Real.exp (-φt w) ≤ Real.exp (-ρt w) :=
    Real.exp_le_exp.2 (neg_le_neg (hφ_sand _ (hmap_symm hw)).1)
  have hexp_le_2φ (w : Fin n → ℂ) (hw : w ∈ U) : Real.exp (-ρt w) ≤ 2 * Real.exp (-φt w) := by
    have h1 := (hφ_sand _ (hmap_symm hw)).2
    have h2 : Real.exp (-ρt w) ≤ Real.exp (Real.log 2 + -φt w) :=
      Real.exp_le_exp.2 (by dsimp only [ρt, φt, Function.comp_apply]; linarith)
    rw [Real.exp_add, Real.exp_log (by norm_num)] at h2
    exact h2
  -- Step 2: `u₀` lies in `L²(U, φt)`.
  have hu₀_mem (K : Finset (Fin n)) (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
      MemLp (u₀ K) 2 (expWeightMeasure (μ.restrict U) (U.indicator φt)) := by
    rw [memLp_two_expWeightMeasure_iff hφt_meas]
    have hmeas : AEStronglyMeasurable (u₀ K) (μ.restrict U) :=
      (hu₀_weak.1 K hK).aestronglyMeasurable
    refine ⟨hmeas, (integrableOn_exp_neg_iff_indicator_open hU).1 ?_⟩
    refine hu₀_int.mono' ((hmeas.norm.pow 2).mul
        ((Real.continuous_exp.comp_continuousOn hφt_sm.continuousOn.neg).aestronglyMeasurable
          hU.measurableSet)) ?_
    refine (ae_restrict_iff' hU.measurableSet).2 (.of_forall fun w hw ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
    have hterm : ‖u₀ K w‖ ^ 2 ≤
        ∑ J ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u₀ J w‖ ^ 2 :=
      Finset.single_le_sum (f := fun J ↦ ‖u₀ J w‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hK
    exact mul_le_mul hterm (hexp_le_ρ w hw) (Real.exp_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  -- Step 3: Kohn minimal-norm projection in `L²(U, φt)` gives `u` with `∂̄ u = v`, `ϑ_{φt} u = 0`.
  obtain ⟨u, hu_mem, hu_weak, hu_energy, hu_adj⟩ :=
    exists_minimal_norm_dbar_solution hU hφt_c2 hu₀_mem hu₀_weak
  -- Step 4: Elliptic `C¹` interior regularity on `U`.
  have hv_c1 : ∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
      ContDiffOn ℝ 1 (liftDolbeaultForm v I) U := fun I hI ↦ by
    have hcard : I.card = q + 1 := (Finset.mem_powersetCard.1 hI).2
    have heq : liftDolbeaultForm v I = fun w ↦ v (I.orderEmbOfFin hcard) ((piEquiv n).symm w) :=
      funext fun w ↦ liftDolbeaultForm_apply_of_card v hcard w
    rw [heq]
    exact (hv.1 (I.orderEmbOfFin hcard)).comp
      ((piEquiv n).symm.contDiff.restrict_scalars ℝ).contDiffOn hmap_symm
  obtain ⟨u_c1, hu_c1⟩ :=
    exists_contDiffOn_one_ae_eq_of_hodge_system hn hU hφt_sm hu_mem hv_c1 hu_weak hu_adj
  -- Step 5: Unlift `u_c1` to `DolbeaultForm n q` and verify `IsDbarSolutionOn D v u_form`.
  let u_form : DolbeaultForm n q := unliftDolbeaultForm u_c1
  have hu_form_diff (I : Fin q ↪o Fin n) : DifferentiableOn ℝ (u_form I) D := by
    have hc1 : ContDiffOn ℝ 1 (u_form I) D :=
      (hu_c1 (orderEmbToFinset I) (orderEmbToFinset_mem_powersetCard I)).1.comp
        ((piEquiv n).contDiff.restrict_scalars ℝ).contDiffOn hmap_fwd
    exact hc1.differentiableOn one_ne_zero
  have hlift_unlift (K : Finset (Fin n)) (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
      liftDolbeaultForm u_form K = u_c1 K := by
    ext w
    have hcard : K.card = q := (Finset.mem_powersetCard.1 hK).2
    rw [liftDolbeaultForm_apply_of_card u_form hcard w]
    simp only [u_form, unliftDolbeaultForm_apply, (piEquiv n).apply_symm_apply]
    congr 1
    exact (orderEmbEquivPowersetCard n q).right_inv ⟨K, hK⟩ |> congrArg Subtype.val
  have hdelBar_eq (J : Finset (Fin n))
      (hJ : J ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n))) :
      ∀ w ∈ U, delBarCoeff u_c1 J w = liftDolbeaultForm v J w := by
    have hw_c1 : HasWeakDelBarFormOn μ U q u_c1 (delBarCoeff u_c1) :=
      HasWeakDelBarFormOn.of_contDiffOn hU fun K hK ↦ (hu_c1 K hK).1
    have hw_v : HasWeakDelBarFormOn μ U q u_c1 (liftDolbeaultForm v) :=
      hu_weak.congr_ae hU (fun K hK ↦ (hu_c1 K hK).2) fun _ _ ↦ EventuallyEq.rfl
    have hdiff_ae : delBarCoeff u_c1 J =ᵐ[μ.restrict U] liftDolbeaultForm v J := by
      have hz := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        ((hw_c1.2.1 J hJ).sub (hw_v.2.1 J hJ)) fun g hg hgc hgs ↦ by
          let η : (Fin n → ℂ) → ℂ := fun w ↦ (g w : ℂ)
          have hη_sm : ContDiff ℝ ∞ η := Complex.ofRealCLM.contDiff.comp hg
          have hη_cpt : HasCompactSupport η := hgc.comp_left Complex.ofReal_zero
          have hη_sub : tsupport η ⊆ U := (tsupport_comp_subset Complex.ofReal_zero g).trans hgs
          have h1 := locallyIntegrableOn_integrable_mul_right (hw_c1.2.1 J hJ) hη_sm.continuous
            hη_cpt hη_sub
          have h2 := locallyIntegrableOn_integrable_mul_right (hw_v.2.1 J hJ) hη_sm.continuous
            hη_cpt hη_sub
          have hsmul (w : Fin n → ℂ) :
              g w • (delBarCoeff u_c1 J w - liftDolbeaultForm v J w) =
                delBarCoeff u_c1 J w * η w - liftDolbeaultForm v J w * η w := by
            simp only [η, Complex.real_smul]; ring
          simp_rw [Pi.sub_apply, hsmul]
          rw [integral_sub h1 h2, hw_c1.2.2 η hη_sm hη_cpt hη_sub J hJ,
            hw_v.2.2 η hη_sm hη_cpt hη_sub J hJ, sub_self]
      rw [EventuallyEq, ae_restrict_iff' hU.measurableSet]
      filter_upwards [hz] with w hw hwU
      simpa only [Pi.sub_apply, sub_eq_zero] using hw hwU
    have hcont_l : ContinuousOn (delBarCoeff u_c1 J) U := by
      rw [funext (delBarCoeff_def u_c1 J)]
      refine continuousOn_finsetSum J fun j hj ↦ ?_
      have hKm : J.erase j ∈ powersetCard q (Finset.univ : Finset (Fin n)) :=
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
          rw [Finset.card_erase_of_mem hj, (Finset.mem_powersetCard.1 hJ).2]; rfl⟩
      have hdf := (hu_c1 _ hKm).1.fderiv_of_isOpen hU (m := 0) (by norm_num)
      have hc : ContinuousOn
          (fun w ↦ conjWirtingerDeriv (u_c1 (J.erase j)) w (Pi.single j 1)) U := by
        simp only [conjWirtingerDeriv_apply]
        exact (((hdf.continuousOn.clm_apply continuousOn_const).add
          ((hdf.continuousOn.clm_apply continuousOn_const).const_smul Complex.I)).const_smul
            (2 : ℂ)⁻¹)
      exact hc.const_smul ((-1 : ℂ) ^ #{i ∈ J | i < j})
    exact Measure.eqOn_open_of_ae_eq hdiff_ae hU hcont_l (hv_c1 J hJ).continuousOn
  have hu_sol : IsDbarSolutionOn D v u_form := by
    refine ⟨hu_form_diff, fun I z hz ↦ ?_⟩
    have hdel_eq : delBarCoeff (liftDolbeaultForm u_form) (orderEmbToFinset I) (piEquiv n z) =
        delBarCoeff u_c1 (orderEmbToFinset I) (piEquiv n z) := by
      rw [delBarCoeff_def, delBarCoeff_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hKm : (orderEmbToFinset I).erase j ∈ powersetCard q (Finset.univ : Finset (Fin n)) :=
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
          rw [Finset.card_erase_of_mem hj, card_orderEmbToFinset I]; rfl⟩
      rw [hlift_unlift _ hKm]
    rw [← delBarCoeff_liftDolbeaultForm u_form I z, hdel_eq,
      hdelBar_eq (orderEmbToFinset I) (orderEmbToFinset_mem_powersetCard I) (piEquiv n z)
        (hmap_fwd hz),
      liftDolbeaultForm_orderEmbToFinset v I (piEquiv n z), (piEquiv n).symm_apply_apply]
  -- Step 6: Transfer weighted `L²(ρ)` integrability and energy bound `≤ 2 * M`.
  have hu_int_φ (K : Finset (Fin n)) (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
      IntegrableOn (fun w ↦ ‖u K w‖ ^ 2 * Real.exp (-φt w)) U μ :=
    (integrableOn_exp_neg_iff_indicator_open hU).2
      ((memLp_two_expWeightMeasure_iff hφt_meas).1 (hu_mem K hK)).2
  have hu₀_int_φ (K : Finset (Fin n)) (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
      IntegrableOn (fun w ↦ ‖u₀ K w‖ ^ 2 * Real.exp (-φt w)) U μ :=
    (integrableOn_exp_neg_iff_indicator_open hU).2
      ((memLp_two_expWeightMeasure_iff hφt_meas).1 (hu₀_mem K hK)).2
  have hsum_u_φ_int : IntegrableOn (fun w ↦
      (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K w‖ ^ 2) *
        Real.exp (-φt w)) U μ := by
    have h1 := integrable_finsetSum (powersetCard q (Finset.univ : Finset (Fin n))) hu_int_φ
    exact h1.congr (.of_forall fun w ↦ by dsimp only; exact (Finset.sum_mul _ _ _).symm)
  have hsum_u_ρ_int : IntegrableOn (fun w ↦
      (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K w‖ ^ 2) *
        Real.exp (-ρt w)) U μ := by
    have hρt_cont : ContinuousOn ρt U :=
      hρ.comp (piEquiv n).symm.continuous.continuousOn hmap_symm
    have hmeas_sum : AEStronglyMeasurable
        (fun w ↦ ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K w‖ ^ 2)
        (μ.restrict U) :=
      Finset.aestronglyMeasurable_fun_sum _ fun K hK ↦
        (hu_weak.1 K hK).aestronglyMeasurable.norm.pow 2
    have hmeas_exp : AEStronglyMeasurable (fun w ↦ Real.exp (-ρt w)) (μ.restrict U) :=
      (show ContinuousOn (fun w ↦ Real.exp (-ρt w)) U from
        Real.continuous_exp.comp_continuousOn hρt_cont.neg).aestronglyMeasurable hU.measurableSet
    refine (hsum_u_φ_int.const_mul 2).mono' (hmeas_sum.mul hmeas_exp) ?_
    refine (ae_restrict_iff' hU.measurableSet).2 (.of_forall fun w hw ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Real.exp_nonneg _))]
    exact (mul_le_mul_of_nonneg_left (hexp_le_2φ w hw)
      (Finset.sum_nonneg (s := powersetCard q (Finset.univ : Finset (Fin n)))
        fun _ _ ↦ sq_nonneg _)).trans_eq (by ring)
  have hsum_ae :
      (fun w ↦ (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K w‖ ^ 2) *
          Real.exp (-ρt w)) =ᵐ[μ.restrict U]
        fun w ↦ (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u_c1 K w‖ ^ 2) *
          Real.exp (-ρt w) := by
    have hall : ∀ᵐ w ∂μ.restrict U,
        ∀ K : {S : Finset (Fin n) // S ∈ powersetCard q (Finset.univ : Finset (Fin n))},
          u K.1 w = u_c1 K.1 w :=
      ae_all_iff.2 fun K ↦ (hu_c1 K.1 K.2).2
    filter_upwards [hall] with w hw
    congr 1
    rw [← Finset.sum_attach (powersetCard q (Finset.univ : Finset (Fin n))),
      ← Finset.sum_attach (powersetCard q (Finset.univ : Finset (Fin n)))]
    exact Finset.sum_congr rfl fun K _ ↦ by rw [hw K]
  have hsum_uc1_ρ_int : IntegrableOn (fun w ↦
      (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u_c1 K w‖ ^ 2) *
        Real.exp (-ρt w)) U μ := hsum_u_ρ_int.congr hsum_ae
  have hdens_eq (z : EuclideanSpace ℂ (Fin n)) :
      weightedL2Density ρ u_form z =
        (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u_c1 K (piEquiv n z)‖ ^ 2) *
          Real.exp (-ρt (piEquiv n z)) := by
    rw [weightedL2Density_apply]
    have hsum : ∑ I : Fin q ↪o Fin n, ‖u_form I z‖ ^ 2 =
        ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u_c1 K (piEquiv n z)‖ ^ 2 := by
      rw [← sum_norm_sq_liftDolbeaultForm u_form z]
      exact Finset.sum_congr rfl fun K hK ↦ by rw [hlift_unlift K hK]
    rw [hsum]; simp [ρt]
  have hpre : piMeasEquiv n ⁻¹' U = D := by
    ext z
    change piEquiv n z ∈ piEquiv n '' D ↔ z ∈ D
    exact (piEquiv n).injective.mem_set_image
  have hu_form_int : IntegrableOn (weightedL2Density ρ u_form) D volume := by
    have h1 := ((measurePreserving_piMeasEquiv n).integrableOn_comp_preimage
      (piMeasEquiv n).measurableEmbedding (s := U)).2 hsum_uc1_ρ_int
    rw [hpre] at h1
    exact h1.congr (.of_forall fun z ↦ (hdens_eq z).symm)
  have hu_form_eq_int :
      ∫ z in D, weightedL2Density ρ u_form z =
        ∫ w in U, (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u_c1 K w‖ ^ 2) *
          Real.exp (-ρt w) ∂μ := by
    have h1 := (measurePreserving_piMeasEquiv n).setIntegral_preimage_emb
      (piMeasEquiv n).measurableEmbedding
      (fun w ↦ (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u_c1 K w‖ ^ 2) *
        Real.exp (-ρt w)) U
    rw [hpre] at h1
    rw [← h1]
    exact setIntegral_congr_fun hD.measurableSet fun z _ ↦ hdens_eq z
  refine ⟨u_form, hu_sol, hu_form_int, ?_⟩
  calc ∫ z in D, weightedL2Density ρ u_form z
      = ∫ w in U, (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u_c1 K w‖ ^ 2) *
          Real.exp (-ρt w) ∂μ := hu_form_eq_int
    _ = ∫ w in U, (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K w‖ ^ 2) *
          Real.exp (-ρt w) ∂μ := integral_congr_ae hsum_ae.symm
    _ ≤ ∫ w in U, 2 * ((∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K w‖ ^ 2) *
          Real.exp (-φt w)) ∂μ := by
        exact setIntegral_mono_on hsum_u_ρ_int (hsum_u_φ_int.const_mul 2) hU.measurableSet
          fun w hw ↦ (mul_le_mul_of_nonneg_left (hexp_le_2φ w hw)
            (Finset.sum_nonneg (s := powersetCard q (Finset.univ : Finset (Fin n)))
              fun _ _ ↦ sq_nonneg _)).trans_eq (by ring)
    _ = 2 * ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ w in U, ‖u K w‖ ^ 2 * Real.exp (-φt w) ∂μ := by
        rw [integral_const_mul, ← integral_finsetSum _ hu_int_φ]
        congr 1; exact setIntegral_congr_fun hU.measurableSet fun w _ ↦ Finset.sum_mul _ _ _
    _ ≤ 2 * ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ w in U, ‖u₀ K w‖ ^ 2 * Real.exp (-φt w) ∂μ :=
        mul_le_mul_of_nonneg_left hu_energy (by norm_num)
    _ = 2 * ∫ w in U, (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u₀ K w‖ ^ 2) *
          Real.exp (-φt w) ∂μ := by
        congr 1; rw [← integral_finsetSum _ hu₀_int_φ]
        exact setIntegral_congr_fun hU.measurableSet fun w _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ 2 * ∫ w in U, (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u₀ K w‖ ^ 2) *
          Real.exp (-ρt w) ∂μ := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine setIntegral_mono_on
          ((integrable_finsetSum _ hu₀_int_φ).congr (.of_forall fun w ↦ by
            dsimp only; exact (Finset.sum_mul _ _ _).symm))
          hu₀_int hU.measurableSet fun w hw ↦
            mul_le_mul_of_nonneg_left (hexp_le_ρ w hw) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ ≤ 2 * M := mul_le_mul_of_nonneg_left hu₀_le (by norm_num)

end ClassicalSolutionUpgrade

end Complex
