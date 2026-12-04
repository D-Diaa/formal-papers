/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.SubRiemannian.ACHorizontalCurve
public import TauCeti.Geometry.Manifold.Distribution.VectorBundle

import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Speed Integrability, Reparametrization, and Sub-Riemannian Length Minimizers

Interval integrability of `PaperLib.Manifold.subRiemannianSpeed` for continuous subbundle
metrics, interval additivity of `PaperLib.Manifold.subRiemannianLength`, invariance under
orientation-preserving affine reparametrizations, subinterval minimality of sub-Riemannian
length minimizers, and the shorter subinterval competitor obstruction (`namespace Manifold`). All
results are proved under standard Lean axioms.

## Main results

- `Manifold.intervalIntegrable_subRiemannianSpeed`: interval integrability of
  `PaperLib.Manifold.subRiemannianSpeed` for an a.e. horizontal curve on a finite-dimensional
  `C¹` manifold with a continuous Riemannian subbundle metric.
- `Manifold.subRiemannianLength_add`: interval additivity of
  `PaperLib.Manifold.subRiemannianLength`.
- `Manifold.IsAbsContCurveOn.comp_affine`, `Manifold.IsAEHorizontalCurveOn.comp_affine`,
  `Manifold.subRiemannianSpeed_comp_mul_add`, `Manifold.subRiemannianLength_comp_mul_add`,
  `Manifold.IsAEHorizontalCurveOn.comp_affineInterval`, `Manifold.subRiemannianLength_comp_affine`:
  preservation of absolute continuity and a.e. horizontality, speed scaling, and length
  invariance under orientation-preserving affine reparametrizations.
- `Manifold.IsSubRiemannianMinimizerOn.mono`,
  `Manifold.not_isSubRiemannianMinimizerOn_of_exists_shorter_subinterval`: subinterval minimality
  of sub-Riemannian length minimizers and the shorter subinterval competitor obstruction.

## References

* R. Montgomery, *A Tour of Subriemannian Geometries, Their Geodesics and Applications*,
  Mathematical Surveys and Monographs, Vol. 91, Amer. Math. Soc., Providence, RI, 2002.
* A. Agrachev, D. Barilari, and U. Boscain, *A Comprehensive Introduction to Sub-Riemannian
  Geometry*, Cambridge Studies in Advanced Mathematics, Vol. 181, Cambridge Univ. Press, 2019.
-/

public section

open Bundle ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Manifold

open PaperLib.Manifold

section PrivateHelpers

private lemma exists_subdivision_mapsTo_of_continuousOn
    {M : Type*} [TopologicalSpace M] {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) {P : Set M → Prop}
    (hcov : ∀ x ∈ γ '' Icc a b, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ P U) :
    ∃ (N : ℕ) (s : Fin (N + 1) → ℝ), Monotone s ∧ s 0 = a ∧ s (Fin.last N) = b ∧
      ∀ i : Fin N, ∃ U : Set M, IsOpen U ∧ MapsTo γ (Icc (s i.castSucc) (s i.succ)) U ∧ P U := by
  classical
  have hball : ∀ t : Icc a b, ∃ U : Set M, IsOpen U ∧ P U ∧
      ∃ r > 0, MapsTo γ (Metric.ball t.1 r ∩ Icc a b) U := fun t ↦ by
    obtain ⟨U, hU, hxt, hPU⟩ := hcov (γ t.1) ⟨t.1, t.2, rfl⟩
    obtain ⟨r, hr, hsub⟩ :=
      Metric.mem_nhdsWithin_iff.mp ((hγ t.1 t.2).preimage_mem_nhdsWithin (hU.mem_nhds hxt))
    exact ⟨U, hU, hPU, r, hr, fun _ hs ↦ hsub hs⟩
  choose U hU_open hU_P r hr_pos hr_maps using hball
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    lebesgue_number_lemma_of_metric (c := fun t : Icc a b ↦ Metric.ball t.1 (r t))
      isCompact_Icc (fun _ ↦ Metric.isOpen_ball)
      (fun t ht ↦ mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hr_pos ⟨t, ht⟩)⟩)
  rcases hab.eq_or_lt with rfl | hab_lt
  · exact ⟨0, fun _ ↦ a, fun _ _ _ ↦ le_rfl, rfl, rfl, fun i ↦ Fin.elim0 i⟩
  · have hba : 0 < b - a := sub_pos.mpr hab_lt
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos hδ_pos hba)
    set N : ℕ := m + 1; set h : ℝ := (b - a) / (N : ℝ)
    have hN : (0 : ℝ) < N := by positivity
    have hNh : (N : ℝ) * h = b - a := mul_div_cancel₀ _ hN.ne'
    have hh_lt : h < δ := by
      have hm' : (1 : ℝ) / N < δ / (b - a) := by simpa [N] using hm
      have hmul := mul_lt_mul_of_pos_right hm' hba
      rwa [one_div_mul_eq_div, div_mul_cancel₀ _ hba.ne'] at hmul
    let s : Fin (N + 1) → ℝ := fun k ↦ a + (k.val : ℝ) * h
    have hs_mem : ∀ k : Fin (N + 1), s k ∈ Icc a b := fun k ↦ by
      have hk : (k.val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ k.isLt
      have hmul : (k.val : ℝ) * h ≤ (N : ℝ) * h :=
        mul_le_mul_of_nonneg_right hk (div_pos hba hN).le
      exact ⟨by dsimp only [s]; nlinarith [Nat.cast_nonneg (α := ℝ) k.val, div_pos hba hN],
        by dsimp only [s]; linarith⟩
    refine ⟨N, s, fun i j hij ↦ add_le_add_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hij) (div_pos hba hN).le) a,
      by simp [s], by dsimp only [s]; rw [Fin.val_last, hNh]; ring, fun i ↦ ?_⟩
    obtain ⟨t₀, ht₀⟩ := hδ (s i.castSucc) (hs_mem i.castSucc)
    refine ⟨U t₀, hU_open t₀, fun u hu ↦ hr_maps t₀ ⟨ht₀ ?_,
      (hs_mem i.castSucc).1.trans hu.1, hu.2.trans (hs_mem i.succ).2⟩, hU_P t₀⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
    have hdiff : s i.succ - s i.castSucc = h := by
      dsimp only [s]; rw [Fin.val_succ, Fin.val_castSucc]; push_cast; ring
    linarith [hu.2]

private lemma uIcc_cell_subset {N : ℕ} {s : Fin (N + 1) → ℝ} {a b : ℝ}
    (hs : Monotone s) (hs0 : s 0 = a) (hsN : s (Fin.last N) = b) (hab : a ≤ b) (i : Fin N) :
    uIcc (s i.castSucc) (s i.succ) ⊆ uIcc a b := by
  rw [uIcc_of_le (hs i.castSucc_le_succ), uIcc_of_le hab]
  exact fun _ ht ↦ ⟨hs0 ▸ (hs (Fin.zero_le _)).trans ht.1,
    ht.2.trans ((hs (Fin.le_last _)).trans hsN.le)⟩

end PrivateHelpers

/-! ### Speed Integrability, Additivity, Reparametrization, and Subinterval Minimality -/

section IntegrabilityAndMinimizers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}

private lemma exists_local_continuous_bilinear_subbundle
    [FiniteDimensional ℝ E] [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiberBundle F (fun x : M ↦ D x)] [VectorBundle ℝ F (fun x : M ↦ D x)]
    (g : Bundle.ContinuousRiemannianMetric F (fun x : M ↦ D x)) (x₀ : M) :
    ∃ (W : Set M) (B : M → E →L[ℝ] E →L[ℝ] ℝ),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ (chartAt H x₀).source ∧ ContinuousOn B W ∧
      ∀ x ∈ W, ∀ w : D x,
        g.inner x w w =
          B x ((trivializationAt E (TangentSpace I) x₀ ⟨x, w.1⟩).2)
              ((trivializationAt E (TangentSpace I) x₀ ⟨x, w.1⟩).2) := by
  -- Step 1: trivialize `D` and `TM` around `x₀` and verify continuity of the inclusion map `A`.
  let eD := trivializationAt F (fun x : M ↦ D x) x₀
  let eT := trivializationAt E (TangentSpace I) x₀
  have hxD : x₀ ∈ eD.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hxT : x₀ ∈ eT.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hFD_F : FiniteDimensional ℝ F :=
    (eD.continuousLinearEquivAt ℝ x₀ hxD).toLinearEquiv.finiteDimensional
  have hComp_F : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let A : M → F →L[ℝ] E := fun x ↦
    (eT.continuousLinearMapAt ℝ x).comp ((Submodule.subtypeL (D x)).comp (eD.symmL ℝ x))
  have hA_apply : ∀ x ∈ eD.baseSet ∩ eT.baseSet, ∀ u : F,
      A x u = (eT ⟨x, (eD.symm x u : TangentSpace I x)⟩).2 := fun x hx u ↦ by
    simp only [A, comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      Trivialization.symmL_apply, hx.1]
    exact eT.continuousLinearMapAt_apply_of_mem (R := ℝ) hx.2 (eD.symm x u : TangentSpace I x)
  have hA_contOn : ContinuousOn A (eD.baseSet ∩ eT.baseSet) := by
    let b := Module.finBasis ℝ F
    have hA_eq : A = fun x ↦ ∑ i, (b.coord i).toContinuousLinearMap.smulRight (A x (b i)) := by
      ext x u; simp only [sum_apply, smulRight_apply, LinearMap.coe_toContinuousLinearMap']
      conv_lhs => rw [← b.sum_repr u]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; rfl
    rw [hA_eq]; intro x hx
    have hterm : ∀ i, ContinuousAt (fun y ↦
        (b.coord i).toContinuousLinearMap.smulRight (A y (b i))) x := fun i ↦
      (smulRightL ℝ F E (b.coord i).toContinuousLinearMap).continuous.continuousAt.comp <|
        (eD.continuousAt_symm_subbundle eT
          (TauCeti.isEmbedding_totalSpace_subbundle E F D).continuous hx.1 hx.2 (b i)).congr
          (eventually_of_mem ((eD.open_baseSet.inter eT.open_baseSet).mem_nhds hx)
            fun y hy ↦ (hA_apply y hy (b i)).symm)
    have hsum : ∀ s : Finset (Fin (Module.finrank ℝ F)), ContinuousAt (fun y ↦
        ∑ i ∈ s, (b.coord i).toContinuousLinearMap.smulRight (A y (b i))) x := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | insert a s has ih =>
        refine (ContinuousAt.add (hterm a) ih).congr (Eventually.of_forall fun y ↦ ?_)
        exact (Finset.sum_insert (f := fun i ↦
          (b.coord i).toContinuousLinearMap.smulRight (A y (b i))) has).symm
    exact (hsum Finset.univ).continuousWithinAt
  -- Step 2: invert `Q(x) = P ∘ A(x)` on an open neighborhood `W` of `x₀` to define `L'`.
  have hA_inj : Function.Injective (A x₀) := fun u₁ u₂ hu ↦ by
    rw [hA_apply x₀ ⟨hxD, hxT⟩ u₁, hA_apply x₀ ⟨hxD, hxT⟩ u₂] at hu
    have heqT : (eT.continuousLinearEquivAt ℝ x₀ hxT) (eD.symm x₀ u₁ : TangentSpace I x₀) =
        (eT.continuousLinearEquivAt ℝ x₀ hxT) (eD.symm x₀ u₂ : TangentSpace I x₀) := by
      simpa [Trivialization.continuousLinearEquivAt_apply, eT, hxT] using hu
    have hsub : eD.symm x₀ u₁ = eD.symm x₀ u₂ :=
      Subtype.ext ((eT.continuousLinearEquivAt ℝ x₀ hxT).injective heqT)
    calc u₁ = (eD ⟨x₀, eD.symm x₀ u₁⟩).2 := (congrArg Prod.snd (eD.apply_mk_symm hxD u₁)).symm
      _ = (eD ⟨x₀, eD.symm x₀ u₂⟩).2 := by rw [hsub]
      _ = u₂ := congrArg Prod.snd (eD.apply_mk_symm hxD u₂)
  obtain ⟨P, hP⟩ := HasLeftInverse.of_injective_of_finiteDimensional_domain hA_inj
  let Q : M → F →L[ℝ] F := fun x ↦ P.comp (A x)
  have hQ_cont : ContinuousOn Q (eD.baseSet ∩ eT.baseSet) := continuousOn_const.clm_comp hA_contOn
  have hQ₀ : IsUnit (Q x₀) := by
    have h1 : Q x₀ = 1 := ContinuousLinearMap.ext hP; rw [h1]; exact isUnit_one
  let W : Set M := (eD.baseSet ∩ eT.baseSet) ∩ Q ⁻¹' {T : F →L[ℝ] F | IsUnit T}
  let L' : M → E →L[ℝ] F := fun x ↦ (Ring.inverse (Q x)).comp P
  have hinv_cont : ContinuousOn (fun x ↦ Ring.inverse (Q x)) W := fun x hx ↦ by
    have hQx : IsUnit (Q x) := hx.2
    have hci : ContinuousAt Ring.inverse (Q x) := by
      simpa using NormedRing.inverse_continuousAt hQx.unit
    exact hci.comp_continuousWithinAt ((hQ_cont.mono inter_subset_left) x hx)
  have hL'_cont : ContinuousOn L' W := hinv_cont.clm_comp continuousOn_const
  -- Step 3: pull back the trivialized metric `g'` via `L'(x)` and match `g.inner x w w`.
  let g' : M → F →L[ℝ] F →L[ℝ] ℝ := fun x ↦
    inCoordinates F (fun y ↦ D y) (F →L[ℝ] ℝ) (fun y ↦ D y →L[ℝ] ℝ) x₀ x x₀ x (g.inner x)
  have hg'_cont : ContinuousOn g' eD.baseSet := by
    let eH := trivializationAt (F →L[ℝ] F →L[ℝ] ℝ) (fun y : M ↦ D y →L[ℝ] D y →L[ℝ] ℝ) x₀
    have hmaps : MapsTo (fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) x (g.inner x))
        eD.baseSet eH.source := fun x hx ↦ by
      rw [eH.mem_source, hom_trivializationAt_baseSet]
      exact ⟨hx, by rw [hom_trivializationAt_baseSet]; exact ⟨hx, mem_univ _⟩⟩
    exact (continuous_snd.comp_continuousOn
      (eH.continuousOn.comp g.continuous.continuousOn hmaps)).congr
        fun x _ ↦ by simp [eH, g', hom_trivializationAt_apply]
  let B : M → E →L[ℝ] E →L[ℝ] ℝ := fun x ↦ (g' x).bilinearComp (L' x) (L' x)
  have hB_cont : ContinuousOn B W := by
    let compFlip : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := (compL ℝ E F ℝ).flip
    exact ((compFlip.continuous.comp_continuousOn hL'_cont).clm_comp
      ((hg'_cont.mono (inter_subset_left.trans inter_subset_left)).clm_comp hL'_cont)).congr
        fun x _ ↦ by ext v w; simp [B, compFlip, bilinearComp_apply]
  refine ⟨W, B,
    hQ_cont.isOpen_inter_preimage (eD.open_baseSet.inter eT.open_baseSet) Units.isOpen,
    ⟨⟨hxD, hxT⟩, hQ₀⟩,
    fun x hx ↦ by simpa only [eT, TangentBundle.trivializationAt_baseSet] using hx.1.2,
    hB_cont, fun x hx w ↦ ?_⟩
  let u : F := eD.continuousLinearMapAt ℝ x w
  have hsymm_u : eD.symm x u = w := by
    rw [show u = (eD ⟨x, w⟩).2 from eD.continuousLinearMapAt_apply_of_mem (R := ℝ) hx.1.1 w]
    exact eD.symm_apply_apply_mk hx.1.1 w
  have hLw : L' x ((eT ⟨x, w.1⟩).2) = u := by
    rw [← hsymm_u, ← hA_apply x hx.1 u]
    simpa [L', Q] using congrArg (fun T : F →L[ℝ] F ↦ T u) (Ring.inverse_mul_cancel _ hx.2)
  rw [show B x ((eT ⟨x, w.1⟩).2) ((eT ⟨x, w.1⟩).2) = g' x u u by
    simp only [B, bilinearComp_apply, hLw]]
  dsimp only [g']; rw [inCoordinates_apply_eq₂ hx.1.1 hx.1.1 (mem_univ _)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq]
  change g.inner x w w = g.inner x (eD.symm x u) (eD.symm x u); rw [hsymm_u]

/-- For an a.e. horizontal curve `γ` on a finite-dimensional `C¹` manifold equipped with a
continuous subbundle metric `g`, the sub-Riemannian speed is interval integrable on `a..b`. -/
theorem intervalIntegrable_subRiemannianSpeed
    [FiniteDimensional ℝ E] [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiberBundle F (fun x : M ↦ D x)] [VectorBundle ℝ F (fun x : M ↦ D x)]
    (g : Bundle.ContinuousRiemannianMetric F (fun x : M ↦ D x))
    {γ : ℝ → M} {a b : ℝ} (hγ : IsAEHorizontalCurveOn I D γ a b) :
    IntervalIntegrable (subRiemannianSpeed I D g.toRiemannianMetric γ) volume a b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hγ.symm (le_of_not_ge hab)).symm
  -- Step 1: subdivide `[a, b]` into cells mapped into local continuous bilinear extensions `B`.
  obtain ⟨N, s, hs_mono, hs0, hsN, hcells⟩ :=
    exists_subdivision_mapsTo_of_continuousOn hab
      (uIcc_of_le hab ▸ hγ.isAbsContCurveOn.continuousOn)
      (P := fun W ↦ ∃ (x₀ : M) (B : M → E →L[ℝ] E →L[ℝ] ℝ),
        W ⊆ (chartAt H x₀).source ∧ ContinuousOn B W ∧
        ∀ x ∈ W, ∀ w : D x,
          g.inner x w w =
            B x ((trivializationAt E (TangentSpace I) x₀ ⟨x, w.1⟩).2)
                ((trivializationAt E (TangentSpace I) x₀ ⟨x, w.1⟩).2))
      (fun x _ ↦ by
        obtain ⟨W, B, hW, hxW, hc, hB, hBeq⟩ := exists_local_continuous_bilinear_subbundle g x
        exact ⟨W, hW, hxW, x, B, hc, hB, hBeq⟩)
  -- Step 2: prove interval integrability on each cell by dominating with `√C₀ * ‖v‖`.
  have hcell_int : ∀ i : Fin N,
      IntervalIntegrable (subRiemannianSpeed I D g.toRiemannianMetric γ)
        volume (s i.castSucc) (s i.succ) := fun i ↦ by
    obtain ⟨W, _, hWmap, x₀, B, hW_chart, hB_cont, hB_eq⟩ := hcells i
    have hsub := uIcc_cell_subset hs_mono hs0 hsN hab i
    have hWmap' : MapsTo γ (uIcc (s i.castSucc) (s i.succ)) W := by
      rwa [uIcc_of_le (hs_mono i.castSucc_le_succ)]
    have hAC_loc : AbsolutelyContinuousOnInterval (extChartAt I x₀ ∘ γ)
        (s i.castSucc) (s i.succ) :=
      hγ.isAbsContCurveOn.comp_extChartAt x₀ hsub fun _ ht ↦ by
        rw [extChartAt_source]; exact hW_chart (hWmap' ht)
    have hv_int := hAC_loc.intervalIntegrable_deriv_of_finiteDimensional
    have hBγ_cont := hB_cont.comp (hγ.isAbsContCurveOn.continuousOn.mono hsub) hWmap'
    obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hBγ_cont
    set C₀ : ℝ := max C 0; let v : ℝ → E := deriv (extChartAt I x₀ ∘ γ)
    let f : ℝ → ℝ := fun t ↦ Real.sqrt (B (γ t) (v t) (v t))
    have hf_ae : (subRiemannianSpeed I D g.toRiemannianMetric γ) =ᵐ[
        volume.restrict (uIoc (s i.castSucc) (s i.succ))] f := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [(hγ.mono hsub).ae_horizontal] with t ht hmem
      obtain ⟨hdiff, hhor⟩ := ht hmem
      have ht_W : γ t ∈ W := hWmap' (uIoc_subset_uIcc hmem)
      have ht_c : γ t ∈ (chartAt H x₀).source := hW_chart ht_W
      have hv_eq : v t = (trivializationAt E (TangentSpace I) x₀
          ⟨γ t, mfderiv 𝓘(ℝ, ℝ) I γ t 1⟩).2 := by
        have hbase : γ t ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
          simpa [TangentBundle.trivializationAt_baseSet] using ht_c
        have hd := TauCeti.Manifold.hasDerivAt_comp_curve (mdifferentiableAt_extChartAt ht_c)
          (TauCeti.Manifold.hasMFDerivAt_curveVelocity hdiff)
        rw [show v t = deriv (extChartAt I x₀ ∘ γ) t from rfl, hd.deriv,
          TauCeti.Manifold.curveVelocity_apply,
          ← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hbase,
          TangentBundle.continuousLinearMapAt_trivializationAt ht_c]
        rfl
      rw [subRiemannianSpeed_of_mem hhor]; dsimp only [f]; rw [hv_eq]
      exact congrArg Real.sqrt (hB_eq (γ t) ht_W ⟨mfderiv 𝓘(ℝ, ℝ) I γ t 1, hhor⟩)
    have hf_meas : AEStronglyMeasurable f (volume.restrict (uIoc (s i.castSucc) (s i.succ))) :=
      (Real.continuous_sqrt.comp (isBoundedBilinearMap_apply.continuous.comp
        (isBoundedBilinearMap_apply.continuous.prodMk continuous_snd))).comp_aestronglyMeasurable
          (((hBγ_cont.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc).prodMk
            hv_int.aestronglyMeasurable_restrict_uIoc)
    have hf_int : IntervalIntegrable f volume (s i.castSucc) (s i.succ) := by
      rw [intervalIntegrable_iff]
      refine Integrable.mono' ((hv_int.norm.const_mul (Real.sqrt C₀)).def') hf_meas ?_
      rw [ae_restrict_iff' measurableSet_uIoc]; filter_upwards with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hle_B : B (γ t) (v t) (v t) ≤ C₀ * ‖v t‖ ^ 2 := by
        calc B (γ t) (v t) (v t) ≤ ‖B (γ t) (v t) (v t)‖ := Real.le_norm_self _
          _ ≤ ‖B (γ t)‖ * ‖v t‖ * ‖v t‖ := le_opNorm₂ (B (γ t)) (v t) (v t)
          _ = ‖B (γ t)‖ * ‖v t‖ ^ 2 := by ring
          _ ≤ C₀ * ‖v t‖ ^ 2 := by
              gcongr; exact (hC t (uIoc_subset_uIcc ht)).trans (le_max_left C 0)
      calc Real.sqrt (B (γ t) (v t) (v t)) ≤ Real.sqrt (C₀ * ‖v t‖ ^ 2) := Real.sqrt_le_sqrt hle_B
        _ = Real.sqrt C₀ * ‖v t‖ := by
            rw [Real.sqrt_mul (le_max_right C 0), Real.sqrt_sq (norm_nonneg _)]
    exact intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp hf_int).congr hf_ae.symm)
  -- Step 3: concatenate cell integrability across the partition `s`.
  have hsum : ∀ (k : ℕ) (f : Fin (k + 1) → ℝ),
      (∀ i : Fin k, IntervalIntegrable (subRiemannianSpeed I D g.toRiemannianMetric γ)
        volume (f i.castSucc) (f i.succ)) →
      IntervalIntegrable (subRiemannianSpeed I D g.toRiemannianMetric γ)
        volume (f 0) (f (Fin.last k)) := fun k ↦ by
    induction k with
    | zero => intro _ _; exact IntervalIntegrable.refl
    | succ k ih =>
      intro f hf
      exact (ih (fun j ↦ f j.castSucc) fun j ↦ by
        simpa only [Fin.castSucc_succ] using hf j.castSucc).trans (hf (Fin.last k))
  simpa only [hs0, hsN] using hsum N s hcell_int

/-- Interval additivity of sub-Riemannian length for an a.e. horizontal curve with respect to a
continuous subbundle metric. -/
theorem subRiemannianLength_add
    [FiniteDimensional ℝ E] [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiberBundle F (fun x : M ↦ D x)] [VectorBundle ℝ F (fun x : M ↦ D x)]
    (g : Bundle.ContinuousRiemannianMetric F (fun x : M ↦ D x))
    {γ : ℝ → M} {a c b : ℝ} (hγ : IsAEHorizontalCurveOn I D γ a b)
    (hac : a ≤ c) (hcb : c ≤ b) :
    subRiemannianLength I D g.toRiemannianMetric γ a b =
      subRiemannianLength I D g.toRiemannianMetric γ a c +
        subRiemannianLength I D g.toRiemannianMetric γ c b := by
  have hint := intervalIntegrable_subRiemannianSpeed g hγ
  have hsub₁ : uIcc a c ⊆ uIcc a b := by
    rw [uIcc_of_le hac, uIcc_of_le (hac.trans hcb)]; exact Icc_subset_Icc le_rfl hcb
  have hsub₂ : uIcc c b ⊆ uIcc a b := by
    rw [uIcc_of_le hcb, uIcc_of_le (hac.trans hcb)]; exact Icc_subset_Icc hac le_rfl
  simp only [subRiemannianLength_def]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set hsub₁) (hint.mono_set hsub₂)).symm

private lemma mapsTo_mul_add_uIcc {m : ℝ} (hm : 0 < m) (k u v : ℝ) :
    MapsTo (fun t : ℝ ↦ m * t + k) (uIcc u v) (uIcc (m * u + k) (m * v + k)) := by
  intro t ht; rw [mem_uIcc] at ht ⊢
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨by nlinarith, by nlinarith⟩
  · right; exact ⟨by nlinarith, by nlinarith⟩

/-- Precomposing an absolutely continuous manifold curve with an orientation-preserving affine
change of parameter `t ↦ m * t + k` (`0 < m`) preserves absolute continuity. -/
theorem IsAbsContCurveOn.comp_affine {γ : ℝ → M} {c d : ℝ} {m : ℝ} (hm : 0 < m) (k : ℝ)
    (hγ : IsAbsContCurveOn I γ (m * c + k) (m * d + k)) :
    IsAbsContCurveOn I (fun t ↦ γ (m * t + k)) c d := by
  rw [isAbsContCurveOn_iff] at hγ ⊢
  have hmap := mapsTo_mul_add_uIcc hm k c d
  refine ⟨hγ.1.comp (by fun_prop : Continuous fun t : ℝ ↦ m * t + k).continuousOn hmap,
    fun e he u v huv hmap_e ↦ ?_⟩
  have hmap_img : MapsTo γ (uIcc (m * u + k) (m * v + k)) e.source := fun s hs ↦ by
    have ht_mem : (s - k) / m ∈ uIcc u v := by
      rw [mem_uIcc] at hs ⊢
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨(le_div_iff₀ hm).mpr (by linarith), (div_le_iff₀ hm).mpr (by linarith)⟩
      · right; exact ⟨(le_div_iff₀ hm).mpr (by linarith), (div_le_iff₀ hm).mpr (by linarith)⟩
    simpa [show m * ((s - k) / m) + k = s by field_simp [hm.ne']; ring] using hmap_e ht_mem
  exact (hγ.2 e he _ _ (uIcc_subset_uIcc (hmap (huv left_mem_uIcc)) (hmap (huv right_mem_uIcc)))
    hmap_img).comp_affine m k (mapsTo_mul_add_uIcc hm k u v)

private lemma mfderiv_mul_add_one (m k t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ m * s + k) t 1 =
      m • (1 : TangentSpace 𝓘(ℝ, ℝ) (m * t + k)) := by
  have hd : HasDerivAt (fun s : ℝ ↦ m * s + k) m t := by
    simpa using ((hasDerivAt_id t).const_mul m).add_const k
  have h1 := TauCeti.Manifold.curveVelocity_eq_deriv (𝕜 := ℝ) (γ := fun s : ℝ ↦ m * s + k) (t := t)
  rw [TauCeti.Manifold.curveVelocity_apply, hd.deriv] at h1
  have h2 : (m • (1 : TangentSpace 𝓘(ℝ, ℝ) (m * t + k)) : ℝ) = m := mul_one m
  exact h1.trans h2.symm

/-- Precomposing an a.e. horizontal curve with `t ↦ m * t + k` (`0 < m`) preserves it. -/
theorem IsAEHorizontalCurveOn.comp_affine {γ : ℝ → M} {c d : ℝ} {m : ℝ} (hm : 0 < m) (k : ℝ)
    (hγ : IsAEHorizontalCurveOn I D γ (m * c + k) (m * d + k)) :
    IsAEHorizontalCurveOn I D (fun t ↦ γ (m * t + k)) c d := by
  rw [isAEHorizontalCurveOn_iff]
  refine ⟨IsAbsContCurveOn.comp_affine hm k hγ.isAbsContCurveOn, ?_⟩
  have hqmp : QuasiMeasurePreserving (fun t : ℝ ↦ m * t + k) volume volume :=
    (measurePreserving_add_right volume k).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume hm.ne')
  filter_upwards [hqmp.ae hγ.ae_horizontal] with t ht hmem
  have hmem' : m * t + k ∈ uIoc (m * c + k) (m * d + k) := by
    rw [uIoc, mem_Ioc] at hmem ⊢
    rw [min_add_add_right, max_add_add_right, ← mul_min_of_nonneg _ _ hm.le,
      ← mul_max_of_nonneg _ _ hm.le]
    exact ⟨by nlinarith [hmem.1], by nlinarith [hmem.2]⟩
  obtain ⟨hdiff, hhor⟩ := ht hmem'
  have hφ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ m * s + k) t :=
    mdifferentiableAt_iff_differentiableAt.mpr (by fun_prop)
  refine ⟨hdiff.comp t hφ_diff, ?_⟩
  rw [show (fun t ↦ γ (m * t + k)) = γ ∘ (fun s : ℝ ↦ m * s + k) from rfl,
    mfderiv_comp t hdiff hφ_diff, comp_apply, mfderiv_mul_add_one, map_smul]
  exact (D _).smul_mem m hhor

/-- Under `t ↦ m * t + k` (`0 < m`), the sub-Riemannian speed scales by `m` everywhere. -/
theorem subRiemannianSpeed_comp_mul_add (g : Bundle.RiemannianMetric (fun x : M ↦ D x))
    (γ : ℝ → M) {m : ℝ} (hm : 0 < m) (k t : ℝ) :
    subRiemannianSpeed I D g (fun s ↦ γ (m * s + k)) t =
      m * subRiemannianSpeed I D g γ (m * t + k) := by
  have hφ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ m * s + k) t :=
    mdifferentiableAt_iff_differentiableAt.mpr (by fun_prop)
  have hψ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ m⁻¹ * (s - k)) (m * t + k) :=
    mdifferentiableAt_iff_differentiableAt.mpr (by fun_prop)
  by_cases hdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (m * t + k)
  · have hchain : mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ γ (m * s + k)) t 1 =
        m • mfderiv 𝓘(ℝ, ℝ) I γ (m * t + k) 1 := by
      rw [show (fun s ↦ γ (m * s + k)) = γ ∘ (fun s : ℝ ↦ m * s + k) from rfl,
        mfderiv_comp t hdiff hφ_diff, comp_apply, mfderiv_mul_add_one, map_smul]
    by_cases hhor : mfderiv 𝓘(ℝ, ℝ) I γ (m * t + k) 1 ∈ D (γ (m * t + k))
    · have hhor' : mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ γ (m * s + k)) t 1 ∈ D (γ (m * t + k)) := by
        rw [hchain]; exact (D _).smul_mem m hhor
      rw [subRiemannianSpeed_of_mem hhor', subRiemannianSpeed_of_mem hhor]
      have hsub : (⟨mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ γ (m * s + k)) t 1, hhor'⟩ : D (γ (m * t + k))) =
          m • ⟨mfderiv 𝓘(ℝ, ℝ) I γ (m * t + k) 1, hhor⟩ := Subtype.ext hchain
      rw [hsub, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le]
    · have hhor' : mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ γ (m * s + k)) t 1 ∉ D (γ (m * t + k)) :=
        fun hmem ↦ hhor (by
          rw [hchain] at hmem; simpa [inv_smul_smul₀ hm.ne'] using (D _).smul_mem m⁻¹ hmem)
      rw [subRiemannianSpeed_of_not_mem hhor', subRiemannianSpeed_of_not_mem hhor, mul_zero]
  · have hndiff : ¬ MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ γ (m * s + k)) t := fun hcomp ↦ by
      have heq : (fun s ↦ γ (m * s + k)) ∘ (fun s : ℝ ↦ m⁻¹ * (s - k)) = γ := by
        funext s; simp [mul_sub, mul_inv_cancel_left₀ hm.ne']
      exact hdiff (heq ▸ hcomp.comp_of_eq (m * t + k) hψ_diff (by field_simp [hm.ne']; ring))
    rw [subRiemannianSpeed_of_not_mdifferentiableAt hndiff,
      subRiemannianSpeed_of_not_mdifferentiableAt hdiff, mul_zero]

/-- Sub-Riemannian length is invariant under `t ↦ m * t + k` (`0 < m`). -/
theorem subRiemannianLength_comp_mul_add (g : Bundle.RiemannianMetric (fun x : M ↦ D x))
    (γ : ℝ → M) {m : ℝ} (hm : 0 < m) (k c d : ℝ) :
    subRiemannianLength I D g (fun s ↦ γ (m * s + k)) c d =
      subRiemannianLength I D g γ (m * c + k) (m * d + k) := by
  rw [subRiemannianLength_def, subRiemannianLength_def]
  simp only [subRiemannianSpeed_comp_mul_add g γ hm k]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_add (f := subRiemannianSpeed I D g γ) hm.ne' k,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]

/-- Affine reparametrization of an a.e. horizontal curve on `[c', d']` onto `[c, d]` (`c < d`,
`c' < d'`) preserves a.e. horizontality. -/
theorem IsAEHorizontalCurveOn.comp_affineInterval {γ : ℝ → M} {c d c' d' : ℝ}
    (hcd : c < d) (hc'd' : c' < d') (hγ : IsAEHorizontalCurveOn I D γ c' d') :
    IsAEHorizontalCurveOn I D (fun t ↦ γ (c' + ((d' - c') / (d - c)) * (t - c))) c d := by
  set m : ℝ := (d' - c') / (d - c); set k : ℝ := c' - m * c
  have hmc : m * c + k = c' := by dsimp only [k]; ring
  have hmd : m * d + k = d' := by dsimp only [m, k]; field_simp [(sub_pos.mpr hcd).ne']; ring
  rw [show (fun t ↦ γ (c' + m * (t - c))) = fun t ↦ γ (m * t + k) from
    funext fun t ↦ congrArg γ (by dsimp only [k]; ring)]
  have hγ' : IsAEHorizontalCurveOn I D γ (m * c + k) (m * d + k) := hmc ▸ hmd ▸ hγ
  exact IsAEHorizontalCurveOn.comp_affine (div_pos (sub_pos.mpr hc'd') (sub_pos.mpr hcd)) k hγ'

/-- Sub-Riemannian length is invariant under the orientation-preserving affine reparametrization
mapping `[c, d]` onto `[c', d']` (`c < d`, `c' < d'`). -/
theorem subRiemannianLength_comp_affine (g : Bundle.RiemannianMetric (fun x : M ↦ D x))
    (γ : ℝ → M) {c d c' d' : ℝ} (hcd : c < d) (hc'd' : c' < d') :
    subRiemannianLength I D g (fun t ↦ γ (c' + ((d' - c') / (d - c)) * (t - c))) c d =
      subRiemannianLength I D g γ c' d' := by
  set m : ℝ := (d' - c') / (d - c); set k : ℝ := c' - m * c
  have hmc : m * c + k = c' := by dsimp only [k]; ring
  have hmd : m * d + k = d' := by dsimp only [m, k]; field_simp [(sub_pos.mpr hcd).ne']; ring
  rw [show (fun t ↦ γ (c' + m * (t - c))) = fun t ↦ γ (m * t + k) from
      funext fun t ↦ congrArg γ (by dsimp only [k]; ring),
    subRiemannianLength_comp_mul_add g γ (div_pos (sub_pos.mpr hc'd') (sub_pos.mpr hcd)) k c d,
    hmc, hmd]

/-- Every subinterval `[c, d] ⊆ [a, b]` of a sub-Riemannian length minimizer on `[a, b]` is again
a sub-Riemannian length minimizer on `[c, d]`. -/
theorem IsSubRiemannianMinimizerOn.mono
    [FiniteDimensional ℝ E] [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiberBundle F (fun x : M ↦ D x)] [VectorBundle ℝ F (fun x : M ↦ D x)]
    {g : Bundle.ContinuousRiemannianMetric F (fun x : M ↦ D x)}
    {γ : ℝ → M} {a c d b : ℝ}
    (hmin : IsSubRiemannianMinimizerOn I D g.toRiemannianMetric γ a b)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    IsSubRiemannianMinimizerOn I D g.toRiemannianMetric γ c d := by
  rw [isSubRiemannianMinimizerOn_iff]
  have hab : a ≤ b := (hac.trans hcd).trans hdb
  have hsub {u v : ℝ} (huv : u ≤ v) (hau : a ≤ u) (hvb : v ≤ b) : uIcc u v ⊆ uIcc a b := by
    rw [uIcc_of_le huv, uIcc_of_le hab]; exact Icc_subset_Icc hau hvb
  refine ⟨hcd, hmin.isAEHorizontalCurveOn.mono (hsub hcd hac hdb),
    hmin.intervalIntegrable.mono_set (hsub hcd hac hdb), fun σ hσ _ hσc hσd ↦ ?_⟩
  let τ₁ : ℝ → M := fun t ↦ if t ≤ c then γ t else σ t
  let τ : ℝ → M := fun t ↦ if t ≤ d then τ₁ t else γ t
  have hτ₁d : τ₁ d = γ d := by
    dsimp only [τ₁]; by_cases hdc : d ≤ c
    · simp [le_antisymm hdc hcd]
    · simp [hdc, hσd]
  have hτ : IsAEHorizontalCurveOn I D τ a b :=
    ((hmin.isAEHorizontalCurveOn.mono (hsub hac le_rfl (hcd.trans hdb))).glue
        hσ hac hcd hσc.symm).glue
      (hmin.isAEHorizontalCurveOn.mono (hsub hdb (hac.trans hcd) le_rfl))
      (hac.trans hcd) hdb hτ₁d
  have hτb : τ b = γ b := by
    dsimp only [τ]; by_cases hbd : b ≤ d
    · simp [le_antisymm hbd hdb, hτ₁d]
    · simp [hbd]
  have hle_ab := hmin.length_le hτ (intervalIntegrable_subRiemannianSpeed g hτ)
    (by dsimp only [τ, τ₁]; simp [hac.trans hcd, hac]) hτb
  have hγ_split := subRiemannianLength_add g hmin.isAEHorizontalCurveOn (hac.trans hcd) hdb
  rw [subRiemannianLength_add g
    (hmin.isAEHorizontalCurveOn.mono (hsub (hac.trans hcd) le_rfl hdb)) hac hcd] at hγ_split
  have hτ_split := subRiemannianLength_add g hτ (hac.trans hcd) hdb
  rw [subRiemannianLength_add g (hτ.mono (hsub (hac.trans hcd) le_rfl hdb)) hac hcd] at hτ_split
  have hτ_ac : subRiemannianLength I D g.toRiemannianMetric τ a c =
      subRiemannianLength I D g.toRiemannianMetric γ a c :=
    subRiemannianLength_congr fun _ ht ↦ by
      rw [uIcc_of_le hac] at ht; simp [τ, τ₁, ht.2.trans hcd, ht.2]
  have hτ_cd : subRiemannianLength I D g.toRiemannianMetric τ c d =
      subRiemannianLength I D g.toRiemannianMetric σ c d :=
    subRiemannianLength_congr fun _ ht ↦ by
      rw [uIcc_of_le hcd] at ht; dsimp only [τ, τ₁]
      rcases ht.1.eq_or_lt with rfl | hlt
      · simp [ht.2, hσc]
      · simp [ht.2, not_le.mpr hlt]
  have hτ_db : subRiemannianLength I D g.toRiemannianMetric τ d b =
      subRiemannianLength I D g.toRiemannianMetric γ d b :=
    subRiemannianLength_congr fun _ ht ↦ by
      rw [uIcc_of_le hdb] at ht; dsimp only [τ]
      rcases ht.1.eq_or_lt with rfl | hlt
      · simp [hτ₁d]
      · simp [not_le.mpr hlt]
  linarith

/-- If a subinterval `[c, d] ⊆ [a, b]` admits a strictly shorter a.e. horizontal competitor `σ` on
any nondegenerate interval `[c', d']` (`c' < d'`) connecting `γ c` to `γ d`, then `γ` is not a
sub-Riemannian length minimizer on `[a, b]`. -/
theorem not_isSubRiemannianMinimizerOn_of_exists_shorter_subinterval
    [FiniteDimensional ℝ E] [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiberBundle F (fun x : M ↦ D x)] [VectorBundle ℝ F (fun x : M ↦ D x)]
    {g : Bundle.ContinuousRiemannianMetric F (fun x : M ↦ D x)}
    {γ σ : ℝ → M} {a c d b c' d' : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) (hc'd' : c' < d')
    (hσ : IsAEHorizontalCurveOn I D σ c' d') (hσc : σ c' = γ c) (hσd : σ d' = γ d)
    (hshort : subRiemannianLength I D g.toRiemannianMetric σ c' d' <
      subRiemannianLength I D g.toRiemannianMetric γ c d) :
    ¬ IsSubRiemannianMinimizerOn I D g.toRiemannianMetric γ a b := fun hmin ↦ by
  rcases hcd.eq_or_lt with rfl | hcd_lt
  · have h0 := subRiemannianLength_nonneg I D g.toRiemannianMetric σ hc'd'.le
    rw [subRiemannianLength_self] at hshort; linarith
  · let σ₁ : ℝ → M := fun t ↦ σ (c' + ((d' - c') / (d - c)) * (t - c))
    have hσ₁d : σ₁ d = γ d := by
      have harg : c' + (d' - c') / (d - c) * (d - c) = d' := by
        rw [div_mul_cancel₀ _ (sub_pos.mpr hcd_lt).ne']; ring
      simp [σ₁, harg, hσd]
    have hσ₁ : IsAEHorizontalCurveOn I D σ₁ c d :=
      IsAEHorizontalCurveOn.comp_affineInterval hcd_lt hc'd' hσ
    have hle := (IsSubRiemannianMinimizerOn.mono hmin hac hcd hdb).length_le hσ₁
      (intervalIntegrable_subRiemannianSpeed g hσ₁) (by simp [σ₁, hσc]) hσ₁d
    rw [subRiemannianLength_comp_affine g.toRiemannianMetric σ hcd_lt hc'd'] at hle; linarith

end IntegrabilityAndMinimizers

end Manifold
