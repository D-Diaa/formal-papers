module

public import PaperLib.Analysis.QuantitativeRectifiability.LipschitzGraph
public import PaperLib.Analysis.QuantitativeRectifiability.RieszSquareFunction

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Function.AreaFormula.Graph

/-!
# Graph Area Formula and Tangential FTC Cancellation on Lipschitz Graphs

This module establishes the tangential integration-by-parts identity on every unrotated
$M$-Lipschitz graph $\Gamma = \{(u, \varphi(u)) : u \in \mathbb{R}^n\} \subseteq \mathbb{R}^{n+1}$
($n \ge 1$):

* Using Rademacher's theorem and the graph area formula
  (`TauCeti.MeasureTheory.Function.AreaFormula.Graph`), the Bochner integral over $\Gamma$ with
  respect to $\mathcal{H}^n$ is converted to a Lebesgue integral over $\mathbb{R}^n$ with Jacobian
  weight $\sqrt{1 + \lVert D\varphi(u) \rVert^2}$.
* Defining the normalized bounded measurable graph weights
  `MeasureTheory.graphWeightB` ($b(y) = (1 + \lVert D\varphi(y_{\mathrm{init}}) \rVert^2)^{-1/2}$)
  and `MeasureTheory.graphWeightBk` ($b_k(y) = b(y) \, \partial_k \varphi(y_{\mathrm{init}})$),
  Fubini's theorem and one-dimensional FTC along coordinate lines yield the exact cancellation
  identity
  $$\Theta_{j, k}^\Gamma(b)(x) + \Theta_{j, n}^\Gamma(b_k)(x) = 0$$
  for every $x \in \Gamma^c$, $j \in \mathrm{Fin}(n + 1)$, and $k \in \mathrm{Fin}\; n$
  (`MeasureTheory.rieszTheta_graphWeightB_add_graphWeightBk_eq_zero`).
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-- Linear isometry equivalence sending `(t, u) ∈ WithLp 2 (ℝ × ℝⁿ)` to
`u.snocCoords t ∈ ℝⁿ⁺¹`, bridging `TauCeti.normalGraphEmbedding` to `EuclideanSpace.snocCoords`. -/
private noncomputable def normalGraphEquiv (n : ℕ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun p := p.snd.snocCoords p.fst
  invFun x := WithLp.toLp 2 (x (Fin.last n), x.initCoords)
  map_add' p q := EuclideanSpace.snocCoords_add p.snd q.snd p.fst q.fst
  map_smul' c p := EuclideanSpace.snocCoords_smul c p.snd p.fst
  left_inv p := (WithLp.ext_iff 2).mpr (Prod.ext (by simp) (by simp))
  right_inv x := EuclideanSpace.snocCoords_initCoords_last x
  norm_map' p := by
    change ‖p.snd.snocCoords p.fst‖ = ‖p‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_snocCoords, WithLp.prod_norm_sq_eq_of_L2,
      Real.norm_eq_abs, sq_abs, add_comm]

private lemma normalGraphEquiv_apply_normalGraphEmbedding {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    normalGraphEquiv n (TauCeti.normalGraphEmbedding φ u) = u.snocCoords (φ u) := by
  change (TauCeti.normalGraphEmbedding φ u).snd.snocCoords
    (TauCeti.normalGraphEmbedding φ u).fst = u.snocCoords (φ u)
  rw [TauCeti.normalGraphEmbedding_fst, TauCeti.normalGraphEmbedding_snd]

private lemma image_normalGraphEquiv_range {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    normalGraphEquiv n '' Set.range (TauCeti.normalGraphEmbedding φ) =
      Set.range (fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords (φ u)) := by
  ext y
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, (normalGraphEquiv_apply_normalGraphEmbedding φ u).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨TauCeti.normalGraphEmbedding φ u, ⟨u, rfl⟩,
      normalGraphEquiv_apply_normalGraphEmbedding φ u⟩

/-- Area formula relating the Bochner integral over an unrotated $M$-Lipschitz graph with respect
to $\mathcal{H}^n$ to Lebesgue integration over $\mathbb{R}^n$. -/
private lemma integral_unrotated_graph_eq {n : ℕ} {M : ℝ≥0}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : LipschitzWith M φ)
    (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    ((Measure.addHaarScalarFactor
        (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[n] : ℝ≥0) : ℝ) *
      ∫ y in Set.range (fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords (φ u)), g y ∂μH[n] =
    ∫ u : EuclideanSpace ℝ (Fin n),
      Real.sqrt (1 + ‖fderiv ℝ φ u‖ ^ 2) * g (u.snocCoords (φ u)) := by
  set c : ℝ≥0 :=
    Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[n]
  set e := normalGraphEquiv n
  set Γ₀ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :=
    Set.range (TauCeti.normalGraphEmbedding φ)
  set Γ : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    Set.range (fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords (φ u))
  have hB0 : volume {u : EuclideanSpace ℝ (Fin n) | ¬ DifferentiableAt ℝ φ u} = 0 :=
    ae_iff.mp hφ.ae_differentiableAt_of_real
  obtain ⟨N, hBN, hN_meas, hN0⟩ := exists_measurable_superset_of_null hB0
  set s : Set (EuclideanSpace ℝ (Fin n)) := Nᶜ
  have hs_meas : MeasurableSet s := hN_meas.compl
  have hs_diff : ∀ u ∈ s, DifferentiableAt ℝ φ u := fun u hu ↦ by
    by_contra hnd; exact hu (hBN hnd)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hs_ae : Γ₀ =ᵐ[μHE[n]] TauCeti.normalGraphEmbedding φ '' s := by
    have hdiff_sub : Γ₀ \ (TauCeti.normalGraphEmbedding φ '' s) ⊆
        TauCeti.normalGraphEmbedding φ '' N := by
      rintro _ ⟨⟨u, rfl⟩, hnot⟩
      refine ⟨u, ?_, rfl⟩
      by_contra huN
      exact hnot ⟨u, huN, rfl⟩
    have hnull : μHE[n] (TauCeti.normalGraphEmbedding φ '' N) = 0 := by
      have h0 := (hφ.euclideanHausdorffMeasure_normalGraphEmbedding_image_eq_zero_iff N).mpr hN0
      rwa [hfin] at h0
    rw [ae_eq_set]
    exact ⟨measure_mono_null hdiff_sub hnull, by
      rw [Set.sdiff_eq_empty.mpr (Set.image_subset_range _ _), measure_empty]⟩
  have hlhs : (c : ℝ) * ∫ y in Γ, g y ∂μH[n] = ∫ y in Γ, g y ∂μHE[n] := by
    rw [Measure.euclideanHausdorffMeasure_def n, Measure.restrict_smul,
      integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  have himg_int : ∫ y in Γ, g y ∂μHE[n] = ∫ z in Γ₀, g (e z) ∂μHE[n] := by
    dsimp only [Γ, Γ₀, e]
    rw [← image_normalGraphEquiv_range φ]
    exact ((normalGraphEquiv n).toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure
      n).setIntegral_image_emb
      (normalGraphEquiv n).toHomeomorph.toMeasurableEquiv.measurableEmbedding g _
  have harea : ∫ z in TauCeti.normalGraphEmbedding φ '' s, g (e z) ∂μHE[n] =
      ∫ u in s, Real.sqrt (1 + ‖fderiv ℝ φ u‖ ^ 2) * g (u.snocCoords (φ u)) := by
    have h1 :=
      TauCeti.integral_normalGraphEmbedding_image_eq_integral_sqrt_one_add_norm_fderiv_sq_smul
        hs_meas hs_diff (fun z ↦ g (e z))
    rw [hfin] at h1
    rw [h1]
    refine setIntegral_congr_fun hs_meas fun u _ ↦ ?_
    rw [smul_eq_mul, normalGraphEquiv_apply_normalGraphEmbedding]
  have hs_univ : s =ᵐ[volume] Set.univ := ae_eq_univ.mpr (by simpa [s] using hN0)
  calc (c : ℝ) * ∫ y in Γ, g y ∂μH[n]
      = ∫ y in Γ, g y ∂μHE[n] := hlhs
    _ = ∫ z in Γ₀, g (e z) ∂μHE[n] := himg_int
    _ = ∫ z in TauCeti.normalGraphEmbedding φ '' s, g (e z) ∂μHE[n] :=
          setIntegral_congr_set hs_ae
    _ = ∫ u in s, Real.sqrt (1 + ‖fderiv ℝ φ u‖ ^ 2) * g (u.snocCoords (φ u)) := harea
    _ = ∫ u in Set.univ, Real.sqrt (1 + ‖fderiv ℝ φ u‖ ^ 2) * g (u.snocCoords (φ u)) :=
          setIntegral_congr_set hs_univ
    _ = ∫ u : EuclideanSpace ℝ (Fin n),
          Real.sqrt (1 + ‖fderiv ℝ φ u‖ ^ 2) * g (u.snocCoords (φ u)) := setIntegral_univ

/-- Equivalence of integrability over an unrotated $M$-Lipschitz graph and over $\mathbb{R}^n$. -/
private lemma integrableOn_unrotated_graph_iff {n : ℕ} {M : ℝ≥0}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : LipschitzWith M φ)
    (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    IntegrableOn g (Set.range (fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords (φ u))) μH[n] ↔
      Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦
        Real.sqrt (1 + ‖fderiv ℝ φ u‖ ^ 2) * g (u.snocCoords (φ u))) volume := by
  set c : ℝ≥0 :=
    Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[n]
  have hc_ne : c ≠ 0 := Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero n
  set e := normalGraphEquiv n
  set Γ₀ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :=
    Set.range (TauCeti.normalGraphEmbedding φ)
  set Γ : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    Set.range (fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords (φ u))
  have hB0 : volume {u : EuclideanSpace ℝ (Fin n) | ¬ DifferentiableAt ℝ φ u} = 0 :=
    ae_iff.mp hφ.ae_differentiableAt_of_real
  obtain ⟨N, hBN, hN_meas, hN0⟩ := exists_measurable_superset_of_null hB0
  set s : Set (EuclideanSpace ℝ (Fin n)) := Nᶜ
  have hs_meas : MeasurableSet s := hN_meas.compl
  have hs_diff : ∀ u ∈ s, DifferentiableAt ℝ φ u := fun u hu ↦ by
    by_contra hnd; exact hu (hBN hnd)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hs_ae : Γ₀ =ᵐ[μHE[n]] TauCeti.normalGraphEmbedding φ '' s := by
    have hdiff_sub : Γ₀ \ (TauCeti.normalGraphEmbedding φ '' s) ⊆
        TauCeti.normalGraphEmbedding φ '' N := by
      rintro _ ⟨⟨u, rfl⟩, hnot⟩
      refine ⟨u, ?_, rfl⟩
      by_contra huN
      exact hnot ⟨u, huN, rfl⟩
    have hnull : μHE[n] (TauCeti.normalGraphEmbedding φ '' N) = 0 := by
      have h0 := (hφ.euclideanHausdorffMeasure_normalGraphEmbedding_image_eq_zero_iff N).mpr hN0
      rwa [hfin] at h0
    rw [ae_eq_set]
    exact ⟨measure_mono_null hdiff_sub hnull, by
      rw [Set.sdiff_eq_empty.mpr (Set.image_subset_range _ _), measure_empty]⟩
  have h1 : IntegrableOn g Γ μH[n] ↔ IntegrableOn g Γ μHE[n] := by
    rw [IntegrableOn, IntegrableOn, Measure.euclideanHausdorffMeasure_def n,
      Measure.restrict_smul, ENNReal.smul_def]
    exact (integrable_smul_measure (ENNReal.coe_ne_zero.mpr hc_ne) ENNReal.coe_ne_top).symm
  have h2 : IntegrableOn g Γ μHE[n] ↔ IntegrableOn (fun z ↦ g (e z)) Γ₀ μHE[n] := by
    dsimp only [Γ, Γ₀, e]
    rw [← image_normalGraphEquiv_range φ]
    exact ((normalGraphEquiv n).toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure
      n).integrableOn_image
      (normalGraphEquiv n).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have h3 : IntegrableOn (fun z ↦ g (e z)) Γ₀ μHE[n] ↔
      IntegrableOn (fun z ↦ g (e z)) (TauCeti.normalGraphEmbedding φ '' s) μHE[n] :=
    integrableOn_congr_set_ae hs_ae
  have h4 := by
    open TauCeti in
    exact
      integrableOn_normalGraphEmbedding_image_iff_integrableOn_sqrt_one_add_norm_fderiv_sq_smul
        hs_meas hs_diff (fun z ↦ g (e z))
  rw [hfin] at h4
  have h5 : IntegrableOn (fun u ↦ Real.sqrt (1 + ‖fderiv ℝ φ u‖ ^ 2) •
        g (e (TauCeti.normalGraphEmbedding φ u))) s volume ↔
      IntegrableOn (fun u ↦ Real.sqrt (1 + ‖fderiv ℝ φ u‖ ^ 2) * g (u.snocCoords (φ u))) s
        volume := by
    refine integrableOn_congr_fun (fun u _ ↦ ?_) hs_meas
    rw [smul_eq_mul, normalGraphEquiv_apply_normalGraphEmbedding]
  have hs_univ : s =ᵐ[volume] Set.univ := ae_eq_univ.mpr (by simpa [s] using hN0)
  rw [h1, h2, h3, h4, h5, integrableOn_congr_set_ae hs_univ, integrableOn_univ]

/-- Graph Jacobian factor $\sqrt{1 + \lVert D\varphi(u) \rVert^2}$. -/
noncomputable def graphJac {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (1 + ‖fderiv ℝ φ u‖ ^ 2)

/-- Normalized positive graph weight
$b(y) = (1 + \lVert D\varphi(y_{\mathrm{init}}) \rVert^2)^{-1/2}$. -/
noncomputable def graphWeightB {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  (graphJac φ y.initCoords)⁻¹

/-- Normalized slope graph weight
$b_k(y) = (1 + \lVert D\varphi(y_{\mathrm{init}}) \rVert^2)^{-1/2}
\partial_k \varphi(y_{\mathrm{init}})$. -/
noncomputable def graphWeightBk {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (k : Fin n) (y : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  (graphJac φ y.initCoords)⁻¹ * fderiv ℝ φ y.initCoords (EuclideanSpace.single k 1)

private lemma graphJac_ge_one {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : 1 ≤ graphJac φ u := by
  dsimp only [graphJac]
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + ‖fderiv ℝ φ u‖ ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖fderiv ℝ φ u‖])

/-- The graph Jacobian factor is strictly positive everywhere. -/
@[simp] theorem graphJac_pos {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : 0 < graphJac φ u :=
  lt_of_lt_of_le zero_lt_one (graphJac_ge_one φ u)

/-- The normalized positive graph weight is strictly positive everywhere. -/
@[simp] theorem graphWeightB_pos {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) : 0 < graphWeightB φ y :=
  inv_pos.mpr (graphJac_pos φ y.initCoords)

private lemma graphJac_le {n : ℕ} {M : ℝ≥0} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : LipschitzWith M φ) (u : EuclideanSpace ℝ (Fin n)) :
    graphJac φ u ≤ Real.sqrt (1 + (M : ℝ) ^ 2) := by
  dsimp only [graphJac]
  refine Real.sqrt_le_sqrt ?_
  have hle : ‖fderiv ℝ φ u‖ ≤ (M : ℝ) := norm_fderiv_le_of_lipschitz ℝ hφ
  gcongr

theorem graphWeightB_bounds {n : ℕ} {M : ℝ≥0} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : LipschitzWith M φ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    (Real.sqrt (1 + (M : ℝ) ^ 2))⁻¹ ≤ graphWeightB φ y ∧ graphWeightB φ y ≤ 1 := by
  dsimp only [graphWeightB]
  have h1 : 1 ≤ graphJac φ y.initCoords := graphJac_ge_one φ y.initCoords
  have hpos : 0 < graphJac φ y.initCoords := lt_of_lt_of_le zero_lt_one h1
  exact ⟨inv_anti₀ hpos (graphJac_le hφ y.initCoords), inv_le_one_of_one_le₀ h1⟩

theorem abs_graphWeightBk_le_one {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (k : Fin n) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    |graphWeightBk φ k y| ≤ 1 := by
  dsimp only [graphWeightBk]
  have hpos : 0 < graphJac φ y.initCoords :=
    lt_of_lt_of_le zero_lt_one (graphJac_ge_one φ y.initCoords)
  rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  have h1 : |fderiv ℝ φ y.initCoords (EuclideanSpace.single k (1 : ℝ))| ≤
      ‖fderiv ℝ φ y.initCoords‖ := by
    rw [← Real.norm_eq_abs]
    simpa [EuclideanSpace.single, PiLp.norm_single] using
      (fderiv ℝ φ y.initCoords).le_opNorm (EuclideanSpace.single k (1 : ℝ))
  have h2 : ‖fderiv ℝ φ y.initCoords‖ ≤ graphJac φ y.initCoords := by
    dsimp only [graphJac]
    conv_lhs => rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith)
  calc (graphJac φ y.initCoords)⁻¹ *
        |fderiv ℝ φ y.initCoords (EuclideanSpace.single k (1 : ℝ))|
      ≤ (graphJac φ y.initCoords)⁻¹ * graphJac φ y.initCoords :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hpos.le)
    _ = 1 := inv_mul_cancel₀ hpos.ne'

theorem measurable_graphWeightB {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    Measurable (graphWeightB φ) := by
  have hinit : Measurable (EuclideanSpace.initCoords (n := n)) :=
    EuclideanSpace.lipschitzWith_initCoords.continuous.measurable
  have hjac : Measurable (graphJac φ) :=
    ((measurable_const.add (((measurable_fderiv ℝ φ).norm).pow_const 2)).sqrt)
  exact (hjac.comp hinit).inv

theorem measurable_graphWeightBk {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (k : Fin n) :
    Measurable (graphWeightBk φ k) := by
  have hinit : Measurable (EuclideanSpace.initCoords (n := n)) :=
    EuclideanSpace.lipschitzWith_initCoords.continuous.measurable
  have hdk : Measurable (fun u : EuclideanSpace ℝ (Fin n) ↦
      fderiv ℝ φ u (EuclideanSpace.single k 1)) :=
    measurable_fderiv_apply_const ℝ φ (EuclideanSpace.single k 1)
  exact (measurable_graphWeightB φ).mul (hdk.comp hinit)

/-- Global Lipschitz bound for `rieszCoordKernel n j` on `{z | δ ≤ ‖z‖}`. -/
private lemma abs_rieszCoordKernel_sub_le_of_le_norm {n : ℕ} (j : Fin (n + 1)) {δ : ℝ}
    (hδ : 0 < δ) {z₁ z₂ : EuclideanSpace ℝ (Fin (n + 1))}
    (hz₁ : δ ≤ ‖z₁‖) (hz₂ : δ ≤ ‖z₂‖) :
    |rieszCoordKernel n j z₁ - rieszCoordKernel n j z₂| ≤
      (1 + ((n : ℝ) + 1) * (2 : ℝ) ^ (n + 2)) * δ ^ (-((n : ℝ) + 1)) * ‖z₁ - z₂‖ := by
  have h1_pos : 0 < ‖z₁‖ := lt_of_lt_of_le hδ hz₁
  have h2_pos : 0 < ‖z₂‖ := lt_of_lt_of_le hδ hz₂
  rw [rieszCoordKernel_eq_mul, rieszCoordKernel_eq_mul]
  have hsplit : ‖z₁‖ ^ (-(n : ℝ) - 1) * z₁ j - ‖z₂‖ ^ (-(n : ℝ) - 1) * z₂ j =
      ‖z₁‖ ^ (-(n : ℝ) - 1) * (z₁ j - z₂ j) +
        (‖z₁‖ ^ (-(n : ℝ) - 1) - ‖z₂‖ ^ (-(n : ℝ) - 1)) * z₂ j := by ring
  rw [hsplit]
  have hterm1 : |‖z₁‖ ^ (-(n : ℝ) - 1) * (z₁ j - z₂ j)| ≤ δ ^ (-((n : ℝ) + 1)) * ‖z₁ - z₂‖ := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg h1_pos.le _)]
    have hpow : ‖z₁‖ ^ (-(n : ℝ) - 1) ≤ δ ^ (-((n : ℝ) + 1)) := by
      rw [show -(n : ℝ) - 1 = -((n : ℝ) + 1) by ring]
      exact Real.rpow_le_rpow_of_nonpos hδ hz₁ (by linarith)
    have hcoord : |z₁ j - z₂ j| ≤ ‖z₁ - z₂‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z₁ - z₂) j
    exact mul_le_mul hpow hcoord (abs_nonneg _) (Real.rpow_nonneg hδ.le _)
  have hterm2 : |(‖z₁‖ ^ (-(n : ℝ) - 1) - ‖z₂‖ ^ (-(n : ℝ) - 1)) * z₂ j| ≤
      ((n : ℝ) + 1) * (2 : ℝ) ^ (n + 2) * δ ^ (-((n : ℝ) + 1)) * ‖z₁ - z₂‖ := by
    rw [abs_mul]
    have hz₂j : |z₂ j| ≤ ‖z₂‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z₂ j
    have hdiff_le : |‖z₁‖ - ‖z₂‖| ≤ ‖z₁ - z₂‖ := abs_norm_sub_norm_le z₁ z₂
    by_cases hcase : ‖z₂‖ ≤ 2 * ‖z₁‖
    · set a : ℝ := min ‖z₁‖ ‖z₂‖
      set b : ℝ := max ‖z₁‖ ‖z₂‖
      have ha_pos : 0 < a := lt_min h1_pos h2_pos
      have hab : a ≤ b := min_le_max
      have h2a : ‖z₂‖ ≤ 2 * a := by
        dsimp only [a]; rw [mul_min_of_nonneg _ _ zero_le_two]
        exact le_min hcase (by linarith)
      have ha_ge : δ ≤ a := le_min hz₁ hz₂
      have hmvt : |‖z₁‖ ^ (-(n : ℝ) - 1) - ‖z₂‖ ^ (-(n : ℝ) - 1)| ≤
          ((n : ℝ) + 1) * a ^ (-((n : ℝ) + 2)) * |‖z₁‖ - ‖z₂‖| := by
        rcases eq_or_lt_of_le hab with heq | hlt
        · have h12 : ‖z₁‖ = ‖z₂‖ := le_antisymm
            ((le_max_left _ _).trans (heq.symm.trans_le (min_le_right _ _)))
            ((le_max_right _ _).trans (heq.symm.trans_le (min_le_left _ _)))
          simp [h12]
        · have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (-(n : ℝ) - 1)) (Set.Icc a b) :=
            continuousOn_id.rpow_const fun s hs ↦ Or.inl (lt_of_lt_of_le ha_pos hs.1).ne'
          have hderiv : ∀ s ∈ Set.Ioo a b, HasDerivAt (fun t : ℝ ↦ t ^ (-(n : ℝ) - 1))
              ((-(n : ℝ) - 1) * s ^ (-(n : ℝ) - 1 - 1)) s := fun s hs ↦
            Real.hasDerivAt_rpow_const (Or.inl (lt_trans ha_pos hs.1).ne')
          obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ (-(n : ℝ) - 1))
            (fun s ↦ (-(n : ℝ) - 1) * s ^ (-(n : ℝ) - 1 - 1)) hlt hcont hderiv
          have hba : 0 < b - a := sub_pos.mpr hlt
          have hsub_eq : b ^ (-(n : ℝ) - 1) - a ^ (-(n : ℝ) - 1) =
              ((-(n : ℝ) - 1) * c ^ (-(n : ℝ) - 1 - 1)) * (b - a) := by
            rw [hceq, div_mul_cancel₀ _ hba.ne']
          have habs_ab : |‖z₁‖ ^ (-(n : ℝ) - 1) - ‖z₂‖ ^ (-(n : ℝ) - 1)| =
              |b ^ (-(n : ℝ) - 1) - a ^ (-(n : ℝ) - 1)| := by
            dsimp only [a, b]
            rcases le_total ‖z₁‖ ‖z₂‖ with h | h
            · rw [min_eq_left h, max_eq_right h, abs_sub_comm]
            · rw [min_eq_right h, max_eq_left h]
          have hba_eq : b - a = |‖z₁‖ - ‖z₂‖| := by
            dsimp only [a, b]
            rcases le_total ‖z₁‖ ‖z₂‖ with h | h
            · rw [min_eq_left h, max_eq_right h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
            · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
          rw [habs_ab, hsub_eq, abs_mul, abs_mul, abs_of_pos hba, hba_eq,
            abs_of_nonneg (Real.rpow_nonneg (lt_trans ha_pos hc.1).le _),
            show |-(n : ℝ) - 1| = (n : ℝ) + 1 by
              rw [show -(n : ℝ) - 1 = -((n : ℝ) + 1) by ring, abs_neg,
                abs_of_pos (by positivity)]]
          have hc_pow : c ^ (-(n : ℝ) - 1 - 1) ≤ a ^ (-((n : ℝ) + 2)) := by
            rw [show -(n : ℝ) - 1 - 1 = -((n : ℝ) + 2) by ring]
            exact Real.rpow_le_rpow_of_nonpos ha_pos hc.1.le (by linarith)
          gcongr
      have ha_mul : a ^ (-((n : ℝ) + 2)) * ‖z₂‖ ≤ (2 : ℝ) ^ (n + 2) * δ ^ (-((n : ℝ) + 1)) := by
        have hpow_a : a ^ (-((n : ℝ) + 2)) * a = a ^ (-((n : ℝ) + 1)) := by
          conv_lhs => rhs; rw [← Real.rpow_one a]
          rw [← Real.rpow_add ha_pos]; congr 1; ring
        have ha_δ : a ^ (-((n : ℝ) + 1)) ≤ δ ^ (-((n : ℝ) + 1)) :=
          Real.rpow_le_rpow_of_nonpos hδ ha_ge (by linarith)
        have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ (n + 2) := pow_le_pow_right₀ one_le_two (by omega)
        calc a ^ (-((n : ℝ) + 2)) * ‖z₂‖
            ≤ a ^ (-((n : ℝ) + 2)) * (2 * a) := by gcongr
          _ = 2 * (a ^ (-((n : ℝ) + 2)) * a) := by ring
          _ = 2 * a ^ (-((n : ℝ) + 1)) := by rw [hpow_a]
          _ ≤ (2 : ℝ) ^ (n + 2) * δ ^ (-((n : ℝ) + 1)) := by gcongr
      calc |‖z₁‖ ^ (-(n : ℝ) - 1) - ‖z₂‖ ^ (-(n : ℝ) - 1)| * |z₂ j|
          ≤ (((n : ℝ) + 1) * a ^ (-((n : ℝ) + 2)) * |‖z₁‖ - ‖z₂‖|) * ‖z₂‖ :=
            mul_le_mul hmvt hz₂j (abs_nonneg _) (by positivity)
        _ = ((n : ℝ) + 1) * (a ^ (-((n : ℝ) + 2)) * ‖z₂‖) * |‖z₁‖ - ‖z₂‖| := by ring
        _ ≤ ((n : ℝ) + 1) * ((2 : ℝ) ^ (n + 2) * δ ^ (-((n : ℝ) + 1))) * ‖z₁ - z₂‖ := by gcongr
        _ = ((n : ℝ) + 1) * (2 : ℝ) ^ (n + 2) * δ ^ (-((n : ℝ) + 1)) * ‖z₁ - z₂‖ := by ring
    · push Not at hcase
      have hsub_ge : ‖z₂‖ ≤ 2 * |‖z₁‖ - ‖z₂‖| := by
        have h1 : ‖z₂‖ - ‖z₁‖ ≤ |‖z₁‖ - ‖z₂‖| := by
          rw [abs_sub_comm]; exact le_abs_self _
        linarith
      have hpow_le : |‖z₁‖ ^ (-(n : ℝ) - 1) - ‖z₂‖ ^ (-(n : ℝ) - 1)| ≤ δ ^ (-((n : ℝ) + 1)) := by
        have hpos2 : 0 ≤ ‖z₂‖ ^ (-(n : ℝ) - 1) := Real.rpow_nonneg h2_pos.le _
        have hlt2 : ‖z₂‖ ^ (-(n : ℝ) - 1) ≤ ‖z₁‖ ^ (-(n : ℝ) - 1) :=
          Real.rpow_le_rpow_of_nonpos h1_pos (by linarith) (by linarith)
        rw [abs_of_nonneg (sub_nonneg.mpr hlt2)]
        have hle1 : ‖z₁‖ ^ (-(n : ℝ) - 1) ≤ δ ^ (-((n : ℝ) + 1)) := by
          rw [show -(n : ℝ) - 1 = -((n : ℝ) + 1) by ring]
          exact Real.rpow_le_rpow_of_nonpos hδ hz₁ (by linarith)
        linarith
      have hc2 : (2 : ℝ) ≤ ((n : ℝ) + 1) * (2 : ℝ) ^ (n + 2) := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ (n + 2) := pow_le_pow_right₀ one_le_two (by omega)
        nlinarith
      calc |‖z₁‖ ^ (-(n : ℝ) - 1) - ‖z₂‖ ^ (-(n : ℝ) - 1)| * |z₂ j|
          ≤ δ ^ (-((n : ℝ) + 1)) * ‖z₂‖ :=
            mul_le_mul hpow_le hz₂j (abs_nonneg _) (Real.rpow_nonneg hδ.le _)
        _ ≤ δ ^ (-((n : ℝ) + 1)) * (2 * |‖z₁‖ - ‖z₂‖|) := by gcongr
        _ ≤ δ ^ (-((n : ℝ) + 1)) * (2 * ‖z₁ - z₂‖) := by gcongr
        _ = 2 * δ ^ (-((n : ℝ) + 1)) * ‖z₁ - z₂‖ := by ring
        _ ≤ (((n : ℝ) + 1) * (2 : ℝ) ^ (n + 2)) * δ ^ (-((n : ℝ) + 1)) * ‖z₁ - z₂‖ := by gcongr
  calc |‖z₁‖ ^ (-(n : ℝ) - 1) * (z₁ j - z₂ j) +
          (‖z₁‖ ^ (-(n : ℝ) - 1) - ‖z₂‖ ^ (-(n : ℝ) - 1)) * z₂ j|
      ≤ |‖z₁‖ ^ (-(n : ℝ) - 1) * (z₁ j - z₂ j)| +
          |(‖z₁‖ ^ (-(n : ℝ) - 1) - ‖z₂‖ ^ (-(n : ℝ) - 1)) * z₂ j| := abs_add_le _ _
    _ ≤ δ ^ (-((n : ℝ) + 1)) * ‖z₁ - z₂‖ +
          ((n : ℝ) + 1) * (2 : ℝ) ^ (n + 2) * δ ^ (-((n : ℝ) + 1)) * ‖z₁ - z₂‖ :=
        add_le_add hterm1 hterm2
    _ = (1 + ((n : ℝ) + 1) * (2 : ℝ) ^ (n + 2)) * δ ^ (-((n : ℝ) + 1)) * ‖z₁ - z₂‖ := by ring

/-- One-dimensional slice FTC along the coordinate line `t ↦ u₀ + t • e_k`. -/
private lemma integral_line_ftc_zero {n : ℕ} (hn : 1 ≤ n) {M : ℝ≥0}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : LipschitzWith M φ)
    (j : Fin (n + 1)) (k : Fin n) {x : EuclideanSpace ℝ (Fin (n + 1))} {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ u : EuclideanSpace ℝ (Fin n), δ ≤ ‖x - u.snocCoords (φ u)‖)
    (u₀ : EuclideanSpace ℝ (Fin n)) (hu₀k : u₀ k = 0)
    (hdiff_t : ∀ᵐ t : ℝ ∂volume, DifferentiableAt ℝ φ (u₀ + t • EuclideanSpace.single k (1 : ℝ)))
    (hint_t : Integrable (fun t : ℝ ↦
      let u := u₀ + t • EuclideanSpace.single k (1 : ℝ)
      rieszDerivKernel n j k.castSucc (x - u.snocCoords (φ u)) +
        fderiv ℝ φ u (EuclideanSpace.single k 1) *
          rieszDerivKernel n j (Fin.last n) (x - u.snocCoords (φ u))) volume) :
    ∫ t : ℝ, (let u := u₀ + t • EuclideanSpace.single k (1 : ℝ)
      rieszDerivKernel n j k.castSucc (x - u.snocCoords (φ u)) +
        fderiv ℝ φ u (EuclideanSpace.single k 1) *
          rieszDerivKernel n j (Fin.last n) (x - u.snocCoords (φ u))) = 0 := by
  let uLine : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ u₀ + t • EuclideanSpace.single k (1 : ℝ)
  let gLine : ℝ → ℝ := fun t ↦ rieszCoordKernel n j (x - (uLine t).snocCoords (φ (uLine t)))
  have huLine_deriv (t : ℝ) : HasDerivAt uLine (EuclideanSpace.single k (1 : ℝ)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ u₀ + s • EuclideanSpace.single k (1 : ℝ))
        ((1 : ℝ) • EuclideanSpace.single k (1 : ℝ)) t :=
      ((hasDerivAt_id t).smul_const _).const_add u₀
    rwa [one_smul] at h1
  have huLine_lip : LipschitzWith 1 uLine := LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
      Real.norm_eq_abs, show ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 by
        simp [EuclideanSpace.single, PiLp.norm_single], mul_one, Real.dist_eq]
  have hLg : ∃ L : ℝ≥0, LipschitzWith L gLine := by
    set L₁ : ℝ := (1 + ((n : ℝ) + 1) * (2 : ℝ) ^ (n + 2)) * δ ^ (-((n : ℝ) + 1))
    set L₂ : ℝ := Real.sqrt (1 + (M : ℝ) ^ 2)
    refine ⟨Real.toNNReal (L₁ * L₂), LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_⟩
    rw [Real.coe_toNNReal _ (by dsimp only [L₁, L₂]; positivity), Real.dist_eq]
    have h1 := abs_rieszCoordKernel_sub_le_of_le_norm j hδ (hdist (uLine t₁)) (hdist (uLine t₂))
    have hsub : ‖(x - (uLine t₁).snocCoords (φ (uLine t₁))) -
        (x - (uLine t₂).snocCoords (φ (uLine t₂)))‖ =
        dist ((uLine t₁).snocCoords (φ (uLine t₁))) ((uLine t₂).snocCoords (φ (uLine t₂))) := by
      rw [sub_sub_sub_cancel_left, norm_sub_rev, dist_eq_norm]
    have h2 : dist ((uLine t₁).snocCoords (φ (uLine t₁)))
          ((uLine t₂).snocCoords (φ (uLine t₂))) ≤ L₂ * dist t₁ t₂ := by
      have hs := (EuclideanSpace.lipschitzWith_snocCoords hφ).dist_le_mul (uLine t₁) (uLine t₂)
      rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)] at hs
      have hu := huLine_lip.dist_le_mul t₁ t₂
      rw [NNReal.coe_one, one_mul] at hu
      exact hs.trans (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _))
    calc |gLine t₁ - gLine t₂|
        ≤ L₁ * dist ((uLine t₁).snocCoords (φ (uLine t₁)))
            ((uLine t₂).snocCoords (φ (uLine t₂))) := by rwa [hsub] at h1
      _ ≤ L₁ * (L₂ * dist t₁ t₂) := by gcongr
      _ = L₁ * L₂ * dist t₁ t₂ := by ring
  obtain ⟨Lg, hLg⟩ := hLg
  have hderiv_ae : ∀ᵐ t : ℝ ∂volume, deriv gLine t =
      -(rieszDerivKernel n j k.castSucc (x - (uLine t).snocCoords (φ (uLine t))) +
        fderiv ℝ φ (uLine t) (EuclideanSpace.single k 1) *
          rieszDerivKernel n j (Fin.last n) (x - (uLine t).snocCoords (φ (uLine t)))) := by
    filter_upwards [hdiff_t] with t ht_diff
    have hφt : HasDerivAt (fun s : ℝ ↦ φ (uLine s))
        (fderiv ℝ φ (uLine t) (EuclideanSpace.single k 1)) t :=
      ht_diff.hasFDerivAt.comp_hasDerivAt t (huLine_deriv t)
    let hcle := (EuclideanSpace.snocCoordsLinearEquiv (n := n)).toContinuousLinearEquiv
    have hΦt : HasDerivAt (fun s : ℝ ↦ (uLine s).snocCoords (φ (uLine s)))
        ((EuclideanSpace.single k (1 : ℝ)).snocCoords
          (fderiv ℝ φ (uLine t) (EuclideanSpace.single k 1))) t := by
      simpa [hcle, Function.comp_def] using
        hcle.hasFDerivAt.comp_hasDerivAt t (HasDerivAt.prodMk (huLine_deriv t) hφt)
    have hne : x - (uLine t).snocCoords (φ (uLine t)) ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le hδ (hdist (uLine t)))
    have hg_d : HasDerivAt gLine
        ((fderiv ℝ (rieszCoordKernel n j) (x - (uLine t).snocCoords (φ (uLine t))))
          (0 - (EuclideanSpace.single k (1 : ℝ)).snocCoords
            (fderiv ℝ φ (uLine t) (EuclideanSpace.single k 1)))) t := by
      simpa only [gLine, Function.comp_def, Pi.sub_apply] using
        ((hasFDerivAt_rieszCoordKernel j hne).differentiableAt.hasFDerivAt).comp_hasDerivAt
          t ((hasDerivAt_const t x).sub hΦt)
    have hvec : (EuclideanSpace.single k (1 : ℝ)).snocCoords
          (fderiv ℝ φ (uLine t) (EuclideanSpace.single k 1)) =
        EuclideanSpace.single k.castSucc (1 : ℝ) +
          fderiv ℝ φ (uLine t) (EuclideanSpace.single k 1) •
            EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
      ext i
      refine Fin.lastCases ?_ (fun r ↦ ?_) i
      · simp [EuclideanSpace.snocCoords_last, EuclideanSpace.single, Fin.castSucc_ne_last]
      · simp [EuclideanSpace.snocCoords_castSucc, EuclideanSpace.single, PiLp.single_apply,
          Fin.castSucc_ne_last]
    rw [hg_d.deriv, zero_sub, map_neg, hvec, map_add, map_smul, smul_eq_mul,
      ← rieszDerivKernel_def, ← rieszDerivKernel_def]
  have huLine_k (t : ℝ) : (uLine t).snocCoords (φ (uLine t)) k.castSucc = t := by
    rw [EuclideanSpace.snocCoords_castSucc]
    simp [uLine, hu₀k, EuclideanSpace.single]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  have hg_top : Tendsto gLine atTop (𝓝 0) := by
    refine squeeze_zero_norm
      (a := fun t : ℝ ↦ ‖x - (uLine t).snocCoords (φ (uLine t))‖ ^ (-(n : ℝ)))
      (fun t ↦ ?_) ?_
    · rw [Real.norm_eq_abs]
      exact abs_rieszCoordKernel_le j (x - (uLine t).snocCoords (φ (uLine t)))
    · refine (tendsto_rpow_neg_atTop hn_pos).comp (tendsto_atTop_mono (fun t ↦ ?_)
        (tendsto_id.atTop_add (tendsto_const_nhds (x := -x k.castSucc))))
      have h2 : |x k.castSucc - t| ≤ ‖x - (uLine t).snocCoords (φ (uLine t))‖ := by
        simpa [Real.norm_eq_abs, huLine_k t] using
          PiLp.norm_apply_le (x - (uLine t).snocCoords (φ (uLine t))) k.castSucc
      have h1 : t - x k.castSucc ≤ |x k.castSucc - t| := by
        rw [abs_sub_comm]; exact le_abs_self _
      dsimp only [id]; linarith
  have hg_bot : Tendsto gLine atBot (𝓝 0) := by
    refine squeeze_zero_norm
      (a := fun t : ℝ ↦ ‖x - (uLine t).snocCoords (φ (uLine t))‖ ^ (-(n : ℝ)))
      (fun t ↦ ?_) ?_
    · rw [Real.norm_eq_abs]
      exact abs_rieszCoordKernel_le j (x - (uLine t).snocCoords (φ (uLine t)))
    · refine (tendsto_rpow_neg_atTop hn_pos).comp (tendsto_atTop_mono (fun t ↦ ?_)
        (tendsto_neg_atBot_atTop.atTop_add (tendsto_const_nhds (x := x k.castSucc))))
      have h2 : |x k.castSucc - t| ≤ ‖x - (uLine t).snocCoords (φ (uLine t))‖ := by
        simpa [Real.norm_eq_abs, huLine_k t] using
          PiLp.norm_apply_le (x - (uLine t).snocCoords (φ (uLine t))) k.castSucc
      have h1 : x k.castSucc - t ≤ |x k.castSucc - t| := le_abs_self _
      linarith
  have hftc (R : ℝ) : ∫ t in (-R)..R, (let u := uLine t
      rieszDerivKernel n j k.castSucc (x - u.snocCoords (φ u)) +
        fderiv ℝ φ u (EuclideanSpace.single k 1) *
          rieszDerivKernel n j (Fin.last n) (x - u.snocCoords (φ u))) = gLine (-R) - gLine R := by
    have hac : AbsolutelyContinuousOnInterval gLine (-R) R :=
      (hLg.lipschitzOnWith (s := Set.uIcc (-R) R)).absolutelyContinuousOnInterval
    have hcongr : ∫ t in (-R)..R, deriv gLine t =
        ∫ t in (-R)..R, -(rieszDerivKernel n j k.castSucc (x - (uLine t).snocCoords (φ (uLine t))) +
          fderiv ℝ φ (uLine t) (EuclideanSpace.single k 1) *
            rieszDerivKernel n j (Fin.last n) (x - (uLine t).snocCoords (φ (uLine t)))) :=
      intervalIntegral.integral_congr_ae (hderiv_ae.mono fun t ht _ ↦ ht)
    rw [hac.integral_deriv_eq_sub, intervalIntegral.integral_neg] at hcongr
    linarith
  have htend1 := intervalIntegral_tendsto_integral hint_t tendsto_neg_atTop_atBot tendsto_id
  have htend2 : Tendsto (fun R : ℝ ↦ gLine (-R) - gLine R) atTop (𝓝 0) := by
    simpa [sub_self] using (hg_bot.comp tendsto_neg_atTop_atBot).sub hg_top
  exact tendsto_nhds_unique htend1 (htend2.congr fun R ↦ (hftc R).symm)

/-- Vanishing of the tangential divergence integral over $\mathbb{R}^n$ via Fubini and 1D FTC. -/
private lemma integral_graph_tangential_eq_zero {n : ℕ} (hn : 1 ≤ n) {M : ℝ≥0}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : LipschitzWith M φ)
    (j : Fin (n + 1)) (k : Fin n) {x : EuclideanSpace ℝ (Fin (n + 1))} {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ u : EuclideanSpace ℝ (Fin n), δ ≤ ‖x - u.snocCoords (φ u)‖)
    (hF_int : Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦
      rieszDerivKernel n j k.castSucc (x - u.snocCoords (φ u)) +
        fderiv ℝ φ u (EuclideanSpace.single k 1) *
          rieszDerivKernel n j (Fin.last n) (x - u.snocCoords (φ u))) volume) :
    ∫ u : EuclideanSpace ℝ (Fin n),
      (rieszDerivKernel n j k.castSucc (x - u.snocCoords (φ u)) +
        fderiv ℝ φ u (EuclideanSpace.single k 1) *
          rieszDerivKernel n j (Fin.last n) (x - u.snocCoords (φ u))) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun u ↦
    rieszDerivKernel (m + 1) j k.castSucc (x - u.snocCoords (φ u)) +
      fderiv ℝ φ u (EuclideanSpace.single k 1) *
        rieszDerivKernel (m + 1) j (Fin.last (m + 1)) (x - u.snocCoords (φ u))
  let e1 := (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm
  let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k
  let e : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × (Fin m → ℝ) := e1.trans e2
  have he_mp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k)
  let G : ℝ × (Fin m → ℝ) → ℝ := fun p ↦ F (e.symm p)
  have hG_int : Integrable G (volume.prod volume) :=
    (he_mp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF_int
  have hdiff_ae_prod : ∀ᵐ p : ℝ × (Fin m → ℝ) ∂(volume.prod volume),
      DifferentiableAt ℝ φ (e.symm p) :=
    he_mp.symm.quasiMeasurePreserving.ae hφ.ae_differentiableAt_of_real
  have hdiff_ae_slice : ∀ᵐ y' : Fin m → ℝ ∂volume,
      ∀ᵐ t : ℝ ∂volume, DifferentiableAt ℝ φ (e.symm (t, y')) :=
    Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hdiff_ae_prod)
  have hslice_zero : ∀ᵐ y' : Fin m → ℝ ∂volume, ∫ t : ℝ, G (t, y') = 0 := by
    filter_upwards [hdiff_ae_slice, hG_int.prod_left_ae] with y' hdiff_t hint_t
    let u₀ : EuclideanSpace ℝ (Fin (m + 1)) := e.symm (0, y')
    have hu_eq (t : ℝ) : e.symm (t, y') = u₀ + t • EuclideanSpace.single k (1 : ℝ) := by
      ext i
      simp only [u₀, e, e1, e2, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
        MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp,
        MeasurableEquiv.piFinSuccAbove_symm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.single, PiLp.single_apply, WithLp.ofLp_toLp]
      by_cases hi : i = k
      · subst hi; simp [Fin.insertNth_apply_same]
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
        simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
    have hu₀k : u₀ k = 0 := by
      simp [u₀, e, e1, e2, Fin.insertNth_apply_same]
    have hdiff_t' : ∀ᵐ t : ℝ ∂volume,
        DifferentiableAt ℝ φ (u₀ + t • EuclideanSpace.single k (1 : ℝ)) :=
      hdiff_t.mono fun t ht ↦ by rwa [← hu_eq t]
    have hint_t' : Integrable (fun t : ℝ ↦
        F (u₀ + t • EuclideanSpace.single k (1 : ℝ))) volume := by
      simpa only [G, hu_eq] using hint_t
    have h0 := integral_line_ftc_zero hn hφ j k hδ hdist u₀ hu₀k hdiff_t' hint_t'
    simpa only [G, F, hu_eq] using h0
  have h1 : ∫ u : EuclideanSpace ℝ (Fin (m + 1)), F u =
      ∫ p : ℝ × (Fin m → ℝ), G p ∂(volume.prod volume) :=
    (he_mp.symm.integral_comp e.symm.measurableEmbedding F).symm
  rw [h1, integral_prod_symm G hG_int]
  exact integral_eq_zero_of_ae hslice_zero

/-- Exact tangential FTC identity on an unrotated $M$-Lipschitz graph:
$\Theta_{j, k}(b)(x) + \Theta_{j, n}(b_k)(x) = 0$ for every $x \in \Gamma^c$,
$j \in \mathrm{Fin}(n+1)$, and $k \in \mathrm{Fin}\; n$. -/
theorem rieszTheta_graphWeightB_add_graphWeightBk_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {M : ℝ≥0} {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : LipschitzWith M φ)
    (j : Fin (n + 1)) (k : Fin n) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ (Set.range fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords (φ u))ᶜ) :
    rieszTheta n j k.castSucc
        (Set.range fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords (φ u))
        (graphWeightB φ) x +
      rieszTheta n j (Fin.last n)
        (Set.range fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords (φ u))
        (graphWeightBk φ k) x = 0 := by
  set Γ : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    Set.range fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords (φ u)
  have hΓ_adr : IsADRegularSetWith n (lipschitzGraphADRConst n M) Γ :=
    (isRotatedLipschitzGraphWith_range_snocCoords hφ).isADRegularSetWith
  have ht_pos : 0 < Metric.infDist x Γ :=
    (hΓ_adr.isClosed.notMem_iff_infDist_pos hΓ_adr.nonempty).mp hx
  have hint_b : IntegrableOn (fun y ↦ rieszDerivKernel n j k.castSucc (x - y) *
      graphWeightB φ y) Γ μH[n] := by
    refine (hΓ_adr.integrableOn_rieszDerivKernel hn j k.castSucc hx).norm.mono'
      ((hΓ_adr.integrableOn_rieszDerivKernel hn j k.castSucc hx).aestronglyMeasurable.mul
        (measurable_graphWeightB φ).aestronglyMeasurable) ?_
    filter_upwards with y
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg
      (lt_of_lt_of_le (by positivity) (graphWeightB_bounds hφ y).1).le]
    exact mul_le_of_le_one_right (abs_nonneg _) (graphWeightB_bounds hφ y).2
  have hint_bk : IntegrableOn (fun y ↦ rieszDerivKernel n j (Fin.last n) (x - y) *
      graphWeightBk φ k y) Γ μH[n] := by
    refine (hΓ_adr.integrableOn_rieszDerivKernel hn j (Fin.last n) hx).norm.mono'
      ((hΓ_adr.integrableOn_rieszDerivKernel hn j (Fin.last n) hx).aestronglyMeasurable.mul
        (measurable_graphWeightBk φ k).aestronglyMeasurable) ?_
    filter_upwards with y
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_graphWeightBk_le_one φ k y)
  have hF_eq : (fun u : EuclideanSpace ℝ (Fin n) ↦
      Real.sqrt (1 + ‖fderiv ℝ φ u‖ ^ 2) *
        (rieszDerivKernel n j k.castSucc (x - u.snocCoords (φ u)) *
            graphWeightB φ (u.snocCoords (φ u)) +
          rieszDerivKernel n j (Fin.last n) (x - u.snocCoords (φ u)) *
            graphWeightBk φ k (u.snocCoords (φ u)))) =
      fun u ↦ rieszDerivKernel n j k.castSucc (x - u.snocCoords (φ u)) +
        fderiv ℝ φ u (EuclideanSpace.single k 1) *
          rieszDerivKernel n j (Fin.last n) (x - u.snocCoords (φ u)) := by
    ext u
    dsimp only [graphWeightB, graphWeightBk]
    rw [EuclideanSpace.initCoords_snocCoords]
    have hjpos : 0 < graphJac φ u := lt_of_lt_of_le zero_lt_one (graphJac_ge_one φ u)
    change graphJac φ u * _ = _
    have hmul : graphJac φ u * (graphJac φ u)⁻¹ = 1 := mul_inv_cancel₀ hjpos.ne'
    calc graphJac φ u *
          (rieszDerivKernel n j k.castSucc (x - u.snocCoords (φ u)) * (graphJac φ u)⁻¹ +
            rieszDerivKernel n j (Fin.last n) (x - u.snocCoords (φ u)) *
              ((graphJac φ u)⁻¹ * fderiv ℝ φ u (EuclideanSpace.single k 1)))
        = (graphJac φ u * (graphJac φ u)⁻¹) *
            rieszDerivKernel n j k.castSucc (x - u.snocCoords (φ u)) +
          (graphJac φ u * (graphJac φ u)⁻¹) *
            (fderiv ℝ φ u (EuclideanSpace.single k 1) *
              rieszDerivKernel n j (Fin.last n) (x - u.snocCoords (φ u))) := by ring
      _ = _ := by rw [hmul, one_mul, one_mul]
  have hF_int : Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦
      rieszDerivKernel n j k.castSucc (x - u.snocCoords (φ u)) +
        fderiv ℝ φ u (EuclideanSpace.single k 1) *
          rieszDerivKernel n j (Fin.last n) (x - u.snocCoords (φ u))) volume := by
    rw [← hF_eq]
    exact (integrableOn_unrotated_graph_iff hφ _).mp (hint_b.add hint_bk)
  have hdist : ∀ u : EuclideanSpace ℝ (Fin n), Metric.infDist x Γ ≤ ‖x - u.snocCoords (φ u)‖ :=
    fun u ↦ by rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem ⟨u, rfl⟩
  have hF_zero := integral_graph_tangential_eq_zero hn hφ j k ht_pos hdist hF_int
  set c : ℝ≥0 := Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[n]
  have hc_pos : (0 : ℝ) < (c : ℝ) :=
    NNReal.coe_pos.mpr
      (pos_iff_ne_zero.mpr (Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero n))
  have harea := integral_unrotated_graph_eq hφ (fun y ↦
    rieszDerivKernel n j k.castSucc (x - y) * graphWeightB φ y +
      rieszDerivKernel n j (Fin.last n) (x - y) * graphWeightBk φ k y)
  rw [hF_eq, hF_zero, integral_add hint_b hint_bk] at harea
  have hsum_zero : (∫ y in Γ, rieszDerivKernel n j k.castSucc (x - y) *
        graphWeightB φ y ∂μH[n]) +
      (∫ y in Γ, rieszDerivKernel n j (Fin.last n) (x - y) *
        graphWeightBk φ k y ∂μH[n]) = 0 :=
    (mul_eq_zero.mp harea).resolve_left hc_pos.ne'
  rw [rieszTheta_def, rieszTheta_def, ← mul_add, hsum_zero, mul_zero]

end MeasureTheory
