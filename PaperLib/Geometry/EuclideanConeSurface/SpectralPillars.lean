module

public import PaperLib.Geometry.Complex.MarkedSurface
public import PaperLib.Geometry.EuclideanConeSurface.ConicalMetric
public import Mathlib.Analysis.Complex.Trigonometric

import PaperLib.Analysis.CoronaCauchyBeltrami.SmoothPotential
import PaperLib.Geometry.Euclidean.ConeSurface.SphereMarkedSurface
import PaperLib.Geometry.Euclidean.ConeSurface.VerlindeUniqueness
import PaperLib.Topology.Surface.EulerGenus
import all PaperLib.Geometry.EuclideanConeSurface.ConicalMetric

/-!
# Spectral and Potential-Theoretic Properties of Conical Riemann Surfaces

This module proves foundational geometric, potential-theoretic, and spectral properties of
conformal conical metrics and marked Riemann surfaces entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`): Troyanov's uniqueness theorem for flat
smooth-conical conformal metrics (together with uniqueness of their Friedrichs spectral zeta
function and regularized value at `s = 1`), Gauss--Bonnet obstructions and curvature sharpness
counterexamples, harmonic-kernel lower bounds for the Friedrichs Laplacian on smooth compact
surfaces (including disconnectedness sharpness), cotangent boundary-parameter asymptotics, and
genus-`0` `MarkedRiemannSurface` realizations, homothety scaling laws, and positive-genus
holomorphic `1`-form nonvanishing.

## Main definitions

- `PaperLib.ConicalSurface.IsEquiangularPiTetrahedronMetric`: predicate characterizing a flat
  smooth-conical metric on `OnePoint ℂ` having `4` conical singularities of angle `π`.

## Main results

- `PaperLib.ConicalSurface.gaussBonnet_flat_genus_one_empty_cones`,
  `PaperLib.ConicalSurface.not_exists_conicalMetric_of_coneOrder_le_neg_one`,
  `PaperLib.ConicalSurface.not_exists_genus_zero_two_cone_points_flat_divisor`,
  `PaperLib.ConicalSurface.isFlatNearCones_of_coneSet_empty`,
  `PaperLib.ConicalSurface.nonflat_conical_factor_smooth_and_pos_curvature`: flat divisor
  obstructions and smoothness/flatness sharpness counterexamples.
- `PaperLib.ConicalSurface.troyanov_metric_unique`,
  `PaperLib.ConicalSurface.troyanov_regZetaOne_unique`: Troyanov uniqueness of smooth-conical flat
  conformal metrics of prescribed divisor and area, and consequent uniqueness of `spectralZeta` and
  `regZetaOne`.
- `PaperLib.ConicalSurface.isEquiangularPiTetrahedronMetric_iff`: unfolding characterization of
  equiangular-`π` tetrahedron metrics on `OnePoint ℂ`.
- `PaperLib.ConicalSurface.one_le_friedrichsLaplacian_eigenMultiplicity_zero_of_coneSet_empty`,
  `PaperLib.ConicalSurface.two_le_friedrichsLaplacian_eigenMultiplicity_zero_of_isClopen`:
  harmonic-kernel lower bounds for the Friedrichs Laplacian on compact smooth conformal surfaces
  and connectedness sharpness via clopen decompositions.
- `PaperLib.ConicalSurface.tendsto_abs_cot_nhdsNE_zero`,
  `PaperLib.ConicalSurface.exists_sin_ne_zero_cot_eq`: divergence of `|cot α|` as `α → 0` and
  surjectivity of `cot` on `{α | sin α ≠ 0}`.
- `PaperLib.ConicalSurface.fay_markedRiemannSurface_exists_genus_zero`,
  `PaperLib.ConicalSurface.markedRiemannSurface_genus_zero_bergman_and_quad_zero`,
  `PaperLib.ConicalSurface.markedRiemannSurface_verlindePhi_scale`,
  `PaperLib.ConicalSurface.not_exists_markedRiemannSurface_zero_abelForm`: genus-`0` marked
  Riemann surface realization, Bergman/Abel vanishing, Verlinde potential homothety scaling, and
  positive-genus normalized `1`-form nonvanishing.

## References

- M. Troyanov, *Les surfaces euclidiennes à singularités coniques*, L'Enseignement Mathématique (2)
  **32** (1986), 79--94.
- J. D. Fay, *Theta Functions on Riemann Surfaces*, Lecture Notes in Mathematics, Vol. 352,
  Springer (1973).
- J. D. Fay, *Kernel Functions, Analytic Torsion, and Moduli Spaces*, Memoirs of the American
  Mathematical Society, Vol. 96, No. 464 (1992).
- E. Verlinde and H. Verlinde, *Chiral bosonization, determinants and the string partition
  function*, Nuclear Phys. B **288** (1987), 357--396.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric PaperLib.RiemannSurface Set Topology
open scoped ENNReal InnerProductSpace Interval Manifold

namespace PaperLib.ConicalSurface

/-! ### Unconditional Base Cases and Hypothesis-Sharpness Counterexamples -/

/-- **Unconditional genus-`1` flat Gauss--Bonnet base case**: when `TauCeti.surfaceGenus X = 1`,
the empty conical divisor (`S = ∅`, `b = 0`) satisfies `-1 < b p` everywhere and the Troyanov
balance `∑_{p ∈ S} b p = 2 g - 2`. -/
theorem gaussBonnet_flat_genus_one_empty_cones {X : Type} [TopologicalSpace X]
    (hg : TauCeti.surfaceGenus X = 1) :
    (∀ _ : X, (-1 : ℝ) < (0 : ℝ)) ∧
      (∑ _ ∈ (∅ : Finset X), (0 : ℝ)) = 2 * (TauCeti.surfaceGenus X : ℝ) - 2 := by
  refine ⟨fun _ ↦ by norm_num, ?_⟩
  rw [hg]
  norm_num

/-- **Hypothesis-sharpness counterexample for `b p > -1`**: if `b p₀ ≤ -1` at some point `p₀ : X`,
no `ConicalConformalMetric X` can have cone-order function `b`. -/
theorem not_exists_conicalMetric_of_coneOrder_le_neg_one {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] {b : X → ℝ} {p₀ : X} (hp₀ : b p₀ ≤ -1) :
    ¬ ∃ g : ConicalConformalMetric X, g.coneOrder = b := by
  rintro ⟨g, rfl⟩
  linarith [g.coneOrder_gt_neg_one p₀]

/-- **Hypothesis-sharpness obstruction on genus-`0` surfaces with at most two cone points**: when
`TauCeti.surfaceGenus X = 0` and `-1 < b p` for all `p ∈ S`, no finite set `S : Finset X` with
`S.card ≤ 2` can satisfy the flat Gauss--Bonnet divisor sum `∑_{p ∈ S} b p = 2 g - 2`. -/
theorem not_exists_genus_zero_two_cone_points_flat_divisor {X : Type} [TopologicalSpace X]
    (hg : TauCeti.surfaceGenus X = 0) (S : Finset X) (hcard : S.card ≤ 2)
    {b : X → ℝ} (hb : ∀ p ∈ S, -1 < b p) :
    ∑ p ∈ S, b p ≠ 2 * (TauCeti.surfaceGenus X : ℝ) - 2 := by
  rw [hg]
  intro hsum
  have hgt : -(S.card : ℝ) ≤ ∑ p ∈ S, b p := by
    calc -(S.card : ℝ)
        = ∑ _ ∈ S, (-1 : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S, b p := Finset.sum_le_sum fun p hp ↦ (hb p hp).le
  rcases eq_or_lt_of_le hgt with heq | hstrict
  · rcases S.eq_empty_or_nonempty with rfl | hne
    · norm_num at hsum
    · have hex : ∃ p ∈ S, (-1 : ℝ) < b p := by
        obtain ⟨p, hp⟩ := hne
        exact ⟨p, hp, hb p hp⟩
      have hlt : ∑ _ ∈ S, (-1 : ℝ) < ∑ p ∈ S, b p :=
        Finset.sum_lt_sum (fun p hp ↦ (hb p hp).le) hex
      simp only [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one] at hlt
      linarith
  · simp only [Nat.cast_zero, mul_zero, zero_sub] at hsum
    have hle : (S.card : ℝ) ≤ 2 := by exact_mod_cast hcard
    linarith

/-- Every smooth conformal metric (`coneSet = ∅`) automatically satisfies `IsFlatNearCones`. -/
theorem isFlatNearCones_of_coneSet_empty {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] {g : ConicalConformalMetric X} (hcone : g.coneSet = ∅) :
    g.IsFlatNearCones := fun p hp ↦ (Finset.notMem_empty p (hcone ▸ hp)).elim

/-! ### Troyanov Uniqueness for Flat Smooth-Conical Conformal Metrics -/

private lemma isOpen_preimage_inter_target {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X ℂ) {U : Set X} (hU : IsOpen U) :
    IsOpen (e.symm ⁻¹' U ∩ e.target) := by
  rw [Set.inter_comm]
  exact e.continuousOn_symm.isOpen_inter_preimage e.open_target hU

private lemma transition_analyticOnNhd {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {e₁ e₂ : OpenPartialHomeomorph X ℂ}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) :
    AnalyticOnNhd ℂ (e₂ ∘ e₁.symm) (e₁.symm ⁻¹' e₂.source ∩ e₁.target) := by
  have hmem := (IsManifold.compatible_of_mem_maximalAtlas he₁ he₂).1
  dsimp [contDiffPregroupoid] at hmem
  have hc : ContDiffOn ℂ 1 (e₂ ∘ e₁.symm) (e₁.symm ⁻¹' e₂.source ∩ e₁.target) := by
    simpa [ContDiffOn, Set.inter_comm, OpenPartialHomeomorph.trans_source, e₁.symm_source]
      using hmem
  exact (hc.differentiableOn one_ne_zero).analyticOnNhd
    (isOpen_preimage_inter_target e₁ e₂.open_source)

private lemma transition_analyticAt {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {e₁ e₂ : OpenPartialHomeomorph X ℂ}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    {p : X} (hp₁ : p ∈ e₁.source) (hp₂ : p ∈ e₂.source) : AnalyticAt ℂ (e₂ ∘ e₁.symm) (e₁ p) :=
  transition_analyticOnNhd he₁ he₂ (e₁ p)
    ⟨by rw [mem_preimage, e₁.left_inv hp₁]; exact hp₂, e₁.map_source hp₁⟩

private lemma deriv_transition_ne_zero {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {e₁ e₂ : OpenPartialHomeomorph X ℂ}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    {p : X} (hp₁ : p ∈ e₁.source) (hp₂ : p ∈ e₂.source) : deriv (e₂ ∘ e₁.symm) (e₁ p) ≠ 0 := by
  have hf : DifferentiableAt ℂ (e₂ ∘ e₁.symm) (e₁ p) :=
    (transition_analyticAt he₁ he₂ hp₁ hp₂).differentiableAt
  have hg : DifferentiableAt ℂ (e₁ ∘ e₂.symm) (e₂ p) :=
    (transition_analyticAt he₂ he₁ hp₂ hp₁).differentiableAt
  have hmem : e₁ p ∈ e₁.symm ⁻¹' e₂.source ∩ e₁.target :=
    ⟨by rw [mem_preimage, e₁.left_inv hp₁]; exact hp₂, e₁.map_source hp₁⟩
  have hid : (e₁ ∘ e₂.symm) ∘ (e₂ ∘ e₁.symm) =ᶠ[𝓝 (e₁ p)] id := by
    filter_upwards [(isOpen_preimage_inter_target e₁ e₂.open_source).mem_nhds hmem] with z hz
    change e₁ (e₂.symm (e₂ (e₁.symm z))) = z
    rw [e₂.left_inv hz.1, e₁.right_inv hz.2]
  have heq : (e₂ ∘ e₁.symm) (e₁ p) = e₂ p := by
    change e₂ (e₁.symm (e₁ p)) = e₂ p; rw [e₁.left_inv hp₁]
  have hcomp := (by rw [← heq] at hg; exact hg.hasDerivAt.comp (e₁ p) hf.hasDerivAt)
  rw [heq] at hcomp
  have h1 : deriv (e₁ ∘ e₂.symm) (e₂ p) * deriv (e₂ ∘ e₁.symm) (e₁ p) = 1 := by
    rw [← hcomp.deriv, hid.deriv_eq, deriv_id (e₁ p)]
  exact right_ne_zero_of_mul_eq_one h1

private lemma contDiffAt_norm_of_analyticAt {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hfz : f z ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) (fun w ↦ ‖f w‖) z := by
  have hnsq (w : ℂ) : (f w).re ^ 2 + (f w).im ^ 2 = ‖f w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hfs : ContDiffAt ℝ (⊤ : ℕ∞) f z := (hf.contDiffAt.restrict_scalars ℝ).of_le le_top
  have hsq : ContDiffAt ℝ (⊤ : ℕ∞) (fun w ↦ (f w).re ^ 2 + (f w).im ^ 2) z :=
    ((Complex.reCLM.contDiff.contDiffAt.comp z hfs).pow 2).add
      ((Complex.imCLM.contDiff.contDiffAt.comp z hfs).pow 2)
  have hnz : (f z).re ^ 2 + (f z).im ^ 2 ≠ 0 := by
    rw [hnsq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hfz)
  refine ((Real.contDiffAt_sqrt hnz).comp z hsq).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ ?_)
  dsimp only [Function.comp_def]; rw [hnsq w, Real.sqrt_sq (norm_nonneg _)]

private lemma contDiffAt_log_norm_of_analyticAt {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hfz : f z ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) (fun w ↦ Real.log ‖f w‖) z :=
  (contDiffAt_norm_of_analyticAt hf hfz).log (norm_ne_zero_iff.mpr hfz)

private lemma chartRho_contDiffAt {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] (g : ConicalConformalMetric X) (hg : g.IsSmoothConicalMetric)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    {p : X} (hp : p ∈ e.source) (hpC : p ∉ g.coneSet) :
    ContDiffAt ℝ (⊤ : ℕ∞) (g.chartRho e) (e p) := by
  obtain ⟨r, e₀, φ, hr, he₀, hp₀, hep₀, htg₀, _, hφ_sm, _, heq₀, h0₀⟩ := hg p
  have hφ_eq : ∀ z ∈ Metric.ball (0 : ℂ) r, g.chartRho e₀ z = φ z := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; exact h0₀ hpC
    · have h := heq₀ z hz hz0
      rwa [g.coneOrder_eq_zero_of_not_mem hpC, Real.rpow_zero, one_mul] at h
  let tr : ℂ → ℂ := e₀ ∘ e.symm
  have htr_an : AnalyticAt ℂ tr (e p) := transition_analyticAt he he₀ hp hp₀
  have htr_der_ne : deriv tr (e p) ≠ 0 := deriv_transition_ne_zero he he₀ hp hp₀
  have hinv_norm : ContDiffAt ℝ (⊤ : ℕ∞) (fun w ↦ ‖deriv tr w‖⁻¹) (e p) :=
    (contDiffAt_inv ℝ (norm_ne_zero_iff.mpr htr_der_ne)).comp (e p)
      (contDiffAt_norm_of_analyticAt htr_an.deriv htr_der_ne)
  have hφ_at : ContDiffAt ℝ (⊤ : ℕ∞) φ (tr (e p)) := by
    have h0 : tr (e p) = 0 := by dsimp [tr]; rw [e.left_inv hp, hep₀]
    rw [h0]; exact hφ_sm.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hprod : ContDiffAt ℝ (⊤ : ℕ∞) (fun w ↦ ‖deriv tr w‖⁻¹ * φ (tr w)) (e p) :=
    hinv_norm.mul (hφ_at.comp (e p) ((htr_an.contDiffAt.restrict_scalars ℝ).of_le le_top))
  refine hprod.congr_of_eventuallyEq ?_
  have hmem_tr : e p ∈ e.symm ⁻¹' e₀.source ∩ e.target :=
    ⟨by rw [mem_preimage, e.left_inv hp]; exact hp₀, e.map_source hp⟩
  have hmem_cone : e p ∈ e.symm ⁻¹' (g.coneSet : Set X)ᶜ ∩ e.target :=
    ⟨by rw [mem_preimage, e.left_inv hp]; exact hpC, e.map_source hp⟩
  filter_upwards [(isOpen_preimage_inter_target e e₀.open_source).mem_nhds hmem_tr,
    (isOpen_preimage_inter_target e g.isClosed_coneSet.isOpen_compl).mem_nhds hmem_cone,
    htr_an.deriv.continuousAt.eventually_ne htr_der_ne] with w hw_tr hw_cone hw_der
  have hcc := g.chartRho_coord_change e he e₀ he₀ (e.symm w)
    ⟨e.map_target hw_tr.2, hw_tr.1⟩ hw_cone.1
  rw [e.right_inv hw_tr.2] at hcc
  have hw_ball : tr w ∈ Metric.ball (0 : ℂ) r := by rw [← htg₀]; exact e₀.map_source hw_tr.1
  change g.chartRho e w = ‖deriv tr w‖⁻¹ * φ (tr w)
  rw [← hφ_eq (tr w) hw_ball]
  change g.chartRho e w = ‖deriv tr w‖⁻¹ * g.chartRho e₀ (e₀ (e.symm w))
  rw [hcc, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hw_der)]

private lemma areaMeasure_eq_smul_of_chartRho_eq_mul {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    {g₁ g₂ : ConicalConformalMetric X} (hcone : g₁.coneSet = g₂.coneSet)
    {lam : ℝ} (hlam : 0 < lam)
    (hrho : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X, ∀ x ∈ e.source,
      x ∉ g₁.coneSet → g₁.chartRho e (e x) = lam * g₂.chartRho e (e x)) :
    g₁.areaMeasure = ENNReal.ofReal (lam⁻¹ ^ 2) • g₂.areaMeasure := by
  classical
  let Uopen : Set X := (g₁.coneSet : Set X)ᶜ
  have hU_eq : ⋃ x : X, (chartAt ℂ x).source \ (g₁.coneSet : Set X) = Uopen := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_compl_iff, Uopen]
    exact ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ⟨x, mem_chart_source ℂ x, hx⟩⟩
  have hopen_chart : ∀ x : X, IsOpen ((chartAt ℂ x).source \ (g₁.coneSet : Set X)) := fun x ↦
    (chartAt ℂ x).open_source.sdiff g₁.isClosed_coneSet
  obtain ⟨S, hS_count, hS_cov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable
      (fun x : X ↦ (chartAt ℂ x).source \ (g₁.coneSet : Set X)) hopen_chart
  rw [hU_eq] at hS_cov
  let c : ℝ≥0∞ := ENNReal.ofReal (lam⁻¹ ^ 2)
  have hchart_meas : ∀ (e : OpenPartialHomeomorph X ℂ)
      (_ : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) (s : Set X),
      MeasurableSet (BorelCarrier.val ⁻¹' s) → s ⊆ e.source \ (g₁.coneSet : Set X) →
      g₁.areaMeasure (BorelCarrier.val ⁻¹' s) = c * g₂.areaMeasure (BorelCarrier.val ⁻¹' s) := by
    intro e he s hs_meas hs_sub
    have hs_borel : @MeasurableSet X (borel X) s := by
      let _ : MeasurableSpace X := borel X
      have _ : BorelSpace X := ⟨rfl⟩
      have hmk : Continuous (BorelCarrier.mk : X → BorelCarrier X) :=
        continuous_induced_rng.mpr continuous_id
      exact hmk.measurable hs_meas
    have he_img_eq : e '' s = e.target ∩ e.symm ⁻¹' s := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩
        have hx_src : x ∈ e.source := (hs_sub hx).1
        exact ⟨e.map_source hx_src, by simpa [e.left_inv hx_src] using hx⟩
      · rintro ⟨hz_t, hz_s⟩
        exact ⟨e.symm z, hz_s, e.right_inv hz_t⟩
    have he_img_meas : MeasurableSet (e '' s) := by
      rw [he_img_eq]
      have h_sub_open : ∀ t : Set X, @MeasurableSet X (borel X) t →
          MeasurableSet (e.target ∩ e.symm ⁻¹' t) := fun t ht ↦ by
        let _ : MeasurableSpace X := borel X
        have _ : BorelSpace X := ⟨rfl⟩
        induction ht with
        | basic u hu =>
          exact (e.continuousOn_symm.isOpen_inter_preimage e.open_target hu).measurableSet
        | empty => simp
        | compl u _ ih =>
          have : e.target ∩ e.symm ⁻¹' uᶜ = e.target \ (e.target ∩ e.symm ⁻¹' u) := by
            ext z; simp
          rw [this]; exact e.open_target.measurableSet.diff ih
        | iUnion f _ ih =>
          rw [Set.preimage_iUnion, Set.inter_iUnion]; exact MeasurableSet.iUnion ih
      exact h_sub_open s hs_borel
    have hs_sub₂ : s ⊆ e.source \ (g₂.coneSet : Set X) := hcone ▸ hs_sub
    rw [g₁.areaMeasure_chart_eq e he s hs_meas he_img_meas hs_sub,
      g₂.areaMeasure_chart_eq e he s hs_meas he_img_meas hs_sub₂,
      ← lintegral_const_mul' c _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun he_img_meas fun w hw ↦ ?_
    obtain ⟨x, hx_s, rfl⟩ := hw
    have hx_src : x ∈ e.source := (hs_sub hx_s).1
    have hx_not : x ∉ g₁.coneSet := (hs_sub hx_s).2
    rw [hrho e he x hx_src hx_not, mul_inv, mul_pow,
      ENNReal.ofReal_mul (by positivity)]
  ext A hA
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · have hU_empty : Uopen = ∅ := by simpa [hS_empty] using hS_cov.symm
    have hcone_univ : (g₁.coneSet : Set X) = Set.univ := by
      rwa [Set.compl_empty_iff] at hU_empty
    have hA1 : g₁.areaMeasure A = 0 :=
      measure_mono_null (fun x _ ↦ by simp [hcone_univ]) g₁.areaMeasure_coneSet_eq_zero
    have hA2 : g₂.areaMeasure A = 0 :=
      measure_mono_null (fun x _ ↦ by simp [← hcone, hcone_univ]) g₂.areaMeasure_coneSet_eq_zero
    rw [hA1, hA2, mul_zero]
  · obtain ⟨seq, hseq⟩ := hS_count.exists_eq_range hS_ne
    let V : ℕ → Set X := fun n ↦ (chartAt ℂ (seq n)).source \ (g₁.coneSet : Set X)
    let D : ℕ → Set X := disjointed V
    have hD_meas : ∀ n : ℕ, MeasurableSet (BorelCarrier.val ⁻¹' D n) := fun n ↦ by
      have hV_meas : ∀ k : ℕ, MeasurableSet (BorelCarrier.val ⁻¹' V k) := fun k ↦
        ((hopen_chart (seq k)).preimage continuous_induced_dom).measurableSet
      have hpre : BorelCarrier.val ⁻¹' D n = disjointed (fun k ↦ BorelCarrier.val ⁻¹' V k) n := by
        simp [D, disjointed]
      rw [hpre]
      exact MeasurableSet.disjointed hV_meas n
    have hD_disj : Pairwise (Disjoint on fun n ↦ A ∩ BorelCarrier.val ⁻¹' D n) := fun m n hmn ↦
      ((disjoint_disjointed (f := V) hmn).preimage BorelCarrier.val).mono Set.inter_subset_right
        Set.inter_subset_right
    have hD_union : ⋃ n : ℕ, D n = Uopen := by
      rw [iUnion_disjointed, ← hS_cov, hseq, Set.biUnion_range]
    have hA_split : A ∩ BorelCarrier.val ⁻¹' Uopen =
        ⋃ n : ℕ, A ∩ BorelCarrier.val ⁻¹' D n := by
      rw [← hD_union, Set.preimage_iUnion, Set.inter_iUnion]
    have hcompl_eq : ∀ (μ : Measure (BorelCarrier X)),
        μ (BorelCarrier.val ⁻¹' (g₁.coneSet : Set X)) = 0 →
        μ A = μ (A ∩ BorelCarrier.val ⁻¹' Uopen) := fun μ hμ0 ↦ by
      have hpart : A = (A ∩ BorelCarrier.val ⁻¹' Uopen) ∪
          (A ∩ BorelCarrier.val ⁻¹' (g₁.coneSet : Set X)) := by
        ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
          Uopen]
        tauto
      have hnull : μ (A ∩ BorelCarrier.val ⁻¹' (g₁.coneSet : Set X)) = 0 :=
        measure_mono_null Set.inter_subset_right hμ0
      conv_lhs => rw [hpart]
      exact le_antisymm ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
        (measure_mono Set.subset_union_left)
    rw [hcompl_eq g₁.areaMeasure g₁.areaMeasure_coneSet_eq_zero,
      hcompl_eq g₂.areaMeasure (hcone ▸ g₂.areaMeasure_coneSet_eq_zero),
      hA_split, measure_iUnion hD_disj (fun n ↦ hA.inter (hD_meas n)),
      measure_iUnion hD_disj (fun n ↦ hA.inter (hD_meas n)), ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    let s : Set X := BorelCarrier.val '' (A ∩ BorelCarrier.val ⁻¹' D n)
    have hs_pre : BorelCarrier.val ⁻¹' s = A ∩ BorelCarrier.val ⁻¹' D n := by
      ext x; constructor
      · rintro ⟨y, hy, hxy⟩
        exact (BorelCarrier.equiv X).injective hxy ▸ hy
      · intro hx; exact ⟨x, hx, rfl⟩
    have hs_sub : s ⊆ (chartAt ℂ (seq n)).source \ (g₁.coneSet : Set X) := by
      rintro _ ⟨y, hy, rfl⟩
      exact disjointed_subset V n hy.2
    rw [← hs_pre]
    exact hchart_meas (chartAt ℂ (seq n)) (IsManifold.chart_mem_maximalAtlas (seq n)) s
      (hs_pre ▸ hA.inter (hD_meas n)) hs_sub

/-- **Troyanov's flat conical metric uniqueness theorem**
(M. Troyanov, *Les surfaces euclidiennes à singularités coniques*, L'Enseignement Mathématique (2)
**32** (1986), 79--94, Theorem, p. 80), proved under standard Lean axioms: two smooth-conical flat
conformal metrics on a closed connected Riemann surface with the same cone set, cone orders, and
total area have identical area measure and local conformal factors outside `coneSet`. -/
theorem troyanov_metric_unique {X : Type*} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] {g₁ g₂ : ConicalConformalMetric X}
    (hg₁ : g₁.IsFlatMetric) (hg₂ : g₂.IsFlatMetric)
    (hs₁ : g₁.IsSmoothConicalMetric) (hs₂ : g₂.IsSmoothConicalMetric)
    (hcone : g₁.coneSet = g₂.coneSet) (hord : g₁.coneOrder = g₂.coneOrder)
    (harea : g₁.area = g₂.area) :
    g₁.areaMeasure = g₂.areaMeasure ∧
      ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X, ∀ x ∈ e.source,
        x ∉ g₁.coneSet → g₁.chartRho e (e x) = g₂.chartRho e (e x) := by
  classical
  have hne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    have _ : IsEmpty (BorelCarrier X) := ⟨fun x ↦ h.false x.val⟩
    exact g₁.areaMeasure_univ_ne_zero (by simp [Set.eq_empty_of_isEmpty])
  let u : X → ℝ := fun x ↦
    Real.log (g₁.chartRho (chartAt ℂ x) (chartAt ℂ x x)) -
      Real.log (g₂.chartRho (chartAt ℂ x) (chartAt ℂ x x))
  have hu_chart : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X, ∀ x ∈ e.source, x ∉ g₁.coneSet →
      u x = Real.log (g₁.chartRho e (e x)) - Real.log (g₂.chartRho e (e x)) := by
    intro e he x hx hxC
    have hxC₂ : x ∉ g₂.coneSet := hcone ▸ hxC
    have hcc₁ := g₁.chartRho_coord_change e he (chartAt ℂ x)
      (IsManifold.chart_mem_maximalAtlas x) x ⟨hx, mem_chart_source ℂ x⟩ hxC
    have hcc₂ := g₂.chartRho_coord_change e he (chartAt ℂ x)
      (IsManifold.chart_mem_maximalAtlas x) x ⟨hx, mem_chart_source ℂ x⟩ hxC₂
    have hd_ne : ‖deriv (chartAt ℂ x ∘ e.symm) (e x)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (deriv_transition_ne_zero he (IsManifold.chart_mem_maximalAtlas x)
        hx (mem_chart_source ℂ x))
    have hr₁_ne : g₁.chartRho e (e x) ≠ 0 := (g₁.chartRho_pos e he x hx hxC).ne'
    have hr₂_ne : g₂.chartRho e (e x) ≠ 0 := (g₂.chartRho_pos e he x hx hxC₂).ne'
    simp only [u, hcc₁, hcc₂, Real.log_mul hd_ne hr₁_ne, Real.log_mul hd_ne hr₂_ne]
    ring
  let S : Set X := (g₁.coneSet : Set X)
  have hS_fin : S.Finite := g₁.coneSet.finite_toSet
  have hu_harm : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X,
      InnerProductSpace.HarmonicOnNhd (u ∘ e.symm) (e.target ∩ e.symm ⁻¹' Sᶜ) := by
    intro e he
    let U : Set ℂ := e.target ∩ e.symm ⁻¹' Sᶜ
    have hU_open : IsOpen U :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target g₁.isClosed_coneSet.isOpen_compl
    have heq_on : ∀ w ∈ U, (u ∘ e.symm) w =
        Real.log (g₁.chartRho e w) - Real.log (g₂.chartRho e w) := fun w hw ↦ by
      have h := hu_chart e he (e.symm w) (e.map_target hw.1) hw.2
      rwa [e.right_inv hw.1] at h
    have hcd₁ : ∀ w ∈ U, ContDiffAt ℝ 2 (fun z ↦ Real.log (g₁.chartRho e z)) w := fun w hw ↦ by
      have hrho_cd := chartRho_contDiffAt g₁ hs₁ he (e.map_target hw.1) hw.2
      rw [e.right_inv hw.1] at hrho_cd
      have hpos : g₁.chartRho e w ≠ 0 := by
        have h := g₁.chartRho_pos e he (e.symm w) (e.map_target hw.1) hw.2
        rw [e.right_inv hw.1] at h
        exact h.ne'
      exact (hrho_cd.log hpos).of_le (by simp)
    have hcd₂ : ∀ w ∈ U, ContDiffAt ℝ 2 (fun z ↦ Real.log (g₂.chartRho e z)) w := fun w hw ↦ by
      have hw₂ : e.symm w ∉ g₂.coneSet := hcone ▸ hw.2
      have hrho_cd := chartRho_contDiffAt g₂ hs₂ he (e.map_target hw.1) hw₂
      rw [e.right_inv hw.1] at hrho_cd
      have hpos : g₂.chartRho e w ≠ 0 := by
        have h := g₂.chartRho_pos e he (e.symm w) (e.map_target hw.1) hw₂
        rw [e.right_inv hw.1] at h
        exact h.ne'
      exact (hrho_cd.log hpos).of_le (by simp)
    have hlap₁ : ∀ w ∈ U,
        (planarLaplacian (fun z : ℂ ↦ (Real.log (g₁.chartRho e z) : ℂ)) w).re = 0 := fun w hw ↦ by
      have hK := g₁.gaussianCurvature_chart_eq e he (e.symm w) (e.map_target hw.1) hw.2
      rw [hg₁ (e.symm w), e.right_inv hw.1] at hK
      have hpos : g₁.chartRho e w ≠ 0 := by
        have h := g₁.chartRho_pos e he (e.symm w) (e.map_target hw.1) hw.2
        rw [e.right_inv hw.1] at h
        exact h.ne'
      have hsq : -(g₁.chartRho e w ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hpos)
      exact (mul_eq_zero.mp hK.symm).resolve_left hsq
    have hlap₂ : ∀ w ∈ U,
        (planarLaplacian (fun z : ℂ ↦ (Real.log (g₂.chartRho e z) : ℂ)) w).re = 0 := fun w hw ↦ by
      have hw₂ : e.symm w ∉ g₂.coneSet := hcone ▸ hw.2
      have hK := g₂.gaussianCurvature_chart_eq e he (e.symm w) (e.map_target hw.1) hw₂
      rw [hg₂ (e.symm w), e.right_inv hw.1] at hK
      have hpos : g₂.chartRho e w ≠ 0 := by
        have h := g₂.chartRho_pos e he (e.symm w) (e.map_target hw.1) hw₂
        rw [e.right_inv hw.1] at h
        exact h.ne'
      have hsq : -(g₂.chartRho e w ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hpos)
      exact (mul_eq_zero.mp hK.symm).resolve_left hsq
    have hharm_sub : InnerProductSpace.HarmonicOnNhd
        (fun w ↦ Real.log (g₁.chartRho e w) - Real.log (g₂.chartRho e w)) U :=
      harmonicOnNhd_of_planarLaplacian_re_eq_zero hU_open
        (fun w hw ↦ (hcd₁ w hw).sub (hcd₂ w hw)) fun w hw ↦ by
          rw [planarLaplacian_sub_re hU_open hw hcd₁ hcd₂, hlap₁ w hw, hlap₂ w hw, sub_self]
    intro w hw
    exact (InnerProductSpace.harmonicAt_congr_nhds
      (Filter.eventually_of_mem (hU_open.mem_nhds hw) heq_on)).mpr (hharm_sub w hw)
  have hbdd_S : ∀ p ∈ S, ∃ C : ℝ, ∀ᶠ x in 𝓝[≠] p, |u x| ≤ C := by
    intro p _
    obtain ⟨r₁, e₁, φ₁, hr₁, he₁, hp₁, hep₁, _, huniq₁, hφ₁_sm, hφ₁0, hφ₁_eq, _⟩ := hs₁ p
    obtain ⟨r₂, e₂, φ₂, hr₂, he₂, hp₂, hep₂, htg₂, _, hφ₂_sm, hφ₂0, hφ₂_eq, _⟩ := hs₂ p
    let b : ℝ := g₁.coneOrder p
    have hb₂ : g₂.coneOrder p = b := congrFun hord.symm p
    let tr : ℂ → ℂ := e₂ ∘ e₁.symm
    have htr0 : tr 0 = 0 := calc
      tr 0 = e₂ (e₁.symm (e₁ p)) := by simp only [tr, Function.comp_apply, hep₁]
      _ = e₂ p := by rw [e₁.left_inv hp₁]
      _ = 0 := hep₂
    have htr_an : AnalyticAt ℂ tr 0 := by
      simpa only [hep₁] using transition_analyticAt he₁ he₂ hp₁ hp₂
    have hd_ne : deriv tr 0 ≠ 0 := by
      simpa only [hep₁] using deriv_transition_ne_zero he₁ he₂ hp₁ hp₂
    have hratio_tend : Tendsto (fun z : ℂ ↦ ‖tr z‖ / ‖z‖) (𝓝[≠] (0 : ℂ)) (𝓝 ‖deriv tr 0‖) := by
      have hslope := htr_an.differentiableAt.hasDerivAt.tendsto_slope_zero
      have hnorm := hslope.norm
      refine hnorm.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z _
      simp only [zero_add, htr0, sub_zero, smul_eq_mul, norm_mul, norm_inv, div_eq_inv_mul]
    have hrpow_tend : Tendsto (fun z : ℂ ↦ (‖tr z‖ / ‖z‖) ^ b) (𝓝[≠] (0 : ℂ))
        (𝓝 (‖deriv tr 0‖ ^ b)) :=
      (Real.continuousAt_rpow_const _ b (Or.inl (norm_pos_iff.mpr hd_ne).ne')).tendsto.comp
        hratio_tend
    have hder_tend : Tendsto (fun z : ℂ ↦ ‖deriv tr z‖) (𝓝[≠] (0 : ℂ)) (𝓝 ‖deriv tr 0‖) :=
      (htr_an.deriv.continuousAt.norm.tendsto).mono_left nhdsWithin_le_nhds
    have hφ₁_tend : Tendsto φ₁ (𝓝[≠] (0 : ℂ)) (𝓝 (φ₁ 0)) :=
      (hφ₁_sm.continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self hr₁))).tendsto.mono_left nhdsWithin_le_nhds
    have hφ₂_tend : Tendsto (fun z : ℂ ↦ φ₂ (tr z)) (𝓝[≠] (0 : ℂ)) (𝓝 (φ₂ 0)) := by
      have hcont₂ : ContinuousAt φ₂ (tr 0) := by
        rw [htr0]
        exact hφ₂_sm.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr₂))
      have hcomp : ContinuousAt (fun z : ℂ ↦ φ₂ (tr z)) 0 := hcont₂.comp htr_an.continuousAt
      simpa [htr0] using hcomp.tendsto.mono_left nhdsWithin_le_nhds
    let L : ℝ := ‖deriv tr 0‖ ^ b * ‖deriv tr 0‖ * (φ₁ 0 / φ₂ 0)
    have hL_pos : 0 < L :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hd_ne) b) (norm_pos_iff.mpr hd_ne))
        (div_pos hφ₁0 hφ₂0)
    have hprod_tend : Tendsto (fun z : ℂ ↦
        (‖tr z‖ / ‖z‖) ^ b * ‖deriv tr z‖ * (φ₁ z / φ₂ (tr z))) (𝓝[≠] (0 : ℂ)) (𝓝 L) :=
      (hrpow_tend.mul hder_tend).mul (hφ₁_tend.div hφ₂_tend hφ₂0.ne')
    have hlog_z : Tendsto (fun z : ℂ ↦ u (e₁.symm z)) (𝓝[≠] (0 : ℂ)) (𝓝 (Real.log L)) := by
      refine ((Real.continuousAt_log hL_pos.ne').tendsto.comp hprod_tend).congr' ?_
      have hmem_tr : (0 : ℂ) ∈ e₁.symm ⁻¹' e₂.source ∩ e₁.target :=
        ⟨by rw [mem_preimage, ← hep₁, e₁.left_inv hp₁]; exact hp₂,
          by rw [← hep₁]; exact e₁.map_source hp₁⟩
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hr₁)),
        nhdsWithin_le_nhds ((isOpen_preimage_inter_target e₁ e₂.open_source).mem_nhds hmem_tr),
        nhdsWithin_le_nhds (htr_an.deriv.continuousAt.eventually_ne hd_ne),
        self_mem_nhdsWithin] with z hz₁ hz_tr hz_der hz0
      have hz0' : z ≠ 0 := hz0
      have hx_src₁ : e₁.symm z ∈ e₁.source := e₁.map_target hz_tr.2
      have hx_src₂ : e₁.symm z ∈ e₂.source := hz_tr.1
      have hx_notC : e₁.symm z ∉ g₁.coneSet := fun hc ↦
        hz0' (by rw [← e₁.right_inv hz_tr.2, huniq₁ _ hx_src₁ hc, hep₁])
      have hx_notC₂ : e₁.symm z ∉ g₂.coneSet := hcone ▸ hx_notC
      have htrz_ne : tr z ≠ 0 := fun h0 ↦ by
        have hx_eq : e₁.symm z = p := e₂.injOn hx_src₂ hp₂ (by simpa [tr, hep₂] using h0)
        exact hz0' (by rw [← e₁.right_inv hz_tr.2, hx_eq, hep₁])
      have htrz_ball : tr z ∈ Metric.ball (0 : ℂ) r₂ := by
        rw [← htg₂]; exact e₂.map_source hx_src₂
      have hcc₂ := g₂.chartRho_coord_change e₁ he₁ e₂ he₂ (e₁.symm z) ⟨hx_src₁, hx_src₂⟩ hx_notC₂
      rw [e₁.right_inv hz_tr.2] at hcc₂
      have hφ₁z := hφ₁_eq z hz₁ hz0'
      have hφ₂z := hφ₂_eq (tr z) htrz_ball htrz_ne
      rw [hb₂] at hφ₂z
      have hρ₁_pos : 0 < g₁.chartRho e₁ z := by
        have h := g₁.chartRho_pos e₁ he₁ (e₁.symm z) hx_src₁ hx_notC
        rwa [e₁.right_inv hz_tr.2] at h
      have hρ₂_pos : 0 < g₂.chartRho e₁ z := by
        have h := g₂.chartRho_pos e₁ he₁ (e₁.symm z) hx_src₁ hx_notC₂
        rwa [e₁.right_inv hz_tr.2] at h
      have hratio_eq : (‖tr z‖ / ‖z‖) ^ b * ‖deriv tr z‖ * (φ₁ z / φ₂ (tr z)) =
          g₁.chartRho e₁ z / g₂.chartRho e₁ z := by
        rw [Real.div_rpow (norm_nonneg _) (norm_nonneg _) b, ← hφ₁z, ← hφ₂z]
        change (‖tr z‖ ^ b / ‖z‖ ^ b) * ‖deriv tr z‖ *
          (‖z‖ ^ b * g₁.chartRho e₁ z / (‖tr z‖ ^ b * g₂.chartRho e₂ (e₂ (e₁.symm z)))) = _
        rw [hcc₂]
        have hz_b : ‖z‖ ^ b ≠ 0 := (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0') b).ne'
        have htrz_b : ‖tr z‖ ^ b ≠ 0 := (Real.rpow_pos_of_pos (norm_pos_iff.mpr htrz_ne) b).ne'
        have hder_n : ‖deriv tr z‖ ≠ 0 := norm_ne_zero_iff.mpr hz_der
        dsimp only [tr] at hder_n htrz_b ⊢
        field_simp [hz_b, htrz_b, hder_n, hρ₂_pos.ne']
      have hu_eq := hu_chart e₁ he₁ (e₁.symm z) hx_src₁ hx_notC
      rw [e₁.right_inv hz_tr.2] at hu_eq
      dsimp only [Function.comp_apply]
      rw [hratio_eq, Real.log_div hρ₁_pos.ne' hρ₂_pos.ne', hu_eq]
    have he₁_tend : Tendsto e₁ (𝓝[≠] p) (𝓝[≠] (0 : ℂ)) := by
      rw [← hep₁]
      refine tendsto_nhdsWithin_iff.mpr
        ⟨(e₁.continuousAt hp₁).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (e₁.open_source.mem_nhds hp₁),
        self_mem_nhdsWithin] with x hxs hxne heq
      exact hxne (e₁.injOn hxs hp₁ heq)
    have hlog_p : Tendsto u (𝓝[≠] p) (𝓝 (Real.log L)) := by
      refine (hlog_z.comp he₁_tend).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (e₁.open_source.mem_nhds hp₁)] with x hxs
      simp only [Function.comp_apply, e₁.left_inv hxs]
    refine ⟨|Real.log L| + 1, ?_⟩
    filter_upwards [hlog_p.eventually (Metric.ball_mem_nhds (Real.log L) one_pos)] with x hx
    rw [Real.dist_eq] at hx
    have htri := abs_add_le (u x - Real.log L) (Real.log L)
    simp only [sub_add_cancel] at htri
    linarith
  obtain ⟨c, hc_const, -⟩ :=
    exists_const_of_harmonicOnNhd_compl_finite_bdd hS_fin hu_harm hbdd_S
  let lam : ℝ := Real.exp c
  have hlam_pos : 0 < lam := Real.exp_pos c
  have hrho_lam : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X, ∀ x ∈ e.source,
      x ∉ g₁.coneSet → g₁.chartRho e (e x) = lam * g₂.chartRho e (e x) := by
    intro e he x hx hxC
    have hu_eq : Real.log (g₁.chartRho e (e x)) - Real.log (g₂.chartRho e (e x)) = c :=
      (hu_chart e he x hx hxC).symm.trans (hc_const x hxC)
    have hρ₁_pos : 0 < g₁.chartRho e (e x) := g₁.chartRho_pos e he x hx hxC
    have hρ₂_pos : 0 < g₂.chartRho e (e x) := g₂.chartRho_pos e he x hx (hcone ▸ hxC)
    have hlog_div : Real.log (g₁.chartRho e (e x) / g₂.chartRho e (e x)) = c := by
      rwa [Real.log_div hρ₁_pos.ne' hρ₂_pos.ne']
    have hdiv : g₁.chartRho e (e x) / g₂.chartRho e (e x) = lam := by
      rw [← Real.exp_log (div_pos hρ₁_pos hρ₂_pos), hlog_div]
    exact (div_eq_iff hρ₂_pos.ne').mp hdiv
  have hmeas_lam : g₁.areaMeasure = ENNReal.ofReal (lam⁻¹ ^ 2) • g₂.areaMeasure :=
    areaMeasure_eq_smul_of_chartRho_eq_mul hcone hlam_pos hrho_lam
  have harea_eq : g₁.area = lam⁻¹ ^ 2 * g₂.area := by
    rw [ConicalConformalMetric.area_def, ConicalConformalMetric.area_def, hmeas_lam,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have hlam_sq : lam⁻¹ ^ 2 = 1 := by
    have hpos : g₂.area ≠ 0 := g₂.area_pos.ne'
    have h1 : lam⁻¹ ^ 2 * g₂.area = 1 * g₂.area := by linarith
    exact mul_right_cancel₀ hpos h1
  have hlam_eq : lam = 1 := by
    have hinv_pos : 0 < lam⁻¹ := inv_pos.mpr hlam_pos
    have hinv_eq : lam⁻¹ = 1 := by nlinarith
    exact inv_eq_one.mp hinv_eq
  refine ⟨?_, fun e he x hx hxC ↦ by rw [hrho_lam e he x hx hxC, hlam_eq, one_mul]⟩
  rw [hmeas_lam, hlam_eq]
  simp

/-- Uniqueness of `spectralZeta` and `regZetaOne` for smooth-conical flat Troyanov metrics with
matching divisor and area (proved under standard Lean axioms). -/
theorem troyanov_regZetaOne_unique {X : Type*} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] {g₁ g₂ : ConicalConformalMetric X}
    (hg₁ : g₁.IsFlatMetric) (hg₂ : g₂.IsFlatMetric)
    (hs₁ : g₁.IsSmoothConicalMetric) (hs₂ : g₂.IsSmoothConicalMetric)
    (hcone : g₁.coneSet = g₂.coneSet) (hord : g₁.coneOrder = g₂.coneOrder)
    (harea : g₁.area = g₂.area) :
    g₁.spectralZeta = g₂.spectralZeta ∧ g₁.regZetaOne = g₂.regZetaOne := by
  obtain ⟨hmeas, hrho⟩ := troyanov_metric_unique hg₁ hg₂ hs₁ hs₂ hcone hord harea
  exact ConicalConformalMetric.regZetaOne_eq_of_data_eq hcone hmeas hrho

/-! ### Equiangular-`π` Tetrahedron Predicate -/

/-- Predicate characterizing a flat smooth-conical metric on `OnePoint ℂ` having `4` conical
singularities all of cone angle `π` (an equiangular-`π` Euclidean tetrahedron). -/
@[expose]
def IsEquiangularPiTetrahedronMetric (g₄ : ConicalConformalMetric (OnePoint ℂ)) : Prop :=
  g₄.coneSet.card = 4 ∧ (∀ p ∈ g₄.coneSet, g₄.coneAngle p = Real.pi) ∧
    g₄.IsFlatMetric ∧ g₄.IsSmoothConicalMetric

/-- Unfolding characterization for `IsEquiangularPiTetrahedronMetric`. -/
@[grind =]
theorem isEquiangularPiTetrahedronMetric_iff (g₄ : ConicalConformalMetric (OnePoint ℂ)) :
    IsEquiangularPiTetrahedronMetric g₄ ↔
      g₄.coneSet.card = 4 ∧ (∀ p ∈ g₄.coneSet, g₄.coneAngle p = Real.pi) ∧
        g₄.IsFlatMetric ∧ g₄.IsSmoothConicalMetric := by
  rfl

/-! ### Harmonic-Kernel Lower Bounds, Clopen Sharpness, and Cotangent Asymptotics -/

/-- **Unconditional harmonic-kernel theorem for empty cone set**: when `X` is compact and
`g.coneSet = ∅`, the constant-`1` function spans a nontrivial subspace of
`g.friedrichsLaplacian.eigenspace 0` (so `1 ≤ g.friedrichsLaplacian.eigenMultiplicity 0` when
finite-dimensional). -/
theorem one_le_friedrichsLaplacian_eigenMultiplicity_zero_of_coneSet_empty
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    (g : ConicalConformalMetric X) (hcone : g.coneSet = ∅) :
    Nontrivial (g.friedrichsLaplacian.eigenspace 0) ∧
      (Module.Finite ℂ (g.friedrichsLaplacian.eigenspace 0) →
        1 ≤ g.friedrichsLaplacian.eigenMultiplicity 0) := by
  have : IsFiniteMeasure g.areaMeasure := ⟨g.areaMeasure_univ_ne_top.lt_top⟩
  let c₁ : g.L2Space := (memLp_const (1 : ℂ) (μ := g.areaMeasure) (p := 2)).toLp fun _ ↦ (1 : ℂ)
  have hc₁_ae : ((c₁ : g.L2Space) : BorelCarrier X → ℂ) =ᵐ[g.areaMeasure] fun _ ↦ (1 : ℂ) :=
    (memLp_const (1 : ℂ) (μ := g.areaMeasure) (p := 2)).coeFn_toLp
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ g.areaMeasure_univ_ne_zero <| by
    have hae : (fun _ : BorelCarrier X ↦ (1 : ℂ)) =ᵐ[g.areaMeasure] 0 :=
      hc₁_ae.symm.trans (h0 ▸ Lp.coeFn_zero ℂ 2 g.areaMeasure)
    rw [Filter.EventuallyEq, ae_iff] at hae; convert hae using 2; ext x; simp
  have hu : IsSmoothCompactAwayFromCones g.coneSet (fun _ : X ↦ (1 : ℂ)) :=
    ⟨fun _ _ ↦ contDiffOn_const, HasCompactSupport.of_compactSpace _, by simp [hcone]⟩
  have hc₁_dom : c₁ ∈ g.minimalLaplacian.domain :=
    (g.minimalLaplacian_domain_iff c₁).mpr ⟨fun _ ↦ (1 : ℂ), hu, hc₁_ae⟩
  have hmin0 : g.minimalLaplacian ⟨c₁, hc₁_dom⟩ = 0 := Lp.ext <| by
    classical
    refine (g.minimalLaplacian_apply_ae ⟨c₁, hc₁_dom⟩ _ hu hc₁_ae).trans ?_
    refine EventuallyEq.trans (ae_of_all g.areaMeasure fun x ↦ ?_)
      (Lp.coeFn_zero ℂ 2 g.areaMeasure).symm
    dsimp only; split_ifs; · rfl
    · simp [Function.comp_def, planarLaplacian_const]
  have hle := LinearPMap.le_friedrichsExtension g.minimalLaplacian g.dense_minimalLaplacian
    g.isFormalAdjoint_minimalLaplacian g.nonneg_minimalLaplacian
  rw [← g.friedrichsLaplacian_def] at hle
  have hmem : c₁ ∈ g.friedrichsLaplacian.eigenspace 0 :=
    (LinearPMap.mem_eigenspace_iff _ _ _).mpr ⟨hle.1 hc₁_dom, by
      simp only [Complex.ofReal_zero, zero_smul]
      rw [← hmin0]; exact (hle.2 (x := ⟨c₁, hc₁_dom⟩) (y := ⟨c₁, hle.1 hc₁_dom⟩) rfl).symm⟩
  have hnt : Nontrivial (g.friedrichsLaplacian.eigenspace 0) :=
    nontrivial_iff.mpr ⟨⟨c₁, hmem⟩, 0, fun h ↦ hc₁_ne (congrArg Subtype.val h)⟩
  exact ⟨hnt, fun _ ↦ by
    rw [LinearPMap.eigenMultiplicity_def]; exact Nat.succ_le_of_lt (Module.finrank_pos_iff.mpr hnt)⟩

private lemma areaMeasure_preimage_ne_zero_of_isOpen {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] (g : ConicalConformalMetric X)
    (hg : g.IsSmoothConicalMetric) (hcone : g.coneSet = ∅) {V : Set X} (hV : IsOpen V)
    (hne : V.Nonempty) : g.areaMeasure (BorelCarrier.val ⁻¹' V) ≠ 0 := by
  obtain ⟨p, hpV⟩ := hne
  obtain ⟨r, e, φ, hr, he, hp, hep, htar, -, hφ_sm, hφ0, hφ_ne, hφ_zero⟩ := hg p
  have hp_not : p ∉ g.coneSet := by simp [hcone]
  have hrho_eq : ∀ z ∈ Metric.ball (0 : ℂ) r, g.chartRho e z = φ z := by
    intro z hz
    by_cases hz0 : z = 0
    · simpa [hz0] using hφ_zero hp_not
    · have h := hφ_ne z hz hz0
      rw [g.coneOrder_eq_zero_of_not_mem hp_not, Real.rpow_zero, one_mul] at h
      exact h
  have hφ_cont : ContinuousAt φ 0 :=
    hφ_sm.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hmem_le : {z : ℂ | φ z ≤ φ 0 + 1} ∈ 𝓝 (0 : ℂ) :=
    hφ_cont.eventually (Iic_mem_nhds (by linarith))
  have hmem_pos : {z : ℂ | 0 < φ z} ∈ 𝓝 (0 : ℂ) :=
    hφ_cont.eventually (Ioi_mem_nhds hφ0)
  have h0_tar : (0 : ℂ) ∈ e.target := by rw [htar]; exact Metric.mem_ball_self hr
  have he0 : e.symm 0 = p := by rw [← hep]; exact e.left_inv hp
  have hmem_V : e.symm ⁻¹' (V ∩ e.source) ∈ 𝓝 (0 : ℂ) := by
    have hcont : ContinuousAt e.symm 0 :=
      e.continuousOn_symm.continuousAt (e.open_target.mem_nhds h0_tar)
    exact hcont.preimage_mem_nhds ((hV.inter e.open_source).mem_nhds
      (by rw [he0]; exact ⟨hpV, hp⟩))
  have hall : (Metric.ball (0 : ℂ) r ∩ {z | φ z ≤ φ 0 + 1} ∩ {z | 0 < φ z} ∩
      e.symm ⁻¹' (V ∩ e.source)) ∈ 𝓝 (0 : ℂ) :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (Metric.ball_mem_nhds 0 hr) hmem_le)
      hmem_pos) hmem_V
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hall
  let s : Set X := e.symm '' Metric.ball (0 : ℂ) δ
  have hs_sub_V : s ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hδ_sub hz).2.1
  have hs_sub_src : s ⊆ e.source \ (g.coneSet : Set X) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨(hδ_sub hz).2.2, by simp [hcone]⟩
  have hs_eq : s = e.source ∩ e ⁻¹' Metric.ball (0 : ℂ) δ := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz_tar : z ∈ e.target := htar.symm ▸ (hδ_sub hz).1.1.1
      exact ⟨(hδ_sub hz).2.2, by simpa [e.right_inv hz_tar] using hz⟩
    · rintro ⟨hx_src, hx_ball⟩
      exact ⟨e x, hx_ball, e.left_inv hx_src⟩
  have hs_open : IsOpen s := by
    rw [hs_eq]
    exact e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hes_eq : e '' s = Metric.ball (0 : ℂ) δ := by
    ext z
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      have hw_tar : w ∈ e.target := htar.symm ▸ (hδ_sub hw).1.1.1
      simpa [e.right_inv hw_tar] using hw
    · intro hz
      have hz_tar : z ∈ e.target := htar.symm ▸ (hδ_sub hz).1.1.1
      exact ⟨e.symm z, ⟨z, hz, rfl⟩, e.right_inv hz_tar⟩
  have hmeas_s : g.areaMeasure (BorelCarrier.val ⁻¹' s) =
      ∫⁻ w in Metric.ball (0 : ℂ) δ,
        ENNReal.ofReal ((g.chartRho e w)⁻¹ ^ 2) ∂MeasureTheory.volume := by
    rw [← hes_eq]
    exact g.areaMeasure_chart_eq e he s (hs_open.preimage continuous_induced_dom).measurableSet
      (hes_eq ▸ Metric.isOpen_ball.measurableSet) hs_sub_src
  let c : ℝ≥0∞ := ENNReal.ofReal (((φ 0 + 1)⁻¹) ^ 2)
  have hc_pos : 0 < c := ENNReal.ofReal_pos.mpr (by positivity)
  have hle_int : c * MeasureTheory.volume (Metric.ball (0 : ℂ) δ) ≤
      g.areaMeasure (BorelCarrier.val ⁻¹' s) := by
    rw [hmeas_s, ← setLIntegral_const]
    refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun w hw ↦ ?_
    have hwr : w ∈ Metric.ball (0 : ℂ) r := (hδ_sub hw).1.1.1
    have hw_le : φ w ≤ φ 0 + 1 := (hδ_sub hw).1.1.2
    have hw_pos : 0 < φ w := (hδ_sub hw).1.2
    rw [hrho_eq w hwr]
    refine ENNReal.ofReal_le_ofReal ?_
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hw_pos hw_le) 2
  have hvol_pos : 0 < MeasureTheory.volume (Metric.ball (0 : ℂ) δ) :=
    Metric.measure_ball_pos MeasureTheory.volume 0 hδ
  have hpos : 0 < g.areaMeasure (BorelCarrier.val ⁻¹' V) :=
    lt_of_lt_of_le (ENNReal.mul_pos hc_pos.ne' hvol_pos.ne')
      (hle_int.trans (measure_mono (preimage_mono hs_sub_V)))
  exact hpos.ne'

private lemma indicator_mem_eigenspace_zero_of_isClopen {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] (g : ConicalConformalMetric X)
    (hcone : g.coneSet = ∅) {V : Set X} (hV : IsClopen V) :
    ∃ u : g.friedrichsLaplacian.eigenspace 0,
      (((u : g.L2Space) : BorelCarrier X → ℂ)) =ᵐ[g.areaMeasure]
        fun x ↦ V.indicator (fun _ ↦ (1 : ℂ)) x.val := by
  have : IsFiniteMeasure g.areaMeasure := ⟨g.areaMeasure_univ_ne_top.lt_top⟩
  let fV : X → ℂ := V.indicator (fun _ ↦ (1 : ℂ))
  have hfV_meas : Measurable (fun x : BorelCarrier X ↦ fV x.val) := by
    have hset : MeasurableSet (BorelCarrier.val ⁻¹' V) :=
      (hV.isOpen.preimage continuous_induced_dom).measurableSet
    have heq : (fun x : BorelCarrier X ↦ fV x.val) =
        (BorelCarrier.val ⁻¹' V).indicator (fun _ ↦ (1 : ℂ)) := by
      ext x; by_cases hx : x.val ∈ V <;> simp [fV, hx]
    rw [heq]
    exact measurable_const.indicator hset
  have hfV_mem : MemLp (fun x : BorelCarrier X ↦ fV x.val) 2 g.areaMeasure :=
    MemLp.of_bound hfV_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      by_cases hx : x.val ∈ V <;> simp [fV, hx])
  let v : g.L2Space := hfV_mem.toLp (fun x ↦ fV x.val)
  have hv_ae : ((v : g.L2Space) : BorelCarrier X → ℂ) =ᵐ[g.areaMeasure] fun x ↦ fV x.val :=
    hfV_mem.coeFn_toLp
  have hloc : ∀ (e : OpenPartialHomeomorph X ℂ) (z : ℂ), z ∈ e.target →
      ∃ c : ℂ, (fV ∘ e.symm) =ᶠ[𝓝 z] fun _ ↦ c := by
    intro e z hz
    have hcont : ContinuousAt e.symm z :=
      e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hz)
    by_cases hx : e.symm z ∈ V
    · refine ⟨1, ?_⟩
      filter_upwards [hcont.preimage_mem_nhds (hV.isOpen.mem_nhds hx)] with w hw
      exact Set.indicator_of_mem hw (fun _ ↦ (1 : ℂ))
    · refine ⟨0, ?_⟩
      filter_upwards [hcont.preimage_mem_nhds (hV.isClosed.isOpen_compl.mem_nhds hx)] with w hw
      exact Set.indicator_of_notMem hw (fun _ ↦ (1 : ℂ))
  have hfV_sm : IsSmoothCompactAwayFromCones g.coneSet fV := by
    refine ⟨fun e _ z hz ↦ ?_, HasCompactSupport.of_compactSpace _, by simp [hcone]⟩
    obtain ⟨c, hc⟩ := hloc e z hz
    exact (contDiffAt_const (c := c).congr_of_eventuallyEq hc).contDiffWithinAt
  have hv_dom : v ∈ g.minimalLaplacian.domain :=
    (g.minimalLaplacian_domain_iff v).mpr ⟨fV, hfV_sm, hv_ae⟩
  have hmin0 : g.minimalLaplacian ⟨v, hv_dom⟩ = 0 := Lp.ext <| by
    classical
    refine (g.minimalLaplacian_apply_ae ⟨v, hv_dom⟩ fV hfV_sm hv_ae).trans ?_
    refine EventuallyEq.trans (ae_of_all g.areaMeasure fun x ↦ ?_)
      (Lp.coeFn_zero ℂ 2 g.areaMeasure).symm
    dsimp only; split_ifs; · rfl
    · obtain ⟨c, hc⟩ := hloc (chartAt ℂ x.val) (chartAt ℂ x.val x.val) (mem_chart_target ℂ x.val)
      rw [planarLaplacian_congr_nhds hc, planarLaplacian_const, mul_zero]; rfl
  have hle := LinearPMap.le_friedrichsExtension g.minimalLaplacian g.dense_minimalLaplacian
    g.isFormalAdjoint_minimalLaplacian g.nonneg_minimalLaplacian
  rw [← g.friedrichsLaplacian_def] at hle
  have hmem : v ∈ g.friedrichsLaplacian.eigenspace 0 :=
    (LinearPMap.mem_eigenspace_iff _ _ _).mpr ⟨hle.1 hv_dom, by
      simp only [Complex.ofReal_zero, zero_smul]
      rw [← hmin0]; exact (hle.2 (x := ⟨v, hv_dom⟩) (y := ⟨v, hle.1 hv_dom⟩) rfl).symm⟩
  exact ⟨⟨v, hmem⟩, hv_ae⟩

/-- **Connectedness sharpness for `eigenMultiplicity 0 = 1`** (proved under standard Lean axioms):
when `X` is a compact Riemann surface with a nontrivial clopen subset `U` (`U.Nonempty` and
`Uᶜ.Nonempty`) and `g` is a smooth conformal metric (`g.IsSmoothConicalMetric`, `g.coneSet = ∅`),
the indicator classes of `U` and `Uᶜ` are `ℂ`-linearly independent in
`g.friedrichsLaplacian.eigenspace 0`, so `2 ≤ g.friedrichsLaplacian.eigenMultiplicity 0` whenever
the harmonic eigenspace is finite-dimensional. -/
theorem two_le_friedrichsLaplacian_eigenMultiplicity_zero_of_isClopen
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    (g : ConicalConformalMetric X) (hg : g.IsSmoothConicalMetric) (hcone : g.coneSet = ∅)
    {U : Set X} (hU : IsClopen U) (hne : U.Nonempty) (hne' : Uᶜ.Nonempty) :
    (∃ u₁ u₂ : g.friedrichsLaplacian.eigenspace 0, LinearIndependent ℂ ![u₁, u₂]) ∧
      (Module.Finite ℂ (g.friedrichsLaplacian.eigenspace 0) →
        2 ≤ g.friedrichsLaplacian.eigenMultiplicity 0) := by
  obtain ⟨u₁, hu₁⟩ := indicator_mem_eigenspace_zero_of_isClopen g hcone hU
  obtain ⟨u₂, hu₂⟩ := indicator_mem_eigenspace_zero_of_isClopen g hcone hU.compl
  have hμ₁ : g.areaMeasure (BorelCarrier.val ⁻¹' U) ≠ 0 :=
    areaMeasure_preimage_ne_zero_of_isOpen g hg hcone hU.isOpen hne
  have hμ₂ : g.areaMeasure (BorelCarrier.val ⁻¹' Uᶜ) ≠ 0 :=
    areaMeasure_preimage_ne_zero_of_isOpen g hg hcone hU.isClosed.isOpen_compl hne'
  have hli : LinearIndependent ℂ ![u₁, u₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hL2 : c 0 • (u₁ : g.L2Space) + c 1 • (u₂ : g.L2Space) = 0 := by
      have hsub := congrArg Subtype.val hc
      simpa [Fin.sum_univ_two] using hsub
    have hae : (fun x : BorelCarrier X ↦ c 0 * U.indicator (fun _ ↦ (1 : ℂ)) x.val +
        c 1 * Uᶜ.indicator (fun _ ↦ (1 : ℂ)) x.val) =ᵐ[g.areaMeasure] 0 := by
      have hadd := Lp.coeFn_add (c 0 • (u₁ : g.L2Space)) (c 1 • (u₂ : g.L2Space))
      have hs₁ := Lp.coeFn_smul (c 0) (u₁ : g.L2Space)
      have hs₂ := Lp.coeFn_smul (c 1) (u₂ : g.L2Space)
      have h0 := hL2 ▸ Lp.coeFn_zero ℂ 2 g.areaMeasure
      filter_upwards [hadd, hs₁, hs₂, hu₁, hu₂, h0] with x hx_add hx_s₁ hx_s₂ hx₁ hx₂ hx0
      have h1 := hx0.symm.trans hx_add
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 hx_s₁ hx_s₂
      rw [hx_s₁, hx_s₂, hx₁, hx₂] at h1
      exact h1.symm
    have hc0 : c 0 = 0 := by
      by_contra hne0
      apply hμ₁
      have hsub : BorelCarrier.val ⁻¹' U ⊆
          {x : BorelCarrier X | c 0 * U.indicator (fun _ ↦ (1 : ℂ)) x.val +
            c 1 * Uᶜ.indicator (fun _ ↦ (1 : ℂ)) x.val ≠ 0} := fun x hx ↦ by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
        rw [Set.indicator_of_mem hx, Set.indicator_of_notMem (not_not.mpr hx)]
        simpa using hne0
      exact measure_mono_null hsub (ae_iff.mp hae)
    have hc1 : c 1 = 0 := by
      by_contra hne1
      apply hμ₂
      have hsub : BorelCarrier.val ⁻¹' Uᶜ ⊆
          {x : BorelCarrier X | c 0 * U.indicator (fun _ ↦ (1 : ℂ)) x.val +
            c 1 * Uᶜ.indicator (fun _ ↦ (1 : ℂ)) x.val ≠ 0} := fun x hx ↦ by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
        rw [Set.indicator_of_notMem hx, Set.indicator_of_mem hx]
        simpa using hne1
      exact measure_mono_null hsub (ae_iff.mp hae)
    intro i; fin_cases i <;> assumption
  refine ⟨⟨u₁, u₂, hli⟩, fun _ ↦ ?_⟩
  rw [LinearPMap.eigenMultiplicity_def]
  simpa using hli.fintype_card_le_finrank

/-- **Hypothesis sharpness for `sin α ≠ 0`**: `|Real.cot α| → +∞` as `α → 0` (`α ≠ 0`), while
Lean's totalized `Real.cot α = 0` whenever `Real.sin α = 0`. -/
theorem tendsto_abs_cot_nhdsNE_zero :
    Tendsto (fun α : ℝ ↦ |Real.cot α|) (𝓝[≠] (0 : ℝ)) atTop ∧
      ∀ α : ℝ, Real.sin α = 0 → Real.cot α = 0 := by
  refine ⟨?_, fun α hsin ↦ by rw [Real.cot_eq_cos_div_sin, hsin, div_zero]⟩
  have hinv : Tendsto (fun α : ℝ ↦ |Real.sin α|⁻¹) (𝓝[≠] (0 : ℝ)) atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero <| tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using Real.continuous_sin.abs.tendsto 0 |>.mono_left nhdsWithin_le_nhds, by
        filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos),
          self_mem_nhdsWithin] with α hIoo hne
        exact abs_pos.mpr fun hs ↦ by
          rcases lt_trichotomy α 0 with hneg | rfl | hpos
          · have hsp := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg) (neg_lt.mp hIoo.1)
            rw [Real.sin_neg, hs, neg_zero] at hsp; exact lt_irrefl 0 hsp
          · exact hne rfl
          · exact (Real.sin_pos_of_pos_of_lt_pi hpos hIoo.2).ne' hs⟩
  have hcos_ge : ∀ᶠ α in 𝓝[≠] (0 : ℝ), (1 / 2 : ℝ) ≤ |Real.cos α| :=
    ((tendsto_order.mp ((by simpa using Real.continuous_cos.abs.tendsto 0 :
      Tendsto (fun α : ℝ ↦ |Real.cos α|) (𝓝 0) (𝓝 1)).mono_left nhdsWithin_le_nhds)).1
      (1 / 2 : ℝ) (by norm_num)).mono fun _ hx ↦ hx.le
  refine tendsto_atTop_mono' _ ?_ (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) hinv)
  filter_upwards [hcos_ge] with α hcos
  rw [Real.cot_eq_cos_div_sin, abs_div, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hcos (inv_nonneg.mpr (abs_nonneg _))

/-- **Existence of matching parameter `α₀` with `cot α₀ = m₀`** (`sin α₀ ≠ 0`). -/
theorem exists_sin_ne_zero_cot_eq (m₀ : ℝ) : ∃ α : ℝ, Real.sin α ≠ 0 ∧ Real.cot α = m₀ := by
  refine ⟨Real.pi / 2 - Real.arctan m₀, ?_, ?_⟩
  · rw [Real.sin_pi_div_two_sub, Real.cos_arctan]; positivity
  · rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
      Real.sin_arctan, Real.cos_arctan]
    have hpos : 0 < Real.sqrt (1 + m₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hpos.ne']

/-! ### Unconditional `MarkedRiemannSurface` Theorems: Genus Zero, Scaling, and Rigidity -/

private lemma abelPeriodQuadForm_genusZero {X : Type} [TopologicalSpace X]
    (hg : TauCeti.surfaceGenus X = 0)
    (Ω : Matrix.SiegelUpperHalfSpace (Fin (TauCeti.surfaceGenus X)))
    (w : Fin (TauCeti.surfaceGenus X) → ℂ) : abelPeriodQuadForm Ω w = 0 :=
  (abelPeriodQuadForm_eq_zero_iff Ω w).mpr fun j ↦ Fin.elim0 (hg ▸ j)

/-- **Unconditional Fay `MarkedRiemannSurface` existence in genus `0`** (proved under standard
Lean axioms): the Riemann sphere `OnePoint ℂ` admits an explicit `MarkedRiemannSurface` with
trivial surface group, empty `1`-form basis, zero Bergman density, and prime-form metric ratio
`|z - w| / √(ρ(z) ρ(w))` (extended to `∞` via `invChart`). -/
theorem fay_markedRiemannSurface_exists_genus_zero :
    Nonempty (MarkedRiemannSurface (OnePoint ℂ)) :=
  ⟨sphereMarkedRiemannSurface⟩

/-- **Genus-`0` vanishing of Bergman density and Abel quadratic form** (proved under standard Lean
axioms): whenever `TauCeti.surfaceGenus X = 0`, every `MarkedRiemannSurface X` has zero Bergman
density at smooth points, zero Abel--period quadratic form everywhere, and Verlinde potential
`-(2π)⁻¹ log(metricPrimeFormNorm g x y)`. -/
theorem markedRiemannSurface_genus_zero_bergman_and_quad_zero
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    (hg : TauCeti.surfaceGenus X = 0) (M : MarkedRiemannSurface X)
    (g : ConicalConformalMetric X) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) {x : X} (hx : x ∈ e.source)
    (hxC : x ∉ g.coneSet) (y : X) :
    M.bergmanDensity g x = 0 ∧
      abelPeriodQuadForm M.periodMatrix (M.abelMapOn x - M.abelMapOn y) = 0 ∧
      M.verlindePhi g x y = -(1 / (2 * Real.pi)) * Real.log (M.metricPrimeFormNorm g x y) := by
  have hberg : M.bergmanDensity g x = 0 := by
    rw [M.bergmanDensity_eq g e he x hx hxC,
      Finset.sum_eq_zero fun j _ ↦ Fin.elim0 (hg ▸ j), mul_zero]
  have hquad := abelPeriodQuadForm_genusZero hg M.periodMatrix (M.abelMapOn x - M.abelMapOn y)
  exact ⟨hberg, hquad, by rw [M.verlindePhi_eq g x y, hquad, mul_zero, sub_zero]⟩

/-- **Homothety rescaling law for `metricPrimeFormNorm` and `verlindePhi`** (proved under standard
Lean axioms): scaling a conformal conical metric `g` by `0 < t` multiplies `metricPrimeFormNorm`
by `√t` and shifts `verlindePhi` by `-log t / (4π)` off the diagonal and conical locus. -/
theorem markedRiemannSurface_verlindePhi_scale
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    (M : MarkedRiemannSurface X) (g : ConicalConformalMetric X) {t : ℝ} (ht : 0 < t)
    {x y : X} (hx : x ∉ g.coneSet) (hy : y ∉ g.coneSet) (hne : x ≠ y) :
    M.metricPrimeFormNorm (g.scale t ht) x y = Real.sqrt t * M.metricPrimeFormNorm g x y ∧
      M.verlindePhi (g.scale t ht) x y = M.verlindePhi g x y - Real.log t / (4 * Real.pi) := by
  have hnorm : M.metricPrimeFormNorm (g.scale t ht) x y =
      Real.sqrt t * M.metricPrimeFormNorm g x y := by
    let e₁ := chartAt ℂ x
    let e₂ := chartAt ℂ y
    have hconf := M.metricPrimeFormNorm_conformal g (g.scale t ht) e₁ e₂
      (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas y)
      x (mem_chart_source ℂ x) y (mem_chart_source ℂ y) hx hx hy hy
    have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    let R := Real.sqrt (g.chartRho e₁ (e₁ x)) * Real.sqrt (g.chartRho e₂ (e₂ y))
    have hinv_sqrt : Real.sqrt ((Real.sqrt t)⁻¹ * g.chartRho e₁ (e₁ x)) *
        Real.sqrt ((Real.sqrt t)⁻¹ * g.chartRho e₂ (e₂ y)) = (Real.sqrt t)⁻¹ * R := by
      rw [Real.sqrt_mul (inv_nonneg.mpr hst_pos.le), Real.sqrt_mul (inv_nonneg.mpr hst_pos.le)]
      have hsq := Real.mul_self_sqrt (inv_nonneg.mpr hst_pos.le)
      linear_combination R * hsq
    have hR_ne : R ≠ 0 := (mul_pos
      (Real.sqrt_pos.mpr <| g.chartRho_pos e₁ (IsManifold.chart_mem_maximalAtlas x) x
        (mem_chart_source ℂ x) hx)
      (Real.sqrt_pos.mpr <| g.chartRho_pos e₂ (IsManifold.chart_mem_maximalAtlas y) y
        (mem_chart_source ℂ y) hy)).ne'
    have hcancel : R * M.metricPrimeFormNorm g x y =
        R * ((Real.sqrt t)⁻¹ * M.metricPrimeFormNorm (g.scale t ht) x y) := by
      rw [← mul_assoc, mul_comm R (Real.sqrt t)⁻¹, ← hinv_sqrt]; exact hconf
    exact ((eq_inv_mul_iff_mul_eq₀ hst_pos.ne').mp (mul_left_cancel₀ hR_ne hcancel)).symm
  have hphi : M.verlindePhi (g.scale t ht) x y =
      M.verlindePhi g x y - Real.log t / (4 * Real.pi) := by
    have hpos := M.metricPrimeFormNorm_pos g x y hx hy hne
    rw [M.verlindePhi_eq (g.scale t ht) x y, M.verlindePhi_eq g x y, hnorm,
      Real.log_mul (Real.sqrt_pos.mpr ht).ne' hpos.ne', Real.log_sqrt ht.le]
    field_simp [Real.pi_ne_zero]; ring
  exact ⟨hnorm, hphi⟩

/-- **Nonvanishing of normalized Abel `1`-forms in positive genus** (proved under standard Lean
axioms): when `0 < TauCeti.surfaceGenus X`, the first normalized holomorphic `1`-form
`M.abelForm ⟨0, hg⟩` cannot vanish across all charts. -/
theorem not_exists_markedRiemannSurface_zero_abelForm
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    (hg : 0 < TauCeti.surfaceGenus X) (M : MarkedRiemannSurface X) :
    ¬ ∀ e z, (M.abelForm ⟨0, hg⟩).chartForm e z = 0 := by
  intro hzero
  exact zero_ne_one (M.not_exists_rescaled_abelForm hg rfl rfl (c := 0)
    fun e z ↦ by rw [hzero e z, zero_mul])

/-! ### Explicit Smooth-Conical Nonflat Curvature Sharpness -/

private lemma fderiv_clm_comp_leftInv {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (Linv : G →L[ℝ] F) (hinv : ∀ y, Linv (L y) = y) (g : E → F) (w v : E) :
    fderiv ℝ (fun t ↦ L (g t)) w v = L (fderiv ℝ g w v) := by
  change fderiv ℝ (L ∘ g) w v = L (fderiv ℝ g w v)
  by_cases hdg : DifferentiableAt ℝ g w
  · rw [(L.hasFDerivAt.comp w hdg.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  · have hnd : ¬ DifferentiableAt ℝ (L ∘ g) w := fun h ↦ hdg <| by
      rw [show g = Linv ∘ (L ∘ g) from funext fun t ↦ (hinv (g t)).symm]
      exact Linv.differentiableAt.comp w h
    simp [fderiv_zero_of_not_differentiableAt hdg, fderiv_zero_of_not_differentiableAt hnd]

private lemma complexPlanarLaplacian_const_mul (c : ℝ) (u : ℂ → ℝ) (z : ℂ) :
    Complex.planarLaplacian (fun w ↦ c * u w) z = c * Complex.planarLaplacian u z := by
  by_cases hc : c = 0
  · subst hc; simp [Complex.planarLaplacian_def]
  · let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ c
    let Linv : ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ c⁻¹
    have hinv : ∀ y : ℝ, Linv (L y) = y := fun y ↦ by simp [L, Linv, inv_mul_cancel_left₀ hc]
    have hdir (v : ℂ) : (fun w : ℂ ↦ fderiv ℝ (fun t ↦ c * u t) w v) =
        fun w ↦ L (fderiv ℝ u w v) := funext fun w ↦ fderiv_clm_comp_leftInv L Linv hinv u w v
    rw [Complex.planarLaplacian_def, Complex.planarLaplacian_def, hdir 1, hdir Complex.I,
      fderiv_clm_comp_leftInv L Linv hinv _ z 1, fderiv_clm_comp_leftInv L Linv hinv _ z Complex.I]
    simp only [L, ContinuousLinearMap.lsmul_apply, smul_eq_mul]; ring

private lemma complexPlanarLaplacian_add_of_contDiffAt {u₁ u₂ : ℂ → ℝ} {z : ℂ}
    (h₁ : ContDiffAt ℝ 2 u₁ z) (h₂ : ContDiffAt ℝ 2 u₂ z) :
    Complex.planarLaplacian (fun w ↦ u₁ w + u₂ w) z =
      Complex.planarLaplacian u₁ z + Complex.planarLaplacian u₂ z := by
  have hnhds {u : ℂ → ℝ} (hu : ContDiffAt ℝ 2 u z) : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ u w :=
    ((hu.of_le (by simp : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)).mono
      fun _ hw ↦ hw.differentiableAt (by simp)
  have hddir {u : ℂ → ℝ} (v : ℂ) (hu : ContDiffAt ℝ 2 u z) :
      DifferentiableAt ℝ (fun w ↦ fderiv ℝ u w v) z :=
    ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp z
      (hu.fderiv_right one_add_one_eq_two.le)).differentiableAt one_ne_zero
  have hdir (v : ℂ) : (fun w ↦ fderiv ℝ (fun t ↦ u₁ t + u₂ t) w v) =ᶠ[𝓝 z]
      fun w ↦ fderiv ℝ u₁ w v + fderiv ℝ u₂ w v :=
    (hnhds h₁).mp ((hnhds h₂).mono fun w hw₂ hw₁ ↦ by
      dsimp only; rw [fderiv_fun_add hw₁ hw₂, add_apply])
  rw [Complex.planarLaplacian_def, Complex.planarLaplacian_def, Complex.planarLaplacian_def,
    (hdir 1).fderiv_eq, (hdir Complex.I).fderiv_eq,
    fderiv_fun_add (hddir 1 h₁) (hddir 1 h₂),
    fderiv_fun_add (hddir Complex.I h₁) (hddir Complex.I h₂), add_apply, add_apply]; ring

private lemma conicalPlanarLaplacian_ofReal_eq (u : ℂ → ℝ) (z : ℂ) :
    (PaperLib.ConicalSurface.planarLaplacian (fun w ↦ (u w : ℂ)) z).re =
      -Complex.planarLaplacian u z := by
  have h2 (g : ℂ → ℝ) (w v : ℂ) :
      fderiv ℝ (fun t ↦ (g t : ℂ)) w v = ((fderiv ℝ g w v : ℝ) : ℂ) :=
    fderiv_clm_comp_leftInv Complex.ofRealCLM Complex.reCLM Complex.ofReal_re g w v
  rw [PaperLib.ConicalSurface.planarLaplacian_def, Complex.planarLaplacian_def,
    show (fun w ↦ fderiv ℝ (fun t ↦ (u t : ℂ)) w 1) = fun w ↦ ((fderiv ℝ u w 1 : ℝ) : ℂ) from
      funext fun w ↦ h2 u w 1,
    show (fun w ↦ fderiv ℝ (fun t ↦ (u t : ℂ)) w Complex.I) =
      fun w ↦ ((fderiv ℝ u w Complex.I : ℝ) : ℂ) from funext fun w ↦ h2 u w Complex.I,
    h2 (fun w ↦ fderiv ℝ u w 1) z 1, h2 (fun w ↦ fderiv ℝ u w Complex.I) z Complex.I]
  simp

private theorem complexPlanarLaplacian_log_one_add (z : ℂ) :
    Complex.planarLaplacian (fun w : ℂ ↦ Real.log (1 + ‖w‖ ^ 2)) z = 4 / (1 + ‖z‖ ^ 2) ^ 2 := by
  have hsq (w : ℂ) : 1 + (w.re ^ 2 + w.im ^ 2) = 1 + ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hder (w : ℂ) : HasFDerivAt (fun u : ℂ ↦ 1 + ‖u‖ ^ 2)
      ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM) w :=
    (HasFDerivAt.const_add 1 (by
      simpa [pow_one, mul_comm, mul_assoc] using
        ((Complex.reCLM.hasFDerivAt (x := w)).pow 2).fun_add
          ((Complex.imCLM.hasFDerivAt (x := w)).pow 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ (hsq u).symm)
  have hfderiv (w : ℂ) : fderiv ℝ (fun u : ℂ ↦ Real.log (1 + ‖u‖ ^ 2)) w =
      (1 + ‖w‖ ^ 2)⁻¹ • ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM) :=
    ((hder w).log (by positivity)).fderiv
  have hmul (L : ℂ →L[ℝ] ℝ) : HasFDerivAt (fun w : ℂ ↦ L w * (1 + ‖w‖ ^ 2)⁻¹)
      ((1 + ‖z‖ ^ 2)⁻¹ • L + L z • (-(((1 + ‖z‖ ^ 2) ^ 2)⁻¹) •
        ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM))) z := by
    have hinv : HasFDerivAt (fun w : ℂ ↦ (1 + ‖w‖ ^ 2)⁻¹) (-(((1 + ‖z‖ ^ 2) ^ 2)⁻¹) •
        ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM)) z :=
      ((hasDerivAt_inv (by positivity : (1 : ℝ) + ‖z‖ ^ 2 ≠ 0)).comp_hasFDerivAt z
        (hder z)).congr_fderiv (by ext w; simp)
    exact ((L.hasFDerivAt (x := z)).mul hinv).congr_fderiv (by ext w; simp [add_comm])
  rw [Complex.planarLaplacian_def,
    show (fun w : ℂ ↦ fderiv ℝ (fun u : ℂ ↦ Real.log (1 + ‖u‖ ^ 2)) w 1) =
      fun w ↦ 2 * (Complex.reCLM w * (1 + ‖w‖ ^ 2)⁻¹) from
        funext fun w ↦ by rw [hfderiv w]; simp [mul_comm, mul_assoc]; ring,
    show (fun w : ℂ ↦ fderiv ℝ (fun u : ℂ ↦ Real.log (1 + ‖u‖ ^ 2)) w Complex.I) =
      fun w ↦ 2 * (Complex.imCLM w * (1 + ‖w‖ ^ 2)⁻¹) from
        funext fun w ↦ by rw [hfderiv w]; simp [mul_comm, mul_assoc]; ring,
    ((hmul Complex.reCLM).const_mul 2).fderiv, ((hmul Complex.imCLM).const_mul 2).fderiv]
  simp only [smul_apply, add_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  have hsqz : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  field_simp [(by positivity : (1 : ℝ) + ‖z‖ ^ 2 ≠ 0)]; nlinarith [hsqz]

/-- **Hypothesis-sharpness counterexample showing `IsSmoothConicalMetric` does not force
`IsFlatNearCones`**: for the explicit smooth-conical conformal factor
`ρ(z) = (1 + ‖z‖²)² / (2 ‖z‖)` (`ds² = 4 |z|² / (1 + |z|²)⁴ |dz|²`, cone order `b = 1`, cone
angle `4π`), `z ↦ ‖z‖ ^ 1 * ρ(z)` extends to the smooth positive function
`φ(z) = (1 + ‖z‖²)² / 2` across `0`, yet the Liouville Gaussian curvature
`-ρ(z)² Re(Δ₀(log ρ)(z))` equals `2 (1 + ‖z‖²)² / ‖z‖² > 0` at every `z ≠ 0`. -/
theorem nonflat_conical_factor_smooth_and_pos_curvature :
    let ρ : ℂ → ℝ := fun z ↦ (1 + ‖z‖ ^ 2) ^ 2 / (2 * ‖z‖)
    let φ : ℂ → ℝ := fun z ↦ (1 + ‖z‖ ^ 2) ^ 2 / 2
    ContDiff ℝ (⊤ : ℕ∞) φ ∧ 0 < φ 0 ∧
      (∀ z : ℂ, z ≠ 0 → ‖z‖ ^ (1 : ℝ) * ρ z = φ z) ∧
      (∀ z : ℂ, z ≠ 0 →
        -(ρ z) ^ 2 * (planarLaplacian (fun w : ℂ ↦ (Real.log (ρ w) : ℂ)) z).re =
          2 * (1 + ‖z‖ ^ 2) ^ 2 / ‖z‖ ^ 2 ∧
        0 < -(ρ z) ^ 2 * (planarLaplacian (fun w : ℂ ↦ (Real.log (ρ w) : ℂ)) z).re) := by
  intro ρ φ
  have hsq (w : ℂ) : 1 + (w.re ^ 2 + w.im ^ 2) = 1 + ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ := by
    rw [show φ = fun w : ℂ ↦ (1 + (w.re ^ 2 + w.im ^ 2)) ^ 2 / 2 from
      (funext fun w ↦ by simp only [φ, hsq w])]
    exact ((contDiff_const.add
      ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2))).pow 2).div_const 2
  refine ⟨hφ_sm, by norm_num [φ], fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · simp only [ρ, φ, Real.rpow_one]; field_simp [norm_ne_zero_iff.mpr hz]
  · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have h1_pos : 0 < (1 : ℝ) + ‖z‖ ^ 2 := by positivity
    have hcd1 : ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.log (1 + ‖w‖ ^ 2)) z := by
      rw [show (fun w : ℂ ↦ Real.log (1 + ‖w‖ ^ 2)) = fun w ↦ Real.log (1 + (w.re ^ 2 + w.im ^ 2))
        from (funext fun w ↦ congrArg Real.log (hsq w).symm)]
      exact ((contDiffAt_const.add ((Complex.reCLM.contDiff.contDiffAt.pow 2).add
        (Complex.imCLM.contDiff.contDiffAt.pow 2))).log
          (by simpa [hsq z] using h1_pos.ne')).of_le (by norm_cast)
    have hcd0 : ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.log ‖w‖) z :=
      (contDiffAt_log_norm_of_analyticAt analyticAt_id hz).of_le (by simp)
    have hev : (fun w : ℂ ↦ Real.log (ρ w)) =ᶠ[𝓝 z]
        fun w ↦ 2 * Real.log (1 + ‖w‖ ^ 2) + (-1 * Real.log ‖w‖ + (-Real.log 2)) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      simp only [ρ]
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
        Real.log_mul two_ne_zero (norm_pos_iff.mpr hw).ne']; push_cast; ring
    have hre_lap : (planarLaplacian (fun w : ℂ ↦ (Real.log (ρ w) : ℂ)) z).re =
        -(8 / (1 + ‖z‖ ^ 2) ^ 2) := by
      rw [conicalPlanarLaplacian_ofReal_eq, Complex.planarLaplacian_congr_of_eventuallyEq hev,
        complexPlanarLaplacian_add_of_contDiffAt (contDiffAt_const.mul hcd1)
          ((contDiffAt_const.mul hcd0).add contDiffAt_const),
        complexPlanarLaplacian_add_of_contDiffAt (contDiffAt_const.mul hcd0) contDiffAt_const,
        complexPlanarLaplacian_const_mul, complexPlanarLaplacian_const_mul,
        Complex.planarLaplacian_const, complexPlanarLaplacian_log_one_add z,
        show (fun w : ℂ ↦ Real.log ‖w‖) = fun w ↦ Real.log ‖id w‖ from rfl,
        Complex.planarLaplacian_log_norm_holo isOpen_compl_singleton differentiableOn_id hz hz]
      ring
    have hK_eq : -(ρ z) ^ 2 * (planarLaplacian (fun w : ℂ ↦ (Real.log (ρ w) : ℂ)) z).re =
        2 * (1 + ‖z‖ ^ 2) ^ 2 / ‖z‖ ^ 2 := by
      rw [hre_lap]; simp only [ρ]; field_simp [hnorm_pos.ne', h1_pos.ne']; ring
    exact ⟨hK_eq, by rw [hK_eq]; positivity⟩

end PaperLib.ConicalSurface
