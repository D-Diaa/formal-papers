module

public import PaperLib.Geometry.MeanCurvatureBernstein.ConeSimonsExcess
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Global Stability and Combined Simons–Stability Integral Inequality

This module establishes the global second-variation stability inequality and combined
Simons–stability integral inequality on smooth minimal cones `C ⊂ ℝ^{m+1}`:

1. **Partition-of-unity extensions on compact subsets of `ℝ^{m+1} \ {0}`**: global `C²` extensions
   of the outer unit normal `ν_C`, squared second fundamental form `|A|²`, and regularized
   `√(|A|² + ε²)`.
2. **Global second-variation stability inequality (`integral_smoothSecondFFNormSq_mul_sq_le`)**:
   `∫_{∂*C} |A|² ψ² ∂μHE[m] ≤ ∫_{∂*C} ‖P_ν(∇ ψ)‖² ∂μHE[m]` for every `ψ ∈ C_c²(ℝ^{m+1} \ {0})`.
3. **Combined Simons–stability integral inequality (`integral_radial_simons_le`)**: combining
   stability with chart integration by parts (`chart_integral_graphLaplacian_mul`) and the pointwise
   conical Simons excess (`conical_simons_excess_in_chart`), then passing `ε → 0⁺`, yields
   `2 ∫_{∂*C} ‖z‖⁻² |A|² ζ² ∂μHE[m] ≤ ∫_{∂*C} |A|² ‖P_ν(∇ ζ)‖² ∂μHE[m]`.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Module Set Topology TopologicalSpace
open scoped ContDiff ENNReal Gradient Manifold Matrix NNReal RealInnerProductSpace symmDiff

namespace TauCeti

open PaperLib.Geometry.MeasureTheory

section GlobalExtensions

variable {m : ℕ}

/-- Multiplying a locally `C^k` vector-valued function on an open set `U` by a globally `C^k`
scalar function whose topological support lies in `U` produces a globally `C^k` function. -/
private lemma contDiff_smul_of_tsupport_subset {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : WithTop ℕ∞}
    {U : Set E} (hU : IsOpen U) {ρ : E → ℝ} {f : E → F} (hρ : ContDiff ℝ k ρ)
    (hsupp : tsupport ρ ⊆ U) (hf : ContDiffOn ℝ k f U) :
    ContDiff ℝ k (fun x ↦ ρ x • f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hρ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
  · have hnot : x ∉ tsupport ρ := fun h ↦ hx (hsupp h)
    have hev : (fun y ↦ ρ y • f y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hnot] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Scalar multiplication version of `contDiff_smul_of_tsupport_subset`. -/
lemma contDiff_mul_of_tsupport_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : WithTop ℕ∞} {U : Set E} (hU : IsOpen U) {ρ f : E → ℝ}
    (hρ : ContDiff ℝ k ρ) (hsupp : tsupport ρ ⊆ U) (hf : ContDiffOn ℝ k f U) :
    ContDiff ℝ k (fun x ↦ ρ x * f x) :=
  contDiff_smul_of_tsupport_subset hU hρ hsupp hf

private lemma isClosed_perimeterSupport_top (s : Set (EuclideanSpace ℝ (Fin (m + 1)))) :
    IsClosed (perimeterSupport (⊤ : Opens _) s) :=
  closure_subset_iff_isClosed.mp (by
    simpa using (closure_perimeterSupport_inter_eq (⊤ : Opens _) s).subset)

/-- If `g` agrees on `∂*C ∩ K` with a continuous function `g₀`, then `g` is `μHE[m]`-integrable
on `∂*C ∩ K`. -/
lemma integrableOn_reducedBoundary_inter_of_eq_continuous
    {C : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (_hC : HasLocallyFinitePerimeterOn volume (⊤ : Opens _) C)
    {K : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hK : IsCompact K)
    {g g₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hg₀ : Continuous g₀)
    (heq : ∀ z ∈ reducedBoundary volume (⊤ : Opens _) C ∩ K, g z = g₀ z) :
    IntegrableOn g (reducedBoundary volume (⊤ : Opens _) C ∩ K) μHE[m] := by
  have hmeas : MeasurableSet (reducedBoundary volume (⊤ : Opens _) C ∩ K) :=
    measurableSet_reducedBoundary_measurability.inter hK.isClosed.measurableSet
  have hfin : μHE[m] (reducedBoundary volume (⊤ : Opens _) C ∩ K) < (∞ : ℝ≥0∞) := by
    simpa [finrank_euclideanSpace_fin] using
      euclideanHausdorffMeasure_reducedBoundary_inter_lt_top (Ω := (⊤ : Opens _)) C hK
        (subset_univ _)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg₀.continuousOn
  have hg₀_int : IntegrableOn g₀ (reducedBoundary volume (⊤ : Opens _) C ∩ K) μHE[m] :=
    Measure.integrableOn_of_bounded hfin.ne hg₀.aestronglyMeasurable (M := max M 0)
      (ae_restrict_of_forall_mem hmeas fun z hz ↦ (hM z hz.2).trans (le_max_left _ _))
  exact hg₀_int.congr_fun (fun z hz ↦ (heq z hz).symm) hmeas

/-- Any function vanishing off `K` has the same `μHE[m]`-integral over `∂*C` and `∂*C ∩ K`. -/
private lemma setIntegral_reducedBoundary_eq_inter {C : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {K : Set (EuclideanSpace ℝ (Fin (m + 1)))} (_hK : MeasurableSet K)
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hzero : ∀ z ∉ K, g z = 0) :
    ∫ z in reducedBoundary volume (⊤ : Opens _) C, g z ∂μHE[m] =
      ∫ z in reducedBoundary volume (⊤ : Opens _) C ∩ K, g z ∂μHE[m] :=
  setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    measurableSet_reducedBoundary_measurability.nullMeasurableSet
    inter_subset_left (Eventually.of_forall fun z hz ↦ hzero z fun hzK ↦ hz.2 ⟨hz.1, hzK⟩)

/-- Cover a compact subset `K ⊆ ℝ^{m+1} \ {0}` by an open neighborhood `W` with compact closure
inside `ℝ^{m+1} \ {0}`, finitely many charts covering `perimeterSupport ⊤ C ∩ closure W`, and a
smooth partition of unity on `closure W` subordinate to `(perimeterSupport ⊤ C)ᶜ` and the charts. -/
private lemma IsSmoothMinimalCone.exists_chart_partition_of_unity
    {C : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hC : IsSmoothMinimalCone C)
    {K : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hK : IsCompact K)
    (hK0 : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∉ K) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k : ℕ) (c : Fin k → SmoothMinimalChart C)
      (ρ : SmoothPartitionOfUnity (Option (Fin k)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
        (EuclideanSpace ℝ (Fin (m + 1))) (closure W)),
      IsOpen W ∧ K ⊆ W ∧ closure W ⊆ ({0}ᶜ : Set _) ∧ IsCompact (closure W) ∧
      (∀ z ∈ closure W, ∑ j : Option (Fin k), ρ j z = 1) ∧
      tsupport (ρ none) ⊆ (perimeterSupport (⊤ : Opens _) C)ᶜ ∧
      (∀ i : Fin k, tsupport (ρ (some i)) ⊆ (c i).openDom) := by
  have hKsub : K ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1)))) := fun z hz h0 ↦ hK0 (h0 ▸ hz)
  obtain ⟨W, hW_open, hKW, hW0, hW_cpt⟩ :=
    exists_open_between_and_isCompact_closure hK isOpen_compl_singleton hKsub
  let K' : Set (EuclideanSpace ℝ (Fin (m + 1))) := closure W
  have hK'_supp_cpt : IsCompact (K' ∩ perimeterSupport (⊤ : Opens _) C) :=
    hW_cpt.inter_right (isClosed_perimeterSupport_top C)
  have hcover_supp : K' ∩ perimeterSupport (⊤ : Opens _) C ⊆
      ⋃ (z : {w // w ∈ K' ∩ perimeterSupport (⊤ : Opens _) C}),
        (Classical.choose (hC.smooth_off_zero z.1 z.2.2 (hW0 z.2.1))).openDom := by
    intro w hw
    exact mem_iUnion.mpr ⟨⟨w, hw⟩,
      Classical.choose_spec (hC.smooth_off_zero w hw.2 (hW0 hw.1))⟩
  obtain ⟨s, hs⟩ := hK'_supp_cpt.elim_finite_subcover
    (fun z : {w // w ∈ K' ∩ perimeterSupport (⊤ : Opens _) C} ↦
      (Classical.choose (hC.smooth_off_zero z.1 z.2.2 (hW0 z.2.1))).openDom)
    (fun z ↦ (Classical.choose (hC.smooth_off_zero z.1 z.2.2 (hW0 z.2.1))).isOpen_openDom)
    hcover_supp
  let e := s.equivFin
  let c : Fin s.card → SmoothMinimalChart C := fun i ↦
    Classical.choose (hC.smooth_off_zero (e.symm i).1.1 (e.symm i).1.2.2 (hW0 (e.symm i).1.2.1))
  let U : Option (Fin s.card) → Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    Option.elim' (perimeterSupport (⊤ : Opens _) C)ᶜ (fun i ↦ (c i).openDom)
  have hU_open : ∀ j, IsOpen (U j) := by
    rintro (_ | i)
    · exact (isClosed_perimeterSupport_top C).isOpen_compl
    · exact (c i).isOpen_openDom
  have hcover : K' ⊆ ⋃ j : Option (Fin s.card), U j := by
    intro z hz
    by_cases hzs : z ∈ perimeterSupport (⊤ : Opens _) C
    · obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.mp (hs ⟨hz, hzs⟩)
      refine mem_iUnion.mpr ⟨some (e ⟨w, hw⟩), ?_⟩
      simpa [U, c, Equiv.symm_apply_apply] using hzw
    · exact mem_iUnion.mpr ⟨none, hzs⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) hW_cpt.isClosed U hU_open hcover
  refine ⟨W, s.card, c, ρ, hW_open, hKW, hW0, hW_cpt, ?_, hρ none, fun i ↦ hρ (some i)⟩
  intro z hz
  simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hz

/-- On `perimeterSupport ⊤ C ∩ W`, the chart weights `ρ (some i)` sum identically to `1` on an open
neighborhood of every point. -/
private lemma sum_some_eventuallyEq_one {k : ℕ}
    {C W : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hW : IsOpen W)
    {ρ : SmoothPartitionOfUnity (Option (Fin k)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
      (EuclideanSpace ℝ (Fin (m + 1))) (closure W)}
    (hsum : ∀ z ∈ closure W, ∑ j : Option (Fin k), ρ j z = 1)
    (hρ0 : tsupport (ρ none) ⊆ (perimeterSupport (⊤ : Opens _) C)ᶜ)
    {z : EuclideanSpace ℝ (Fin (m + 1))} (hz : z ∈ perimeterSupport (⊤ : Opens _) C ∩ W) :
    (fun x ↦ ∑ i : Fin k, ρ (some i) x) =ᶠ[𝓝 z] 1 := by
  have hnot : z ∉ tsupport (ρ none) := fun h ↦ hρ0 h hz.1
  filter_upwards [hW.mem_nhds hz.2, (isClosed_tsupport (ρ none)).isOpen_compl.mem_nhds hnot] with
    x hxW hx0
  have h1 := hsum x (subset_closure hxW)
  rw [Fintype.sum_option] at h1
  have hnone : ρ none x = 0 := image_eq_zero_of_notMem_tsupport hx0
  simpa [hnone] using h1

/-- Pointwise consequence of `sum_some_eventuallyEq_one`. -/
private lemma sum_some_eq_one {k : ℕ}
    {C W : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {ρ : SmoothPartitionOfUnity (Option (Fin k)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
      (EuclideanSpace ℝ (Fin (m + 1))) (closure W)}
    (hsum : ∀ z ∈ closure W, ∑ j : Option (Fin k), ρ j z = 1)
    (hρ0 : tsupport (ρ none) ⊆ (perimeterSupport (⊤ : Opens _) C)ᶜ)
    {z : EuclideanSpace ℝ (Fin (m + 1))} (hz : z ∈ perimeterSupport (⊤ : Opens _) C ∩ closure W) :
    ∑ i : Fin k, ρ (some i) z = 1 := by
  have h1 := hsum z hz.2
  rw [Fintype.sum_option] at h1
  have hnone : ρ none z = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hρ0 h hz.1
  simpa [hnone] using h1

/-- From a chart partition of unity on `closure W`, build global `C²` extensions of `outerNormal`
and `smoothSecondFFNormSq`, plus the regularized `√(|A|² + ε²)` for any `ε > 0`. -/
private lemma SmoothMinimalChart.contDiffOn_rot_upwardNormal
    {C : Set (EuclideanSpace ℝ (Fin (m + 1)))} (c : SmoothMinimalChart C) :
    ContDiffOn ℝ 2 (fun z ↦ c.rot (graphUpwardNormal c.fn (c.coord z))) c.openDom := by
  have hN : ContDiffOn ℝ 2 (graphUpwardNormal c.fn) (ball 0 c.radius) :=
    contDiffOn_graphUpwardNormal isOpen_ball (c.contDiff.of_le (by norm_num))
  exact c.rot.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
    (hN.comp (c.contDiff_coord.of_le (by simp)).contDiffOn
      fun _ hz ↦ c.coord_mem_ball_of_mem_openDom hz)

private lemma SmoothMinimalChart.contDiffOn_chart_secondFFNormSq
    {C : Set (EuclideanSpace ℝ (Fin (m + 1)))} (c : SmoothMinimalChart C) :
    ContDiffOn ℝ 2 (fun z ↦ c.scale⁻¹ ^ 2 * graphSecondFFNormSq c.fn (c.coord z)) c.openDom := by
  have hA : ContDiffOn ℝ 2 (graphSecondFFNormSq c.fn) (ball 0 c.radius) :=
    contDiffOn_graphSecondFFNormSq isOpen_ball (by simpa using c.contDiff)
  exact contDiffOn_const.mul (hA.comp (c.contDiff_coord.of_le (by simp)).contDiffOn
    fun _ hz ↦ c.coord_mem_ball_of_mem_openDom hz)

/-- Global `C²` extensions of `outerNormal` and `smoothSecondFFNormSq` from a chart partition of
unity on `closure W`. -/
private lemma IsSmoothMinimalCone.exists_normal_and_secondFF_of_partition {k : ℕ}
    {C W : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hC : IsSmoothMinimalCone C)
    (c : Fin k → SmoothMinimalChart C)
    (ρ : SmoothPartitionOfUnity (Option (Fin k)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
      (EuclideanSpace ℝ (Fin (m + 1))) (closure W))
    (hsum : ∀ z ∈ closure W, ∑ j : Option (Fin k), ρ j z = 1)
    (hρ0 : tsupport (ρ none) ⊆ (perimeterSupport (⊤ : Opens _) C)ᶜ)
    (hρc : ∀ i : Fin k, tsupport (ρ (some i)) ⊆ (c i).openDom) :
    ∃ (N : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
      (A2 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ),
      ContDiff ℝ 2 N ∧ ContDiff ℝ 2 A2 ∧
      (∀ z ∈ perimeterSupport (⊤ : Opens _) C ∩ W, N z = outerNormal volume (⊤ : Opens _) C z) ∧
      (∀ z ∈ perimeterSupport (⊤ : Opens _) C ∩ W, A2 z = smoothSecondFFNormSq C z) := by
  let N : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) := fun z ↦
    ∑ i : Fin k, ρ (some i) z • (c i).rot (graphUpwardNormal (c i).fn ((c i).coord z))
  let A2 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦
    ∑ i : Fin k, ρ (some i) z *
      ((c i).scale⁻¹ ^ 2 * graphSecondFFNormSq (c i).fn ((c i).coord z))
  refine ⟨N, A2, ?_, ?_, ?_, ?_⟩
  · exact ContDiff.sum fun i _ ↦ contDiff_smul_of_tsupport_subset (c i).isOpen_openDom
      (((ρ (some i)).contMDiff.contDiff).of_le (by simp)) (hρc i)
      (c i).contDiffOn_rot_upwardNormal
  · exact ContDiff.sum fun i _ ↦ contDiff_mul_of_tsupport_subset (c i).isOpen_openDom
      (((ρ (some i)).contMDiff.contDiff).of_le (by simp)) (hρc i)
      (c i).contDiffOn_chart_secondFFNormSq
  · intro z hz
    have hterm : ∀ i : Fin k,
        ρ (some i) z • (c i).rot (graphUpwardNormal (c i).fn ((c i).coord z)) =
          ρ (some i) z • outerNormal volume (⊤ : Opens _) C z := fun i ↦ by
      by_cases hdom : z ∈ (c i).openDom
      · obtain ⟨hyb, hmap⟩ := (c i).map_coord_eq ⟨hz.1, hdom⟩
        have hon := ((c i).mem_reducedBoundary_and_outerNormal hC.isMinimizer.1 hyb).2
        rw [hmap] at hon; rw [hon]
      · simp [image_eq_zero_of_notMem_tsupport fun ht ↦ hdom (hρc i ht)]
    simp only [N, hterm, ← Finset.sum_smul,
      sum_some_eq_one hsum hρ0 ⟨hz.1, subset_closure hz.2⟩, one_smul]
  · intro z hz
    have hterm : ∀ i : Fin k,
        ρ (some i) z * ((c i).scale⁻¹ ^ 2 * graphSecondFFNormSq (c i).fn ((c i).coord z)) =
          ρ (some i) z * smoothSecondFFNormSq C z := fun i ↦ by
      by_cases hdom : z ∈ (c i).openDom
      · obtain ⟨hyb, hmap⟩ := (c i).map_coord_eq ⟨hz.1, hdom⟩
        have hA := smoothSecondFFNormSq_chart_map hC.isMinimizer.1 (c i) hyb
        rw [hmap] at hA; rw [hA]
      · simp [image_eq_zero_of_notMem_tsupport fun ht ↦ hdom (hρc i ht)]
    simp only [A2, hterm, ← Finset.sum_mul,
      sum_some_eq_one hsum hρ0 ⟨hz.1, subset_closure hz.2⟩, one_mul]

/-- Any compact subset `K ⊆ ℝ^{m+1} \ {0}` admits an open neighborhood `W ⊇ K` and a globally `C²`
function `A2 : ℝ^{m+1} → ℝ` agreeing with `smoothSecondFFNormSq C` on `perimeterSupport ⊤ C ∩ W`. -/
theorem IsSmoothMinimalCone.exists_contDiff_secondFF_extension
    {C : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hC : IsSmoothMinimalCone C)
    {K : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hK : IsCompact K)
    (hK0 : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∉ K) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin (m + 1)))) (A2 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ),
      IsOpen W ∧ K ⊆ W ∧ ContDiff ℝ 2 A2 ∧
      ∀ z ∈ perimeterSupport (⊤ : Opens _) C ∩ W, A2 z = smoothSecondFFNormSq C z := by
  obtain ⟨W, _, c, ρ, hW_open, hKW, _, _, hsum, hρ0, hρc⟩ :=
    hC.exists_chart_partition_of_unity hK hK0
  obtain ⟨_, A2, _, hA2_cd, _, hA2_eq⟩ :=
    hC.exists_normal_and_secondFF_of_partition c ρ hsum hρ0 hρc
  exact ⟨W, A2, hW_open, hKW, hA2_cd, hA2_eq⟩

/-- Continuity of `z ↦ tangentialProj (N z) (∇ g z)` when `N` is continuous and `g ∈ C²`. -/
private lemma continuous_tangentialProj_grad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {N : E → E} {g : E → ℝ}
    (hN : Continuous N) (hg : ContDiff ℝ 2 g) :
    Continuous (fun z : E ↦ tangentialProj (N z) (∇ g z)) := by
  have hgr : Continuous (∇ g) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((hg.of_le (by norm_num)).continuous_fderiv one_ne_zero)
  have hsm : Continuous (fun z : E ↦ ⟪N z, ∇ g z⟫ • N z) :=
    continuous_smul.comp ((hN.inner hgr).prodMk hN)
  have heq : (fun z : E ↦ tangentialProj (N z) (∇ g z)) =
      fun z ↦ ∇ g z - ⟪N z, ∇ g z⟫ • N z := funext fun z ↦ tangentialProj_apply _ _
  rw [heq]
  exact hgr.sub hsm

/-- Continuity of `z ↦ cofactorNorm (id + s • fderiv ℝ X z) (N z)` when `id + s • DX` has positive
determinant everywhere. -/
private lemma continuous_cofactorNorm_flow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X N : E → E} (hX : ContDiff ℝ 2 X)
    (hN : Continuous N) (s : ℝ)
    (hdet : ∀ z, 0 < (ContinuousLinearMap.id ℝ E + s • fderiv ℝ X z).det) :
    Continuous (fun z : E ↦
      cofactorNorm (ContinuousLinearMap.id ℝ E + s • fderiv ℝ X z) (N z)) := by
  let L : E → (E →L[ℝ] E) := fun z ↦ ContinuousLinearMap.id ℝ E + s • fderiv ℝ X z
  have hL_cont : Continuous L :=
    continuous_const.add (((hX.of_le (by norm_num)).continuous_fderiv one_ne_zero).const_smul s)
  have hdet_c : Continuous (fun z ↦ (L z).det) := by
    let b := Module.finBasis ℝ E
    let entry (i j : Fin (finrank ℝ E)) : (E →L[ℝ] E) →L[ℝ] ℝ :=
      ((b.coord i).toContinuousLinearMap).comp (ContinuousLinearMap.apply ℝ E (b j))
    have hdet_eq (z : E) : (L z).det = ∑ σ : Equiv.Perm (Fin (finrank ℝ E)),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin (finrank ℝ E), entry (σ i) i (L z) := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [Units.smul_def, zsmul_eq_mul]
      congr 1; exact Finset.prod_congr rfl fun i _ ↦ by simp [entry, LinearMap.toMatrix_apply]
    have hfun : (fun z ↦ (L z).det) = fun z ↦ ∑ σ : Equiv.Perm (Fin (finrank ℝ E)),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin (finrank ℝ E), entry (σ i) i (L z) := funext hdet_eq
    rw [hfun]
    exact continuous_finsetSum _ fun σ _ ↦ continuous_const.mul
      (continuous_finsetProd _ fun i _ ↦ (entry (σ i) i).continuous.comp hL_cont)
  have hinv_c : Continuous (fun z ↦ Ring.inverse (L z)) := by
    rw [continuous_iff_continuousAt]
    intro z
    obtain ⟨u0, hu0⟩ :=
      (LinearMap.isUnit_iff_isUnit_det (L z).toLinearMap).mpr (isUnit_iff_ne_zero.mpr (hdet z).ne')
    let eL : E ≃ₗ[ℝ] E := LinearEquiv.ofLinearMap (L z).toLinearMap (↑u0⁻¹ : E →ₗ[ℝ] E)
      (by rw [← hu0]; exact u0.mul_inv) (by rw [← hu0]; exact u0.inv_mul)
    let e : E ≃L[ℝ] E := eL.toContinuousLinearEquiv
    have he : (e : E →L[ℝ] E) = L z := by ext v; rfl
    let u : (E →L[ℝ] E)ˣ := ⟨L z, (e.symm : E →L[ℝ] E),
      by ext v; change L z (e.symm v) = v; rw [← he]; exact e.apply_symm_apply v,
      by ext v; change e.symm (L z v) = v; rw [← he]; exact e.symm_apply_apply v⟩
    have h1 : ContinuousAt Ring.inverse (L z) := by
      exact (contDiffAt_ringInverse ℝ u (n := (0 : WithTop ℕ∞))).continuousAt
    exact h1.comp hL_cont.continuousAt
  have hadj_c : Continuous (fun z ↦ (L z).det • (Ring.inverse (L z)).adjoint (N z)) :=
    continuous_smul.comp (hdet_c.prodMk
      ((ContinuousLinearMap.adjoint.continuous.comp hinv_c).clm_apply hN))
  have heq : (fun z : E ↦ cofactorNorm (L z) (N z)) =
      fun z : E ↦ ‖(L z).det • (Ring.inverse (L z)).adjoint (N z)‖ :=
    funext fun z ↦ cofactorNorm_apply (L z) (N z)
  exact heq ▸ hadj_c.norm

/-- Continuity of `graphLaplacian u f` on an open set `U` where `u, f ∈ C²(U)` and `H_u ≡ 0`. -/
private lemma continuousOn_graphLaplacian_of_minimal {n : ℕ}
    {u f : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hf : ContDiffOn ℝ 2 f U)
    (hH : ∀ x ∈ U, graphMeanCurvature u x = 0) :
    ContinuousOn (graphLaplacian u f) U := by
  have hgu : ContinuousOn (∇ u) U :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      ((hu.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn)
  have hinv_cont (i j : Fin n) :
      ContinuousOn (fun x ↦ invGraphMetricMatrix (∇ u x) i j) U := by
    have heq : (fun x ↦ invGraphMetricMatrix (∇ u x) i j) =
        fun x ↦ (if i = j then (1 : ℝ) else 0) -
          (∇ u x) i * (∇ u x) j / (1 + ‖∇ u x‖ ^ 2) :=
      funext fun x ↦ invGraphMetricMatrix_apply (∇ u x) i j
    rw [heq]
    have hgi : ContinuousOn (fun x ↦ (∇ u x) i) U :=
      (EuclideanSpace.proj i).continuous.comp_continuousOn hgu
    have hgj : ContinuousOn (fun x ↦ (∇ u x) j) U :=
      (EuclideanSpace.proj j).continuous.comp_continuousOn hgu
    refine continuousOn_const.sub ((hgi.mul hgj).div
      (continuousOn_const.add (hgu.norm.pow 2)) fun x _ ↦ by positivity)
  have hf2 : ContinuousOn (fderiv ℝ (fderiv ℝ f)) U :=
    ((hf.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).fderiv_of_isOpen hU
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
  have hhess_cont (i j : Fin n) : ContinuousOn (fun x ↦ graphHessianMatrix f x i j) U := by
    have heq : (fun x ↦ graphHessianMatrix f x i j) =
        fun x ↦ fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
      funext fun x ↦ graphHessianMatrix_apply f x i j
    rw [heq]
    exact (hf2.clm_apply continuousOn_const).clm_apply continuousOn_const
  have hsum : ContinuousOn (fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix (∇ u x) i j * graphHessianMatrix f x i j) U :=
    continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      (hinv_cont i j).mul (hhess_cont i j)
  exact hsum.congr fun x hx ↦
    graphLaplacian_eq_sum_of_minimal (hu.contDiffAt (hU.mem_nhds hx))
      (hf.contDiffAt (hU.mem_nhds hx)) (hH x hx)

end GlobalExtensions

section GlobalStability

variable {m : ℕ}

/-- **Global second-variation stability inequality for smooth minimal cones**: for `m ≥ 1`, any
smooth minimal cone `C ⊂ ℝ^{m+1}`, and any `ψ ∈ C_c²(ℝ^{m+1} \ {0})`,
`∫_{∂*C} |A|² ψ² ∂μHE[m] ≤ ∫_{∂*C} ‖P_ν(∇ ψ)‖² ∂μHE[m]`. -/
theorem IsSmoothMinimalCone.integral_smoothSecondFFNormSq_mul_sq_le
    {C : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hC : IsSmoothMinimalCone C)
    {ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hψ_cd : ContDiff ℝ 2 ψ)
    (hψ_hc : HasCompactSupport ψ) (hψ0 : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∉ tsupport ψ) :
    ∫ z in reducedBoundary volume (⊤ : Opens _) C,
        smoothSecondFFNormSq C z * ψ z ^ 2 ∂μHE[m] ≤
      ∫ z in reducedBoundary volume (⊤ : Opens _) C,
        ‖tangentialProj (outerNormal volume (⊤ : Opens _) C z) (∇ ψ z)‖ ^ 2 ∂μHE[m] := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let K : Set E := tsupport ψ
  have hK_cpt : IsCompact K := hψ_hc.isCompact
  obtain ⟨W, k, c, ρ, hW_open, hKW, _, _, hsum, hρ0, hρc⟩ :=
    hC.exists_chart_partition_of_unity hK_cpt hψ0
  obtain ⟨N, A2, hN_cd, hA2_cd, hN_eq, hA2_eq⟩ :=
    hC.exists_normal_and_secondFF_of_partition c ρ hsum hρ0 hρc
  -- Normal variation vector field `X = ψ • N`.
  let X : E → E := fun z ↦ ψ z • N z
  have hX_cd : ContDiff ℝ 2 X := hψ_cd.smul hN_cd
  have hX_zero : ∀ z ∉ K, X z = 0 := fun z hz ↦ by
    simp [X, image_eq_zero_of_notMem_tsupport hz]
  have hDX_cont : Continuous (fderiv ℝ X) :=
    (hX_cd.of_le (by norm_num)).continuous_fderiv one_ne_zero
  obtain ⟨M₀, hM₀⟩ := hK_cpt.exists_bound_of_continuousOn hDX_cont.continuousOn
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hDX_le : ∀ z : E, ‖fderiv ℝ X z‖ ≤ M := by
    intro z
    by_cases hz : z ∈ K
    · exact (hM₀ z hz).trans (le_max_left _ _)
    · have hev : X =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with x hx
        exact hX_zero x hx
      have h0 : fderiv ℝ X z = 0 := by rw [hev.fderiv_eq]; simp
      rw [h0, norm_zero]
      exact hM_nn
  let δ : ℝ := (2 * (M + 1))⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr (by linarith)
  have hδM : δ * M ≤ 1 / 2 := by
    have hM1 : 0 < M + 1 := by linarith
    calc δ * M ≤ δ * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
      _ = 1 / 2 := by dsimp only [δ]; field_simp [hM1.ne']
  obtain ⟨C₀, _, hbound⟩ := exists_cofactorNorm_symm_second_diff_bound (E := E) hM_nn hδ_pos hδM
  -- Measure finiteness on `R_K := ∂*C ∩ K`.
  let R_K : Set E := reducedBoundary volume (⊤ : Opens _) C ∩ K
  have hRK_meas : MeasurableSet R_K :=
    measurableSet_reducedBoundary_measurability.inter hK_cpt.isClosed.measurableSet
  have hRK_fin : μHE[m] R_K < (∞ : ℝ≥0∞) := by
    simpa [finrank_euclideanSpace_fin] using
      euclideanHausdorffMeasure_reducedBoundary_inter_lt_top (Ω := (⊤ : Opens _)) C hK_cpt
        (subset_univ _)
  -- For `t ∈ ℝ` with `0 < |t| ≤ δ`, apply the master variation inequality at `+t` and `-t`.
  let g : ℝ → E → ℝ := fun t z ↦
    (cofactorNorm (ContinuousLinearMap.id ℝ E + t • fderiv ℝ X z)
        (outerNormal volume (⊤ : Opens _) C z) +
      cofactorNorm (ContinuousLinearMap.id ℝ E + (-t) • fderiv ℝ X z)
        (outerNormal volume (⊤ : Opens _) C z) - 2) / t ^ 2
  have hfderiv_flow (t : ℝ) (z : E) :
      fderiv ℝ (fun x : E ↦ x + t • X x) z = ContinuousLinearMap.id ℝ E + t • fderiv ℝ X z := by
    have h1 : HasFDerivAt (fun x : E ↦ x + t • X x)
        (ContinuousLinearMap.id ℝ E + t • fderiv ℝ X z) z :=
      (hasFDerivAt_id z).add (((hX_cd.differentiable (by norm_num) z).hasFDerivAt).const_smul t)
    exact h1.fderiv
  have hdet_pos_of_le (s : ℝ) (hs : |s| ≤ δ) :
      ∀ z : E, 0 < (ContinuousLinearMap.id ℝ E + s • fderiv ℝ X z).det := by
    have hsM : |s| * M ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hs hM_nn).trans hδM
    obtain ⟨_, _, _, _, hdet, _⟩ := exists_diffeo_id_add_smul hX_cd hDX_le hsM
    intro z; rw [← hfderiv_flow s z]; exact hdet z
  have hgt_int_nonneg (t : ℝ) (_ht0 : 0 < |t|) (htδ : |t| ≤ δ) :
      0 ≤ ∫ z in R_K, g t z ∂μHE[m] := by
    have hstep (s : ℝ) (hs : |s| ≤ δ) :
        0 ≤ ∫ z in R_K,
          (cofactorNorm (ContinuousLinearMap.id ℝ E + s • fderiv ℝ X z)
            (outerNormal volume (⊤ : Opens _) C z) - 1) ∂μHE[m] ∧
        IntegrableOn (fun z ↦
          cofactorNorm (ContinuousLinearMap.id ℝ E + s • fderiv ℝ X z)
            (outerNormal volume (⊤ : Opens _) C z) - 1) R_K μHE[m] := by
      have hsM : |s| * M ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hs hM_nn).trans hδM
      obtain ⟨Ψ, hleft, hright, hΨ_cont, hdet, _⟩ := exists_diffeo_id_add_smul hX_cd hDX_le hsM
      have hΦ_cd : ContDiff ℝ 2 (fun x : E ↦ x + s • X x) :=
        contDiff_id.add (hX_cd.const_smul s)
      have hΦ_id : ∀ x ∉ K, x + s • X x = x := fun x hx ↦ by simp [hX_zero x hx]
      have h0 := hC.isMinimizer.zero_le_integral_cofactor_sub_one hleft hright hΦ_cd hΨ_cont
        hdet hK_cpt (subset_univ _) hΦ_id
      have hfinrank : finrank ℝ E - 1 = m := by simp [E]
      rw [hfinrank] at h0
      have h0' : 0 ≤ ∫ z in R_K,
          (cofactorNorm (ContinuousLinearMap.id ℝ E + s • fderiv ℝ X z)
            (outerNormal volume (⊤ : Opens _) C z) - 1) ∂μHE[m] := by
        refine h0.trans_eq (setIntegral_congr_fun hRK_meas fun z _ ↦ ?_)
        rw [hfderiv_flow s z, cofactorNorm_apply]
      refine ⟨h0', ?_⟩
      have hΦ1_cont : Continuous (fun z : E ↦
          cofactorNorm (ContinuousLinearMap.id ℝ E + s • fderiv ℝ X z) (N z) - 1) :=
        (continuous_cofactorNorm_flow hX_cd hN_cd.continuous s (hdet_pos_of_le s hs)).sub
          continuous_const
      exact integrableOn_reducedBoundary_inter_of_eq_continuous hC.isMinimizer.1 hK_cpt
        hΦ1_cont fun z hz ↦ by
          rw [hN_eq z ⟨reducedBoundary_subset_perimeterSupport hz.1, hKW hz.2⟩]
    have hp := hstep t htδ
    have hm' := hstep (-t) (by simpa [abs_neg] using htδ)
    have hsum_nn : 0 ≤ ∫ z in R_K,
        ((cofactorNorm (ContinuousLinearMap.id ℝ E + t • fderiv ℝ X z)
            (outerNormal volume (⊤ : Opens _) C z) - 1) +
          (cofactorNorm (ContinuousLinearMap.id ℝ E + (-t) • fderiv ℝ X z)
            (outerNormal volume (⊤ : Opens _) C z) - 1)) ∂μHE[m] := by
      rw [integral_add hp.2 hm'.2]
      linarith [hp.1, hm'.1]
    have hdiv : ∫ z in R_K, g t z ∂μHE[m] =
        (t ^ 2)⁻¹ * ∫ z in R_K,
          ((cofactorNorm (ContinuousLinearMap.id ℝ E + t • fderiv ℝ X z)
              (outerNormal volume (⊤ : Opens _) C z) - 1) +
            (cofactorNorm (ContinuousLinearMap.id ℝ E + (-t) • fderiv ℝ X z)
              (outerNormal volume (⊤ : Opens _) C z) - 1)) ∂μHE[m] := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hRK_meas fun z _ ↦ ?_
      dsimp only [g]; ring
    rw [hdiv]
    exact mul_nonneg (inv_nonneg.mpr (sq_nonneg t)) hsum_nn
  -- Pass `t_n = δ / (n + 1) → 0` by Dominated Convergence.
  let seq : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 1)
  have hseq_pos (n : ℕ) : 0 < seq n := div_pos hδ_pos (by positivity)
  have hseq_le (n : ℕ) : seq n ≤ δ := div_le_self hδ_pos.le (by linarith)
  have hseq_tend : Tendsto seq atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ (hseq_pos n).ne'⟩
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [seq] using tendsto_const_nhds.div_atTop h1
  let limFn : E → ℝ := fun z ↦
    ‖tangentialProj (outerNormal volume (⊤ : Opens _) C z) (∇ ψ z)‖ ^ 2 -
      smoothSecondFFNormSq C z * ψ z ^ 2
  have hlim_pt : ∀ z ∈ R_K, Tendsto (fun n ↦ g (seq n) z) atTop (𝓝 (limFn z)) := by
    intro z hz
    have hz_supp : z ∈ perimeterSupport (⊤ : Opens _) C :=
      reducedBoundary_subset_perimeterSupport hz.1
    have hzW : z ∈ W := hKW hz.2
    have hν_norm : ‖outerNormal volume (⊤ : Opens _) C z‖ = 1 := norm_outerNormal hz.1
    have hlim0 := ((hbound (fderiv ℝ X z) (hDX_le z) hν_norm).2).comp hseq_tend
    -- Identify the limit via a chart containing `z`.
    have hex_chart : ∃ i : Fin k, z ∈ (c i).openDom := by
      by_contra hno
      push Not at hno
      have h0 : ∑ i : Fin k, ρ (some i) z = 0 :=
        Finset.sum_eq_zero fun i _ ↦ image_eq_zero_of_notMem_tsupport fun ht ↦ hno i (hρc i ht)
      have h1 := sum_some_eq_one hsum hρ0 ⟨hz_supp, subset_closure hzW⟩
      linarith
    obtain ⟨i, hi_dom⟩ := hex_chart
    obtain ⟨hyb, hmap⟩ := (c i).map_coord_eq ⟨hz_supp, hi_dom⟩
    let y := (c i).coord z
    have hmap_eq : (c i).base + (c i).scale • (c i).rot (graphImmersion (c i).fn y) = z := by
      rw [← (c i).map_eq]; exact hmap
    have hV_ev : ∀ᶠ y' in 𝓝 y,
        X ((c i).base + (c i).scale • (c i).rot (graphImmersion (c i).fn y')) =
          ψ ((c i).base + (c i).scale • (c i).rot (graphImmersion (c i).fn y')) •
            ((1 : ℝ) • (c i).rot (graphUpwardNormal (c i).fn y')) := by
      have hnhds_W : (c i).map ⁻¹' W ∈ 𝓝 y :=
        ((c i).contDiffOn_map.continuousOn.continuousAt
          (isOpen_ball.mem_nhds hyb)).preimage_mem_nhds (hW_open.mem_nhds (by rwa [hmap]))
      filter_upwards [isOpen_ball.mem_nhds hyb, hnhds_W] with y' hy' hy'W
      have hmem' : (c i).map y' ∈ perimeterSupport (⊤ : Opens _) C ∩ (c i).openDom := by
        rw [(c i).support_inter_openDom]; exact ⟨y', hy', rfl⟩
      have hon' := ((c i).mem_reducedBoundary_and_outerNormal hC.isMinimizer.1 hy').2
      simp only [X, ← (c i).map_eq, one_smul]
      rw [hN_eq ((c i).map y') ⟨hmem'.1, hy'W⟩, hon']
    have htr := trace_tangential_and_sq_of_normal_variation
      (((c i).contDiff.contDiffAt (isOpen_ball.mem_nhds hyb)).of_le (by norm_num))
      (c i).scale_pos (by norm_num : (1 : ℝ) ^ 2 = 1) (c i).base (c i).rot
      (by rw [hmap_eq]; exact hψ_cd.differentiable (by norm_num) z)
      (by rw [hmap_eq]; exact hX_cd.differentiable (by norm_num) z)
      hV_ev
    dsimp only at htr
    have hon := ((c i).mem_reducedBoundary_and_outerNormal hC.isMinimizer.1 hyb).2
    rw [hmap] at hon
    have hA_eq := smoothSecondFFNormSq_chart_map hC.isMinimizer.1 (c i) hyb
    rw [hmap] at hA_eq
    have hH0 : graphMeanCurvature (c i).fn y = 0 := (c i).minimal y hyb
    rw [hmap_eq, one_smul, ← hon, hH0, mul_zero] at htr
    have heq_lim : ‖tangentialProj (outerNormal volume (⊤ : Opens _) C z)
          ((fderiv ℝ X z).adjoint (outerNormal volume (⊤ : Opens _) C z))‖ ^ 2 +
        (LinearMap.trace ℝ E ((tangentialProj (outerNormal volume (⊤ : Opens _) C z)).comp
          ((fderiv ℝ X z).comp
            (tangentialProj (outerNormal volume (⊤ : Opens _) C z)))).toLinearMap) ^ 2 -
        LinearMap.trace ℝ E (((tangentialProj (outerNormal volume (⊤ : Opens _) C z)).comp
          ((fderiv ℝ X z).comp
            (tangentialProj (outerNormal volume (⊤ : Opens _) C z)))).comp
          ((tangentialProj (outerNormal volume (⊤ : Opens _) C z)).comp
            ((fderiv ℝ X z).comp
              (tangentialProj (outerNormal volume (⊤ : Opens _) C z))))).toLinearMap =
        limFn z := by
      rw [htr.1, htr.2.1, htr.2.2, zero_pow two_ne_zero, add_zero]
      dsimp only [limFn]
      rw [hA_eq, div_eq_mul_inv, mul_pow]
      ring
    rwa [heq_lim] at hlim0
  -- Continuity of `g (seq n)` after replacing `outerNormal` with `N` gives `AEStronglyMeasurable`.
  have hg_aesm (n : ℕ) : AEStronglyMeasurable (g (seq n)) (μHE[m].restrict R_K) := by
    have hgn_cont : Continuous (fun z : E ↦
        (cofactorNorm (ContinuousLinearMap.id ℝ E + seq n • fderiv ℝ X z) (N z) +
          cofactorNorm (ContinuousLinearMap.id ℝ E + (-seq n) • fderiv ℝ X z) (N z) - 2) /
          (seq n) ^ 2) :=
      (((continuous_cofactorNorm_flow hX_cd hN_cd.continuous (seq n)
            (hdet_pos_of_le (seq n) (by rw [abs_of_pos (hseq_pos n)]; exact hseq_le n))).add
        (continuous_cofactorNorm_flow hX_cd hN_cd.continuous (-seq n)
            (hdet_pos_of_le (-seq n)
              (by rw [abs_neg, abs_of_pos (hseq_pos n)]; exact hseq_le n)))).sub
        continuous_const).div_const _
    refine (hgn_cont.continuousOn.aestronglyMeasurable hRK_meas).congr
      (ae_restrict_of_forall_mem hRK_meas fun z hz ↦ ?_)
    dsimp only [g]
    rw [hN_eq z ⟨reducedBoundary_subset_perimeterSupport hz.1, hKW hz.2⟩]
  have hbound_ae (n : ℕ) : ∀ᵐ z ∂(μHE[m].restrict R_K), ‖g (seq n) z‖ ≤ C₀ := by
    refine ae_restrict_of_forall_mem hRK_meas fun z hz ↦ ?_
    have hν_norm : ‖outerNormal volume (⊤ : Opens _) C z‖ = 1 := norm_outerNormal hz.1
    rw [Real.norm_eq_abs]
    exact (hbound (fderiv ℝ X z) (hDX_le z) hν_norm).1 (seq n)
      (by rw [abs_of_pos (hseq_pos n)]; exact hseq_pos n)
      (by rw [abs_of_pos (hseq_pos n)]; exact hseq_le n)
  have hconst_int : Integrable (fun _ : E ↦ C₀) (μHE[m].restrict R_K) :=
    integrableOn_const hRK_fin.ne
  have htend_int : Tendsto (fun n ↦ ∫ z in R_K, g (seq n) z ∂μHE[m]) atTop
      (𝓝 (∫ z in R_K, limFn z ∂μHE[m])) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ C₀) hg_aesm hconst_int hbound_ae
      (ae_restrict_of_forall_mem hRK_meas hlim_pt)
  have hlim_nonneg : 0 ≤ ∫ z in R_K, limFn z ∂μHE[m] :=
    ge_of_tendsto' htend_int fun n ↦ hgt_int_nonneg (seq n)
      (by rw [abs_of_pos (hseq_pos n)]; exact hseq_pos n)
      (by rw [abs_of_pos (hseq_pos n)]; exact hseq_le n)
  -- Split `limFn` into two integrable parts and extend from `R_K` to `∂*C`.
  have hgrad_cont : Continuous (fun z : E ↦ ‖tangentialProj (N z) (∇ ψ z)‖ ^ 2) :=
    ((continuous_tangentialProj_grad hN_cd.continuous hψ_cd).norm).pow 2
  have h1_int : IntegrableOn
      (fun z ↦ ‖tangentialProj (outerNormal volume (⊤ : Opens _) C z) (∇ ψ z)‖ ^ 2)
      R_K μHE[m] :=
    integrableOn_reducedBoundary_inter_of_eq_continuous hC.isMinimizer.1 hK_cpt
      hgrad_cont fun z hz ↦ by
        rw [hN_eq z ⟨reducedBoundary_subset_perimeterSupport hz.1, hKW hz.2⟩]
  have h2_int : IntegrableOn (fun z ↦ smoothSecondFFNormSq C z * ψ z ^ 2) R_K μHE[m] :=
    integrableOn_reducedBoundary_inter_of_eq_continuous hC.isMinimizer.1 hK_cpt
      (Continuous.mul hA2_cd.continuous (hψ_cd.continuous.pow 2)) fun z hz ↦ by
        simp only [Pi.mul_apply, Pi.pow_apply]
        rw [hA2_eq z ⟨reducedBoundary_subset_perimeterSupport hz.1, hKW hz.2⟩]
  rw [integral_sub h1_int h2_int] at hlim_nonneg
  rw [setIntegral_reducedBoundary_eq_inter hK_cpt.isClosed.measurableSet (fun z hz ↦ by
      simp [image_eq_zero_of_notMem_tsupport hz]),
    setIntegral_reducedBoundary_eq_inter hK_cpt.isClosed.measurableSet (fun z hz ↦ by
      simp [gradient_of_notMem_tsupport hz])]
  linarith

end GlobalStability

section SimonsIntegralInequality

variable {m : ℕ}

/-- Pointwise gradient identity: for differentiable `ζ, F : E → ℝ` and any vector `ν : E`,
`‖P_ν(∇(ζ F))‖² = F² ‖P_ν(∇ ζ)‖² + ⟪P_ν(∇(ζ² F)), P_ν(∇ F)⟫`. -/
private lemma norm_sq_tangentialProj_grad_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ζ F : E → ℝ} {z ν : E}
    (hζ : DifferentiableAt ℝ ζ z) (hF : DifferentiableAt ℝ F z) :
    ‖tangentialProj ν (∇ (fun x ↦ ζ x * F x) z)‖ ^ 2 =
      F z ^ 2 * ‖tangentialProj ν (∇ ζ z)‖ ^ 2 +
        ⟪tangentialProj ν (∇ (fun x ↦ ζ x ^ 2 * F x) z), tangentialProj ν (∇ F z)⟫ := by
  have hgrad_prod : ∇ (fun x ↦ ζ x * F x) z = F z • ∇ ζ z + ζ z • ∇ F z := by
    have hfd : fderiv ℝ (fun x ↦ ζ x * F x) z =
        F z • fderiv ℝ ζ z + ζ z • fderiv ℝ F z := by
      have h1 := (hζ.hasFDerivAt.fun_mul hF.hasFDerivAt).fderiv
      rw [h1, add_comm]
    change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun x ↦ ζ x * F x) z) =
      F z • (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ ζ z) +
        ζ z • (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ F z)
    rw [hfd, map_add, map_smul, map_smul]
  have hgrad_sq_prod : ∇ (fun x ↦ ζ x ^ 2 * F x) z =
      (2 * ζ z * F z) • ∇ ζ z + ζ z ^ 2 • ∇ F z := by
    have hsq : HasFDerivAt (fun x ↦ ζ x ^ 2) ((2 * ζ z) • fderiv ℝ ζ z) z := by
      have h1 : HasFDerivAt (fun x ↦ ζ x * ζ x) (ζ z • fderiv ℝ ζ z + ζ z • fderiv ℝ ζ z) z :=
        hζ.hasFDerivAt.fun_mul hζ.hasFDerivAt
      have heq : (fun x ↦ ζ x ^ 2) = fun x ↦ ζ x * ζ x := funext fun x ↦ sq (ζ x)
      rw [heq, two_mul, add_smul]
      exact h1
    have hfd : fderiv ℝ (fun x ↦ ζ x ^ 2 * F x) z =
        (2 * ζ z * F z) • fderiv ℝ ζ z + ζ z ^ 2 • fderiv ℝ F z := by
      have h1 := (hsq.fun_mul hF.hasFDerivAt).fderiv
      rw [h1, smul_smul, add_comm]
      congr 2; ring
    change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun x ↦ ζ x ^ 2 * F x) z) =
      (2 * ζ z * F z) • (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ ζ z) +
        ζ z ^ 2 • (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ F z)
    rw [hfd, map_add, map_smul, map_smul]
  rw [hgrad_prod, hgrad_sq_prod, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  let u := tangentialProj ν (∇ ζ z)
  let v := tangentialProj ν (∇ F z)
  change ‖F z • u + ζ z • v‖ ^ 2 =
    F z ^ 2 * ‖u‖ ^ 2 + ⟪(2 * ζ z * F z) • u + ζ z ^ 2 • v, v⟫
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, inner_add_left,
    inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [conj_trivial]
  ring

/-- Helper: a chart integrand continuous on `ball 0 c.radius ∩ c.map ⁻¹' U` and vanishing whenever
`c.map y ∉ K₀` (for compact `K₀ ⊆ U ⊆ c.openDom`) is `IntegrableOn (ball 0 c.radius) volume`. -/
private lemma integrableOn_ball_chart_of_compact_support
    {C : Set (EuclideanSpace ℝ (Fin (m + 1)))} (c : SmoothMinimalChart C)
    {U K₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU_sub : U ⊆ c.openDom)
    (hK₀_cpt : IsCompact K₀) (hK₀_sub : K₀ ⊆ U)
    {h : EuclideanSpace ℝ (Fin m) → ℝ}
    (hh_cont : ContinuousOn h (ball 0 c.radius ∩ c.map ⁻¹' U))
    (hh_zero : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) c.radius, c.map y ∉ K₀ → h y = 0) :
    IntegrableOn h (ball (0 : EuclideanSpace ℝ (Fin m)) c.radius) volume := by
  let K₁ : Set (EuclideanSpace ℝ (Fin m)) :=
    c.coord '' (perimeterSupport (⊤ : Opens _) C ∩ K₀)
  have hK₁_cpt : IsCompact K₁ :=
    (hK₀_cpt.inter_left (isClosed_perimeterSupport_top C)).image c.contDiff_coord.continuous
  have hK₁_sub : K₁ ⊆ ball 0 c.radius ∩ c.map ⁻¹' U := by
    rintro _ ⟨z, ⟨hzs, hzK⟩, rfl⟩
    obtain ⟨hyb, hmap⟩ := c.map_coord_eq ⟨hzs, hU_sub (hK₀_sub hzK)⟩
    exact ⟨hyb, by change c.map (c.coord z) ∈ U; rw [hmap]; exact hK₀_sub hzK⟩
  have hK₁_ball : K₁ ⊆ ball 0 c.radius := hK₁_sub.trans inter_subset_left
  have hh_K₁ : IntegrableOn h K₁ volume := (hh_cont.mono hK₁_sub).integrableOn_compact hK₁_cpt
  have hh_diff : IntegrableOn h (ball 0 c.radius \ K₁) volume := by
    refine (integrableOn_zero (μ := volume) (s := ball 0 c.radius \ K₁)).congr_fun
      (fun y hy ↦ (hh_zero y hy.1 fun hK ↦ hy.2 ?_).symm)
      (measurableSet_ball.diff hK₁_cpt.isClosed.measurableSet)
    have hmem : c.map y ∈ perimeterSupport (⊤ : Opens _) C ∩ c.openDom := by
      rw [c.support_inter_openDom]; exact ⟨y, hy.1, rfl⟩
    exact ⟨c.map y, ⟨hmem.1, hK⟩, c.coord_map y⟩
  rw [← union_sdiff_cancel hK₁_ball]
  exact hh_K₁.union hh_diff

/-- Continuous chart Jacobian weight `c.scale ^ m * graphAreaElement c.fn`. -/
private lemma SmoothMinimalChart.continuousOn_areaWeight
    {C : Set (EuclideanSpace ℝ (Fin (m + 1)))} (c : SmoothMinimalChart C) :
    ContinuousOn (fun y ↦ c.scale ^ m * graphAreaElement c.fn y) (ball 0 c.radius) := by
  have heq : (fun y ↦ c.scale ^ m * graphAreaElement c.fn y) =
      fun y ↦ c.scale ^ m * √(1 + ‖∇ c.fn y‖ ^ 2) :=
    funext fun y ↦ by rw [graphAreaElement_apply]
  rw [heq]
  have hgr : ContinuousOn (∇ c.fn) (ball 0 c.radius) := by
    have hfd := ((c.contDiff.of_le (by norm_num)).fderiv_of_isOpen isOpen_ball
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn
    exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn hfd
  exact continuousOn_const.mul ((continuousOn_const.add (hgr.norm.pow 2)).sqrt)

/-- **Combined Simons–stability integral inequality**: for `m ≥ 1`, any smooth minimal cone
`C ⊂ ℝ^{m+1}`, and any `ζ ∈ C_c²(ℝ^{m+1} \ {0})`,
`2 ∫_{∂*C} ‖z‖⁻² |A|² ζ² ∂μHE[m] ≤ ∫_{∂*C} |A|² ‖P_ν(∇ ζ)‖² ∂μHE[m]`. -/
theorem IsSmoothMinimalCone.integral_radial_simons_le (hm : 1 ≤ m)
    {C : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hC : IsSmoothMinimalCone C)
    {ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hζ_cd : ContDiff ℝ 2 ζ)
    (hζ_hc : HasCompactSupport ζ) (hζ0 : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∉ tsupport ζ) :
    2 * ∫ z in reducedBoundary volume (⊤ : Opens _) C,
        ‖z‖⁻¹ ^ 2 * smoothSecondFFNormSq C z * ζ z ^ 2 ∂μHE[m] ≤
      ∫ z in reducedBoundary volume (⊤ : Opens _) C,
        smoothSecondFFNormSq C z *
          ‖tangentialProj (outerNormal volume (⊤ : Opens _) C z) (∇ ζ z)‖ ^ 2 ∂μHE[m] := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let K : Set E := tsupport ζ
  have hK_cpt : IsCompact K := hζ_hc.isCompact
  have hK_meas : MeasurableSet K := hK_cpt.isClosed.measurableSet
  obtain ⟨W, k, c, ρ, hW_open, hKW, hW0, _, hsum, hρ0, hρc⟩ :=
    hC.exists_chart_partition_of_unity hK_cpt hζ0
  let R_K : Set E := reducedBoundary volume (⊤ : Opens _) C ∩ K
  have hRK_meas : MeasurableSet R_K := measurableSet_reducedBoundary_measurability.inter hK_meas
  obtain ⟨N, A2, hN_cd, hA2_cd, hN_eq, hA2_eq⟩ :=
    hC.exists_normal_and_secondFF_of_partition c ρ hsum hρ0 hρc
  have hζ_tp_cont : Continuous (fun z : E ↦ ‖tangentialProj (N z) (∇ ζ z)‖ ^ 2) :=
    ((continuous_tangentialProj_grad hN_cd.continuous hζ_cd).norm).pow 2
  -- Restrict both target integrals to `R_K`.
  rw [setIntegral_reducedBoundary_eq_inter hK_meas (fun z hz ↦ by
      simp [image_eq_zero_of_notMem_tsupport hz]),
    setIntegral_reducedBoundary_eq_inter hK_meas (fun z hz ↦ by
      simp [gradient_of_notMem_tsupport hz])]
  -- Prove the `ε`-perturbed bound for every `ε > 0`, then send `ε → 0⁺`.
  let D : ℝ := ∫ z in R_K,
    ‖tangentialProj (outerNormal volume (⊤ : Opens _) C z) (∇ ζ z)‖ ^ 2 ∂μHE[m]
  have hD_nn : 0 ≤ D := setIntegral_nonneg hRK_meas fun _ _ ↦ sq_nonneg _
  have h_eps : ∀ ε : ℝ, 0 < ε →
      2 * ∫ z in R_K, ‖z‖⁻¹ ^ 2 * smoothSecondFFNormSq C z * ζ z ^ 2 ∂μHE[m] ≤
        ∫ z in R_K, smoothSecondFFNormSq C z *
          ‖tangentialProj (outerNormal volume (⊤ : Opens _) C z) (∇ ζ z)‖ ^ 2 ∂μHE[m] +
          ε ^ 2 * D := by
    intro ε hε
    let F : E → ℝ := fun z ↦
      ∑ i : Fin k, ρ (some i) z *
        √((c i).scale⁻¹ ^ 2 * graphSecondFFNormSq (c i).fn ((c i).coord z) + ε ^ 2)
    have hF_cd : ContDiff ℝ 2 F := by
      refine ContDiff.sum fun i _ ↦ contDiff_mul_of_tsupport_subset (c i).isOpen_openDom
        (((ρ (some i)).contMDiff.contDiff).of_le (by simp)) (hρc i) ?_
      exact ((c i).contDiffOn_chart_secondFFNormSq.add contDiffOn_const).sqrt fun z hz ↦ by
        have hnn : 0 ≤ graphSecondFFNormSq (c i).fn ((c i).coord z) :=
          graphSecondFFNormSq_nonneg (((c i).contDiff.contDiffAt
            (isOpen_ball.mem_nhds ((c i).coord_mem_ball_of_mem_openDom hz))).of_le (by norm_num))
        positivity
    have hF_eq : ∀ z ∈ perimeterSupport (⊤ : Opens _) C ∩ W,
        F z = √(smoothSecondFFNormSq C z + ε ^ 2) := by
      intro z hz
      have hterm : ∀ i : Fin k,
          ρ (some i) z *
            √((c i).scale⁻¹ ^ 2 * graphSecondFFNormSq (c i).fn ((c i).coord z) + ε ^ 2) =
            ρ (some i) z * √(smoothSecondFFNormSq C z + ε ^ 2) := fun i ↦ by
        by_cases hdom : z ∈ (c i).openDom
        · obtain ⟨hyb, hmap⟩ := (c i).map_coord_eq ⟨hz.1, hdom⟩
          have hA := smoothSecondFFNormSq_chart_map hC.isMinimizer.1 (c i) hyb
          rw [hmap] at hA; rw [hA]
        · simp [image_eq_zero_of_notMem_tsupport fun ht ↦ hdom (hρc i ht)]
      simp only [F, hterm, ← Finset.sum_mul,
        sum_some_eq_one hsum hρ0 ⟨hz.1, subset_closure hz.2⟩, one_mul]
    let ψ : E → ℝ := fun z ↦ ζ z * F z
    let φ : E → ℝ := fun z ↦ ζ z ^ 2 * F z
    have hψ_cd : ContDiff ℝ 2 ψ := hζ_cd.mul hF_cd
    have hφ_cd : ContDiff ℝ 2 φ := (hζ_cd.pow 2).mul hF_cd
    have hψ_hc : HasCompactSupport ψ := hζ_hc.mul_right
    have hζ2_hc : HasCompactSupport (fun z ↦ ζ z ^ 2) := by
      convert hζ_hc.mul_right (f' := ζ) using 1
      ext z; exact sq (ζ z)
    have hφ_hc : HasCompactSupport φ := hζ2_hc.mul_right
    have hψ_supp : tsupport ψ ⊆ K := tsupport_mul_subset_left
    have hφ_supp : tsupport φ ⊆ K :=
      tsupport_mul_subset_left.trans (by
        simpa [sq] using (tsupport_mul_subset_left (f := ζ) (g := ζ)))
    -- Step A: global stability applied to `ψ = ζ * F`.
    have hstab := hC.integral_smoothSecondFFNormSq_mul_sq_le hψ_cd hψ_hc
      (fun h0 ↦ hζ0 (hψ_supp h0))
    rw [setIntegral_reducedBoundary_eq_inter hK_meas (fun z hz ↦ by
        simp [ψ, image_eq_zero_of_notMem_tsupport hz]),
      setIntegral_reducedBoundary_eq_inter hK_meas (fun z hz ↦ by
        have hnot : z ∉ tsupport ψ := fun h ↦ hz (hψ_supp h)
        simp [gradient_of_notMem_tsupport hnot])] at hstab
    -- Split the RHS of stability via `norm_sq_tangentialProj_grad_mul`.
    have hF2_tp_int : IntegrableOn
        (fun z ↦ F z ^ 2 * ‖tangentialProj (outerNormal volume (⊤ : Opens _) C z) (∇ ζ z)‖ ^ 2)
        R_K μHE[m] :=
      integrableOn_reducedBoundary_inter_of_eq_continuous hC.isMinimizer.1 hK_cpt
        ((hF_cd.continuous.pow 2).mul hζ_tp_cont) fun z hz ↦ by
          simp only [Pi.mul_apply, Pi.pow_apply]
          rw [hN_eq z ⟨reducedBoundary_subset_perimeterSupport hz.1, hKW hz.2⟩]
    have hpair_int : IntegrableOn
        (fun z ↦ ⟪tangentialProj (outerNormal volume (⊤ : Opens _) C z) (∇ φ z),
          tangentialProj (outerNormal volume (⊤ : Opens _) C z) (∇ F z)⟫) R_K μHE[m] :=
      integrableOn_reducedBoundary_inter_of_eq_continuous hC.isMinimizer.1 hK_cpt
        ((continuous_tangentialProj_grad hN_cd.continuous hφ_cd).inner
          (continuous_tangentialProj_grad hN_cd.continuous hF_cd)) fun z hz ↦ by
          rw [hN_eq z ⟨reducedBoundary_subset_perimeterSupport hz.1, hKW hz.2⟩]
    have hstab' : ∫ z in R_K, smoothSecondFFNormSq C z * ψ z ^ 2 ∂μHE[m] ≤
        ∫ z in R_K, F z ^ 2 *
          ‖tangentialProj (outerNormal volume (⊤ : Opens _) C z) (∇ ζ z)‖ ^ 2 ∂μHE[m] +
        ∫ z in R_K, ⟪tangentialProj (outerNormal volume (⊤ : Opens _) C z) (∇ φ z),
          tangentialProj (outerNormal volume (⊤ : Opens _) C z) (∇ F z)⟫ ∂μHE[m] := by
      rw [← integral_add hF2_tp_int hpair_int]
      refine hstab.trans_eq (setIntegral_congr_fun hRK_meas fun z _ ↦ ?_)
      exact norm_sq_tangentialProj_grad_mul (hζ_cd.differentiable (by norm_num) z)
        (hF_cd.differentiable (by norm_num) z)
    -- Step B: for each chart `c i`, combine `conical_simons_excess_in_chart` with IBP.
    have hchart (i : Fin k) :
        ∫ z in R_K, ρ (some i) z * (2 * ‖z‖⁻¹ ^ 2 * smoothSecondFFNormSq C z * ζ z ^ 2) ∂μHE[m] ≤
          -∫ z in R_K,
              ⟪tangentialProj (outerNormal volume (⊤ : Opens _) C z)
                (∇ (fun x ↦ ρ (some i) x * φ x) z),
                tangentialProj (outerNormal volume (⊤ : Opens _) C z) (∇ F z)⟫ ∂μHE[m] +
          ∫ z in R_K, ρ (some i) z * (smoothSecondFFNormSq C z * ψ z ^ 2) ∂μHE[m] := by
      let ρi : E → ℝ := ρ (some i)
      have hρi_cd : ContDiff ℝ 2 ρi := ((ρ (some i)).contMDiff.contDiff).of_le (by simp)
      let φi : E → ℝ := fun x ↦ ρi x * φ x
      have hφi_cd : ContDiff ℝ 2 φi := hρi_cd.mul hφ_cd
      have hφi_hc : HasCompactSupport φi := hφ_hc.mul_left
      let Ui : Set E := W ∩ (c i).openDom
      have hUi_open : IsOpen Ui := hW_open.inter (c i).isOpen_openDom
      let K_i : Set E := tsupport ρi ∩ K
      have hKi_cpt : IsCompact K_i := hK_cpt.inter_left (isClosed_tsupport ρi)
      have hKi_sub : K_i ⊆ Ui := fun z hz ↦ ⟨hKW hz.2, hρc i hz.1⟩
      have hφi_supp : tsupport φi ⊆ Ui := fun z hz ↦
        ⟨hKW (hφ_supp (tsupport_mul_subset_right hz)), hρc i (tsupport_mul_subset_left hz)⟩
      -- Pointwise inequality on `ball 0 (c i).radius`.
      let Jw : EuclideanSpace ℝ (Fin m) → ℝ :=
        fun y ↦ (c i).scale ^ m * graphAreaElement (c i).fn y
      let lhs_y : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦
        ρi ((c i).map y) *
          (2 * ‖(c i).map y‖⁻¹ ^ 2 * smoothSecondFFNormSq C ((c i).map y) * ζ ((c i).map y) ^ 2) *
          Jw y
      let lap_y : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦
        φi ((c i).map y) * ((c i).scale⁻¹ ^ 2 * graphLaplacian (c i).fn (F ∘ (c i).map) y) * Jw y
      let rhs2_y : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦
        ρi ((c i).map y) * (smoothSecondFFNormSq C ((c i).map y) * ψ ((c i).map y) ^ 2) * Jw y
      have hpt_le : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) (c i).radius,
          lhs_y y ≤ lap_y y + rhs2_y y := by
        intro y hy
        by_cases hyW : (c i).map y ∈ W
        · have hz0 : (c i).map y ≠ 0 := hW0 (subset_closure hyW)
          have hmem : (c i).map y ∈ perimeterSupport (⊤ : Opens _) C ∩ (c i).openDom := by
            rw [(c i).support_inter_openDom]; exact ⟨y, hy, rfl⟩
          have hF_ev : (F ∘ (c i).map) =ᶠ[𝓝 y]
              fun ξ ↦ √(smoothSecondFFNormSq C ((c i).map ξ) + ε ^ 2) := by
            have hnhds_W : (c i).map ⁻¹' W ∈ 𝓝 y :=
              ((c i).contDiffOn_map.continuousOn.continuousAt
                (isOpen_ball.mem_nhds hy)).preimage_mem_nhds (hW_open.mem_nhds hyW)
            filter_upwards [isOpen_ball.mem_nhds hy, hnhds_W] with ξ hξ hξW
            have hmem' : (c i).map ξ ∈ perimeterSupport (⊤ : Opens _) C ∩ (c i).openDom := by
              rw [(c i).support_inter_openDom]; exact ⟨ξ, hξ, rfl⟩
            exact hF_eq ((c i).map ξ) ⟨hmem'.1, hξW⟩
          have hlap_eq : graphLaplacian (c i).fn (F ∘ (c i).map) y =
              graphLaplacian (c i).fn
                (fun ξ ↦ √(smoothSecondFFNormSq C ((c i).map ξ) + ε ^ 2)) y :=
            graphLaplacian_congr_of_eventuallyEq
              (((c i).contDiff.contDiffAt (isOpen_ball.mem_nhds hy)).of_le (by norm_num))
              (hF_cd.contDiffAt.comp y (((c i).contDiffOn_map.contDiffAt
                (isOpen_ball.mem_nhds hy)).of_le (by norm_num)))
              ((c i).minimal y hy) hF_ev
          have hsim := conical_simons_excess_in_chart hm hC (c i) hy hz0 hε
          dsimp only at hsim
          have hFy : F ((c i).map y) = √(smoothSecondFFNormSq C ((c i).map y) + ε ^ 2) :=
            hF_eq ((c i).map y) ⟨hmem.1, hyW⟩
          have hwt_nn : 0 ≤ ρi ((c i).map y) * ζ ((c i).map y) ^ 2 * Jw y :=
            mul_nonneg (mul_nonneg (ρ.nonneg (some i) _) (sq_nonneg _))
              (mul_nonneg (pow_nonneg (c i).scale_pos.le m) (graphAreaElement_pos _ _).le)
          have hmul := mul_le_mul_of_nonneg_left hsim hwt_nn
          have hl : lhs_y y = ρi ((c i).map y) * ζ ((c i).map y) ^ 2 * Jw y *
              (2 * ‖(c i).map y‖⁻¹ ^ 2 * smoothSecondFFNormSq C ((c i).map y)) := by
            dsimp only [lhs_y]; ring
          have hr : lap_y y + rhs2_y y = ρi ((c i).map y) * ζ ((c i).map y) ^ 2 * Jw y *
              (√(smoothSecondFFNormSq C ((c i).map y) + ε ^ 2) *
                  ((c i).scale⁻¹ ^ 2 * graphLaplacian (c i).fn
                    (fun ξ ↦ √(smoothSecondFFNormSq C ((c i).map ξ) + ε ^ 2)) y) +
                smoothSecondFFNormSq C ((c i).map y) *
                  √(smoothSecondFFNormSq C ((c i).map y) + ε ^ 2) ^ 2) := by
            dsimp only [lap_y, rhs2_y, φi, φ, ψ]
            rw [hlap_eq, hFy]; ring
          rw [hl, hr]; exact hmul
        · have hζ0' : ζ ((c i).map y) = 0 :=
            image_eq_zero_of_notMem_tsupport fun ht ↦ hyW (hKW ht)
          simp [lhs_y, lap_y, rhs2_y, φi, φ, ψ, hζ0']
      -- Integrability of `lhs_y`, `lap_y`, `rhs2_y` over `ball 0 (c i).radius`.
      have hUi_open_ball : IsOpen (ball (0 : EuclideanSpace ℝ (Fin m)) (c i).radius ∩
          (c i).map ⁻¹' Ui) :=
        (c i).contDiffOn_map.continuousOn.isOpen_inter_preimage isOpen_ball hUi_open
      have hA2_map_cont : ContinuousOn (fun y ↦ smoothSecondFFNormSq C ((c i).map y))
          (ball 0 (c i).radius) :=
        (contDiffOn_smoothSecondFFNormSq_comp_map hC.isMinimizer.1 (c i)).continuousOn
      have hnorm_inv_cont : ContinuousOn (fun y ↦ ‖(c i).map y‖⁻¹ ^ 2)
          (ball 0 (c i).radius ∩ (c i).map ⁻¹' Ui) :=
        (((((c i).contDiffOn_map.continuousOn.mono inter_subset_left).norm).inv₀
          fun y (hy : y ∈ ball 0 (c i).radius ∩ (c i).map ⁻¹' Ui) ↦
            norm_ne_zero_iff.mpr (hW0 (subset_closure hy.2.1))).pow 2)
      have hlhs_int : IntegrableOn lhs_y (ball 0 (c i).radius) volume := by
        refine integrableOn_ball_chart_of_compact_support (c i) inter_subset_right hKi_cpt hKi_sub
          ?_ (fun y _ hnot ↦ ?_)
        · exact (((hρi_cd.continuous.comp_continuousOn ((c i).contDiffOn_map.continuousOn.mono
              inter_subset_left)).mul
            (((continuousOn_const.mul hnorm_inv_cont).mul
              (hA2_map_cont.mono inter_subset_left)).mul
              (((hζ_cd.continuous.pow 2).comp_continuousOn
                ((c i).contDiffOn_map.continuousOn.mono inter_subset_left))))).mul
            ((c i).continuousOn_areaWeight.mono inter_subset_left))
        · by_cases h1 : (c i).map y ∈ tsupport ρi
          · have h2 : (c i).map y ∉ K := fun hk ↦ hnot ⟨h1, hk⟩
            simp [lhs_y, image_eq_zero_of_notMem_tsupport h2]
          · simp [lhs_y, image_eq_zero_of_notMem_tsupport h1]
      have hrhs2_int : IntegrableOn rhs2_y (ball 0 (c i).radius) volume := by
        refine integrableOn_ball_chart_of_compact_support (c i) inter_subset_right hKi_cpt hKi_sub
          ?_ (fun y _ hnot ↦ ?_)
        · exact (((hρi_cd.continuous.comp_continuousOn ((c i).contDiffOn_map.continuousOn.mono
              inter_subset_left)).mul
            ((hA2_map_cont.mono inter_subset_left).mul
              ((hψ_cd.continuous.pow 2).comp_continuousOn
                ((c i).contDiffOn_map.continuousOn.mono inter_subset_left)))).mul
            ((c i).continuousOn_areaWeight.mono inter_subset_left))
        · by_cases h1 : (c i).map y ∈ tsupport ρi
          · have h2 : (c i).map y ∉ K := fun hk ↦ hnot ⟨h1, hk⟩
            simp [rhs2_y, ψ, image_eq_zero_of_notMem_tsupport h2]
          · simp [rhs2_y, image_eq_zero_of_notMem_tsupport h1]
      have hlap_int : IntegrableOn lap_y (ball 0 (c i).radius) volume := by
        refine integrableOn_ball_chart_of_compact_support (c i) inter_subset_right hKi_cpt hKi_sub
          ?_ (fun y _ hnot ↦ ?_)
        · have hlap_c : ContinuousOn (graphLaplacian (c i).fn (F ∘ (c i).map))
              (ball 0 (c i).radius ∩ (c i).map ⁻¹' Ui) :=
            continuousOn_graphLaplacian_of_minimal hUi_open_ball
              ((c i).contDiff.mono inter_subset_left |>.of_le (by norm_num))
              (hF_cd.comp_contDiffOn (((c i).contDiffOn_map.mono inter_subset_left).of_le
                (by norm_num)))
              (fun y hy ↦ (c i).minimal y hy.1)
          exact (((hφi_cd.continuous.comp_continuousOn ((c i).contDiffOn_map.continuousOn.mono
              inter_subset_left)).mul (continuousOn_const.mul hlap_c)).mul
            ((c i).continuousOn_areaWeight.mono inter_subset_left))
        · by_cases h1 : (c i).map y ∈ tsupport ρi
          · have h2 : (c i).map y ∉ K := fun hk ↦ hnot ⟨h1, hk⟩
            simp [lap_y, φi, φ, image_eq_zero_of_notMem_tsupport h2]
          · simp [lap_y, φi, image_eq_zero_of_notMem_tsupport h1]
      have hint_ball : ∫ y in ball 0 (c i).radius, lhs_y y ≤
          (∫ y in ball 0 (c i).radius, lap_y y) + ∫ y in ball 0 (c i).radius, rhs2_y y := by
        rw [← integral_add hlap_int hrhs2_int]
        exact setIntegral_mono_on hlhs_int (hlap_int.add hrhs2_int) measurableSet_ball hpt_le
      -- Transfer the three ball integrals back to `R_K`.
      have hibp := chart_integral_graphLaplacian_mul hm hC.isMinimizer.1 (c i) hUi_open
        inter_subset_right hF_cd.contDiffOn (hφi_cd.of_le (by norm_num)) hφi_hc hφi_supp
      have hdom_eq (g₀ : E → ℝ) (hg₀_zero : ∀ z ∉ K_i, g₀ z = 0) :
          ∫ z in reducedBoundary volume (⊤ : Opens _) C ∩ (c i).openDom, g₀ z ∂μHE[m] =
            ∫ z in R_K, g₀ z ∂μHE[m] := by
        have h1 : ∫ z in reducedBoundary volume (⊤ : Opens _) C ∩ (c i).openDom, g₀ z ∂μHE[m] =
            ∫ z in reducedBoundary volume (⊤ : Opens _) C ∩ K_i, g₀ z ∂μHE[m] :=
          setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
            (measurableSet_reducedBoundary_measurability.inter
              (c i).isOpen_openDom.measurableSet).nullMeasurableSet
            (inter_subset_inter_right _ (hKi_sub.trans inter_subset_right))
            (Eventually.of_forall fun z hz ↦ hg₀_zero z fun hK ↦ hz.2 ⟨hz.1.1, hK⟩)
        have h2 : ∫ z in R_K, g₀ z ∂μHE[m] =
            ∫ z in reducedBoundary volume (⊤ : Opens _) C ∩ K_i, g₀ z ∂μHE[m] :=
          setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hRK_meas.nullMeasurableSet
            (inter_subset_inter_right _ inter_subset_right)
            (Eventually.of_forall fun z hz ↦ hg₀_zero z fun hK ↦ hz.2 ⟨hz.1.1, hK⟩)
        rw [h1, h2]
      have hlap_RK : ∫ y in ball 0 (c i).radius, lap_y y =
          -∫ z in R_K,
            ⟪tangentialProj (outerNormal volume (⊤ : Opens _) C z) (∇ φi z),
              tangentialProj (outerNormal volume (⊤ : Opens _) C z) (∇ F z)⟫ ∂μHE[m] := by
        rw [hibp, hdom_eq]
        intro z hz
        have hnot : z ∉ tsupport φi := fun ht ↦
          hz ⟨tsupport_mul_subset_left ht, hφ_supp (tsupport_mul_subset_right ht)⟩
        simp [gradient_of_notMem_tsupport hnot]
      have hlhs_RK : ∫ y in ball 0 (c i).radius, lhs_y y =
          ∫ z in R_K, ρi z * (2 * ‖z‖⁻¹ ^ 2 * smoothSecondFFNormSq C z * ζ z ^ 2) ∂μHE[m] := by
        have hg_aesm : AEStronglyMeasurable
            (fun z ↦ ρi z * (2 * ‖z‖⁻¹ ^ 2 * smoothSecondFFNormSq C z * ζ z ^ 2))
            (μHE[m].restrict (reducedBoundary volume (⊤ : Opens _) C ∩ (c i).openDom)) := by
          have hmeas_d : MeasurableSet (reducedBoundary volume (⊤ : Opens _) C ∩ (c i).openDom) :=
            measurableSet_reducedBoundary_measurability.inter (c i).isOpen_openDom.measurableSet
          have hg_c : Continuous (fun z : E ↦
              (ρi z * ζ z ^ 2) * (2 * ‖z‖⁻¹ ^ 2 * A2 z)) := by
            rw [continuous_iff_continuousAt]
            intro z
            by_cases hzW : z ∈ W
            · have hz0 : z ≠ 0 := hW0 (subset_closure hzW)
              exact (hρi_cd.continuous.continuousAt.mul
                  (hζ_cd.continuous.continuousAt.pow 2)).mul
                ((continuousAt_const.mul ((continuousAt_id.norm.inv₀
                  (norm_ne_zero_iff.mpr hz0)).pow 2)).mul hA2_cd.continuous.continuousAt)
            · have hev : (fun x : E ↦ (ρi x * ζ x ^ 2) * (2 * ‖x‖⁻¹ ^ 2 * A2 x)) =ᶠ[𝓝 z] 0 := by
                filter_upwards [(isClosed_tsupport ζ).isOpen_compl.mem_nhds
                  fun ht ↦ hzW (hKW ht)] with x hx
                simp [image_eq_zero_of_notMem_tsupport hx]
              exact continuousAt_const.congr hev.symm
          refine hg_c.aestronglyMeasurable.congr (ae_restrict_of_forall_mem hmeas_d fun z hz ↦ ?_)
          dsimp only
          by_cases hzW : z ∈ W
          · rw [hA2_eq z ⟨reducedBoundary_subset_perimeterSupport hz.1, hzW⟩]; ring
          · simp [image_eq_zero_of_notMem_tsupport fun ht ↦ hzW (hKW ht)]
        rw [← (c i).setIntegral_openDom hC.isMinimizer.1 hg_aesm, hdom_eq]
        intro z hz
        by_cases h1 : z ∈ tsupport ρi
        · simp [image_eq_zero_of_notMem_tsupport fun h2 ↦ hz ⟨h1, h2⟩]
        · simp [image_eq_zero_of_notMem_tsupport h1]
      have hrhs2_RK : ∫ y in ball 0 (c i).radius, rhs2_y y =
          ∫ z in R_K, ρi z * (smoothSecondFFNormSq C z * ψ z ^ 2) ∂μHE[m] := by
        have hg_aesm : AEStronglyMeasurable
            (fun z ↦ ρi z * (smoothSecondFFNormSq C z * ψ z ^ 2))
            (μHE[m].restrict (reducedBoundary volume (⊤ : Opens _) C ∩ (c i).openDom)) := by
          have hmeas_d : MeasurableSet (reducedBoundary volume (⊤ : Opens _) C ∩ (c i).openDom) :=
            measurableSet_reducedBoundary_measurability.inter (c i).isOpen_openDom.measurableSet
          have hg_c : Continuous (fun z : E ↦ ρi z * (A2 z * ψ z ^ 2)) :=
            hρi_cd.continuous.mul (hA2_cd.continuous.mul (hψ_cd.continuous.pow 2))
          refine hg_c.aestronglyMeasurable.congr (ae_restrict_of_forall_mem hmeas_d fun z hz ↦ ?_)
          dsimp only
          by_cases hzW : z ∈ W
          · rw [hA2_eq z ⟨reducedBoundary_subset_perimeterSupport hz.1, hzW⟩]
          · simp [ψ, image_eq_zero_of_notMem_tsupport fun ht ↦ hzW (hKW ht)]
        rw [← (c i).setIntegral_openDom hC.isMinimizer.1 hg_aesm, hdom_eq]
        intro z hz
        by_cases h1 : z ∈ tsupport ρi
        · simp [ψ, image_eq_zero_of_notMem_tsupport fun h2 ↦ hz ⟨h1, h2⟩]
        · simp [image_eq_zero_of_notMem_tsupport h1]
      rw [← hlhs_RK, ← hlap_RK, ← hrhs2_RK]
      exact hint_ball
    -- Step C: sum `hchart i` over `i : Fin k` and combine with `hstab'`.
    have hsum_ineq := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hchart i
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum_ineq
    -- Integrability of each summand on `R_K` to pull `∑` inside `∫`.
    have hlhs_i_int (i : Fin k) : IntegrableOn
        (fun z ↦ ρ (some i) z * (2 * ‖z‖⁻¹ ^ 2 * smoothSecondFFNormSq C z * ζ z ^ 2))
        R_K μHE[m] := by
      have hg_c : Continuous (fun z : E ↦
          ρ (some i) z * (2 * (if z = 0 then 0 else ‖z‖⁻¹ ^ 2) * A2 z * ζ z ^ 2)) := by
        rw [continuous_iff_continuousAt]
        intro z
        by_cases hzW : z ∈ W
        · have hz0 : z ≠ 0 := hW0 (subset_closure hzW)
          have hev : (fun x : E ↦
              ρ (some i) x * (2 * (if x = 0 then 0 else ‖x‖⁻¹ ^ 2) * A2 x * ζ x ^ 2)) =ᶠ[𝓝 z]
              fun x ↦ ρ (some i) x * (2 * ‖x‖⁻¹ ^ 2 * A2 x * ζ x ^ 2) := by
            filter_upwards [isOpen_ne.mem_nhds hz0] with x hx; simp [hx]
          refine (ContinuousAt.congr ?_ hev.symm)
          exact (((ρ (some i)).contMDiff.contDiff.continuous.continuousAt).mul
            (((continuousAt_const.mul ((continuousAt_id.norm.inv₀
              (norm_ne_zero_iff.mpr hz0)).pow 2)).mul hA2_cd.continuous.continuousAt).mul
              (hζ_cd.continuous.continuousAt.pow 2)))
        · have hev : (fun x : E ↦
              ρ (some i) x * (2 * (if x = 0 then 0 else ‖x‖⁻¹ ^ 2) * A2 x * ζ x ^ 2)) =ᶠ[𝓝 z]
              0 := by
            filter_upwards [(isClosed_tsupport ζ).isOpen_compl.mem_nhds
              fun ht ↦ hzW (hKW ht)] with x hx
            simp [image_eq_zero_of_notMem_tsupport hx]
          exact continuousAt_const.congr hev.symm
      exact integrableOn_reducedBoundary_inter_of_eq_continuous hC.isMinimizer.1 hK_cpt hg_c
        fun z hz ↦ by
          have hz0 : z ≠ 0 := hW0 (subset_closure (hKW hz.2))
          simp only [hz0, ↓reduceIte]
          rw [hA2_eq z ⟨reducedBoundary_subset_perimeterSupport hz.1, hKW hz.2⟩]
    have hpair_i_int (i : Fin k) : IntegrableOn
        (fun z ↦ ⟪tangentialProj (outerNormal volume (⊤ : Opens _) C z)
            (∇ (fun x ↦ ρ (some i) x * φ x) z),
          tangentialProj (outerNormal volume (⊤ : Opens _) C z) (∇ F z)⟫) R_K μHE[m] := by
      have hφi_cd : ContDiff ℝ 2 (fun x ↦ ρ (some i) x * φ x) :=
        (((ρ (some i)).contMDiff.contDiff).of_le (by simp)).mul hφ_cd
      exact integrableOn_reducedBoundary_inter_of_eq_continuous hC.isMinimizer.1 hK_cpt
        ((continuous_tangentialProj_grad hN_cd.continuous hφi_cd).inner
          (continuous_tangentialProj_grad hN_cd.continuous hF_cd)) fun z hz ↦ by
          rw [hN_eq z ⟨reducedBoundary_subset_perimeterSupport hz.1, hKW hz.2⟩]
    have hrhs2_i_int (i : Fin k) : IntegrableOn
        (fun z ↦ ρ (some i) z * (smoothSecondFFNormSq C z * ψ z ^ 2)) R_K μHE[m] :=
      integrableOn_reducedBoundary_inter_of_eq_continuous hC.isMinimizer.1 hK_cpt
        ((((ρ (some i)).contMDiff.contDiff.continuous).mul
          (hA2_cd.continuous.mul (hψ_cd.continuous.pow 2)))) fun z hz ↦ by
          simp only [Pi.mul_apply, Pi.pow_apply]
          rw [hA2_eq z ⟨reducedBoundary_subset_perimeterSupport hz.1, hKW hz.2⟩]
    rw [← integral_finsetSum _ fun i _ ↦ hlhs_i_int i,
      ← integral_finsetSum _ fun i _ ↦ hpair_i_int i,
      ← integral_finsetSum _ fun i _ ↦ hrhs2_i_int i] at hsum_ineq
    -- Simplify the three summed integrands on `R_K`.
    have hsum_lhs : ∫ z in R_K,
          ∑ i : Fin k, ρ (some i) z * (2 * ‖z‖⁻¹ ^ 2 * smoothSecondFFNormSq C z * ζ z ^ 2) ∂μHE[m] =
        2 * ∫ z in R_K, ‖z‖⁻¹ ^ 2 * smoothSecondFFNormSq C z * ζ z ^ 2 ∂μHE[m] := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hRK_meas fun z hz ↦ ?_
      rw [← Finset.sum_mul, sum_some_eq_one hsum hρ0
        ⟨reducedBoundary_subset_perimeterSupport hz.1, subset_closure (hKW hz.2)⟩, one_mul]
      ring
    have hsum_rhs2 : ∫ z in R_K,
          ∑ i : Fin k, ρ (some i) z * (smoothSecondFFNormSq C z * ψ z ^ 2) ∂μHE[m] =
        ∫ z in R_K, smoothSecondFFNormSq C z * ψ z ^ 2 ∂μHE[m] := by
      refine setIntegral_congr_fun hRK_meas fun z hz ↦ ?_
      rw [← Finset.sum_mul, sum_some_eq_one hsum hρ0
        ⟨reducedBoundary_subset_perimeterSupport hz.1, subset_closure (hKW hz.2)⟩, one_mul]
    have hsum_pair : ∫ z in R_K,
          ∑ i : Fin k, ⟪tangentialProj (outerNormal volume (⊤ : Opens _) C z)
              (∇ (fun x ↦ ρ (some i) x * φ x) z),
            tangentialProj (outerNormal volume (⊤ : Opens _) C z) (∇ F z)⟫ ∂μHE[m] =
        ∫ z in R_K, ⟪tangentialProj (outerNormal volume (⊤ : Opens _) C z) (∇ φ z),
          tangentialProj (outerNormal volume (⊤ : Opens _) C z) (∇ F z)⟫ ∂μHE[m] := by
      refine setIntegral_congr_fun hRK_meas fun z hz ↦ ?_
      rw [← sum_inner, ← map_sum]
      congr 2
      have hev : (fun x ↦ ∑ i : Fin k, ρ (some i) x * φ x) =ᶠ[𝓝 z] φ := by
        filter_upwards [sum_some_eventuallyEq_one hW_open hsum hρ0
          ⟨reducedBoundary_subset_perimeterSupport hz.1, hKW hz.2⟩] with x hx
        simp only [Pi.one_apply] at hx
        rw [← Finset.sum_mul, hx, one_mul]
      have hfd_sum : fderiv ℝ (fun x ↦ ∑ i : Fin k, ρ (some i) x * φ x) z =
          ∑ i : Fin k, fderiv ℝ (fun x ↦ ρ (some i) x * φ x) z :=
        fderiv_fun_sum fun i _ ↦
          ((((ρ (some i)).contMDiff.contDiff.differentiable (by simp) z)).mul
            (hφ_cd.differentiable (by norm_num) z))
      have hfd_eq : ∑ i : Fin k, fderiv ℝ (fun x ↦ ρ (some i) x * φ x) z = fderiv ℝ φ z := by
        rw [← hfd_sum, hev.fderiv_eq]
      change ∑ i : Fin k, (InnerProductSpace.toDual ℝ E).symm
          (fderiv ℝ (fun x ↦ ρ (some i) x * φ x) z) =
        (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ z)
      rw [← map_sum, hfd_eq]
    rw [hsum_lhs, hsum_rhs2, hsum_pair] at hsum_ineq
    -- Rewrite `∫ F² ‖P_ν(∇ ζ)‖²` as `∫ |A|² ‖P_ν(∇ ζ)‖² + ε² * D`.
    have hA2_tp_int : IntegrableOn
        (fun z ↦ smoothSecondFFNormSq C z *
          ‖tangentialProj (outerNormal volume (⊤ : Opens _) C z) (∇ ζ z)‖ ^ 2) R_K μHE[m] :=
      integrableOn_reducedBoundary_inter_of_eq_continuous hC.isMinimizer.1 hK_cpt
        (hA2_cd.continuous.mul hζ_tp_cont) fun z hz ↦ by
          simp only [Pi.mul_apply]
          rw [hA2_eq z ⟨reducedBoundary_subset_perimeterSupport hz.1, hKW hz.2⟩,
            hN_eq z ⟨reducedBoundary_subset_perimeterSupport hz.1, hKW hz.2⟩]
    have htp_int : IntegrableOn
        (fun z ↦ ‖tangentialProj (outerNormal volume (⊤ : Opens _) C z) (∇ ζ z)‖ ^ 2)
        R_K μHE[m] :=
      integrableOn_reducedBoundary_inter_of_eq_continuous hC.isMinimizer.1 hK_cpt
        hζ_tp_cont fun z hz ↦ by
          rw [hN_eq z ⟨reducedBoundary_subset_perimeterSupport hz.1, hKW hz.2⟩]
    have hF2_split : ∫ z in R_K, F z ^ 2 *
          ‖tangentialProj (outerNormal volume (⊤ : Opens _) C z) (∇ ζ z)‖ ^ 2 ∂μHE[m] =
        ∫ z in R_K, smoothSecondFFNormSq C z *
          ‖tangentialProj (outerNormal volume (⊤ : Opens _) C z) (∇ ζ z)‖ ^ 2 ∂μHE[m] +
        ε ^ 2 * D := by
      rw [← integral_const_mul, ← integral_add hA2_tp_int (htp_int.const_mul (ε ^ 2))]
      refine setIntegral_congr_fun hRK_meas fun z hz ↦ ?_
      have hnn : 0 ≤ smoothSecondFFNormSq C z := smoothSecondFFNormSq_nonneg C z
      rw [hF_eq z ⟨reducedBoundary_subset_perimeterSupport hz.1, hKW hz.2⟩,
        Real.sq_sqrt (by positivity)]
      ring
    linarith
  -- Pass `ε → 0⁺`.
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := √(δ / (D + 1))
  have hε : 0 < ε := Real.sqrt_pos.mpr (div_pos hδ (by linarith))
  have hε_sq : ε ^ 2 = δ / (D + 1) := Real.sq_sqrt (div_nonneg hδ.le (by linarith))
  have hle := h_eps ε hε
  have hsmall : ε ^ 2 * D ≤ δ := by
    rw [hε_sq, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

end SimonsIntegralInequality

end TauCeti
