module

public import PaperLib.Geometry.MeanCurvatureBernstein.TiltExcess
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Convolution
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Isometry
import TauCeti.Analysis.BoundedVariation.Translation
import TauCeti.Analysis.Distribution.TestFunction.NormDuality
import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Cylindrical Slicing, Horizontal Difference Bounds, and Slab Monotonicity

This module develops the cylindrical slicing tools used for the De Giorgi height bound and
excess-decay regularity of perimeter minimizers in `ℝ^{n+1}` (`n ≥ 1`):

1. **Open cylinders and slabs (`openCylinder`, `openSlab`)** and the connectedness dichotomy
   `empty_or_full_of_isConnected_disjoint_perimeterSupport`.
2. **Horizontal translation difference bound (`horizontal_translation_diff_le`)**: `L¹` shift bound
   via segment averaging (`exists_testFunction_eq_intervalIntegral`), norm duality
   (`iSup_ofReal_integral_apply_eq_setLIntegral_enorm`), and De Giorgi–Gauss–Green.
3. **Slice product bound (`lintegral_slice_mul_compl_le_sqrt_tiltExcess`)**: integrating horizontal
   shifts across `openCylinder r h` centered at `x₀` with axis `Q (eLast n)` (`r² + h² ≤ R²`)
   controls `∫_{-h}^{h} vol(E_t) · vol(B'_r \ E_t) dt` by
   `sliceProductConst n r R * √(tiltExcess s x₀ R (Q (eLast n)))`.
4. **Slab monotonicity (`slab_monotonicity`)**: mollified vertical-flux test fields give
   `⨍_{B₂} w ≤ ⨍_{B₁} w + R^n * tiltExcess s x₀ R (Q (eLast n))` for horizontally weighted
   slice volumes.
-/

open Filter MeasureTheory Metric Module Set Topology TopologicalSpace TestFunction
open ContinuousLinearMap (lsmul)
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Distributions symmDiff
open scoped Convolution Pointwise

namespace PaperLib.Geometry.MeanCurvatureBernstein

open PaperLib.Geometry.MeasureTheory
open TauCeti

section OpenCylinders

@[simp] public theorem graphSplitCLE_projInit_last {n : ℕ}
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    graphSplitCLE n (projInit n z, z (Fin.last n)) = z := by
  rw [← graphSplitCLE_symm_apply, (graphSplitCLE n).apply_symm_apply]

/-- Open vertical cylinder `{(x', t) ∈ ℝ^{n+1} | ‖x'‖ < r ∧ |t| < h}`. -/
@[expose] public def openCylinder {n : ℕ} (r h : ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {z | ‖projInit n z‖ < r ∧ |z (Fin.last n)| < h}

/-- Open vertical slab `{(x', t) ∈ ℝ^{n+1} | ‖x'‖ < r ∧ a < t < b}`. -/
@[expose] public def openSlab {n : ℕ} (r a b : ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {z | ‖projInit n z‖ < r ∧ a < z (Fin.last n) ∧ z (Fin.last n) < b}

public theorem isOpen_openCylinder {n : ℕ} (r h : ℝ) :
    IsOpen (openCylinder (n := n) r h) := by
  rw [openCylinder, ofPred_and]
  refine (isOpen_lt (projInit n).continuous.norm continuous_const).inter ?_
  exact isOpen_lt ((EuclideanSpace.proj (Fin.last n)).continuous.abs) continuous_const

/-- The open cylinder `openCylinder r h` bundled as an `Opens`. -/
@[expose] public def openCylinderOpens {n : ℕ} (r h : ℝ) :
    Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
  ⟨openCylinder r h, isOpen_openCylinder r h⟩

public theorem isOpen_openSlab {n : ℕ} (r a b : ℝ) :
    IsOpen (openSlab (n := n) r a b) := by
  rw [openSlab, ofPred_and, ofPred_and]
  refine (isOpen_lt (projInit n).continuous.norm continuous_const).inter ?_
  refine (isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last n)).continuous).inter ?_
  exact isOpen_lt (EuclideanSpace.proj (Fin.last n)).continuous continuous_const

/-- The open slab `openSlab r a b` bundled as an `Opens`. -/
@[expose] public def openSlabOpens {n : ℕ} (r a b : ℝ) :
    Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
  ⟨openSlab r a b, isOpen_openSlab r a b⟩

public theorem graphSplitCLE_mem_openCylinder_iff {n : ℕ} {r h : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    graphSplitCLE n (x, t) ∈ openCylinder r h ↔ x ∈ ball 0 r ∧ t ∈ Ioo (-h) h := by
  simp only [openCylinder, mem_ofPred_eq, projInit_graphSplitCLE, graphSplitCLE_last,
    mem_ball_zero_iff, mem_Ioo, abs_lt]

public theorem graphSplitCLE_mem_openSlab_iff {n : ℕ} {r a b : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    graphSplitCLE n (x, t) ∈ openSlab r a b ↔ x ∈ ball 0 r ∧ t ∈ Ioo a b := by
  simp only [openSlab, mem_ofPred_eq, projInit_graphSplitCLE, graphSplitCLE_last,
    mem_ball_zero_iff, mem_Ioo]

public theorem openCylinder_subset_ball {n : ℕ} {r h R : ℝ} (hR : 0 ≤ R)
    (hsum : r ^ 2 + h ^ 2 ≤ R ^ 2) :
    openCylinder (n := n) r h ⊆ ball 0 R := by
  intro z ⟨hx, ht⟩
  rw [mem_ball_zero_iff]
  have hsq : ‖z‖ ^ 2 < R ^ 2 := by
    rw [norm_sq_eq_projInit_add_last]
    have h1 : ‖projInit n z‖ ^ 2 < r ^ 2 := by
      nlinarith [norm_nonneg (projInit n z)]
    have h2 : (z (Fin.last n)) ^ 2 < h ^ 2 := by
      have : |z (Fin.last n)| ^ 2 < h ^ 2 := by nlinarith [abs_nonneg (z (Fin.last n))]
      rwa [sq_abs] at this
    linarith
  nlinarith [norm_nonneg z]

public theorem openSlab_subset_ball {n : ℕ} {r a b R : ℝ} (hR : 0 ≤ R)
    (ha : r ^ 2 + a ^ 2 ≤ R ^ 2) (hb : r ^ 2 + b ^ 2 ≤ R ^ 2) :
    openSlab (n := n) r a b ⊆ ball 0 R := by
  intro z ⟨hx, hta, htb⟩
  rw [mem_ball_zero_iff]
  have hsq : ‖z‖ ^ 2 < R ^ 2 := by
    rw [norm_sq_eq_projInit_add_last]
    have h1 : ‖projInit n z‖ ^ 2 < r ^ 2 := by nlinarith [norm_nonneg (projInit n z)]
    have h2 : (z (Fin.last n)) ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
      rcases le_or_gt 0 (z (Fin.last n)) with hnn | hneg
      · exact (by nlinarith : (z (Fin.last n)) ^ 2 ≤ b ^ 2).trans (le_max_right _ _)
      · exact (by nlinarith : (z (Fin.last n)) ^ 2 ≤ a ^ 2).trans (le_max_left _ _)
    have hmax : r ^ 2 + max (a ^ 2) (b ^ 2) ≤ R ^ 2 := by
      rcases max_choice (a ^ 2) (b ^ 2) with h | h <;> rw [h] <;> linarith
    linarith
  nlinarith [norm_nonneg z]

public theorem ball_subset_openCylinder {n : ℕ} {R r h : ℝ} (hr : R ≤ r) (hh : R ≤ h) :
    ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R ⊆ openCylinder r h := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  refine ⟨(norm_projInit_le z).trans_lt (hz.trans_le hr), ?_⟩
  have hlast : |z (Fin.last n)| ≤ ‖z‖ := by
    have hsq := norm_sq_eq_projInit_add_last z
    have h1 : (z (Fin.last n)) ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖projInit n z‖]
    rw [← sq_abs] at h1
    nlinarith [abs_nonneg (z (Fin.last n)), norm_nonneg z]
  exact hlast.trans_lt (hz.trans_le hh)

public theorem convex_openCylinder {n : ℕ} (r h : ℝ) :
    Convex ℝ (openCylinder (n := n) r h) := by
  have heq : openCylinder (n := n) r h =
      graphSplitCLE n '' (ball (0 : EuclideanSpace ℝ (Fin n)) r ×ˢ Ioo (-h) h) := by
    ext z
    constructor
    · intro hz
      refine ⟨(projInit n z, z (Fin.last n)), ?_, graphSplitCLE_projInit_last z⟩
      simpa only [openCylinder, mem_ofPred_eq, mem_prod, mem_ball_zero_iff, mem_Ioo, abs_lt]
        using hz
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      exact graphSplitCLE_mem_openCylinder_iff.mpr ⟨hx, ht⟩
  rw [heq]
  exact ((convex_ball (0 : EuclideanSpace ℝ (Fin n)) r).prod (convex_Ioo (-h) h)).linear_image
    (graphSplitCLE n).toLinearMap

public theorem isConnected_openSlab {n : ℕ} {r a b : ℝ} (hr : 0 < r) (hab : a < b) :
    IsConnected (openSlab (n := n) r a b) := by
  have heq : openSlab (n := n) r a b =
      graphSplitCLE n '' (ball (0 : EuclideanSpace ℝ (Fin n)) r ×ˢ Ioo a b) := by
    ext z
    constructor
    · intro hz
      refine ⟨(projInit n z, z (Fin.last n)), ?_, graphSplitCLE_projInit_last z⟩
      simpa only [openSlab, mem_ofPred_eq, mem_prod, mem_ball_zero_iff, mem_Ioo] using hz
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      exact graphSplitCLE_mem_openSlab_iff.mpr ⟨hx, ht⟩
  rw [heq]
  have hconn : IsConnected (ball (0 : EuclideanSpace ℝ (Fin n)) r ×ˢ Ioo a b) :=
    ⟨⟨(0, (a + b) / 2), mem_ball_self hr, by constructor <;> linarith⟩,
      ((convex_ball (0 : EuclideanSpace ℝ (Fin n)) r).prod (convex_Ioo a b)).isPreconnected⟩
  exact hconn.image (graphSplitCLE n) (graphSplitCLE n).continuous.continuousOn

/-- If a connected open set `U` is disjoint from `perimeterSupport ⊤ s`, then `s` is either
almost empty or almost full on `U`. -/
public theorem empty_or_full_of_isConnected_disjoint_perimeterSupport {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {U : Opens E} (hU : IsConnected (U : Set E)) {s : Set E}
    (hdisj : Disjoint (U : Set E) (perimeterSupport (⊤ : Opens E) s)) :
    volume (s ∩ (U : Set E)) = 0 ∨ volume ((U : Set E) \ s) = 0 := by
  set U₀ : Set E := {x ∈ (U : Set E) | ∃ r > 0, volume (s ∩ ball x r) = 0}
  set U₁ : Set E := {x ∈ (U : Set E) | ∃ r > 0, volume (ball x r \ s) = 0}
  have hU₀_open : IsOpen U₀ := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hxU, r, hr, hzero⟩
    filter_upwards [U.isOpen.mem_nhds hxU, ball_mem_nhds x (half_pos hr)] with y hyU hyb
    refine ⟨hyU, r / 2, half_pos hr, measure_mono_null (inter_subset_inter_right _ ?_) hzero⟩
    intro z hz
    rw [mem_ball] at hyb hz ⊢
    exact (dist_triangle z y x).trans_lt (by linarith)
  have hU₁_open : IsOpen U₁ := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hxU, r, hr, hzero⟩
    filter_upwards [U.isOpen.mem_nhds hxU, ball_mem_nhds x (half_pos hr)] with y hyU hyb
    refine ⟨hyU, r / 2, half_pos hr, measure_mono_null (sdiff_subset_sdiff_left ?_) hzero⟩
    intro z hz
    rw [mem_ball] at hyb hz ⊢
    exact (dist_triangle z y x).trans_lt (by linarith)
  have hcov : (U : Set E) ⊆ U₀ ∪ U₁ := by
    intro x hxU
    have hnot : x ∉ perimeterSupport (⊤ : Opens E) s := disjoint_left.mp hdisj hxU
    rw [mem_perimeterSupport_iff] at hnot
    push Not at hnot
    obtain ⟨r, hr, hzero⟩ := hnot (Opens.mem_top x)
    by_cases h1 : volume (s ∩ ball x r) = 0
    · exact Or.inl ⟨hxU, r, hr, h1⟩
    · exact Or.inr ⟨hxU, r, hr, le_antisymm (hzero (pos_iff_ne_zero.mpr h1)) bot_le⟩
  have hdisj01 : U₀ ∩ U₁ = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, r₀, hr₀, h0⟩, ⟨_, r₁, hr₁, h1⟩⟩
    set r := min r₀ r₁
    have hr : 0 < r := lt_min hr₀ hr₁
    have hle : volume (ball x r) ≤ volume (s ∩ ball x r₀) + volume (ball x r₁ \ s) := by
      refine (measure_mono (fun z hz ↦ ?_)).trans (measure_union_le _ _)
      by_cases hzs : z ∈ s
      · exact Or.inl ⟨hzs, ball_subset_ball (min_le_left _ _) hz⟩
      · exact Or.inr ⟨ball_subset_ball (min_le_right _ _) hz, hzs⟩
    rw [h0, h1, add_zero] at hle
    exact (measure_ball_pos volume x hr).not_ge hle
  have hchoice : (U : Set E) ⊆ U₀ ∨ (U : Set E) ⊆ U₁ := by
    by_cases hne0 : ((U : Set E) ∩ U₀).Nonempty
    · left
      have hne1 : ((U : Set E) ∩ U₁) = ∅ := by
        by_contra h1
        obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr h1
        have := hU.isPreconnected U₀ U₁ hU₀_open hU₁_open hcov hne0 ⟨y, hy⟩
        obtain ⟨z, _, hz0, hz1⟩ := this
        exact Set.eq_empty_iff_forall_notMem.mp hdisj01 z ⟨hz0, hz1⟩
      intro x hx
      rcases hcov hx with h0 | h1
      · exact h0
      · exfalso; exact Set.eq_empty_iff_forall_notMem.mp hne1 x ⟨hx, h1⟩
    · right
      rw [Set.not_nonempty_iff_eq_empty] at hne0
      intro x hx
      rcases hcov hx with h0 | h1
      · exfalso; exact Set.eq_empty_iff_forall_notMem.mp hne0 x ⟨hx, h0⟩
      · exact h1
  have hcov_null : ∀ {A : Set E},
      (∀ x ∈ (U : Set E), ∃ r > 0, volume (A ∩ ball x r) = 0) →
      volume (A ∩ (U : Set E)) = 0 := by
    intro A hA
    let B : {x : E // x ∈ (U : Set E)} → Set E := fun x ↦ ball x.1 (hA x.1 x.2).choose
    obtain ⟨t, ht_cnt, ht_eq⟩ := isOpen_iUnion_countable B fun _ ↦ isOpen_ball
    have hU_sub : (U : Set E) ⊆ ⋃ x ∈ t, B x := by
      rw [ht_eq]
      exact fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hA x hx).choose_spec.1⟩
    refine measure_mono_null (inter_subset_inter_right A hU_sub) ?_
    rw [inter_iUnion₂]
    exact (measure_biUnion_null_iff ht_cnt).mpr fun x _ ↦ (hA x.1 x.2).choose_spec.2
  rcases hchoice with hsub | hsub
  · exact Or.inl (hcov_null fun x hx ↦ (hsub hx).2)
  · refine Or.inr ?_
    rw [sdiff_eq, inter_comm]
    exact hcov_null fun x hx ↦ by
      obtain ⟨r, hr, h0⟩ := (hsub hx).2
      exact ⟨r, hr, by rwa [inter_comm, ← sdiff_eq]⟩

end OpenCylinders

section HorizontalDifference

public theorem inner_graphSplitCLE_zero {n : ℕ} (h' : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪graphSplitCLE n (h', 0), z⟫ = ⟪h', projInit n z⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_castSucc, graphSplitCLE_castSucc, graphSplitCLE_last, projInit_apply,
    mul_zero, add_zero]

/-- **Horizontal translation `L¹` difference bound** for a set of locally finite perimeter `s`:
for any horizontal shift `h = (h', 0)` mapping `V + [0, 1] h ⊆ Ω`,
`∫_V |1_s(z + h) - 1_s(z)| dz ≤ ‖h'‖ · ∫_{∂*s ∩ Ω} ‖projInit n (ν_s)‖ dH^n`. -/
public theorem horizontal_translation_diff_le {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens _) s)
    {V Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (h' : EuclideanSpace ℝ (Fin n))
    (hVO : ∀ t ∈ Icc (0 : ℝ) 1,
      MapsTo (· + t • graphSplitCLE n (h', 0)) (V : Set _) (Ω : Set _)) :
    ∫⁻ z in (V : Set _),
        ‖s.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
          (z + graphSplitCLE n (h', 0)) - s.indicator 1 z‖ₑ ≤
      ‖h'‖ₑ * ∫⁻ y in reducedBoundary volume (⊤ : Opens _) s ∩ (Ω : Set _),
        ‖projInit n (outerNormal volume (⊤ : Opens _) s y)‖ₑ ∂μHE[n] := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let h : E := graphSplitCLE n (h', 0)
  let G : E → ℝ →L[ℝ] ℝ := fun z ↦
    (s.indicator (1 : E → ℝ) (z + h) - s.indicator 1 z) • ContinuousLinearMap.id ℝ ℝ
  have h1_loc : LocallyIntegrable (s.indicator (1 : E → ℝ)) volume := by
    simpa only [Opens.coe_top, locallyIntegrableOn_univ] using hs.locallyIntegrableOn
  have hshift_loc : LocallyIntegrable (fun z : E ↦ s.indicator (1 : E → ℝ) (z + h)) volume := by
    refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
    have hint := h1_loc.integrableOn_isCompact (hK.image (continuous_add_const h))
    have hcomp := ((measurePreserving_add_right (volume : Measure E) h).integrableOn_comp_preimage
      (Homeomorph.addRight h).measurableEmbedding).mpr hint
    rwa [preimage_image_eq K (add_left_injective h)] at hcomp
  have hG_loc : LocallyIntegrableOn G (V : Set E) volume :=
    (locallyIntegrable_iff.mpr fun _ hK ↦
      ((hshift_loc.sub h1_loc).integrableOn_isCompact hK).smul_const _).locallyIntegrableOn _
  have hnorm_G : ∀ z : EuclideanSpace ℝ (Fin (n + 1)), ‖G z‖ₑ =
      ‖s.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        (z + graphSplitCLE n (h', 0)) - s.indicator 1 z‖ₑ := fun z ↦ by
    change ‖(s.indicator (1 : E → ℝ) (z + h) - s.indicator 1 z) •
      ContinuousLinearMap.id ℝ ℝ‖ₑ = _
    rw [eNorm_smul, ← ofReal_norm (ContinuousLinearMap.id ℝ ℝ),
      ContinuousLinearMap.norm_id, ENNReal.ofReal_one, mul_one]
  simp_rw [← hnorm_G]
  rw [← hG_loc.iSup_ofReal_integral_apply_eq_setLIntegral_enorm]
  refine iSup₂_le fun g hg ↦ ?_
  obtain ⟨Φ, hΦ_eq⟩ := exists_testFunction_eq_intervalIntegral hVO g
  have hΦ_norm : ∀ y : E, ‖Φ y‖ ≤ 1 := fun y ↦ by
    rw [hΦ_eq y]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun t _ ↦ hg _).trans
      (by simp)
  have hΦ_deriv : ∀ y : E, fderiv ℝ (Φ : E → ℝ) y h = g y - g (y - h) := fun y ↦ by
    let f : ℝ → ℝ := fun u ↦ g (y - u • h)
    have hf_cont : Continuous f :=
      g.contDiff.continuous.comp (continuous_const.sub (continuous_id.smul continuous_const))
    have hcomp : ∀ ε : ℝ, Φ (y + ε • h) =
        (∫ u in (0 : ℝ)..(1 - ε), f u) - ∫ u in (0 : ℝ)..(-ε), f u := fun ε ↦ by
      rw [hΦ_eq (y + ε • h), show (fun t : ℝ ↦ g (y + ε • h - t • h)) = fun t ↦ f (t - ε) from
        funext fun t ↦ by simp only [f, sub_smul]; congr 1; abel,
        intervalIntegral.integral_comp_sub_right f ε, zero_sub]
      exact (intervalIntegral.integral_interval_sub_left
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
    let F : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, f u
    have hF_deriv : ∀ x : ℝ, HasDerivAt F (f x) x := fun x ↦
      intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 x)
        (hf_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hf_cont.continuousAt
    have hd_lhs := (((hF_deriv (1 - 0)).comp (0 : ℝ) ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
      (hasDerivAt_id (0 : ℝ)))).sub ((hF_deriv (-0)).comp (0 : ℝ)
      (hasDerivAt_id (0 : ℝ)).neg)).congr_of_eventuallyEq (Eventually.of_forall hcomp)
    have hΦ0 : HasFDerivAt (Φ : E → ℝ) (fderiv ℝ (Φ : E → ℝ) y) (y + (0 : ℝ) • h) := by
      rw [zero_smul, add_zero]; exact (Φ.contDiff.differentiable (by simp) y).hasFDerivAt
    have heq := (hΦ0.comp_hasDerivAt 0
      ((hasDerivAt_const (0 : ℝ) y).add ((hasDerivAt_id (0 : ℝ)).smul_const h))).unique hd_lhs
    simp only [f, one_smul, zero_smul, sub_zero, zero_sub, neg_zero, zero_add] at heq
    linarith
  set X : E → E := fun y ↦ (-Φ y) • h
  have hX_cd : ContDiff ℝ 1 X := (Φ.contDiff.neg.smul contDiff_const).of_le (by simp)
  have hX_hc : HasCompactSupport X := Φ.hasCompactSupport.neg.smul_right
  have hdiv_X : ∀ y : E,
      LinearMap.trace ℝ E (fderiv ℝ X y : E →ₗ[ℝ] E) = g (y - h) - g y := fun y ↦ by
    change LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ (-⇑Φ) y • h) y : E →ₗ[ℝ] E) = g (y - h) - g y
    rw [trace_fderiv_smul_const (Φ.contDiff.differentiable (by simp) y).neg h,
      fderiv_neg, neg_apply, hΦ_deriv y]; ring
  have hs_nmeas : NullMeasurableSet s volume := by simpa using hs.nullMeasurableSet_inter
  have hg_int : Integrable (fun y : E ↦ (g y : ℝ)) volume :=
    g.contDiff.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  have hgh_int : Integrable (fun y : E ↦ g (y - h)) volume := by
    simpa only [sub_eq_add_neg] using hg_int.comp_add_right (-h)
  have hpair : ∫ z, G z (g z) =
      ∫ y in s, LinearMap.trace ℝ E (fderiv ℝ X y : E →ₗ[ℝ] E) := by
    have hint_mul {a : E} (ha : LocallyIntegrable (fun z : E ↦ s.indicator (1 : E → ℝ) (z + a))
        volume) : Integrable (fun z : E ↦ s.indicator (1 : E → ℝ) (z + a) * g z) volume := by
      refine hg_int.norm.mono' (ha.aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ ?_)
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans_eq (one_mul _)
      by_cases hm : z + a ∈ s <;> simp [hm]
    have hL1 : ∫ z, G z (g z) =
        (∫ z, s.indicator (1 : E → ℝ) (z + h) * g z) - ∫ z, s.indicator (1 : E → ℝ) z * g z := by
      rw [show (fun z : E ↦ G z (g z)) = fun z ↦
          s.indicator (1 : E → ℝ) (z + h) * g z - s.indicator (1 : E → ℝ) z * g z from
        funext fun z ↦ by simp [G, sub_mul], integral_sub (hint_mul hshift_loc)]
      simpa only [add_zero] using hint_mul (a := 0) (by simpa only [add_zero] using h1_loc)
    have hshift : (∫ z, s.indicator (1 : E → ℝ) (z + h) * g z) =
        ∫ y, s.indicator (1 : E → ℝ) y * g (y - h) := by
      simpa only [add_sub_cancel_right] using integral_add_right_eq_self
        (μ := (volume : Measure E)) (fun y ↦ s.indicator (1 : E → ℝ) y * g (y - h)) h
    have hind (f : E → ℝ) : (∫ y, s.indicator (1 : E → ℝ) y * f y) = ∫ y in s, f y := by
      rw [← integral_indicator₀ hs_nmeas]; congr 1; ext y; by_cases hm : y ∈ s <;> simp [hm]
    rw [hL1, hshift, hind, hind, ← integral_sub hgh_int.integrableOn hg_int.integrableOn]
    exact setIntegral_congr_ae₀ hs_nmeas (Eventually.of_forall fun y _ ↦ (hdiv_X y).symm)
  rw [hpair, hs.integral_trace_fderiv_eq_integral_inner_outerNormal hX_cd hX_hc (subset_univ _),
    show finrank ℝ E - 1 = n by simp [E]]
  refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
  rw [← Real.eNorm_eq_ofReal_abs]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← lintegral_const_mul' _ _ eNorm_ne_top]
  have hrestrict : ∫⁻ y in reducedBoundary volume (⊤ : Opens E) s,
      ‖⟪X y, outerNormal volume (⊤ : Opens E) s y⟫‖ₑ ∂μHE[n] =
      ∫⁻ y in reducedBoundary volume (⊤ : Opens E) s ∩ (Ω : Set E),
        ‖⟪X y, outerNormal volume (⊤ : Opens E) s y⟫‖ₑ ∂μHE[n] := by
    rw [inter_comm, ← Measure.restrict_restrict Ω.isOpen.measurableSet]
    refine (setLIntegral_eq_of_support_subset fun y hy ↦ ?_).symm
    by_contra hyΩ
    have h0 : Φ y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hyΩ (Φ.tsupport_subset hm)
    exact hy (by simp [X, h0])
  rw [hrestrict]
  refine setLIntegral_mono'
    (measurableSet_reducedBoundary_measurability.inter Ω.isOpen.measurableSet) fun y _ ↦ ?_
  have hbd : ‖⟪X y, outerNormal volume (⊤ : Opens E) s y⟫‖ ≤
      ‖h'‖ * ‖projInit n (outerNormal volume (⊤ : Opens E) s y)‖ := by
    dsimp only [X, h, E]
    rw [real_inner_smul_left, inner_graphSplitCLE_zero, norm_mul, norm_neg]
    calc ‖Φ y‖ * ‖⟪h', projInit n (outerNormal volume (⊤ : Opens E) s y)⟫‖
        ≤ 1 * (‖h'‖ * ‖projInit n (outerNormal volume (⊤ : Opens E) s y)‖) :=
          mul_le_mul (hΦ_norm y) (abs_real_inner_le_norm _ _) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hbd

end HorizontalDifference

section SliceProductBound

private lemma cauchySchwarz_real_of_amgm {A B x : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 ≤ x)
    (h : ∀ t > 0, x ≤ A / (2 * t) + (t / 2) * B) : x ≤ Real.sqrt (A * B) := by
  by_cases hB0 : B = 0
  · subst hB0
    have hx0 : x ≤ 0 := by
      by_contra hpos; push Not at hpos
      have h1 := h ((A + 1) / x) (by positivity)
      simp only [mul_zero, add_zero] at h1
      rw [show A / (2 * ((A + 1) / x)) = A * x / (2 * (A + 1)) by field_simp,
        le_div_iff₀ (by positivity)] at h1
      nlinarith
    exact hx0.trans (Real.sqrt_nonneg _)
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    by_cases hA0 : A = 0
    · subst hA0
      have hx0 : x ≤ 0 := by
        by_contra hpos; push Not at hpos
        have h1 := h (x / B) (by positivity)
        simp only [zero_div, zero_add] at h1
        rw [show x / B / 2 * B = x / 2 by field_simp] at h1
        linarith
      exact hx0.trans (Real.sqrt_nonneg _)
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      set t := Real.sqrt (A / B)
      have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hApos hBpos)
      have ht_sq : t ^ 2 = A / B := Real.sq_sqrt (div_pos hApos hBpos).le
      have h1 := h t ht
      have hsq : (A / (2 * t) + (t / 2) * B) ^ 2 = A * B := by
        have hne : t ≠ 0 := ht.ne'
        have hBne : B ≠ 0 := hBpos.ne'
        calc (A / (2 * t) + (t / 2) * B) ^ 2
            = A ^ 2 / (4 * t ^ 2) + A * B / 2 + t ^ 2 * B ^ 2 / 4 := by field_simp; ring
          _ = A ^ 2 / (4 * (A / B)) + A * B / 2 + (A / B) * B ^ 2 / 4 := by rw [ht_sq]
          _ = A * B := by field_simp; ring
      have h2 : A / (2 * t) + (t / 2) * B = Real.sqrt (A * B) := by
        nlinarith [Real.sq_sqrt (mul_pos hApos hBpos).le,
          show 0 ≤ A / (2 * t) + (t / 2) * B by positivity, Real.sqrt_nonneg (A * B)]
      linarith

public theorem norm_projInit_sq_le_two_mul_one_sub {n : ℕ} {ν : EuclideanSpace ℝ (Fin (n + 1))}
    (hν : ‖ν‖ = 1) : ‖projInit n ν‖ ^ 2 ≤ 2 * (1 - ⟪ν, eLast n⟫) := by
  have hsq := norm_sq_eq_projInit_add_last ν
  rw [hν, one_pow] at hsq
  have hlast : ⟪ν, eLast n⟫ = ν (Fin.last n) := inner_eLast_right ν
  have hle1 : ν (Fin.last n) ≤ 1 := by
    have := real_inner_le_norm ν (eLast n)
    rwa [hν, norm_eLast, mul_one, hlast] at this
  have hge : -1 ≤ ν (Fin.last n) := by
    have := real_inner_le_norm (-ν) (eLast n)
    rw [norm_neg, hν, norm_eLast, mul_one, inner_neg_left, hlast] at this
    linarith
  rw [hlast]
  nlinarith

/-- Explicit constant in the cylindrical slice-product inequality for horizontal cylinder radius
`r > 0` and ambient ball radius `R > 0`. -/
public noncomputable def sliceProductConst (n : ℕ) (r R : ℝ) : ℝ :=
  r * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (ball 0 (2 * r)) * R ^ n *
    Real.sqrt ((n + 1 : ℝ) *
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).real (ball 0 1))

public theorem sliceProductConst_pos (n : ℕ) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    0 < sliceProductConst n r R := by
  unfold sliceProductConst
  have h1 : 0 < (volume : Measure (EuclideanSpace ℝ (Fin n))).real (ball 0 (2 * r)) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ (by positivity)).ne' measure_ball_lt_top.ne
  have h2 : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  positivity

private lemma lintegral_slice_mul_compl_le_sqrt_tiltExcess_zero {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hs_meas : MeasurableSet s)
    (hs : IsPerimeterMinimizerOn (⊤ : Opens _) s)
    {r h R : ℝ} (hr : 0 < r) (_hh : 0 < h) (hR : 0 < R) (hrhR : r ^ 2 + h ^ 2 ≤ R ^ 2) :
    ∫⁻ t in Ioo (-h) h,
        volume {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r |
            graphSplitCLE n (x', t) ∈ s} *
        volume {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r |
            graphSplitCLE n (x', t) ∉ s} ≤
      ENNReal.ofReal (sliceProductConst n r R *
        Real.sqrt (tiltExcess s 0 R (eLast n))) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let E' := EuclideanSpace ℝ (Fin n)
  have hC_sub_ball : openCylinder (n := n) r h ⊆ ball 0 R :=
    openCylinder_subset_ball hR.le hrhR
  set J : ℝ≥0∞ := ∫⁻ y in reducedBoundary volume (⊤ : Opens E) s ∩ ball 0 R,
    ‖projInit n (outerNormal volume (⊤ : Opens E) s y)‖ₑ ∂μHE[n]
  have hshift_bd : ∀ h' : E',
      ∫⁻ z in {z : E | z ∈ openCylinder r h ∧
          z + graphSplitCLE n (h', 0) ∈ openCylinder r h},
        ‖s.indicator (1 : E → ℝ) (z + graphSplitCLE n (h', 0)) - s.indicator 1 z‖ₑ ≤
      ‖h'‖ₑ * J := fun h' ↦ by
    set hv : E := graphSplitCLE n (h', 0)
    have hV_open : IsOpen {z : E | z ∈ openCylinder r h ∧ z + hv ∈ openCylinder r h} := by
      rw [ofPred_and]
      exact (isOpen_openCylinder r h).inter
        ((isOpen_openCylinder r h).preimage (continuous_id.add continuous_const))
    let V : Opens E := ⟨{z : E | z ∈ openCylinder r h ∧ z + hv ∈ openCylinder r h}, hV_open⟩
    have hVO : ∀ t ∈ Icc (0 : ℝ) 1,
        MapsTo (· + t • hv) (V : Set E) (openCylinderOpens (n := n) r h : Set E) := by
      intro t ht z ⟨hz1, hz2⟩
      have hcomb : z + t • hv = (1 - t) • z + t • (z + hv) := by
        rw [smul_add, sub_smul, one_smul]; abel
      change z + t • hv ∈ openCylinder r h
      rw [hcomb]
      exact convex_openCylinder r h hz1 hz2 (sub_nonneg.mpr ht.2) ht.1 (by ring)
    refine (horizontal_translation_diff_le hs.1 h' hVO).trans ?_
    gcongr
    exact lintegral_mono_set (inter_subset_inter_right _ hC_sub_ball)
  set F : E' × E → ℝ≥0∞ := fun p ↦
    ({z : E | z ∈ openCylinder r h ∧ z + graphSplitCLE n (p.1, 0) ∈ openCylinder r h}).indicator
      (fun z ↦ ‖s.indicator (1 : E → ℝ) (z + graphSplitCLE n (p.1, 0)) -
        s.indicator 1 z‖ₑ) p.2
  have hF_meas : Measurable F := by
    have hset : MeasurableSet {p : E' × E | p.2 ∈ openCylinder r h ∧
        p.2 + graphSplitCLE n (p.1, 0) ∈ openCylinder r h} := by
      rw [ofPred_and]
      exact ((isOpen_openCylinder r h).measurableSet.preimage measurable_snd).inter
        ((isOpen_openCylinder r h).measurableSet.preimage
          (measurable_snd.add ((graphSplitCLE n).continuous.measurable.comp
            (measurable_fst.prodMk measurable_const))))
    have hval : Measurable (fun p : E' × E ↦
        ‖s.indicator (1 : E → ℝ) (p.2 + graphSplitCLE n (p.1, 0)) - s.indicator 1 p.2‖ₑ) :=
      (((measurable_const.indicator hs_meas).comp
        (measurable_snd.add ((graphSplitCLE n).continuous.measurable.comp
          (measurable_fst.prodMk measurable_const)))).sub
        ((measurable_const.indicator hs_meas).comp measurable_snd)).eNorm
    have hF_eq : F = {p : E' × E | p.2 ∈ openCylinder r h ∧
        p.2 + graphSplitCLE n (p.1, 0) ∈ openCylinder r h}.indicator
        (fun p : E' × E ↦ ‖s.indicator (1 : E → ℝ) (p.2 + graphSplitCLE n (p.1, 0)) -
          s.indicator 1 p.2‖ₑ) := by
      ext ⟨h', z⟩
      by_cases hm : z ∈ openCylinder r h ∧ z + graphSplitCLE n (h', 0) ∈ openCylinder r h <;>
        simp [F, hm]
    exact hF_eq ▸ hval.indicator hset
  have htonelli : ∫⁻ h' in ball (0 : E') (2 * r), ∫⁻ z, F (h', z) =
      ∫⁻ z in openCylinder r h, ∫⁻ h' in ball (0 : E') (2 * r), F (h', z) := by
    rw [lintegral_lintegral_swap hF_meas.aemeasurable]
    refine (setLIntegral_eq_of_support_subset fun z hz ↦ ?_).symm
    by_contra hzC; apply hz
    refine (lintegral_eq_zero_iff (hF_meas.comp (measurable_id.prodMk measurable_const))).mpr ?_
    exact Eventually.of_forall fun h' ↦ by
      simp only [Function.comp_apply, id_eq, F, Pi.zero_apply]
      exact indicator_of_notMem (s := {z : E | z ∈ openCylinder r h ∧
        z + graphSplitCLE n (h', 0) ∈ openCylinder r h}) (fun hmem ↦ hzC hmem.1) _
  have hinner_z : ∀ z ∈ openCylinder r h,
      (∫⁻ h' in ball (0 : E') (2 * r), F (h', z)) =
        ∫⁻ y' in ball (0 : E') r,
          ‖s.indicator (1 : E → ℝ) (graphSplitCLE n (y', z (Fin.last n))) -
            s.indicator 1 z‖ₑ := fun z hz ↦ by
    have hadd_eq : ∀ h' : E', z + graphSplitCLE n (h', 0) =
        graphSplitCLE n (projInit n z + h', z (Fin.last n)) := fun h' ↦ by
      conv_lhs => rw [← graphSplitCLE_projInit_last z]
      rw [← map_add]; simp
    have hball_sub : ∀ h' : E', projInit n z + h' ∈ ball (0 : E') r →
        h' ∈ ball (0 : E') (2 * r) := fun h' hy ↦ by
      rw [mem_ball_zero_iff] at hy ⊢
      have htr := norm_sub_le (projInit n z + h') (projInit n z)
      rw [add_sub_cancel_left] at htr; linarith [hz.1]
    have hrewrite : ∀ h' : E', F (h', z) = (ball (0 : E') r).indicator
        (fun y' ↦ ‖s.indicator (1 : E → ℝ) (graphSplitCLE n (y', z (Fin.last n))) -
          s.indicator 1 z‖ₑ) (projInit n z + h') := fun h' ↦ by
      dsimp only [F]
      by_cases hy : projInit n z + h' ∈ ball (0 : E') r
      · have hmem : z ∈ {z : E | z ∈ openCylinder r h ∧
            z + graphSplitCLE n (h', 0) ∈ openCylinder r h} :=
          ⟨hz, by rw [hadd_eq h', graphSplitCLE_mem_openCylinder_iff]; exact ⟨hy, abs_lt.mp hz.2⟩⟩
        rw [indicator_of_mem hmem, indicator_of_mem hy, hadd_eq h']
      · have hnot : z ∉ {z : E | z ∈ openCylinder r h ∧
            z + graphSplitCLE n (h', 0) ∈ openCylinder r h} := fun hm ↦
          hy ((graphSplitCLE_mem_openCylinder_iff.mp (hadd_eq h' ▸ hm.2)).1)
        rw [indicator_of_notMem hnot, indicator_of_notMem hy]
    calc ∫⁻ h' in ball (0 : E') (2 * r), F (h', z)
        = ∫⁻ h' : E', F (h', z) := setLIntegral_eq_of_support_subset fun h' hh' ↦ by
          rw [Function.mem_support, hrewrite h'] at hh'
          by_contra hnot; exact hh' (indicator_of_notMem (fun hy ↦ hnot (hball_sub h' hy)) _)
      _ = ∫⁻ h' : E', (ball (0 : E') r).indicator
            (fun y' ↦ ‖s.indicator (1 : E → ℝ) (graphSplitCLE n (y', z (Fin.last n))) -
              s.indicator 1 z‖ₑ) (projInit n z + h') := by simp_rw [hrewrite]
      _ = ∫⁻ y' : E', (ball (0 : E') r).indicator
            (fun y' ↦ ‖s.indicator (1 : E → ℝ) (graphSplitCLE n (y', z (Fin.last n))) -
              s.indicator 1 z‖ₑ) y' := lintegral_add_left_eq_self _ (projInit n z)
      _ = ∫⁻ y' in ball (0 : E') r,
            ‖s.indicator (1 : E → ℝ) (graphSplitCLE n (y', z (Fin.last n))) -
              s.indicator 1 z‖ₑ := lintegral_indicator measurableSet_ball _
  have hLHS_eq : ∫⁻ z in openCylinder r h, ∫⁻ h' in ball (0 : E') (2 * r), F (h', z) =
      2 * ∫⁻ t in Ioo (-h) h,
        volume {x' ∈ ball (0 : E') r | graphSplitCLE n (x', t) ∈ s} *
        volume {x' ∈ ball (0 : E') r | graphSplitCLE n (x', t) ∉ s} := by
    rw [setLIntegral_congr_fun (isOpen_openCylinder r h).measurableSet hinner_z]
    have hpre : graphSplitCLE n ⁻¹' openCylinder r h = ball (0 : E') r ×ˢ Ioo (-h) h := by
      ext ⟨x', t⟩; exact graphSplitCLE_mem_openCylinder_iff
    rw [← (measurePreserving_graphSplitCLE n).setLIntegral_comp_preimage_emb
        (graphSplitCLE n).toHomeomorph.measurableEmbedding _ (openCylinder r h), hpre]
    have hmeas_int : Measurable (fun p : E' × ℝ ↦
        ∫⁻ y' in ball (0 : E') r,
          ‖s.indicator (1 : E → ℝ) (graphSplitCLE n (y', (graphSplitCLE n p) (Fin.last n))) -
            s.indicator 1 (graphSplitCLE n p)‖ₑ) := by
      have hjoint : Measurable (fun q : (E' × ℝ) × E' ↦
          ‖s.indicator (1 : E → ℝ) (graphSplitCLE n (q.2, q.1.2)) -
            s.indicator 1 (graphSplitCLE n q.1)‖ₑ) :=
        (((measurable_const.indicator hs_meas).comp
          ((graphSplitCLE n).continuous.measurable.comp
            (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).sub
          ((measurable_const.indicator hs_meas).comp
            ((graphSplitCLE n).continuous.measurable.comp measurable_fst))).eNorm
      rw [show (fun p : E' × ℝ ↦ ∫⁻ y' in ball (0 : E') r,
          ‖s.indicator (1 : E → ℝ) (graphSplitCLE n (y', (graphSplitCLE n p) (Fin.last n))) -
            s.indicator 1 (graphSplitCLE n p)‖ₑ) = fun p ↦ ∫⁻ y' in ball (0 : E') r,
            ‖s.indicator (1 : E → ℝ) (graphSplitCLE n (y', p.2)) -
              s.indicator 1 (graphSplitCLE n p)‖ₑ from
        funext fun ⟨_, _⟩ ↦ lintegral_congr fun _ ↦ by rw [graphSplitCLE_last]]
      exact hjoint.lintegral_prod_right'
    rw [← Measure.prod_restrict, lintegral_prod_symm _ hmeas_int.aemeasurable,
      ← lintegral_const_mul' 2 _ (by simp)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    set Et : Set E' := {x' ∈ ball (0 : E') r | graphSplitCLE n (x', t) ∈ s}
    set Etc : Set E' := {x' ∈ ball (0 : E') r | graphSplitCLE n (x', t) ∉ s}
    have hEt_meas : MeasurableSet Et := measurableSet_ball.inter
      (hs_meas.preimage ((graphSplitCLE n).continuous.measurable.comp
        (measurable_id.prodMk measurable_const)))
    have hEtc_meas : MeasurableSet Etc := measurableSet_ball.inter
      (hs_meas.compl.preimage ((graphSplitCLE n).continuous.measurable.comp
        (measurable_id.prodMk measurable_const)))
    have hinner_x : ∀ x' ∈ ball (0 : E') r, (∫⁻ y' in ball (0 : E') r,
        ‖s.indicator (1 : E → ℝ) (graphSplitCLE n (y', (graphSplitCLE n (x', t)) (Fin.last n))) -
          s.indicator 1 (graphSplitCLE n (x', t))‖ₑ) =
        Et.indicator (fun _ ↦ volume Etc) x' + Etc.indicator (fun _ ↦ volume Et) x' := by
      intro x' hxB; simp only [graphSplitCLE_last]
      by_cases hx : graphSplitCLE n (x', t) ∈ s
      · rw [indicator_of_mem hx, Pi.one_apply, indicator_of_mem (s := Et) ⟨hxB, hx⟩,
          indicator_of_notMem (s := Etc) (fun hmem ↦ hmem.2 hx), add_zero]
        have hpt : ∀ y' ∈ ball (0 : E') r,
            ‖s.indicator (1 : E → ℝ) (graphSplitCLE n (y', t)) - 1‖ₑ =
              Etc.indicator (fun _ ↦ (1 : ℝ≥0∞)) y' := fun y' hy' ↦ by
          by_cases hy : graphSplitCLE n (y', t) ∈ s
          · rw [indicator_of_mem hy, Pi.one_apply, sub_self, eNorm_zero,
              indicator_of_notMem (s := Etc) fun hmem ↦ hmem.2 hy]
          · rw [indicator_of_notMem hy, zero_sub, eNorm_neg, eNorm_one,
              indicator_of_mem (s := Etc) ⟨hy', hy⟩]
        rw [setLIntegral_congr_fun measurableSet_ball hpt, lintegral_indicator hEtc_meas,
          Measure.restrict_restrict hEtc_meas,
          inter_eq_self_of_subset_left (s := Etc) (fun _ hm ↦ hm.1), setLIntegral_const, one_mul]
      · rw [indicator_of_notMem hx, indicator_of_notMem (s := Et) (fun hmem ↦ hx hmem.2),
          indicator_of_mem (s := Etc) ⟨hxB, hx⟩, zero_add]
        have hpt : ∀ y' ∈ ball (0 : E') r,
            ‖s.indicator (1 : E → ℝ) (graphSplitCLE n (y', t)) - 0‖ₑ =
              Et.indicator (fun _ ↦ (1 : ℝ≥0∞)) y' := fun y' hy' ↦ by
          rw [sub_zero]
          by_cases hy : graphSplitCLE n (y', t) ∈ s
          · rw [indicator_of_mem hy, Pi.one_apply, eNorm_one,
              indicator_of_mem (s := Et) ⟨hy', hy⟩]
          · rw [indicator_of_notMem hy, eNorm_zero,
              indicator_of_notMem (s := Et) fun hmem ↦ hy hmem.2]
        rw [setLIntegral_congr_fun measurableSet_ball hpt, lintegral_indicator hEt_meas,
          Measure.restrict_restrict hEt_meas,
          inter_eq_self_of_subset_left (s := Et) (fun _ hm ↦ hm.1), setLIntegral_const, one_mul]
    rw [setLIntegral_congr_fun measurableSet_ball hinner_x,
      lintegral_add_left (measurable_const.indicator hEt_meas),
      lintegral_indicator hEt_meas, lintegral_indicator hEtc_meas,
      Measure.restrict_restrict hEt_meas, Measure.restrict_restrict hEtc_meas,
      inter_eq_self_of_subset_left (s := Et) (fun _ hm ↦ hm.1),
      inter_eq_self_of_subset_left (s := Etc) (fun _ hm ↦ hm.1),
      setLIntegral_const, setLIntegral_const, mul_comm (volume Etc), ← two_mul]
  have hRHS_bd : ∫⁻ h' in ball (0 : E') (2 * r), ∫⁻ z, F (h', z) ≤
      ENNReal.ofReal (2 * r) * volume (ball (0 : E') (2 * r)) * J := by
    have hpt : ∀ h' ∈ ball (0 : E') (2 * r),
        (∫⁻ z, F (h', z)) ≤ ENNReal.ofReal (2 * r) * J := fun h' hh' ↦ by
      have hmeas_V : MeasurableSet {z : E | z ∈ openCylinder r h ∧
          z + graphSplitCLE n (h', 0) ∈ openCylinder r h} := by
        rw [ofPred_and]
        exact ((isOpen_openCylinder r h).inter
          ((isOpen_openCylinder r h).preimage
            (continuous_add_const (graphSplitCLE n (h', 0))))).measurableSet
      dsimp only [F]; rw [lintegral_indicator hmeas_V _]
      refine (hshift_bd h').trans (mul_le_mul_of_nonneg_right ?_ zero_le)
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.mp hh').le
    calc ∫⁻ h' in ball (0 : E') (2 * r), ∫⁻ z, F (h', z)
        ≤ ∫⁻ _ in ball (0 : E') (2 * r), ENNReal.ofReal (2 * r) * J :=
          setLIntegral_mono' measurableSet_ball hpt
      _ = ENNReal.ofReal (2 * r) * volume (ball (0 : E') (2 * r)) * J := by
          rw [setLIntegral_const]; ring
  have hfin_per : μHE[n] (reducedBoundary volume (⊤ : Opens E) s ∩ ball 0 R) ≤
      ENNReal.ofReal (((n + 1 : ℝ) * R ^ n * volume.real (ball (0 : E) 1)) / 2) := by
    have h2per := hs.two_mul_perimeter_ball_le (x₀ := 0) (r := R) hR (subset_univ _)
    rw [perimeter_ball hR] at h2per
    have hmap := congrArg (fun μ' : Measure E ↦ μ' (ball 0 R))
      (map_variationMeasure_eq_restrict_reducedBoundary (⊤ : Opens E) s)
    rw [Measure.map_apply measurable_subtype_coe measurableSet_ball,
      Measure.restrict_apply measurableSet_ball, inter_comm] at hmap
    have hper_eq : perimeter volume ⟨ball (0 : E) R, isOpen_ball⟩ s =
        μHE[n] (reducedBoundary volume (⊤ : Opens E) s ∩ ball 0 R) := by
      rw [perimeter_def, ← variationMeasure_preimage_coe hs.1.locallyIntegrableOn
          (fun _ hL hLΩ ↦ hs.1.exists_opens_totalVariationOn_ne_top hL hLΩ)
          (show ⟨ball (0 : E) R, isOpen_ball⟩ ≤ (⊤ : Opens E) from le_top)]
      have hfd : finrank ℝ E - 1 = n := by simp [E]
      rwa [hfd] at hmap
    rw [hper_eq, show finrank ℝ E = n + 1 by simp [E], Nat.add_sub_cancel,
      ← (ofReal_measureReal measure_ball_lt_top.ne), ← ENNReal.ofReal_natCast (n + 1),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at h2per
    have hdiv := ENNReal.div_le_div_right h2per 2
    rw [mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)] at hdiv
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
    push_cast at hdiv; exact hdiv
  have hfin_lt := hfin_per.trans_lt ENNReal.ofReal_lt_top
  set A : ℝ := ((n + 1 : ℝ) * R ^ n * volume.real (ball (0 : E) 1)) / 2
  set B : ℝ := 2 * R ^ n * tiltExcess s 0 R (eLast n)
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := mul_nonneg (by positivity) (tiltExcess_nonneg _ _ hR.le (norm_eLast n))
  have hJ_le : J ≤ ENNReal.ofReal (Real.sqrt (A * B)) := by
    have hmeas_p : AEStronglyMeasurable
        (fun y : E ↦ ‖projInit n (outerNormalBorel volume (⊤ : Opens E) s y)‖) μHE[n] :=
      ((projInit n).continuous.measurable.comp
        measurable_outerNormalBorel).norm.aestronglyMeasurable
    have hint_p : IntegrableOn (fun y : E ↦ ‖projInit n (outerNormal volume (⊤ : Opens E) s y)‖)
        (reducedBoundary volume (⊤ : Opens E) s ∩ ball 0 R) μHE[n] := by
      refine (Measure.integrableOn_of_bounded hfin_lt.ne hmeas_p (M := 1) ?_).congr_fun
        (fun y hy ↦ by
          change ‖projInit n (outerNormalBorel volume (⊤ : Opens E) s y)‖ = _
          rw [outerNormalBorel_of_mem hy.1])
        (measurableSet_reducedBoundary_measurability.inter measurableSet_ball)
      refine (ae_restrict_iff'
          (measurableSet_reducedBoundary_measurability.inter measurableSet_ball)).mpr
        (Eventually.of_forall fun y hy ↦ ?_)
      rw [outerNormalBorel_of_mem hy.1, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact (norm_projInit_le _).trans_eq (norm_outerNormal hy.1)
    have hJ_eq : J = ENNReal.ofReal (∫ y in reducedBoundary volume (⊤ : Opens E) s ∩ ball 0 R,
        ‖projInit n (outerNormal volume (⊤ : Opens E) s y)‖ ∂μHE[n]) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_p (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      exact lintegral_congr fun y ↦ (ofReal_norm _).symm
    rw [hJ_eq]
    refine ENNReal.ofReal_le_ofReal (cauchySchwarz_real_of_amgm hA_nn hB_nn
      (integral_nonneg fun _ ↦ norm_nonneg _) fun t ht ↦ ?_)
    have hint_ex : IntegrableOn (fun y : E ↦ 1 - ⟪outerNormal volume (⊤ : Opens E) s y, eLast n⟫)
        (reducedBoundary volume (⊤ : Opens E) s ∩ ball 0 R) μHE[n] := by
      have hfin_lt' : μHE[finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1]
          (reducedBoundary volume (⊤ : Opens _) s ∩ ball 0 R) < (∞ : ℝ≥0∞) := by
        convert hfin_lt using 2; simp
      convert integrableOn_one_sub_inner_outerNormal s (eLast n) measurableSet_ball hfin_lt'
        using 2; simp
    have hint_rhs : IntegrableOn (fun y : E ↦
          (2 * t)⁻¹ + t * (1 - ⟪outerNormal volume (⊤ : Opens E) s y, eLast n⟫))
        (reducedBoundary volume (⊤ : Opens E) s ∩ ball 0 R) μHE[n] :=
      (integrableOn_const hfin_lt.ne : IntegrableOn (fun _ : E ↦ (2 * t)⁻¹) _ _).add
        (hint_ex.const_mul t)
    have hpt_amgm : ∀ y ∈ reducedBoundary volume (⊤ : Opens E) s ∩ ball 0 R,
        ‖projInit n (outerNormal volume (⊤ : Opens E) s y)‖ ≤
          (2 * t)⁻¹ + t * (1 - ⟪outerNormal volume (⊤ : Opens E) s y, eLast n⟫) := fun y hy ↦ by
      set a := ‖projInit n (outerNormal volume (⊤ : Opens E) s y)‖
      have hsq := norm_projInit_sq_le_two_mul_one_sub (norm_outerNormal hy.1)
      have h1 : 0 ≤ (t * a - 1) ^ 2 := sq_nonneg _
      have h2 : a ≤ (2 * t)⁻¹ + (t / 2) * a ^ 2 := by
        have htne : t ≠ 0 := ht.ne'
        have hmul : 2 * t * a ≤ 1 + t ^ 2 * a ^ 2 := by nlinarith
        have := (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * t)).mpr hmul
        rw [show 2 * t * a / (2 * t) = a by field_simp,
          show (1 + t ^ 2 * a ^ 2) / (2 * t) = (2 * t)⁻¹ + (t / 2) * a ^ 2 by field_simp] at this
        exact this
      nlinarith
    have hmono := setIntegral_mono_on hint_p hint_rhs
      (measurableSet_reducedBoundary_measurability.inter measurableSet_ball) hpt_amgm
    rw [integral_add (integrableOn_const hfin_lt.ne) (hint_ex.const_mul t),
      setIntegral_const, smul_eq_mul, mul_comm, measureReal_def, integral_const_mul] at hmono
    have hA_ge : (μHE[n] (reducedBoundary volume (⊤ : Opens E) s ∩ ball 0 R)).toReal ≤ A := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfin_per
      rwa [ENNReal.toReal_ofReal hA_nn] at this
    have hB_eq : ∫ y in reducedBoundary volume (⊤ : Opens E) s ∩ ball 0 R,
        (1 - ⟪outerNormal volume (⊤ : Opens E) s y, eLast n⟫) ∂μHE[n] = B / 2 := by
      have hex : tiltExcess s 0 R (eLast n) = (R ^ n)⁻¹ *
          ∫ y in reducedBoundary volume (⊤ : Opens E) s ∩ ball 0 R,
            (1 - ⟪outerNormal volume (⊤ : Opens E) s y, eLast n⟫) ∂μHE[n] := by
        rw [tiltExcess_eq, show finrank ℝ E - 1 = n by simp [E]]
      dsimp only [B]; rw [hex]; field_simp [pow_pos hR n |>.ne']
    rw [hB_eq] at hmono
    have h1 : (2 * t)⁻¹ * (μHE[n] (reducedBoundary volume (⊤ : Opens E) s ∩ ball 0 R)).toReal ≤
        A / (2 * t) := by rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hA_ge (by positivity)
    linarith
  have h2_le : 2 * ∫⁻ t in Ioo (-h) h,
        volume {x' ∈ ball (0 : E') r | graphSplitCLE n (x', t) ∈ s} *
        volume {x' ∈ ball (0 : E') r | graphSplitCLE n (x', t) ∉ s} ≤
      ENNReal.ofReal (2 * r * volume.real (ball (0 : E') (2 * r)) * Real.sqrt (A * B)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ofReal_measureReal measure_ball_lt_top.ne]
    calc 2 * ∫⁻ t in Ioo (-h) h,
            volume {x' ∈ ball (0 : E') r | graphSplitCLE n (x', t) ∈ s} *
            volume {x' ∈ ball (0 : E') r | graphSplitCLE n (x', t) ∉ s}
        = ∫⁻ h' in ball (0 : E') (2 * r), ∫⁻ z, F (h', z) := by rw [htonelli, hLHS_eq]
      _ ≤ ENNReal.ofReal (2 * r) * volume (ball (0 : E') (2 * r)) * J := hRHS_bd
      _ ≤ ENNReal.ofReal (2 * r) * volume (ball (0 : E') (2 * r)) *
            ENNReal.ofReal (Real.sqrt (A * B)) := by gcongr
  calc ∫⁻ t in Ioo (-h) h,
          volume {x' ∈ ball (0 : E') r | graphSplitCLE n (x', t) ∈ s} *
          volume {x' ∈ ball (0 : E') r | graphSplitCLE n (x', t) ∉ s}
      = (2 * ∫⁻ t in Ioo (-h) h,
          volume {x' ∈ ball (0 : E') r | graphSplitCLE n (x', t) ∈ s} *
          volume {x' ∈ ball (0 : E') r | graphSplitCLE n (x', t) ∉ s}) / 2 := by
        rw [mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
    _ ≤ ENNReal.ofReal (2 * r * volume.real (ball (0 : E') (2 * r)) * Real.sqrt (A * B)) / 2 :=
        ENNReal.div_le_div_right h2_le 2
    _ = ENNReal.ofReal ((2 * r * volume.real (ball (0 : E') (2 * r)) * Real.sqrt (A * B)) / 2) := by
        simp [ENNReal.ofReal_div_of_pos two_pos]
    _ = ENNReal.ofReal (sliceProductConst n r R * Real.sqrt (tiltExcess s 0 R (eLast n))) := by
        congr 1
        have hAB : A * B = (R ^ n) ^ 2 *
            ((n + 1 : ℝ) * volume.real (ball (0 : E) 1) * tiltExcess s 0 R (eLast n)) := by
          dsimp only [A, B]; ring
        have hsqrt : Real.sqrt (A * B) = R ^ n *
            Real.sqrt ((n + 1 : ℝ) * volume.real (ball (0 : E) 1)) *
            Real.sqrt (tiltExcess s 0 R (eLast n)) := by
          rw [hAB, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hR.le n),
            Real.sqrt_mul (by positivity), ← mul_assoc]
        rw [hsqrt]; unfold sliceProductConst; ring

/-- **Slice-product bound**: for a global perimeter minimizer `s ⊆ ℝ^{n+1}`, center `x₀`,
linear isometry `Q`, and radii `r, h, R > 0` with `r² + h² ≤ R²`, integrating the product
`vol(E_t) · vol(B'_r \ E_t)` of horizontal cross-sections in the frame `(x₀, Q)` over
`t ∈ (-h, h)` is controlled by `sliceProductConst n r R * √(tiltExcess s x₀ R (Q (eLast n)))`. -/
public theorem lintegral_slice_mul_compl_le_sqrt_tiltExcess {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hs_meas : MeasurableSet s)
    (hs : IsPerimeterMinimizerOn (⊤ : Opens _) s)
    (x₀ : EuclideanSpace ℝ (Fin (n + 1)))
    (Q : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {r h R : ℝ} (hr : 0 < r) (hh : 0 < h) (hR : 0 < R) (hrhR : r ^ 2 + h ^ 2 ≤ R ^ 2) :
    ∫⁻ t in Ioo (-h) h,
        volume {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r |
            Q (graphSplitCLE n (x', t)) + x₀ ∈ s} *
        volume {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r |
            Q (graphSplitCLE n (x', t)) + x₀ ∉ s} ≤
      ENNReal.ofReal (sliceProductConst n r R *
        Real.sqrt (tiltExcess s x₀ R (Q (eLast n)))) := by
  let s' : Set (EuclideanSpace ℝ (Fin (n + 1))) := Q ⁻¹' ((· + x₀) ⁻¹' s)
  have hs'_meas : MeasurableSet s' :=
    (hs_meas.preimage (measurable_id.add_const x₀)).preimage Q.continuous.measurable
  have hs'_min : IsPerimeterMinimizerOn (⊤ : Opens _) s' := by
    convert (hs.preimage_addRight x₀).preimage_lie Q Q.measurePreserving using 1
    ext x; simp
  have hex_eq : tiltExcess s' 0 R (eLast n) = tiltExcess s x₀ R (Q (eLast n)) := by
    have h1 := tiltExcess_preimage_lie Q ((· + x₀) ⁻¹' s) 0 R (Q (eLast n))
    simpa only [Q.symm_apply_apply, map_zero, tiltExcess_preimage_addRight, zero_add] using h1
  simpa only [s', mem_preimage, hex_eq] using
    lintegral_slice_mul_compl_le_sqrt_tiltExcess_zero hs'_meas hs'_min hr hh hR hrhR

end SliceProductBound

section SlabMonotonicity

private lemma hasLocallyFinitePerimeterOn_top_preimage_addRight {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens _) s)
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) :
    HasLocallyFinitePerimeterOn volume (⊤ : Opens _) ((· + x₀) ⁻¹' s) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  refine ⟨?_, fun K hK _ ↦ ?_⟩
  · rw [Opens.coe_top, locallyIntegrableOn_univ, locallyIntegrable_iff]
    intro K hK
    have h1 : LocallyIntegrable (s.indicator (1 : E → ℝ)) volume := by
      simpa only [Opens.coe_top, locallyIntegrableOn_univ] using hs.locallyIntegrableOn
    have hint := h1.integrableOn_isCompact (hK.image (continuous_add_const x₀))
    have hcomp := ((measurePreserving_add_right (volume : Measure E) x₀).integrableOn_comp_preimage
      (Homeomorph.addRight x₀).measurableEmbedding).mpr hint
    rwa [preimage_image_eq K (add_left_injective x₀)] at hcomp
  · obtain ⟨U, hKU, hUfin⟩ := hs.exists_opens_totalVariationOn_ne_top
      (hK.image (continuous_add_const x₀)) (subset_univ _)
    refine ⟨⟨(· + x₀) ⁻¹' (U : Set E), U.isOpen.preimage (continuous_add_const x₀)⟩,
      fun x hx ↦ hKU ⟨x, hx, rfl⟩, ?_⟩
    rw [← perimeter_def, perimeter_preimage_add_right (Ω := U) (fun _ hx ↦ hx)
      (fun y hy ↦ by change y - x₀ + x₀ ∈ U; simpa using hy)]
    rwa [← perimeter_def] at hUfin

private lemma hasLocallyFinitePerimeterOn_top_preimage_lie {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens _) s)
    (Q : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    HasLocallyFinitePerimeterOn volume (⊤ : Opens _) (Q ⁻¹' s) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  refine ⟨?_, fun K hK _ ↦ ?_⟩
  · rw [Opens.coe_top, locallyIntegrableOn_univ, locallyIntegrable_iff]
    intro K hK
    have h1 : LocallyIntegrable (s.indicator (1 : E → ℝ)) volume := by
      simpa only [Opens.coe_top, locallyIntegrableOn_univ] using hs.locallyIntegrableOn
    have hint := h1.integrableOn_isCompact (hK.image Q.continuous)
    have hcomp := (Q.measurePreserving.integrableOn_comp_preimage
      Q.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding).mpr hint
    rwa [preimage_image_eq K Q.injective] at hcomp
  · obtain ⟨U, hKU, hUfin⟩ := hs.exists_opens_totalVariationOn_ne_top
      (hK.image Q.continuous) (subset_univ _)
    refine ⟨⟨Q ⁻¹' (U : Set E), U.isOpen.preimage Q.continuous⟩,
      fun x hx ↦ hKU ⟨x, hx, rfl⟩, ?_⟩
    rw [← perimeter_def, LinearIsometryEquiv.perimeter_preimage Q Q.measurePreserving (Ω := U)
      (fun _ hx ↦ hx) (fun y hy ↦ by change Q (Q.symm y) ∈ U; simpa using hy)]
    rwa [← perimeter_def] at hUfin

private lemma slab_slice_weight_props {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hs_meas : MeasurableSet s)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    let η : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x' ↦ smoothStepDown (r₁ ^ 2) (r₂ ^ 2) (‖x'‖ ^ 2)
    let w : ℝ → ℝ := fun t ↦ ∫ x', η x' *
      s.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (graphSplitCLE n (x', t))
    ContDiff ℝ (⊤ : ℕ∞) η ∧
      tsupport η ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂ ∧
      HasCompactSupport η ∧
      (∀ x', 0 ≤ η x' ∧ η x' ≤ 1) ∧
      Integrable η volume ∧
      Measurable w ∧
      (∀ t, 0 ≤ w t ∧ w t ≤ ∫ x', η x') := by
  intro η w
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η :=
    (contDiff_smoothStepDown (r₁ ^ 2) (r₂ ^ 2)).comp (contDiff_norm_sq ℝ)
  have hη_tsupp : tsupport η ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂ :=
    tsupport_smoothStepDown_norm_sq_subset hr₁ hr₁₂
  have hη_hc : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r₂)
      (subset_tsupport η |>.trans (hη_tsupp.trans ball_subset_closedBall))
  have hη_01 (x' : EuclideanSpace ℝ (Fin n)) : 0 ≤ η x' ∧ η x' ≤ 1 :=
    ⟨smoothStepDown_nonneg (by nlinarith) _, smoothStepDown_le_one (by nlinarith) _⟩
  have hη_int : Integrable η volume := hη_cd.continuous.integrable_of_hasCompactSupport hη_hc
  have hw_meas : Measurable w := by
    have hjoint : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        η p.2 * s.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
          (graphSplitCLE n (p.2, p.1))) :=
      (hη_cd.continuous.measurable.comp measurable_snd).mul
        ((measurable_const.indicator hs_meas).comp
          ((graphSplitCLE n).continuous.measurable.comp (measurable_snd.prodMk measurable_fst)))
    exact hjoint.stronglyMeasurable.integral_prod_right.measurable
  have hw_bd (t : ℝ) : 0 ≤ w t ∧ w t ≤ ∫ x', η x' := by
    have hint_t : Integrable (fun x' : EuclideanSpace ℝ (Fin n) ↦
        η x' * s.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
          (graphSplitCLE n (x', t))) volume := by
      refine hη_int.mono' ?_ (Eventually.of_forall fun x' ↦ ?_)
      · exact (hη_cd.continuous.measurable.mul ((measurable_const.indicator hs_meas).comp
          ((graphSplitCLE n).continuous.measurable.comp
            (measurable_id.prodMk measurable_const)))).aestronglyMeasurable
      · by_cases hm : graphSplitCLE n (x', t) ∈ s
        · simp [hm, abs_of_nonneg (hη_01 x').1]
        · rw [indicator_of_notMem hm, mul_zero, norm_zero]; exact (hη_01 x').1
    refine ⟨integral_nonneg fun x' ↦ mul_nonneg (hη_01 x').1
        (indicator_nonneg (fun _ _ ↦ zero_le_one) _),
      integral_mono hint_t hη_int fun x' ↦ ?_⟩
    by_cases hm : graphSplitCLE n (x', t) ∈ s
    · simp [hm]
    · rw [indicator_of_notMem hm, mul_zero]; exact (hη_01 x').1
  exact ⟨hη_cd, hη_tsupp, hη_hc, hη_01, hη_int, hw_meas, hw_bd⟩

private lemma slab_monotonicity_mollified {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hs_meas : MeasurableSet s) (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens _) s)
    {r₁ r₂ h R : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hR : 0 < R)
    {c₁ c₂ δ : ℝ} (hc₁ : -h < c₁) (_hc₁₂ : c₁ < c₂) (hc₂ : c₂ < h)
    (hδ_pos : 0 < δ) (hδ_c : δ < (c₂ - c₁) / 4) (hδ_R : r₂ ^ 2 + (h + δ) ^ 2 < R ^ 2)
    {f₁ f₂ : ℝ → ℝ}
    (hf₁_cd : ContDiff ℝ (⊤ : ℕ∞) f₁) (hf₂_cd : ContDiff ℝ (⊤ : ℕ∞) f₂)
    (hf₁_nn : ∀ t, 0 ≤ f₁ t) (hf₂_nn : ∀ t, 0 ≤ f₂ t)
    (hf₁_int : Integrable f₁ volume) (hf₂_int : Integrable f₂ volume)
    (hf₁_one : ∫ t, f₁ t = 1) (hf₂_one : ∫ t, f₂ t = 1)
    (hf₁_supp : Function.support f₁ ⊆ Icc (-h - δ) (c₁ + δ))
    (hf₂_supp : Function.support f₂ ⊆ Icc (c₂ - δ) (h + δ)) :
    let η : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x' ↦ smoothStepDown (r₁ ^ 2) (r₂ ^ 2) (‖x'‖ ^ 2)
    let w : ℝ → ℝ := fun t ↦ ∫ x', η x' *
      s.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (graphSplitCLE n (x', t))
    (∫ t, f₂ t * w t) ≤ (∫ t, f₁ t * w t) + R ^ n * tiltExcess s 0 R (eLast n) := by
  intro η w
  obtain ⟨hη_cd, hη_tsupp, _, hη_01, hη_int, hw_meas, hw_bd⟩ :=
    slab_slice_weight_props hs_meas hr₁ hr₁₂
  set W : ℝ := ∫ x', η x'
  set L : ℝ := -(h + δ + 1)
  have hL_lt : L < -h - δ := by dsimp only [L]; linarith
  set ψ : ℝ → ℝ := fun t ↦ ∫ u in L..t, (f₁ u - f₂ u)
  have hψ_deriv (t : ℝ) : HasDerivAt ψ (f₁ t - f₂ t) t := by
    have hcont : Continuous (fun u ↦ f₁ u - f₂ u) := hf₁_cd.continuous.sub hf₂_cd.continuous
    exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt
  have hψ_cd : ContDiff ℝ 1 ψ := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hψ_deriv t).differentiableAt, ?_⟩
    rw [show deriv ψ = fun t ↦ f₁ t - f₂ t from funext fun t ↦ (hψ_deriv t).deriv]
    exact hf₁_cd.continuous.sub hf₂_cd.continuous
  have hf_zero_lt {f : ℝ → ℝ} {a : ℝ} (hsupp : ∀ u ∈ Function.support f, a ≤ u)
      (hLa : L < a) {t : ℝ} (ht : t < a) : ∫ u in L..t, f u = 0 := by
    have hcongr : ∫ u in L..t, f u = ∫ _ in L..t, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      have hu_le : u ≤ max L t :=
        (mem_uIcc.mp hu).elim (fun h1 ↦ h1.2.trans (le_max_right _ _))
          (fun h1 ↦ h1.2.trans (le_max_left _ _))
      by_contra hne
      linarith [hsupp u hne, hu_le, max_lt hLa ht]
    simpa only [intervalIntegral.integral_zero] using hcongr
  have hf_int_one {f : ℝ → ℝ} {b : ℝ} (hf_supp : Function.support f ⊆ Icc (-h - δ) b)
      (hf_one : ∫ u, f u = 1) {t : ℝ} (ht : b ≤ t) : ∫ u in L..t, f u = 1 := by
    have hne : (Function.support f).Nonempty := by
      by_contra h0; rw [Set.not_nonempty_iff_eq_empty, Function.support_eq_empty_iff] at h0
      simp [h0] at hf_one
    obtain ⟨u₀, hu₀⟩ := hne
    rw [intervalIntegral.integral_of_le (by linarith [(hf_supp hu₀).1, (hf_supp hu₀).2]),
      setIntegral_eq_integral_of_forall_compl_eq_zero, hf_one]
    intro u hu; by_contra hne; have hm := hf_supp hne
    exact hu ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hψ_split (t : ℝ) : ψ t = (∫ u in L..t, f₁ u) - ∫ u in L..t, f₂ u :=
    intervalIntegral.integral_sub (hf₁_cd.continuous.intervalIntegrable _ _)
      (hf₂_cd.continuous.intervalIntegrable _ _)
  have hψ_supp : Function.support ψ ⊆ Icc (-h - δ) (h + δ) := by
    intro t ht; by_contra hnot
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hgt
    · have h1 := hf_zero_lt (fun u hu ↦ (hf₁_supp hu).1) hL_lt hlt
      have h2 := hf_zero_lt (a := c₂ - δ) (t := t) (fun u hu ↦ (hf₂_supp hu).1)
        (by linarith) (by linarith)
      exact ht (by rw [hψ_split t, h1, h2, sub_zero])
    · have h1 := hf_int_one
        (fun u hu ↦ ⟨(hf₁_supp hu).1, (hf₁_supp hu).2.trans (by linarith)⟩)
        hf₁_one hgt.le
      have h2 := hf_int_one
        (fun u hu ↦ ⟨(by linarith [(hf₂_supp hu).1] : -h - δ ≤ u), (hf₂_supp hu).2⟩)
        hf₂_one hgt.le
      exact ht (by rw [hψ_split t, h1, h2, sub_self])
  have hψ_01 (t : ℝ) : 0 ≤ ψ t ∧ ψ t ≤ 1 := by
    set m : ℝ := (c₁ + c₂) / 2
    have hm₁ : c₁ + δ < m := by dsimp only [m]; linarith
    have hm₂ : m < c₂ - δ := by dsimp only [m]; linarith
    rcases le_or_gt t m with htm | htm
    · have hf₂_zero : ∫ u in L..t, f₂ u = 0 :=
        hf_zero_lt (fun u hu ↦ (hf₂_supp hu).1) (by linarith) (htm.trans_lt hm₂)
      rw [hψ_split t, hf₂_zero, sub_zero]
      rcases le_or_gt t L with htL | htL
      · rw [hf_zero_lt (fun u hu ↦ (hf₁_supp hu).1) hL_lt (htL.trans_lt hL_lt)]
        exact ⟨le_rfl, zero_le_one⟩
      · rw [intervalIntegral.integral_of_le htL.le]
        exact ⟨setIntegral_nonneg measurableSet_Ioc fun u _ ↦ hf₁_nn u,
          (setIntegral_le_integral hf₁_int (Eventually.of_forall hf₁_nn)).trans_eq hf₁_one⟩
    · have hL_le : L ≤ t := by linarith
      have hf₁_full : ∫ u in L..t, f₁ u = 1 := hf_int_one hf₁_supp hf₁_one (by linarith)
      rw [hψ_split t, hf₁_full, intervalIntegral.integral_of_le hL_le]
      have hnn : 0 ≤ ∫ u in Ioc L t, f₂ u :=
        setIntegral_nonneg measurableSet_Ioc fun u _ ↦ hf₂_nn u
      have hle1 : ∫ u in Ioc L t, f₂ u ≤ 1 :=
        (setIntegral_le_integral hf₂_int (Eventually.of_forall hf₂_nn)).trans_eq hf₂_one
      exact ⟨by linarith, by linarith⟩
  set X : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun z ↦ (η (projInit n z) * ψ (z (Fin.last n))) • eLast n
  have hX_cd : ContDiff ℝ 1 X :=
    (((hη_cd.of_le (by simp)).comp (projInit n).contDiff).mul
      (hψ_cd.comp (EuclideanSpace.proj (Fin.last n)).contDiff)).smul contDiff_const
  set K : Set (EuclideanSpace ℝ (Fin (n + 1))) := graphSplitCLE n ''
    (closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂ ×ˢ Icc (-h - δ) (h + δ))
  have hK_ball : K ⊆ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R := by
    rintro _ ⟨⟨x', t⟩, ⟨hx', ht⟩, rfl⟩
    rw [mem_ball_zero_iff]
    rw [mem_closedBall_zero_iff] at hx'
    have hsq : ‖graphSplitCLE n (x', t)‖ ^ 2 < R ^ 2 := by
      rw [norm_sq_eq_projInit_add_last, projInit_graphSplitCLE, graphSplitCLE_last]
      have h1 : ‖x'‖ ^ 2 ≤ r₂ ^ 2 := by nlinarith [norm_nonneg x']
      have h2 : t ^ 2 ≤ (h + δ) ^ 2 := by
        have habs : |t| ≤ h + δ := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
        rw [← sq_abs t]; nlinarith [abs_nonneg t]
      nlinarith
    nlinarith [norm_nonneg (graphSplitCLE n (x', t))]
  have hsupp_X : Function.support X ⊆ K := fun z hz ↦ by
    have hne : η (projInit n z) * ψ (z (Fin.last n)) ≠ 0 := fun h0 ↦ hz (by simp [X, h0])
    exact ⟨(projInit n z, z (Fin.last n)), ⟨ball_subset_closedBall
      (hη_tsupp (subset_tsupport η (left_ne_zero_of_mul hne))),
      hψ_supp (right_ne_zero_of_mul hne)⟩, graphSplitCLE_projInit_last z⟩
  have hX_hc : HasCompactSupport X := HasCompactSupport.of_support_subset_isCompact
    (((isCompact_closedBall 0 r₂).prod isCompact_Icc).image (graphSplitCLE n).continuous) hsupp_X
  have hX_zero_out : ∀ z ∉ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R, X z = 0 := fun z hz ↦ by
    by_contra hne; exact hz (hK_ball (hsupp_X hne))
  have hdiv_X (z : EuclideanSpace ℝ (Fin (n + 1))) :
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1))) (fderiv ℝ X z : _ →ₗ[ℝ] _) =
        η (projInit n z) * (f₁ (z (Fin.last n)) - f₂ (z (Fin.last n))) := by
    have hg₁ := ((hη_cd.differentiable (by simp) (projInit n z)).hasFDerivAt).comp z
      (projInit n).hasFDerivAt
    have hg₂ := (hψ_deriv (z (Fin.last n))).comp_hasFDerivAt z
      (EuclideanSpace.proj (Fin.last n) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).hasFDerivAt
    have hmul := hg₁.mul hg₂
    have he : (eLast n) (Fin.last n) = 1 := by
      rw [← inner_eLast_right, real_inner_self_eq_norm_sq, norm_eLast, one_pow]
    change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
      (fderiv ℝ (fun y ↦ (η ∘ projInit n *
        (ψ ∘ (EuclideanSpace.proj (Fin.last n) :
          EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ))) y • eLast n) z :
        EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) = _
    rw [trace_fderiv_smul_const hmul.differentiableAt (eLast n), hmul.fderiv]
    simp [η, projInit_eLast, he]
  have hGG := hs.integral_trace_fderiv_eq_integral_inner_outerNormal hX_cd hX_hc (subset_univ _)
  have hfd : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by simp
  rw [hfd] at hGG
  have hLHS_eq : (∫ z in s, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
        (fderiv ℝ X z : _ →ₗ[ℝ] _)) = (∫ t, f₁ t * w t) - ∫ t, f₂ t * w t := by
    set G : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦
      s.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) z *
        (η (projInit n z) * (f₁ (z (Fin.last n)) - f₂ (z (Fin.last n))))
    have h1 : (∫ z in s, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
          (fderiv ℝ X z : _ →ₗ[ℝ] _)) = ∫ z, G z := by
      rw [setIntegral_congr_fun hs_meas fun z _ ↦ hdiv_X z, ← integral_indicator hs_meas]
      congr 1; ext z; by_cases hm : z ∈ s <;> simp [hm, G]
    have hG_int : Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ G (graphSplitCLE n p))
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume : Measure ℝ)) := by
      refine (hη_int.mul_prod (hf₁_int.add hf₂_int)).mono' ?_
        (Eventually.of_forall fun ⟨x', t⟩ ↦ ?_)
      · exact ((((measurable_const : Measurable (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)).indicator
            hs_meas).comp (graphSplitCLE n).continuous.measurable).mul
          ((hη_cd.continuous.measurable.comp measurable_fst).mul
            ((hf₁_cd.continuous.measurable.comp measurable_snd).sub
              (hf₂_cd.continuous.measurable.comp measurable_snd)))).aestronglyMeasurable.congr
          (Eventually.of_forall fun ⟨x', t⟩ ↦ by
            simp only [G, Function.comp_apply, Pi.mul_apply, Pi.sub_apply,
              projInit_graphSplitCLE, graphSplitCLE_last]; rfl)
      · simp only [G, projInit_graphSplitCLE, graphSplitCLE_last, Real.norm_eq_abs, abs_mul,
          Pi.add_apply]
        have h1s : |s.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
            (graphSplitCLE n (x', t))| ≤ 1 := by
          by_cases hm : graphSplitCLE n (x', t) ∈ s <;> simp [hm]
        have h3s : |f₁ t - f₂ t| ≤ f₁ t + f₂ t := by
          rw [abs_le]; constructor <;> linarith [hf₁_nn t, hf₂_nn t]
        rw [abs_of_nonneg (hη_01 x').1]
        calc |s.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (graphSplitCLE n (x', t))| *
                (η x' * |f₁ t - f₂ t|)
            ≤ 1 * (η x' * (f₁ t + f₂ t)) :=
              mul_le_mul h1s (mul_le_mul_of_nonneg_left h3s (hη_01 x').1)
                (mul_nonneg (hη_01 x').1 (abs_nonneg _)) zero_le_one
          _ = η x' * (f₁ t + f₂ t) := one_mul _
    rw [h1, ← (measurePreserving_graphSplitCLE n).integral_comp
        (graphSplitCLE n).toHomeomorph.measurableEmbedding G]
    change (∫ p : EuclideanSpace ℝ (Fin n) × ℝ, G (graphSplitCLE n p)
      ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume : Measure ℝ))) = _
    rw [integral_prod_symm _ hG_int]
    have hslice (t : ℝ) : (∫ x' : EuclideanSpace ℝ (Fin n), G (graphSplitCLE n (x', t))) =
        (f₁ t - f₂ t) * w t := by
      rw [show (fun x' : EuclideanSpace ℝ (Fin n) ↦ G (graphSplitCLE n (x', t))) = fun x' ↦
          (f₁ t - f₂ t) * (η x' * s.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
            (graphSplitCLE n (x', t))) from
        funext fun x' ↦ by simp only [G, projInit_graphSplitCLE, graphSplitCLE_last]; ring,
        integral_const_mul]
    simp_rw [hslice, sub_mul]
    have hint_fw {f : ℝ → ℝ} (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f) (hf_nn : ∀ t, 0 ≤ f t)
        (hf_int : Integrable f volume) : Integrable (fun t ↦ f t * w t) volume := by
      refine (hf_int.const_mul W).mono'
        (hf_cd.continuous.measurable.mul hw_meas).aestronglyMeasurable
        (Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn t), abs_of_nonneg (hw_bd t).1, mul_comm]
      exact mul_le_mul_of_nonneg_right (hw_bd t).2 (hf_nn t)
    exact integral_sub (hint_fw hf₁_cd hf₁_nn hf₁_int) (hint_fw hf₂_cd hf₂_nn hf₂_int)
  have hRHS_eq : (∫ z in reducedBoundary volume (⊤ : Opens _) s,
        ⟪X z, outerNormal volume (⊤ : Opens _) s z⟫ ∂μHE[n]) =
      ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ ball 0 R,
        ⟪X z, outerNormal volume (⊤ : Opens _) s z⟫ ∂μHE[n] :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      measurableSet_reducedBoundary_measurability.nullMeasurableSet inter_subset_left
      (Eventually.of_forall fun z hz ↦ by simp [hX_zero_out z fun hb ↦ hz.2 ⟨hz.1, hb⟩])
  have hfin_per' : μHE[finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1]
      (reducedBoundary volume (⊤ : Opens _) s ∩ ball 0 R) < (∞ : ℝ≥0∞) :=
    (measure_mono (inter_subset_inter_right _ ball_subset_closedBall)).trans_lt
      (euclideanHausdorffMeasure_reducedBoundary_inter_lt_top s (isCompact_closedBall 0 R)
        (subset_univ _))
  have hfin_per : μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ ball 0 R) < (∞ : ℝ≥0∞) := by
    convert hfin_per' using 2; simp
  have hX_int : IntegrableOn
      (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ -⟪X z, outerNormal volume (⊤ : Opens _) s z⟫)
      (reducedBoundary volume (⊤ : Opens _) s ∩ ball 0 R) μHE[n] := by
    have hmeas : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
        -⟪X z, outerNormalBorel volume (⊤ : Opens _) s z⟫) μHE[n] :=
      (continuous_inner.measurable.comp
        (hX_cd.continuous.measurable.prodMk measurable_outerNormalBorel)).neg.aestronglyMeasurable
    refine (Measure.integrableOn_of_bounded hfin_per.ne hmeas (M := 1) ?_).congr_fun
      (fun z hz ↦ by simp [outerNormalBorel_of_mem hz.1])
      (measurableSet_reducedBoundary_measurability.inter measurableSet_ball)
    refine (ae_restrict_iff'
        (measurableSet_reducedBoundary_measurability.inter measurableSet_ball)).mpr
      (Eventually.of_forall fun z hz ↦ ?_)
    rw [outerNormalBorel_of_mem hz.1, norm_neg]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_outerNormal hz.1, mul_one,
      show ‖X z‖ = η (projInit n z) * ψ (z (Fin.last n)) by
        dsimp only [X]; rw [norm_smul, norm_eLast n, mul_one, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (hη_01 _).1, abs_of_nonneg (hψ_01 _).1]]
    nlinarith [(hη_01 (projInit n z)).1, (hη_01 (projInit n z)).2,
      (hψ_01 (z (Fin.last n))).1, (hψ_01 (z (Fin.last n))).2]
  have hex_int : IntegrableOn (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
        1 - ⟪outerNormal volume (⊤ : Opens _) s z, eLast n⟫)
      (reducedBoundary volume (⊤ : Opens _) s ∩ ball 0 R) μHE[n] := by
    convert integrableOn_one_sub_inner_outerNormal s (eLast n) measurableSet_ball hfin_per'
      using 2; simp
  have hpt_bd : ∀ z ∈ reducedBoundary volume (⊤ : Opens _) s ∩ ball 0 R,
      -⟪X z, outerNormal volume (⊤ : Opens _) s z⟫ ≤
        1 - ⟪outerNormal volume (⊤ : Opens _) s z, eLast n⟫ := fun z hz ↦ by
    set c : ℝ := η (projInit n z) * ψ (z (Fin.last n))
    have hc0 : 0 ≤ c := mul_nonneg (hη_01 _).1 (hψ_01 _).1
    have hc1 : c ≤ 1 := by
      nlinarith [(hη_01 (projInit n z)).1, (hη_01 (projInit n z)).2,
        (hψ_01 (z (Fin.last n))).1, (hψ_01 (z (Fin.last n))).2]
    have ha1 : ⟪outerNormal volume (⊤ : Opens _) s z, eLast n⟫ ≤ 1 := by
      have h1 := real_inner_le_norm (outerNormal volume (⊤ : Opens _) s z) (eLast n)
      rwa [norm_outerNormal hz.1, norm_eLast n, mul_one] at h1
    rw [show ⟪X z, outerNormal volume (⊤ : Opens _) s z⟫ =
        c * ⟪outerNormal volume (⊤ : Opens _) s z, eLast n⟫ by
      change ⟪c • eLast n, outerNormal volume (⊤ : Opens _) s z⟫ = _
      rw [real_inner_smul_left, real_inner_comm]]
    nlinarith
  have hmono := setIntegral_mono_on hX_int hex_int
    (measurableSet_reducedBoundary_measurability.inter measurableSet_ball) hpt_bd
  have hdiff : (∫ t, f₂ t * w t) - (∫ t, f₁ t * w t) =
      ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ ball 0 R,
        -⟪X z, outerNormal volume (⊤ : Opens _) s z⟫ ∂μHE[n] := by
    rw [integral_neg, ← hRHS_eq, ← hGG, hLHS_eq]; ring
  have hex_eq : ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ ball 0 R,
        (1 - ⟪outerNormal volume (⊤ : Opens _) s z, eLast n⟫) ∂μHE[n] =
      R ^ n * tiltExcess s 0 R (eLast n) := by
    rw [tiltExcess_eq, hfd, ← mul_assoc, mul_inv_cancel₀ (pow_pos hR n).ne', one_mul]
  linarith

private lemma slab_monotonicity_strict {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hs_meas : MeasurableSet s) (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens _) s)
    {r₁ r₂ h R : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hR : 0 < R)
    (hrhR : r₂ ^ 2 + h ^ 2 < R ^ 2)
    {c₁ c₂ : ℝ} (hc₁ : -h < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < h)
    {B₁ B₂ : Set ℝ} (hB₁_meas : MeasurableSet B₁) (hB₂_meas : MeasurableSet B₂)
    (hB₁_sub : B₁ ⊆ Ioo (-h) c₁) (hB₂_sub : B₂ ⊆ Ioo c₂ h)
    (hB₁_pos : 0 < volume B₁) (hB₂_pos : 0 < volume B₂) :
    let η : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x' ↦ smoothStepDown (r₁ ^ 2) (r₂ ^ 2) (‖x'‖ ^ 2)
    let w : ℝ → ℝ := fun t ↦ ∫ x', η x' *
      s.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (graphSplitCLE n (x', t))
    (⨍ t in B₂, w t) ≤ (⨍ t in B₁, w t) + R ^ n * tiltExcess s 0 R (eLast n) := by
  intro η w
  have hh_pos : 0 < h := by linarith
  have hB₁_fin : volume B₁ < (∞ : ℝ≥0∞) :=
    (measure_mono hB₁_sub).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  have hB₂_fin : volume B₂ < (∞ : ℝ≥0∞) :=
    (measure_mono hB₂_sub).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  have hB₁_rpos : 0 < volume.real B₁ := ENNReal.toReal_pos hB₁_pos.ne' hB₁_fin.ne
  have hB₂_rpos : 0 < volume.real B₂ := ENNReal.toReal_pos hB₂_pos.ne' hB₂_fin.ne
  obtain ⟨_, _, _, _, _, hw_meas, hw_bd⟩ := slab_slice_weight_props hs_meas hr₁ hr₁₂
  set W : ℝ := ∫ x', η x'
  set ρ₁ : ℝ → ℝ := (volume.real B₁)⁻¹ • B₁.indicator 1
  set ρ₂ : ℝ → ℝ := (volume.real B₂)⁻¹ • B₂.indicator 1
  have hρ_int {B : Set ℝ} (hBm : MeasurableSet B) (hBf : volume B < (∞ : ℝ≥0∞)) :
      Integrable ((volume.real B)⁻¹ • B.indicator (1 : ℝ → ℝ)) volume :=
    ((integrable_indicator_iff hBm).mpr (integrableOn_const hBf.ne)).smul _
  have hρ_nn {B : Set ℝ} (hBr : 0 < volume.real B) (t : ℝ) :
      0 ≤ ((volume.real B)⁻¹ • B.indicator (1 : ℝ → ℝ)) t := by
    by_cases hm : t ∈ B <;> simp [hm, inv_nonneg.mpr hBr.le]
  have hρ_one {B : Set ℝ} (hBm : MeasurableSet B) (hBr : 0 < volume.real B) :
      ∫ t, ((volume.real B)⁻¹ • B.indicator (1 : ℝ → ℝ)) t = 1 := by
    simp [integral_const_mul, integral_indicator_one hBm, inv_mul_cancel₀ hBr.ne']
  have hρ₁_int := hρ_int hB₁_meas hB₁_fin
  have hρ₂_int := hρ_int hB₂_meas hB₂_fin
  set ε : ℝ := R ^ 2 - (r₂ ^ 2 + h ^ 2)
  have hε_pos : 0 < ε := sub_pos.mpr hrhR
  set δ₀ : ℝ := min ((c₂ - c₁) / 4) (min (1 / 2) (ε / (2 * h + 1)))
  have hδ₀_pos : 0 < δ₀ := lt_min (by linarith) (lt_min (by norm_num) (by positivity))
  let δseq : ℕ → ℝ := fun k ↦ δ₀ / (k + 2 : ℝ)
  have hδ_pos (k : ℕ) : 0 < δseq k := by dsimp only [δseq]; positivity
  have hδ_lt (k : ℕ) : δseq k < δ₀ := div_lt_self hδ₀_pos (by norm_cast; omega)
  let φ : ℕ → ContDiffBump (0 : ℝ) := fun k ↦
    ⟨δseq k / 2, δseq k, half_pos (hδ_pos k), half_lt_self (hδ_pos k)⟩
  let f₁ : ℕ → ℝ → ℝ := fun k ↦ (φ k).normed (volume : Measure ℝ) ⋆[lsmul ℝ ℝ, volume] ρ₁
  let f₂ : ℕ → ℝ → ℝ := fun k ↦ (φ k).normed (volume : Measure ℝ) ⋆[lsmul ℝ ℝ, volume] ρ₂
  have hstep : ∀ k : ℕ, (∫ t, f₂ k t * w t) ≤
      (∫ t, f₁ k t * w t) + R ^ n * tiltExcess s 0 R (eLast n) := fun k ↦ by
    have hδ_lt_eps : δseq k < ε / (2 * h + 1) :=
      (hδ_lt k).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hδ_lt_1 : δseq k < 1 :=
      (hδ_lt k).trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (by norm_num)))
    have hδ_R : r₂ ^ 2 + (h + δseq k) ^ 2 < R ^ 2 := by
      have hsq : δseq k ^ 2 < δseq k := by nlinarith [hδ_pos k]
      have hmul : δseq k * (2 * h + 1) < ε := (lt_div_iff₀ (by positivity)).mp hδ_lt_eps
      dsimp only [ε] at hmul; nlinarith
    have hsupp_conv : ∀ {B : Set ℝ} {a b : ℝ} (hB_sub : B ⊆ Ioo a b),
        Function.support ((φ k).normed (volume : Measure ℝ) ⋆[lsmul ℝ ℝ, volume]
          ((volume.real B)⁻¹ • B.indicator (1 : ℝ → ℝ))) ⊆ Icc (a - δseq k) (b + δseq k) := by
      intro B a b hB_sub
      refine (support_convolution_subset (lsmul ℝ ℝ)).trans ?_
      rintro _ ⟨u, hu, v, hv, rfl⟩
      have hu' : |u| ≤ δseq k := by
        have hmem := (subset_tsupport _ |>.trans (φ k).tsupport_normed_eq.subset) hu
        simpa [mem_closedBall_zero_iff, Real.norm_eq_abs, φ] using hmem
      have hv' : v ∈ Ioo a b := hB_sub (by by_contra hnot; exact hv (by simp [hnot]))
      rw [abs_le] at hu'
      exact ⟨by linarith [hu'.1, hv'.1], by linarith [hu'.2, hv'.2]⟩
    have hconv_nn {B : Set ℝ} (hBr : 0 < volume.real B) (t : ℝ) :
        0 ≤ ((φ k).normed (volume : Measure ℝ) ⋆[lsmul ℝ ℝ, volume]
          ((volume.real B)⁻¹ • B.indicator (1 : ℝ → ℝ))) t := integral_nonneg fun u ↦ by
      change 0 ≤ (lsmul ℝ ℝ ((φ k).normed volume u))
        (((volume.real B)⁻¹ • B.indicator (1 : ℝ → ℝ)) (t - u))
      rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      exact mul_nonneg ((φ k).nonneg_normed u) (hρ_nn hBr (t - u))
    refine slab_monotonicity_mollified hs_meas hs hr₁ hr₁₂ hR hc₁ hc₁₂ hc₂
      (hδ_pos k) ((hδ_lt k).trans_le (min_le_left _ _)) hδ_R
      ((φ k).hasCompactSupport_normed.contDiff_convolution_left _
        ((φ k).contDiff_normed (n := (⊤ : ℕ∞))) hρ₁_int.locallyIntegrable)
      ((φ k).hasCompactSupport_normed.contDiff_convolution_left _
        ((φ k).contDiff_normed (n := (⊤ : ℕ∞))) hρ₂_int.locallyIntegrable)
      (hconv_nn hB₁_rpos) (hconv_nn hB₂_rpos)
      ((φ k).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hρ₁_int)
      ((φ k).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hρ₂_int)
      (by dsimp only [f₁]; rw [integral_convolution (lsmul ℝ ℝ) (φ k).integrable_normed hρ₁_int,
        (φ k).integral_normed, hρ_one hB₁_meas hB₁_rpos]; simp)
      (by dsimp only [f₂]; rw [integral_convolution (lsmul ℝ ℝ) (φ k).integrable_normed hρ₂_int,
        (φ k).integral_normed, hρ_one hB₂_meas hB₂_rpos]; simp)
      (hsupp_conv hB₁_sub) (hsupp_conv hB₂_sub)
  have hφ_rOut : Tendsto (fun k : ℕ ↦ (φ k).rOut) atTop (𝓝 0) := by
    have hbase := tendsto_const_div_atTop_nhds_zero_nat δ₀
    exact (hbase.comp (tendsto_add_atTop_nat 2)).congr fun k ↦ by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat, φ, δseq]
  have hconv_w : ∀ (B : Set ℝ) (hB_meas : MeasurableSet B)
      (ρ : ℝ → ℝ) (hρ_eq : ρ = (volume.real B)⁻¹ • B.indicator 1) (hρ_int : Integrable ρ volume),
      Tendsto (fun k ↦ ∫ t,
          ((φ k).normed (volume : Measure ℝ) ⋆[lsmul ℝ ℝ, volume] ρ) t * w t)
        atTop (𝓝 (⨍ t in B, w t)) := fun B hB_meas ρ hρ_eq hρ_int ↦ by
    let fk : ℕ → ℝ → ℝ := fun k ↦ (φ k).normed (volume : Measure ℝ) ⋆[lsmul ℝ ℝ, volume] ρ
    have havg : ∫ t, ρ t * w t = ⨍ t in B, w t := by
      rw [hρ_eq, setAverage_eq, smul_eq_mul]
      have hpt : (fun t ↦ ((volume.real B)⁻¹ • B.indicator (1 : ℝ → ℝ)) t * w t) =
          fun t ↦ (volume.real B)⁻¹ * B.indicator w t := funext fun t ↦ by
        by_cases hm : t ∈ B <;> simp [hm]
      rw [hpt, integral_const_mul, integral_indicator hB_meas]
    rw [← havg]
    have hL1_enn := tendsto_lintegral_enorm_normed_convolution_sub hφ_rOut hρ_int
    have hL1_real : Tendsto (fun k ↦ ∫ t, ‖fk k t - ρ t‖) atTop (𝓝 0) := by
      have hto := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL1_enn
      simp only [ENNReal.toReal_zero] at hto
      refine hto.congr fun k ↦ ?_
      have hsub_int : Integrable (fun t ↦ fk k t - ρ t) volume :=
        ((φ k).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hρ_int).sub hρ_int
      change (∫⁻ t, ‖fk k t - ρ t‖ₑ ∂volume).toReal = ∫ t, ‖fk k t - ρ t‖
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hsub_int,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa [mul_zero] using hL1_real.const_mul W)
    have hf_int : Integrable (fk k) volume :=
      (φ k).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hρ_int
    have hmul_int {g : ℝ → ℝ} (hg : Integrable g volume) :
        Integrable (fun t ↦ g t * w t) volume := by
      refine (hg.norm.const_mul W).mono' (hg.aestronglyMeasurable.mul hw_meas.aestronglyMeasurable)
        (Eventually.of_forall fun t ↦ ?_)
      rw [norm_mul, Real.norm_eq_abs (w t), abs_of_nonneg (hw_bd t).1, mul_comm]
      exact mul_le_mul_of_nonneg_right (hw_bd t).2 (norm_nonneg _)
    rw [← integral_sub (hmul_int hf_int) (hmul_int hρ_int)]
    calc ‖∫ t, (fk k t * w t - ρ t * w t)‖
        ≤ ∫ t, ‖fk k t * w t - ρ t * w t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t, W * ‖fk k t - ρ t‖ := by
          refine integral_mono ((hmul_int hf_int).sub (hmul_int hρ_int)).norm
            ((hf_int.sub hρ_int).norm.const_mul W) fun t ↦ ?_
          rw [← sub_mul, norm_mul, Real.norm_eq_abs (w t), abs_of_nonneg (hw_bd t).1, mul_comm]
          exact mul_le_mul_of_nonneg_right (hw_bd t).2 (norm_nonneg _)
      _ = W * ∫ t, ‖fk k t - ρ t‖ := integral_const_mul W _
  exact le_of_tendsto_of_tendsto (hconv_w B₂ hB₂_meas ρ₂ rfl hρ₂_int)
    ((hconv_w B₁ hB₁_meas ρ₁ rfl hρ₁_int).add tendsto_const_nhds) (Eventually.of_forall hstep)

private lemma slab_monotonicity_zero {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hs_meas : MeasurableSet s) (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens _) s)
    {r₁ r₂ h R : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hR : 0 < R)
    (hrhR : r₂ ^ 2 + h ^ 2 ≤ R ^ 2)
    {c₁ c₂ : ℝ} (hc₁ : -h < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < h)
    {B₁ B₂ : Set ℝ} (hB₁_meas : MeasurableSet B₁) (hB₂_meas : MeasurableSet B₂)
    (hB₁_sub : B₁ ⊆ Ioo (-h) c₁) (hB₂_sub : B₂ ⊆ Ioo c₂ h)
    (hB₁_pos : 0 < volume B₁) (hB₂_pos : 0 < volume B₂) :
    let η : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x' ↦ smoothStepDown (r₁ ^ 2) (r₂ ^ 2) (‖x'‖ ^ 2)
    let w : ℝ → ℝ := fun t ↦ ∫ x', η x' *
      s.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (graphSplitCLE n (x', t))
    (⨍ t in B₂, w t) ≤ (⨍ t in B₁, w t) + R ^ n * tiltExcess s 0 R (eLast n) := by
  intro η w
  have hh_pos : 0 < h := by linarith
  obtain ⟨_, _, _, _, _, hw_meas, hw_bd⟩ := slab_slice_weight_props hs_meas hr₁ hr₁₂
  set W : ℝ := ∫ x', η x'
  let hseq : ℕ → ℝ := fun k ↦ h - h / (k + 2 : ℝ)
  have hhseq_pos (k : ℕ) : 0 < hseq k :=
    sub_pos.mpr (div_lt_self hh_pos (by norm_cast; omega))
  have hhseq_lt (k : ℕ) : hseq k < h := sub_lt_self h (by positivity)
  have hhseq_mono : Monotone hseq := fun _ _ hij ↦
    sub_le_sub_left (div_le_div_of_nonneg_left hh_pos.le (by positivity) (by gcongr)) h
  have hhseq_lim : Tendsto hseq atTop (𝓝 h) := by
    simpa [hseq] using tendsto_const_nhds.sub
      ((tendsto_const_div_atTop_nhds_zero_nat h).comp (tendsto_add_atTop_nat 2))
  let B₁seq : ℕ → Set ℝ := fun k ↦ B₁ ∩ Ioo (-hseq k) c₁
  let B₂seq : ℕ → Set ℝ := fun k ↦ B₂ ∩ Ioo c₂ (hseq k)
  have hB₁_union : ⋃ k, B₁seq k = B₁ := by
    ext t; simp only [mem_iUnion, B₁seq, mem_inter_iff, mem_Ioo]
    refine ⟨fun ⟨_, ht, _⟩ ↦ ht, fun ht ↦ ?_⟩
    obtain ⟨k, hk⟩ := (hhseq_lim.neg.eventually (Iio_mem_nhds (hB₁_sub ht).1)).exists
    exact ⟨k, ht, hk, (hB₁_sub ht).2⟩
  have hB₂_union : ⋃ k, B₂seq k = B₂ := by
    ext t; simp only [mem_iUnion, B₂seq, mem_inter_iff, mem_Ioo]
    refine ⟨fun ⟨_, ht, _⟩ ↦ ht, fun ht ↦ ?_⟩
    obtain ⟨k, hk⟩ := (hhseq_lim.eventually (Ioi_mem_nhds (hB₂_sub ht).2)).exists
    exact ⟨k, ht, (hB₂_sub ht).1, hk⟩
  have havg_lim : ∀ (B : Set ℝ) (hB_meas : MeasurableSet B)
      (hB_fin : volume B < (∞ : ℝ≥0∞)) (hB_pos : 0 < volume B)
      (Bseq : ℕ → Set ℝ) (hBseq_meas : ∀ k, MeasurableSet (Bseq k))
      (hBseq_sub : ∀ k, Bseq k ⊆ B) (hBseq_mono : Monotone Bseq)
      (hBseq_union : ⋃ k, Bseq k = B),
      Tendsto (fun k ↦ ⨍ t in Bseq k, w t) atTop (𝓝 (⨍ t in B, w t)) := by
    intro B hB_meas hB_fin hB_pos Bseq hBseq_meas hBseq_sub hBseq_mono hBseq_union
    have hvol_lim : Tendsto (fun k ↦ volume (Bseq k)) atTop (𝓝 (volume B)) :=
      hBseq_union ▸ tendsto_measure_iUnion_atTop hBseq_mono
    have hreal_lim : Tendsto (fun k ↦ volume.real (Bseq k)) atTop (𝓝 (volume.real B)) :=
      (ENNReal.tendsto_toReal hB_fin.ne).comp hvol_lim
    have hB_rpos : 0 < volume.real B := ENNReal.toReal_pos hB_pos.ne' hB_fin.ne
    have hint_lim : Tendsto (fun k ↦ ∫ t in Bseq k, w t) atTop (𝓝 (∫ t in B, w t)) := by
      simp_rw [← integral_indicator (hBseq_meas _), ← integral_indicator hB_meas]
      refine tendsto_integral_of_dominated_convergence (fun t ↦ B.indicator (fun _ ↦ W) t)
        (fun k ↦ (hw_meas.indicator (hBseq_meas k)).aestronglyMeasurable)
        ((integrable_indicator_iff hB_meas).mpr (integrableOn_const hB_fin.ne))
        (fun k ↦ Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun t ↦ ?_)
      · by_cases ht : t ∈ Bseq k
        · rw [indicator_of_mem ht, indicator_of_mem (hBseq_sub k ht), Real.norm_eq_abs,
            abs_of_nonneg (hw_bd t).1]; exact (hw_bd t).2
        · rw [indicator_of_notMem ht, norm_zero]
          exact indicator_nonneg (fun _ _ ↦ (hw_bd 0).1.trans (hw_bd 0).2) _
      · by_cases ht : t ∈ B
        · obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp (hBseq_union.symm ▸ ht : t ∈ ⋃ k, Bseq k)
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩)
          dsimp only; rw [indicator_of_mem (hBseq_mono hk hk₀), indicator_of_mem ht]
        · refine tendsto_const_nhds.congr fun k ↦ ?_
          rw [indicator_of_notMem (fun h1 ↦ ht (hBseq_sub k h1)), indicator_of_notMem ht]
    simp_rw [setAverage_eq, smul_eq_mul]
    exact (hreal_lim.inv₀ hB_rpos.ne').mul hint_lim
  have hB₁_fin : volume B₁ < (∞ : ℝ≥0∞) :=
    (measure_mono hB₁_sub).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  have hB₂_fin : volume B₂ < (∞ : ℝ≥0∞) :=
    (measure_mono hB₂_sub).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  have hB₁_mono : Monotone B₁seq :=
    fun _ _ hij _ ⟨h1, h2⟩ ↦ ⟨h1, by linarith [hhseq_mono hij, h2.1], h2.2⟩
  have hB₂_mono : Monotone B₂seq :=
    fun _ _ hij _ ⟨h1, h2⟩ ↦ ⟨h1, h2.1, by linarith [hhseq_mono hij, h2.2]⟩
  have hlim₁ := havg_lim B₁ hB₁_meas hB₁_fin hB₁_pos B₁seq
    (fun k ↦ hB₁_meas.inter measurableSet_Ioo) (fun _ ↦ inter_subset_left) hB₁_mono hB₁_union
  have hlim₂ := havg_lim B₂ hB₂_meas hB₂_fin hB₂_pos B₂seq
    (fun k ↦ hB₂_meas.inter measurableSet_Ioo) (fun _ ↦ inter_subset_left) hB₂_mono hB₂_union
  have hev_v₁ : ∀ᶠ k in atTop, 0 < volume (B₁seq k) :=
    (hB₁_union ▸ tendsto_measure_iUnion_atTop hB₁_mono).eventually (Ioi_mem_nhds hB₁_pos)
  have hev_v₂ : ∀ᶠ k in atTop, 0 < volume (B₂seq k) :=
    (hB₂_union ▸ tendsto_measure_iUnion_atTop hB₂_mono).eventually (Ioi_mem_nhds hB₂_pos)
  have hev_step : ∀ᶠ k in atTop,
      (⨍ t in B₂seq k, w t) ≤ (⨍ t in B₁seq k, w t) + R ^ n * tiltExcess s 0 R (eLast n) := by
    filter_upwards [hhseq_lim.neg.eventually (Iio_mem_nhds hc₁),
      hhseq_lim.eventually (Ioi_mem_nhds hc₂), hev_v₁, hev_v₂] with k hkc₁ hkc₂ hkv₁ hkv₂
    have hsq_lt : r₂ ^ 2 + (hseq k) ^ 2 < R ^ 2 := by
      have h1 : (hseq k) ^ 2 < h ^ 2 := by nlinarith [hhseq_pos k, hhseq_lt k]
      linarith
    exact slab_monotonicity_strict hs_meas hs hr₁ hr₁₂ hR hsq_lt hkc₁ hc₁₂ hkc₂
      (hB₁_meas.inter measurableSet_Ioo) (hB₂_meas.inter measurableSet_Ioo)
      inter_subset_right inter_subset_right hkv₁ hkv₂
  exact le_of_tendsto_of_tendsto hlim₂ (hlim₁.add tendsto_const_nhds) hev_step

/-- **Slab monotonicity**: for any radial horizontal weight
`η(x') = smoothStepDown r₁² r₂² ‖x'‖²` (`0 < r₁ < r₂`), cylinder/ball radii `(r₂, h, R)` with
`r₂² + h² ≤ R²`, center `x₀`, linear isometry `Q`, and measurable vertical sets `B₁ ⊆ (-h, c₁)`,
`B₂ ⊆ (c₂, h)` (`-h < c₁ < c₂ < h`) of positive measure, the weighted slice volume
`w(t) = ∫_{E_t} η(x') dx'` satisfies
`⨍_{B₂} w ≤ ⨍_{B₁} w + R^n · tiltExcess s x₀ R (Q (eLast n))`. -/
public theorem slab_monotonicity {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hs_meas : MeasurableSet s) (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens _) s)
    (x₀ : EuclideanSpace ℝ (Fin (n + 1)))
    (Q : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {r₁ r₂ h R : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hR : 0 < R)
    (hrhR : r₂ ^ 2 + h ^ 2 ≤ R ^ 2)
    {c₁ c₂ : ℝ} (hc₁ : -h < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < h)
    {B₁ B₂ : Set ℝ} (hB₁_meas : MeasurableSet B₁) (hB₂_meas : MeasurableSet B₂)
    (hB₁_sub : B₁ ⊆ Ioo (-h) c₁) (hB₂_sub : B₂ ⊆ Ioo c₂ h)
    (hB₁_pos : 0 < volume B₁) (hB₂_pos : 0 < volume B₂) :
    let η : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x' ↦ smoothStepDown (r₁ ^ 2) (r₂ ^ 2) (‖x'‖ ^ 2)
    let w : ℝ → ℝ := fun t ↦ ∫ x', η x' *
      s.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        (Q (graphSplitCLE n (x', t)) + x₀)
    (⨍ t in B₂, w t) ≤ (⨍ t in B₁, w t) + R ^ n * tiltExcess s x₀ R (Q (eLast n)) := by
  let s' : Set (EuclideanSpace ℝ (Fin (n + 1))) := Q ⁻¹' ((· + x₀) ⁻¹' s)
  have hs'_meas : MeasurableSet s' :=
    (hs_meas.preimage (measurable_id.add_const x₀)).preimage Q.continuous.measurable
  have hs'_lfp : HasLocallyFinitePerimeterOn volume (⊤ : Opens _) s' :=
    hasLocallyFinitePerimeterOn_top_preimage_lie
      (hasLocallyFinitePerimeterOn_top_preimage_addRight hs x₀) Q
  have hex_eq : tiltExcess s' 0 R (eLast n) = tiltExcess s x₀ R (Q (eLast n)) := by
    have h1 := tiltExcess_preimage_lie Q ((· + x₀) ⁻¹' s) 0 R (Q (eLast n))
    simpa only [Q.symm_apply_apply, map_zero, tiltExcess_preimage_addRight, zero_add] using h1
  have hind_eq (x' : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
      s'.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (graphSplitCLE n (x', t)) =
        s.indicator 1 (Q (graphSplitCLE n (x', t)) + x₀) := by
    by_cases hm : Q (graphSplitCLE n (x', t)) + x₀ ∈ s <;> simp [s', hm]
  simpa only [hind_eq, hex_eq] using
    slab_monotonicity_zero hs'_meas hs'_lfp hr₁ hr₁₂ hR hrhR hc₁ hc₁₂ hc₂
      hB₁_meas hB₂_meas hB₁_sub hB₂_sub hB₁_pos hB₂_pos

end SlabMonotonicity

end PaperLib.Geometry.MeanCurvatureBernstein
