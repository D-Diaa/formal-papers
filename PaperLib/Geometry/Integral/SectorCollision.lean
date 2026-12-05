module

public import PaperLib.Geometry.Integral.DirectionalProjection
public import PaperLib.MeasureTheory.Geometric.PurelyUnrectifiable

import PaperLib.Geometry.Integral.PureUnrectifiability
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import TauCeti.MeasureTheory.Covering.HausdorffDensity
import TauCeti.MeasureTheory.Function.Coarea.Eilenberg

/-!
# Empty-Sector Rectifiability and Compact Besicovitch Planar Projection

Geometric sector-collision engine for Besicovitch's planar projection theorem on purely
$1$-unrectifiable subsets of $\mathbb{C}$:
- **Empty-sector rectifiability** (`ae_hausdorffMeasure_one_inter_planarUpperSector_pos`,
  `ae_restrict_hausdorffMeasure_one_inter_planarUpperSector_pos`): for purely $1$-unrectifiable
  $F \subseteq \mathbb{C}$, $\theta \in \mathbb{R}$, and $0 < s \le 1$, at $\mathcal{H}^1$-almost
  every $z \in F$ every open upper sector `planarUpperSector θ s R z` ($R > 0$) meets $F$ in
  positive $\mathcal{H}^1$ measure.
- **Compact Besicovitch planar projection** (`ae_volume_image_lineProjCoord_eq_zero_of_isCompact`):
  for compact purely $1$-unrectifiable $K \subseteq \mathbb{C}$ with $\mathcal{H}^1(K) < \infty$,
  `volume (lineProjCoord θ '' K) = 0` for Lebesgue-almost every $\theta \in [0, \pi]$.
- **Sharpness witnesses** on $\mathrm{ofReal}([0, 1]) \subseteq \mathbb{C}$
  (`not_ae_restrict_hausdorffMeasure_one_inter_planarUpperSector_pos_ofReal_Icc`,
  `not_ae_volume_image_lineProjCoord_eq_zero_ofReal_Icc`).

## Main declarations

- `ae_hausdorffMeasure_one_inter_planarUpperSector_pos`,
  `ae_restrict_hausdorffMeasure_one_inter_planarUpperSector_pos`: empty-sector rectifiability.
- `ae_volume_image_lineProjCoord_eq_zero_of_isCompact`: compact Besicovitch planar projection.
- `not_ae_restrict_hausdorffMeasure_one_inter_planarUpperSector_pos_ofReal_Icc`,
  `not_ae_volume_image_lineProjCoord_eq_zero_ofReal_Icc`: unit-segment sharpness witnesses.
-/

@[expose] public section

section EmptySectorRectifiability

open MeasureTheory Metric Set
open scoped ENNReal NNReal

private lemma isOpen_planarUpperSector_apex (θ s R : ℝ) (w : ℂ) :
    IsOpen {z : ℂ | w ∈ planarUpperSector θ s R z} := by
  simpa only [mem_planarUpperSector_iff, mem_planarTruncatedCone_iff, mem_planarDoubleCone_iff,
    ofPred_and] using ((isOpen_lt (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (by fun_prop) continuous_const)).inter (isOpen_lt continuous_const (by fun_prop))

private lemma planarUpperSector_mono_radius {θ s R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (z : ℂ) :
    planarUpperSector θ s R₁ z ⊆ planarUpperSector θ s R₂ z := fun _ hw ↦ by
  rw [mem_planarUpperSector_iff, mem_planarTruncatedCone_iff] at hw ⊢
  exact ⟨⟨hw.1.1, hw.1.2.trans_le hR⟩, hw.2⟩

private lemma exists_open_null_kernel (F : Set ℂ) :
    ∃ U₀ : Set ℂ, IsOpen U₀ ∧ μH[1] (F ∩ U₀) = 0 ∧
      ∀ V : Set ℂ, IsOpen V → (μH[1] (F ∩ V) = 0 ↔ V ⊆ U₀) := by
  obtain ⟨ℬ, hℬ_count, -, hℬ_basis⟩ := TopologicalSpace.exists_countable_basis ℂ
  let ℬ₀ : Set (Set ℂ) := {B ∈ ℬ | μH[1] (F ∩ B) = 0}
  set U₀ : Set ℂ := ⋃₀ ℬ₀ with hU₀_def
  have hℬ₀_count : ℬ₀.Countable := hℬ_count.mono fun _ hB ↦ hB.1
  have hU₀_null : μH[1] (F ∩ U₀) = 0 := by
    rw [hU₀_def, sUnion_eq_biUnion, inter_iUnion₂]
    exact (measure_biUnion_null_iff hℬ₀_count).mpr fun _ hB ↦ hB.2
  refine ⟨U₀, isOpen_sUnion fun _ hB ↦ hℬ_basis.isOpen hB.1, hU₀_null, fun V hV ↦
    ⟨fun hV0 x hxV ↦ ?_,
      fun hVU ↦ measure_mono_null (inter_subset_inter_right F hVU) hU₀_null⟩⟩
  obtain ⟨B, hBℬ, hxB, hBV⟩ := hℬ_basis.mem_nhds_iff.mp (hV.mem_nhds hxV)
  exact mem_sUnion.mpr
    ⟨B, ⟨hBℬ, measure_mono_null (inter_subset_inter_right F hBV) hV0⟩, hxB⟩

private lemma forall_pos_sector_iff_nat (F : Set ℂ) (θ s : ℝ) (z : ℂ) :
    (∀ R > 0, 0 < μH[1] (F ∩ planarUpperSector θ s R z)) ↔
      ∀ k : ℕ, 0 < μH[1] (F ∩ planarUpperSector θ s (((k : ℝ) + 1)⁻¹) z) := by
  refine ⟨fun h k ↦ h _ (by positivity), fun h R hR ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hR
  rw [one_div] at hk
  exact (h k).trans_le
    (measure_mono (inter_subset_inter_right F (planarUpperSector_mono_radius hk.le z)))

private lemma measurableSet_forall_hausdorffMeasure_inter_planarUpperSector_pos
    (F : Set ℂ) (θ s : ℝ) :
    MeasurableSet {z : ℂ | ∀ R > 0, 0 < μH[1] (F ∩ planarUpperSector θ s R z)} := by
  obtain ⟨U₀, -, -, hU₀_iff⟩ := exists_open_null_kernel F
  have hopen_k (k : ℕ) :
      IsOpen {z : ℂ | 0 < μH[1] (F ∩ planarUpperSector θ s (((k : ℝ) + 1)⁻¹) z)} := by
    rw [show {z : ℂ | 0 < μH[1] (F ∩ planarUpperSector θ s (((k : ℝ) + 1)⁻¹) z)} =
        ⋃ w ∈ U₀ᶜ, {z : ℂ | w ∈ planarUpperSector θ s (((k : ℝ) + 1)⁻¹) z} by
      ext z
      simp only [mem_ofPred_eq, pos_iff_ne_zero, Ne,
        hU₀_iff _ (isOpen_planarUpperSector θ s (((k : ℝ) + 1)⁻¹) z),
        not_subset, mem_iUnion, mem_compl_iff, exists_prop]
      exact ⟨fun ⟨w, hwS, hwU⟩ ↦ ⟨w, hwU, hwS⟩,
        fun ⟨w, hwU, hwS⟩ ↦ ⟨w, hwS, hwU⟩⟩]
    exact isOpen_biUnion fun w _ ↦ isOpen_planarUpperSector_apex θ s (((k : ℝ) + 1)⁻¹) w
  rw [show {z : ℂ | ∀ R > 0, 0 < μH[1] (F ∩ planarUpperSector θ s R z)} =
      ⋂ k : ℕ, {z : ℂ | 0 < μH[1] (F ∩ planarUpperSector θ s (((k : ℝ) + 1)⁻¹) z)} by
    ext z; simp only [mem_ofPred_eq, forall_pos_sector_iff_nat, mem_iInter]]
  exact MeasurableSet.iInter fun k ↦ (hopen_k k).measurableSet

private lemma antiLipschitz_lineProjCoord_of_disjoint_planarUpperSector {F₁ P : Set ℂ}
    {θ s R : ℝ} (hs1 : s ≤ 1) (hPF : P ⊆ F₁)
    (hdiam : ∀ z₁ ∈ P, ∀ z₂ ∈ P, dist z₁ z₂ < R)
    (hemp : ∀ z ∈ P, F₁ ∩ planarUpperSector θ s R z = ∅) :
    ∀ z₁ ∈ P, ∀ z₂ ∈ P,
      s * dist z₁ z₂ ≤ dist (lineProjCoord θ z₁) (lineProjCoord θ z₂) := by
  intro z₁ hz₁ z₂ hz₂
  rcases eq_or_ne z₁ z₂ with rfl | hne
  · simp only [dist_self, mul_zero, le_refl]
  by_contra! hlt
  rw [Real.dist_eq, ← lineProjCoord_sub, dist_eq_norm] at hlt
  have hnorm_pos : 0 < ‖z₁ - z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hv_ne : lineProjCoord (θ + Real.pi / 2) (z₁ - z₂) ≠ 0 := fun hv0 ↦ by
    have hlt_norm := hlt.trans_le (mul_le_of_le_one_left hnorm_pos.le hs1)
    have hsq_lt : lineProjCoord θ (z₁ - z₂) ^ 2 < ‖z₁ - z₂‖ ^ 2 :=
      sq_lt_sq.mpr (by rwa [abs_of_pos hnorm_pos])
    nlinarith [lineProjCoord_sq_add_orth_sq θ (z₁ - z₂)]
  rcases lt_or_gt_of_ne hv_ne with hv_neg | hv_pos
  · refine (eq_empty_iff_forall_notMem.mp (hemp z₁ hz₁)) z₂
      ⟨hPF hz₂, ⟨⟨?_, hdiam z₂ hz₂ z₁ hz₁⟩, ?_⟩⟩
    · rw [mem_planarDoubleCone_iff, show z₂ - z₁ = -(z₁ - z₂) by abel,
        show lineProjCoord θ (-(z₁ - z₂)) = -lineProjCoord θ (z₁ - z₂) by
          simpa only [lineProjCoord_zero_right, zero_sub] using
            lineProjCoord_sub θ 0 (z₁ - z₂),
        abs_neg, norm_neg]
      exact hlt
    · linarith [lineProjCoord_sub (θ + Real.pi / 2) z₂ z₁,
        lineProjCoord_sub (θ + Real.pi / 2) z₁ z₂]
  · exact (eq_empty_iff_forall_notMem.mp (hemp z₂ hz₂)) z₁
      ⟨hPF hz₁, ⟨⟨hlt, hdiam z₁ hz₁ z₂ hz₂⟩, hv_pos⟩⟩

private lemma hausdorffMeasure_eq_zero_of_antiLipschitz_lineProjCoord {F P : Set ℂ}
    (hF : PurelyUnrectifiable 1 F) (hPF : P ⊆ F) {θ s : ℝ} (hs0 : 0 < s)
    (hanti : ∀ z₁ ∈ P, ∀ z₂ ∈ P,
      s * dist z₁ z₂ ≤ dist (lineProjCoord θ z₁) (lineProjCoord θ z₂)) :
    μH[1] P = 0 := by
  classical
  let f₀ : ℝ → ℂ := fun t ↦
    if h : ∃ z ∈ P, lineProjCoord θ z = t then h.choose else 0
  have hf₀_apply (z : ℂ) (hz : z ∈ P) : f₀ (lineProjCoord θ z) = z := by
    have hw : f₀ (lineProjCoord θ z) ∈ P ∧
        lineProjCoord θ (f₀ (lineProjCoord θ z)) = lineProjCoord θ z := by
      dsimp only [f₀]; split_ifs with hex
      · exact hex.choose_spec
      · exact (hex ⟨z, hz, rfl⟩).elim
    have hle := hanti _ hw.1 z hz; rw [hw.2, dist_self] at hle
    exact dist_le_zero.mp (nonpos_of_mul_nonpos_right hle hs0)
  have hf₀_lip :
      LipschitzOnWith ⟨s⁻¹, inv_nonneg.mpr hs0.le⟩ f₀ (lineProjCoord θ '' P) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
    rw [hf₀_apply z₁ hz₁, hf₀_apply z₂ hz₂]
    exact (le_inv_mul_iff₀ hs0).mpr (hanti z₁ hz₁ z₂ hz₂)
  obtain ⟨g, hg_lip, hg_eq⟩ := hf₀_lip.extend_finite_dimension
  have hsub : P ⊆ F ∩ range g := fun z hz ↦
    ⟨hPF hz, lineProjCoord θ z, (hg_eq ⟨z, hz, rfl⟩).symm.trans (hf₀_apply z hz)⟩
  exact measure_mono_null hsub (purelyUnrectifiable_one_iff.mp hF g ⟨_, hg_lip⟩)

/-- **Empty-sector rectifiability** (`ae` implication form): if $F \subseteq \mathbb{C}$ is purely
$1$-unrectifiable, $\theta \in \mathbb{R}$, and $0 < s \le 1$, then at $\mathcal{H}^1$-almost every
point $z \in F$ every open upper sector $C^+(\theta, s, R, z)$ ($R > 0$) meets $F$ in positive
$\mathcal{H}^1$ measure. -/
theorem ae_hausdorffMeasure_one_inter_planarUpperSector_pos {F : Set ℂ}
    (hF : PurelyUnrectifiable 1 F) (θ : ℝ) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∀ᵐ z ∂(μH[1] : Measure ℂ),
      z ∈ F → ∀ R > 0, 0 < μH[1] (F ∩ planarUpperSector θ s R z) := by
  obtain ⟨U₀, -, hU₀_null, hU₀_iff⟩ := exists_open_null_kernel F
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq ℂ; let F₁ : Set ℂ := F \ U₀
  let P : ℕ × ℕ → Set ℂ := fun p ↦
    {z ∈ F₁ | F₁ ∩ planarUpperSector θ s (((p.1 : ℝ) + 1)⁻¹) z = ∅} ∩
      ball (d p.2) ((((p.1 : ℝ) + 1)⁻¹) / 2)
  have hP_null : ∀ p : ℕ × ℕ, μH[1] (P p) = 0 := fun ⟨k, n⟩ ↦ by
    have hdiam (z₁ : ℂ) (hz₁ : z₁ ∈ P (k, n)) (z₂ : ℂ) (hz₂ : z₂ ∈ P (k, n)) :
        dist z₁ z₂ < ((k : ℝ) + 1)⁻¹ := by
      have htri := dist_triangle z₁ (d n) z₂; rw [dist_comm (d n) z₂] at htri
      linarith [mem_ball.mp hz₁.2, mem_ball.mp hz₂.2]
    exact hausdorffMeasure_eq_zero_of_antiLipschitz_lineProjCoord hF (fun _ hz ↦ hz.1.1.1) hs0
      (antiLipschitz_lineProjCoord_of_disjoint_planarUpperSector hs1
        (fun _ hz ↦ hz.1.1) hdiam (fun _ hz ↦ hz.1.2))
  have hcov :
      {z : ℂ | ¬ (z ∈ F → ∀ R > 0, 0 < μH[1] (F ∩ planarUpperSector θ s R z))} ⊆
        (F ∩ U₀) ∪ ⋃ p : ℕ × ℕ, P p := fun z hz ↦ by
    rw [mem_ofPred_eq, not_imp, forall_pos_sector_iff_nat, not_forall] at hz
    obtain ⟨hzF, k, hk⟩ := hz
    by_cases hzU : z ∈ U₀
    · exact Or.inl ⟨hzF, hzU⟩
    · rw [not_lt, nonpos_iff_eq_zero,
        hU₀_iff _ (isOpen_planarUpperSector θ s (((k : ℝ) + 1)⁻¹) z)] at hk
      obtain ⟨n, hn⟩ :=
        Metric.mem_closure_range_iff.mp (hd z) (((k : ℝ) + 1)⁻¹ / 2) (by positivity)
      refine Or.inr (mem_iUnion.mpr ⟨(k, n), ⟨⟨hzF, hzU⟩, ?_⟩, by rwa [mem_ball]⟩)
      exact eq_empty_iff_forall_notMem.mpr fun w hw ↦ hw.1.2 (hk hw.2)
  rw [ae_iff]
  exact measure_mono_null hcov (measure_union_null hU₀_null (measure_iUnion_null hP_null))

/-- **Empty-sector rectifiability** (restricted-measure form): if $F \subseteq \mathbb{C}$ is purely
$1$-unrectifiable, $\theta \in \mathbb{R}$, and $0 < s \le 1$, then for
$(\mathcal{H}^1|_F)$-almost every $z$, $\mathcal{H}^1(F \cap C^+(\theta, s, R, z)) > 0$ for every
$R > 0$. -/
theorem ae_restrict_hausdorffMeasure_one_inter_planarUpperSector_pos {F : Set ℂ}
    (hF : PurelyUnrectifiable 1 F) (θ : ℝ) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∀ᵐ z ∂(μH[1] : Measure ℂ).restrict F,
      ∀ R > 0, 0 < μH[1] (F ∩ planarUpperSector θ s R z) := (ae_restrict_iff
    (measurableSet_forall_hausdorffMeasure_inter_planarUpperSector_pos F θ s)).mpr
    (ae_hausdorffMeasure_one_inter_planarUpperSector_pos hF θ hs0 hs1)

end EmptySectorRectifiability

section UniqueFiberAndStripDensity

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

private lemma ae_exists_nat_volume_inter_closedBall_ge {S : Set ℝ} (hS : MeasurableSet S)
    (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∀ᵐ x ∂volume, x ∈ S →
      ∃ k : ℕ, ∀ r : ℝ, 0 < r → r ≤ ((k : ℝ) + 1)⁻¹ →
        ENNReal.ofReal (c * (2 * r)) ≤ volume (S ∩ closedBall x r) := by
  have hlt1 : ENNReal.ofReal c < 1 :=
    ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hc1
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hS]
    with x hx hxS
  rw [indicator_of_mem hxS, Pi.one_apply] at hx
  obtain ⟨δ, hδ, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hx (Ioi_mem_nhds hlt1))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  rw [one_div] at hk
  refine ⟨k, fun r hr0 hr_le ↦ ?_⟩
  have hdiv : ENNReal.ofReal c ≤ volume (S ∩ closedBall x r) / volume (closedBall x r) :=
    (hIoo ⟨hr0, hr_le.trans_lt hk⟩).le
  have hne0 : volume (closedBall x r) ≠ 0 := by
    rw [Real.volume_closedBall]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hnetop : volume (closedBall x r) ≠ ⊤ := by
    rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top
  calc ENNReal.ofReal (c * (2 * r))
    _ = ENNReal.ofReal c * volume (closedBall x r) := by
        rw [Real.volume_closedBall, ENNReal.ofReal_mul hc0]
    _ ≤ (volume (S ∩ closedBall x r) / volume (closedBall x r)) * volume (closedBall x r) :=
        by gcongr
    _ = volume (S ∩ closedBall x r) := ENNReal.div_mul_cancel hne0 hnetop

private def uniqueFiberSet (K₀ : Set ℂ) (θ : ℝ) : Set ℝ :=
  {t : ℝ | ∃! z : ℂ, z ∈ K₀ ∧ lineProjCoord θ z = t}

private def uniqueFiberLocus (K₀ : Set ℂ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.2 ∈ uniqueFiberSet K₀ p.1}

private lemma ae_finite_inter_preimage_lineProjCoord {E : Set ℂ}
    (hfin : μH[1] E < ⊤) (θ : ℝ) :
    ∀ᵐ t ∂volume, (E ∩ lineProjCoord θ ⁻¹' {t}).Finite := by
  have hlip : LipschitzOnWith 1 (lineProjCoord θ) E :=
    (lipschitzWith_lineProjCoord θ).lipschitzOnWith
  have hfin' : μH[(Module.finrank ℝ ℝ : ℝ) + (0 : ℝ)] E ≠ ⊤ := by
    simpa only [Module.finrank_self, Nat.cast_one, add_zero, Ne] using hfin.ne
  filter_upwards [hlip.ae_hausdorffMeasure_inter_preimage_lt_top volume hfin'] with t ht
  rw [TauCeti.hausdorffMeasure_zero_eq_count] at ht
  exact (E ∩ lineProjCoord θ ⁻¹' {t}).finite_or_infinite.resolve_right fun hinf ↦
    ht.ne (Measure.count_apply_infinite hinf)

private lemma mem_iUnion_uniqueFiberSet_of_finite {K : Set ℂ} {d : ℕ → ℂ}
    (hd : DenseRange d) {θ t : ℝ} (ht_mem : t ∈ lineProjCoord θ '' K)
    (ht_fin : (K ∩ lineProjCoord θ ⁻¹' {t}).Finite) :
    ∃ p : ℕ × ℕ,
      t ∈ uniqueFiberSet (K ∩ closedBall (d p.1) (((p.2 : ℝ) + 1)⁻¹)) θ := by
  obtain ⟨z₀, hz₀K, hz₀t⟩ := ht_mem
  have hF'_closed : IsClosed ((K ∩ lineProjCoord θ ⁻¹' {t}) \ {z₀}) :=
    (ht_fin.subset sdiff_subset).isClosed
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hF'_closed.isOpen_compl z₀ fun h ↦ h.2 rfl
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hδ); rw [one_div] at hm
  obtain ⟨n, hn⟩ := Metric.mem_closure_range_iff.mp (hd z₀) _
    (by positivity : 0 < ((m : ℝ) + 1)⁻¹)
  refine ⟨(n, m), z₀, ⟨⟨hz₀K, mem_closedBall.mpr hn.le⟩, hz₀t⟩,
    fun z ⟨⟨hzK, hzb⟩, hzt⟩ ↦ ?_⟩
  by_contra hne
  have htri := dist_triangle z (d n) z₀; rw [dist_comm (d n) z₀] at htri
  exact hball (mem_ball.mpr (by linarith [mem_closedBall.mp hzb])) ⟨⟨hzK, hzt⟩, hne⟩

private lemma measurableSet_uniqueFiberLocus_of_isCompact {K₀ : Set ℂ}
    (hK₀ : IsCompact K₀) :
    MeasurableSet (uniqueFiberLocus K₀) := by
  have : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK₀
  let B : ℕ → Set (ℝ × ℝ) := fun k ↦
    {p : ℝ × ℝ | ∃ z₁ ∈ K₀, ∃ z₂ ∈ K₀, lineProjCoord p.1 z₁ = p.2 ∧
      lineProjCoord p.1 z₂ = p.2 ∧ ((k : ℝ) + 1)⁻¹ ≤ dist z₁ z₂}
  have hB_closed (k : ℕ) : IsClosed (B k) := by
    let Ck : Set ((ℝ × ℝ) × (K₀ × K₀)) :=
      {q | lineProjCoord q.1.1 q.2.1.1 = q.1.2 ∧ lineProjCoord q.1.1 q.2.2.1 = q.1.2 ∧
        ((k : ℝ) + 1)⁻¹ ≤ dist q.2.1.1 q.2.2.1}
    have hCk_closed : IsClosed Ck :=
      (isClosed_eq (f := fun q : (ℝ × ℝ) × (K₀ × K₀) ↦ lineProjCoord q.1.1 q.2.1.1)
        (g := fun q ↦ q.1.2) (by fun_prop) (by fun_prop)).inter
      ((isClosed_eq (f := fun q : (ℝ × ℝ) × (K₀ × K₀) ↦ lineProjCoord q.1.1 q.2.2.1)
        (g := fun q ↦ q.1.2) (by fun_prop) (by fun_prop)).inter
        (isClosed_le (f := fun _ : (ℝ × ℝ) × (K₀ × K₀) ↦ ((k : ℝ) + 1)⁻¹)
          (g := fun q : (ℝ × ℝ) × (K₀ × K₀) ↦ dist q.2.1.1 q.2.2.1)
          continuous_const (by fun_prop)))
    rw [show B k = Prod.fst '' Ck by
      ext ⟨θ, t⟩
      simp only [B, Ck, mem_ofPred_eq, mem_image, Prod.exists, Subtype.exists]
      exact ⟨fun ⟨z₁, hz₁, z₂, hz₂, h1, h2, hd⟩ ↦
          ⟨θ, t, z₁, hz₁, z₂, hz₂, ⟨h1, h2, hd⟩, rfl⟩,
        fun ⟨_, _, z₁, hz₁, z₂, hz₂, ⟨h1, h2, hd⟩, hp⟩ ↦ by
          cases hp; exact ⟨z₁, hz₁, z₂, hz₂, h1, h2, hd⟩⟩]
    exact isClosedMap_fst_of_compactSpace Ck hCk_closed
  rw [show uniqueFiberLocus K₀ =
      {p : ℝ × ℝ | p.2 ∈ lineProjCoord p.1 '' K₀} \ ⋃ k : ℕ, B k by
    ext ⟨θ, t⟩
    refine ⟨fun ⟨z₀, ⟨hz₀, hzt₀⟩, huniq⟩ ↦
        ⟨⟨z₀, hz₀, hzt₀⟩, fun hmem ↦ ?_⟩,
      fun ⟨⟨z₀, hz₀, hzt₀⟩, hno⟩ ↦
        ⟨z₀, ⟨hz₀, hzt₀⟩, fun z ⟨hz, hzt⟩ ↦ ?_⟩⟩
    · rcases mem_iUnion.mp hmem with ⟨k, z₁, hz₁, z₂, hz₂, h1, h2, hd⟩
      rw [huniq z₁ ⟨hz₁, h1⟩, huniq z₂ ⟨hz₂, h2⟩, dist_self] at hd
      exact not_lt_of_ge hd (by positivity)
    · by_contra hne
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (dist_pos.mpr hne); rw [one_div] at hk
      exact hno (mem_iUnion.mpr ⟨k, z, hz, z₀, hz₀, hzt, hzt₀, hk.le⟩)]
  exact (isClosed_mem_image_lineProjCoord_prod hK₀).measurableSet.diff
    (MeasurableSet.iUnion fun k ↦ (hB_closed k).measurableSet)

private def badStripSet (K₀ : Set ℂ) (M N : ℕ) : Set (ℝ × ℝ) :=
  ⋃ q : {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < ((N : ℝ) + 1)⁻¹},
    {p : ℝ × ℝ | ENNReal.ofReal (((M : ℝ) + 1) * (2 * (q.1 : ℝ))) <
      ((μH[1] : Measure ℂ).restrict K₀)
        {w : ℂ | |lineProjCoord p.1 w - p.2| ≤ (q.1 : ℝ)}}

private def goodFiberLocus (K₀ : Set ℂ) (M N_δ : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ |
    p.1 ∈ Icc 0 Real.pi ∧ p ∈ uniqueFiberLocus K₀ ∧ p ∉ badStripSet K₀ M N_δ}

private lemma measurableSet_badStripSet {K₀ : Set ℂ} (hfin₀ : μH[1] K₀ < ⊤) (M N : ℕ) :
    MeasurableSet (badStripSet K₀ M N) := by
  let μ : Measure ℂ := (μH[1] : Measure ℂ).restrict K₀
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hfin₀⟩
  refine MeasurableSet.iUnion fun q ↦ ?_
  have hSq :
      IsClosed {x : (ℝ × ℝ) × ℂ | |lineProjCoord x.1.1 x.2 - x.1.2| ≤ (q.1 : ℝ)} :=
    isClosed_le (by fun_prop) continuous_const
  exact measurableSet_lt measurable_const (measurable_measure_prodMk_left hSq.measurableSet)

private lemma volume_iInter_badStripSet_eq_zero {K₀ : Set ℂ}
    (hfin₀ : μH[1] K₀ < ⊤) (θ : ℝ) :
    volume {t : ℝ | ∀ M N : ℕ, (θ, t) ∈ badStripSet K₀ M N} = 0 := by
  let μ : Measure ℂ := (μH[1] : Measure ℂ).restrict K₀
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hfin₀⟩
  let ν : Measure ℝ := μ.map (lineProjCoord θ)
  set B : Set ℝ := {t : ℝ | ∀ M N : ℕ, (θ, t) ∈ badStripSet K₀ M N}
  have hle_M (M : ℕ) : ENNReal.ofReal ((M : ℝ) + 1) * volume B ≤ μH[1] K₀ := by
    have hfreq : ∀ t ∈ B, ∃ᶠ r in 𝓝[>] (0 : ℝ),
        ENNReal.ofReal ((M : ℝ) + 1) * ENNReal.ofReal (2 * r) ^ (1 : ℝ) ≤
          ν (closedBall t r) := fun t ht ↦ by
      rw [Filter.frequently_iff]; intro V hV
      obtain ⟨δ, hδ, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hV
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ; rw [one_div] at hN
      obtain ⟨⟨q, hq0, hqN⟩, hq_meas⟩ := mem_iUnion.mp (ht M N)
      refine ⟨(q : ℝ), hIoo ⟨hq0, hqN.trans hN⟩, ?_⟩
      have hpre : lineProjCoord θ ⁻¹' closedBall t (q : ℝ) =
          {w : ℂ | |lineProjCoord θ w - t| ≤ (q : ℝ)} := by
        ext w; simp only [mem_preimage, mem_closedBall, Real.dist_eq, mem_ofPred_eq]
      rw [ENNReal.rpow_one, ← ENNReal.ofReal_mul (by positivity),
        Measure.map_apply (measurable_lineProjCoord θ) measurableSet_closedBall, hpre]
      exact hq_meas.le
    calc ENNReal.ofReal ((M : ℝ) + 1) * volume B
      _ = ENNReal.ofReal ((M : ℝ) + 1) * μH[(1 : ℝ)] B := by rw [hausdorffMeasure_real]
      _ ≤ ν univ := (ν.mul_hausdorffMeasure_le_measure zero_le_one hfreq).trans
          (measure_mono (subset_univ B))
      _ = μH[1] K₀ := by
          rw [Measure.map_apply (measurable_lineProjCoord θ) MeasurableSet.univ,
            preimage_univ, Measure.restrict_apply_univ]
  by_contra hne
  have hB_fin : volume B ≠ ⊤ := by
    have h1 := hle_M 0; rw [Nat.cast_zero, zero_add, ENNReal.ofReal_one, one_mul] at h1
    exact (h1.trans_lt hfin₀).ne
  have hB_pos : 0 < (volume B).toReal := ENNReal.toReal_pos hne hB_fin
  obtain ⟨M, hM⟩ := exists_nat_gt ((μH[1] K₀).toReal / (volume B).toReal)
  have hle_real : ((M : ℝ) + 1) * (volume B).toReal ≤ (μH[1] K₀).toReal := by
    have h2 := ENNReal.toReal_mono hfin₀.ne (hle_M M)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
  linarith [(div_lt_iff₀ hB_pos).mp hM]

private lemma hausdorffMeasure_strip_le_of_notMem_badStripSet {K₀ : Set ℂ} {M N_δ : ℕ}
    {θ t : ℝ} (hnot : (θ, t) ∉ badStripSet K₀ M N_δ) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ_lt : ρ < ((N_δ : ℝ) + 1)⁻¹ / 2) :
    μH[1] ({w : ℂ | |lineProjCoord θ w - t| ≤ ρ} ∩ K₀) ≤
      ENNReal.ofReal (4 * ((M : ℝ) + 1) * ρ) := by
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show ρ < 2 * ρ by linarith)
  have hle_q :
      ((μH[1] : Measure ℂ).restrict K₀) {w : ℂ | |lineProjCoord θ w - t| ≤ (q : ℝ)} ≤
        ENNReal.ofReal (((M : ℝ) + 1) * (2 * (q : ℝ))) := by
    by_contra! hgt; exact hnot (mem_iUnion.mpr ⟨⟨q, hρ0.trans hq_gt, by linarith⟩, hgt⟩)
  have hclosed : IsClosed {w : ℂ | |lineProjCoord θ w - t| ≤ (q : ℝ)} :=
    isClosed_le (by fun_prop) continuous_const
  rw [Measure.restrict_apply hclosed.measurableSet] at hle_q
  exact (measure_mono (inter_subset_inter_left K₀ fun _ hw ↦ le_trans hw hq_gt.le)).trans
    (hle_q.trans (ENNReal.ofReal_le_ofReal (by nlinarith)))

end UniqueFiberAndStripDensity

section CompactAngularDensitySlice

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

private def angularDensityLevel (E_C : Set (ℝ × ℂ)) (ε₀ : ℝ) (k₀ : ℕ) :
    Set (ℝ × ℂ) :=
  {p : ℝ × ℂ | p ∈ E_C ∧ ∀ h : ℝ, 0 < h → h ≤ ((k₀ : ℝ) + 1)⁻¹ →
    ENNReal.ofReal ((1 - ε₀) * (2 * h)) ≤
      volume ({θ : ℝ | (θ, p.2) ∈ E_C} ∩ closedBall p.1 h)}

private lemma upperSemicontinuous_volume_angularSlice_inter_closedBall {E_C : Set (ℝ × ℂ)}
    (hEC : IsCompact E_C) (hEC_sub : ∀ p ∈ E_C, p.1 ∈ Icc 0 Real.pi) (h : ℝ) :
    UpperSemicontinuous
      (fun p : ℝ × ℂ ↦ volume ({θ : ℝ | (θ, p.2) ∈ E_C} ∩ closedBall p.1 h)) := by
  have : CompactSpace (Icc (0 : ℝ) Real.pi) := isCompact_iff_compactSpace.mp isCompact_Icc
  intro p₀ a ha; obtain ⟨U, hsubU, hU_open, hU_lt⟩ :=
    ({θ : ℝ | (θ, p₀.2) ∈ E_C} ∩ closedBall p₀.1 h).exists_isOpen_lt_of_lt a ha
  let B : Set ((ℝ × ℂ) × Icc (0 : ℝ) Real.pi) :=
    {x | ((x.2 : ℝ), x.1.2) ∈ E_C ∧ dist (x.2 : ℝ) x.1.1 ≤ h ∧ (x.2 : ℝ) ∈ Uᶜ}
  have hB_closed : IsClosed B :=
    (hEC.isClosed.preimage
        (f := fun x : (ℝ × ℂ) × Icc (0 : ℝ) Real.pi ↦ ((x.2 : ℝ), x.1.2))
        (by fun_prop)).inter
      ((isClosed_le (f := fun x : (ℝ × ℂ) × Icc (0 : ℝ) Real.pi ↦ dist (x.2 : ℝ) x.1.1)
        (g := fun _ ↦ h) (by fun_prop) continuous_const).inter
        (hU_open.isClosed_compl.preimage
          (f := fun x : (ℝ × ℂ) × Icc (0 : ℝ) Real.pi ↦ (x.2 : ℝ)) (by fun_prop)))
  have hgood_open :
      IsOpen {p : ℝ × ℂ | {θ : ℝ | (θ, p.2) ∈ E_C} ∩ closedBall p.1 h ⊆ U} := by
    rw [show {p : ℝ × ℂ | {θ : ℝ | (θ, p.2) ∈ E_C} ∩ closedBall p.1 h ⊆ U} =
        (Prod.fst '' B)ᶜ by
      ext ⟨θ, q⟩
      simp only [B, mem_ofPred_eq, subset_def, mem_inter_iff, mem_closedBall, mem_compl_iff,
        mem_image, Prod.exists, Subtype.exists, not_exists, not_and]
      refine ⟨fun hsub _ _ ψ _ ⟨hψEC, hd, hnotU⟩ hp ↦ ?_,
        fun hall ψ ⟨hψEC, hd⟩ ↦ Classical.byContradiction fun hnotU ↦
          hall θ q ψ (hEC_sub (ψ, q) hψEC) ⟨hψEC, hd, hnotU⟩ rfl⟩
      cases hp; exact hnotU (hsub ψ ⟨hψEC, hd⟩)]
    exact (isClosedMap_fst_of_compactSpace B hB_closed).isOpen_compl
  exact Filter.mem_of_superset (hgood_open.mem_nhds hsubU) fun p hp ↦
    (measure_mono hp).trans_lt hU_lt

private lemma isClosed_angularDensityLevel {E_C : Set (ℝ × ℂ)} (hEC : IsCompact E_C)
    (hEC_sub : ∀ p ∈ E_C, p.1 ∈ Icc 0 Real.pi) (ε₀ : ℝ) (k₀ : ℕ) :
    IsClosed (angularDensityLevel E_C ε₀ k₀) := by
  have hclosed_h (h : ℝ) : IsClosed {p : ℝ × ℂ | ENNReal.ofReal ((1 - ε₀) * (2 * h)) ≤
      volume ({θ : ℝ | (θ, p.2) ∈ E_C} ∩ closedBall p.1 h)} := by
    have husc := upperSemicontinuous_volume_angularSlice_inter_closedBall hEC hEC_sub h
    have hopen :
        IsOpen {p : ℝ × ℂ | volume ({θ : ℝ | (θ, p.2) ∈ E_C} ∩ closedBall p.1 h) <
          ENNReal.ofReal ((1 - ε₀) * (2 * h))} :=
      isOpen_iff_mem_nhds.mpr fun p hp ↦ husc p _ hp
    convert hopen.isClosed_compl using 1; ext p; simp only [mem_ofPred_eq, mem_compl_iff, not_lt]
  rw [show angularDensityLevel E_C ε₀ k₀ =
      E_C ∩ ⋂ (h : ℝ) (_ : 0 < h) (_ : h ≤ ((k₀ : ℝ) + 1)⁻¹),
        {p : ℝ × ℂ | ENNReal.ofReal ((1 - ε₀) * (2 * h)) ≤
          volume ({θ : ℝ | (θ, p.2) ∈ E_C} ∩ closedBall p.1 h)} by
    ext p; simp only [angularDensityLevel, mem_ofPred_eq, mem_inter_iff, mem_iInter]]
  exact hEC.isClosed.inter
    (isClosed_iInter fun h ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ hclosed_h h)

private lemma ae_section_sdiff_angularDensity_null {K₀ : Set ℂ} (hfin₀ : μH[1] K₀ < ⊤)
    {E_C : Set (ℝ × ℂ)} (hEC : IsCompact E_C) (hEC_sub : ∀ p ∈ E_C, p.1 ∈ Icc 0 Real.pi)
    {ε₀ : ℝ} (hε₀_pos : 0 < ε₀) (hε₀_lt : ε₀ < 1) :
    ∀ᵐ θ ∂volume, ((μH[1] : Measure ℂ).restrict K₀)
      {q : ℂ | (θ, q) ∈ E_C \ ⋃ k₀ : ℕ, angularDensityLevel E_C ε₀ k₀} = 0 := by
  let μ : Measure ℂ := (μH[1] : Measure ℂ).restrict K₀
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hfin₀⟩
  set W : Set (ℝ × ℂ) := E_C \ ⋃ k₀ : ℕ, angularDensityLevel E_C ε₀ k₀
  have hW_meas : MeasurableSet W := hEC.isClosed.measurableSet.diff
    (MeasurableSet.iUnion fun k₀ ↦
      (isClosed_angularDensityLevel hEC hEC_sub ε₀ k₀).measurableSet)
  have hslice_null (q : ℂ) : volume {θ : ℝ | (θ, q) ∈ W} = 0 := by
    have hSq_closed : IsClosed {θ : ℝ | (θ, q) ∈ E_C} := hEC.isClosed.preimage (by fun_prop)
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_exists_nat_volume_inter_closedBall_ge hSq_closed.measurableSet
      (1 - ε₀) (by linarith) (by linarith)] with θ hθ ⟨hθEC, hnotD⟩
    obtain ⟨k₀, hk₀⟩ := hθ hθEC; exact hnotD (mem_iUnion.mpr ⟨k₀, hθEC, hk₀⟩)
  have hprod_null : ((volume : Measure ℝ).prod μ) W = 0 := by
    rw [← Measure.prod_swap (μ := μ) (ν := volume), Measure.map_apply measurable_swap hW_meas]
    exact Measure.measure_prod_null_of_ae_null (measurable_swap hW_meas)
      (Eventually.of_forall hslice_null)
  exact (Measure.measure_prod_null hW_meas).mp hprod_null

private lemma exists_compact_goodSlice_of_pos_prod_volume {K₀ : Set ℂ} (hK₀ : IsCompact K₀)
    (hfin₀ : μH[1] K₀ < ⊤) {G : Set (ℝ × ℝ)} (hG_meas : MeasurableSet G)
    (hG_sub : ∀ p ∈ G, p.1 ∈ Icc 0 Real.pi ∧ p.2 ∈ uniqueFiberSet K₀ p.1)
    (hG_pos : 0 < ((volume : Measure ℝ).prod volume) G) {ε₀ : ℝ} (hε₀_pos : 0 < ε₀)
    (hε₀_lt : ε₀ < 1) : ∃ (θ₀ : ℝ) (k₀ : ℕ) (S : ℂ → Set ℝ) (F₀ : Set ℂ),
      IsCompact F₀ ∧ F₀ ⊆ K₀ ∧ 0 < volume (lineProjCoord θ₀ '' F₀) ∧
      (∀ q ∈ F₀, IsCompact (S q) ∧ θ₀ ∈ S q ∧
        (∀ θ ∈ S q, (θ, lineProjCoord θ q) ∈ G) ∧
        ∀ h : ℝ, 0 < h → h ≤ ((k₀ : ℝ) + 1)⁻¹ →
          volume (closedBall θ₀ h \ S q) ≤ ENNReal.ofReal (2 * ε₀ * h)) := by
  obtain ⟨R_K, hR_K⟩ := hK₀.isBounded.subset_closedBall (0 : ℂ)
  have hG_box : G ⊆ Icc 0 Real.pi ×ˢ Icc (-R_K) R_K := fun ⟨θ, t⟩ hp ↦ by
    obtain ⟨hθ, z, ⟨hzK, hzt⟩, -⟩ := hG_sub (θ, t) hp; dsimp at hθ hzt; subst hzt
    have hnorm : ‖z‖ ≤ R_K := by simpa only [mem_closedBall, dist_zero_right] using hR_K hzK
    exact ⟨hθ, abs_le.mp ((abs_lineProjCoord_le_norm θ z).trans hnorm)⟩
  have hG_fin : ((volume : Measure ℝ).prod volume) G ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne (measure_mono hG_box)
  obtain ⟨C, hCG, hC_compact, hC_pos⟩ := hG_meas.exists_lt_isCompact_of_ne_top hG_fin hG_pos
  let E_C : Set (ℝ × ℂ) :=
    {p : ℝ × ℂ | p.1 ∈ Icc 0 Real.pi ∧ p.2 ∈ K₀ ∧ (p.1, lineProjCoord p.1 p.2) ∈ C}
  have hEC_compact : IsCompact E_C := by
    rw [show E_C = (Icc 0 Real.pi ×ˢ K₀) ∩
        (fun p : ℝ × ℂ ↦ (p.1, lineProjCoord p.1 p.2)) ⁻¹' C by
      ext ⟨θ, q⟩
      simp only [E_C, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_preimage, and_assoc]]
    exact (isCompact_Icc.prod hK₀).inter_right (hC_compact.isClosed.preimage (by fun_prop))
  have hae_null := ae_section_sdiff_angularDensity_null hfin₀ hEC_compact
    (fun _ hp ↦ hp.1) hε₀_pos hε₀_lt
  have hex_θ₀ : ∃ θ₀ : ℝ, 0 < volume (lineProjCoord θ₀ ''
      {q : ℂ | (θ₀, q) ∈ ⋃ k₀ : ℕ, angularDensityLevel E_C ε₀ k₀}) := by
    by_contra! hall
    have hae_C : ∀ᵐ θ ∂volume, volume (Prod.mk θ ⁻¹' C) = 0 := by
      filter_upwards [hae_null] with θ hθ_null
      have hproj_EC : Prod.mk θ ⁻¹' C = lineProjCoord θ '' {q : ℂ | (θ, q) ∈ E_C} := by
        ext t; simp only [mem_preimage, mem_image, mem_ofPred_eq, E_C]
        refine ⟨fun htC ↦ ?_, fun ⟨q, hq, hqt⟩ ↦ hqt ▸ hq.2.2⟩
        obtain ⟨hθI, z, ⟨hzK, hzt⟩, -⟩ := hG_sub (θ, t) (hCG htC)
        dsimp at hθI hzt; subst hzt
        exact ⟨z, ⟨hθI, hzK, htC⟩, rfl⟩
      have hcov_EC : {q : ℂ | (θ, q) ∈ E_C} ⊆
          {q : ℂ | (θ, q) ∈ ⋃ k₀ : ℕ, angularDensityLevel E_C ε₀ k₀} ∪
            {q : ℂ | (θ, q) ∈ E_C \ ⋃ k₀ : ℕ, angularDensityLevel E_C ε₀ k₀} :=
        fun q hq ↦ (em ((θ, q) ∈ ⋃ k₀ : ℕ, angularDensityLevel E_C ε₀ k₀)).elim
          Or.inl fun hn ↦ Or.inr ⟨hq, hn⟩
      have hsub_K₀ :
          {q : ℂ | (θ, q) ∈ E_C \
            ⋃ k₀ : ℕ, angularDensityLevel E_C ε₀ k₀} ⊆ K₀ :=
        fun _ hq ↦ hq.1.2.1
      have hH_rem := (Measure.restrict_eq_self (μH[1] : Measure ℂ) hsub_K₀).symm.trans hθ_null
      have hrem_vol := nonpos_iff_eq_zero.mp
        ((volume_image_lineProjCoord_le_hausdorffMeasure_one θ _).trans_eq hH_rem)
      rw [hproj_EC]; exact measure_mono_null (image_mono hcov_EC)
        (by rw [image_union]; exact measure_union_null (nonpos_iff_eq_zero.mp (hall θ)) hrem_vol)
    exact hC_pos.ne' (Measure.measure_prod_null_of_ae_null hC_compact.isClosed.measurableSet hae_C)
  obtain ⟨θ₀, hθ₀_pos⟩ := hex_θ₀
  have hex_k₀ : ∃ k₀ : ℕ, 0 < volume (lineProjCoord θ₀ ''
      {q : ℂ | (θ₀, q) ∈ angularDensityLevel E_C ε₀ k₀}) := by
    by_contra! hall
    rw [show lineProjCoord θ₀ ''
          {q : ℂ | (θ₀, q) ∈ ⋃ k₀ : ℕ, angularDensityLevel E_C ε₀ k₀} =
        ⋃ k₀ : ℕ,
          lineProjCoord θ₀ '' {q : ℂ | (θ₀, q) ∈ angularDensityLevel E_C ε₀ k₀} by
      ext t; simp only [mem_image, mem_ofPred_eq, mem_iUnion]
      exact ⟨fun ⟨q, ⟨k₀, hq⟩, hqt⟩ ↦ ⟨k₀, q, hq, hqt⟩,
        fun ⟨k₀, q, hq, hqt⟩ ↦ ⟨q, ⟨k₀, hq⟩, hqt⟩⟩] at hθ₀_pos
    exact hθ₀_pos.ne' (measure_iUnion_null fun k₀ ↦ nonpos_iff_eq_zero.mp (hall k₀))
  obtain ⟨k₀, hk₀_pos⟩ := hex_k₀
  let S : ℂ → Set ℝ := fun q ↦ {θ : ℝ | (θ, q) ∈ E_C}
  let F₀ : Set ℂ := {q : ℂ | (θ₀, q) ∈ angularDensityLevel E_C ε₀ k₀}
  have hF₀_sub : F₀ ⊆ K₀ := fun _ hq ↦ hq.1.2.1
  have hF₀_closed : IsClosed F₀ :=
    (isClosed_angularDensityLevel hEC_compact (fun _ hp ↦ hp.1) ε₀ k₀).preimage (by fun_prop)
  refine ⟨θ₀, k₀, S, F₀, hK₀.of_isClosed_subset hF₀_closed hF₀_sub,
    hF₀_sub, hk₀_pos, fun q hq ↦ ?_⟩
  have hSq_closed : IsClosed (S q) := hEC_compact.isClosed.preimage (by fun_prop)
  refine ⟨isCompact_Icc.of_isClosed_subset hSq_closed fun _ hθ ↦ hθ.1, hq.1,
    fun θ hθ ↦ hCG hθ.2.2, fun h hh0 hh_le ↦ ?_⟩
  have hsplit : volume (S q ∩ closedBall θ₀ h) + volume (closedBall θ₀ h \ S q) =
      ENNReal.ofReal ((1 - ε₀) * (2 * h)) + ENNReal.ofReal (2 * ε₀ * h) := by
    rw [inter_comm, measure_inter_add_sdiff _ hSq_closed.measurableSet, Real.volume_closedBall,
      ← ENNReal.ofReal_add (by nlinarith) (by positivity),
      show (1 - ε₀) * (2 * h) + 2 * ε₀ * h = 2 * h by ring]
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
    ((add_le_add_left (hq.2 h hh0 hh_le) _).trans_eq hsplit)

end CompactAngularDensitySlice

section RadialStripAndSectorCollision

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

private lemma abs_lineProjCoord_sub_angle_le (θ₁ θ₂ : ℝ) (u : ℂ) :
    |lineProjCoord θ₁ u - lineProjCoord θ₂ u| ≤ ‖u‖ * |θ₁ - θ₂| := by
  have hrot : lineProjCoord θ₁ u =
      lineProjCoord θ₂ (Complex.exp (Complex.I * ((θ₂ - θ₁ : ℝ) : ℂ)) * u) := by
    rw [mul_comm Complex.I, lineProjCoord_exp_mul]; congr 1; ring
  rw [hrot, ← lineProjCoord_sub]; refine (abs_lineProjCoord_le_norm θ₂ _).trans ?_
  rw [← sub_one_mul, norm_mul, mul_comm ‖u‖]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg u)
  simpa only [Real.norm_eq_abs, abs_sub_comm] using
    Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ₂ - θ₁)

private lemma lineProjCoord_sub_arctan_div_orth_eq_zero (θ₀ : ℝ) {u : ℂ}
    (hu : lineProjCoord (θ₀ + Real.pi / 2) u ≠ 0) :
    lineProjCoord (θ₀ - Real.arctan
      (lineProjCoord θ₀ u / lineProjCoord (θ₀ + Real.pi / 2) u)) u = 0 := by
  set α := Real.arctan (lineProjCoord θ₀ u / lineProjCoord (θ₀ + Real.pi / 2) u)
  have hlin : lineProjCoord (θ₀ - α) u =
      lineProjCoord θ₀ u * Real.cos α -
        lineProjCoord (θ₀ + Real.pi / 2) u * Real.sin α := by
    simp only [lineProjCoord_eq_inner_polarUnitVec, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_two, Fin.isValue, polarUnitVec_apply_zero,
      polarUnitVec_apply_one, Real.cos_sub, Real.sin_sub, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two]; ring
  have hsin : Real.sin α =
      (lineProjCoord θ₀ u / lineProjCoord (θ₀ + Real.pi / 2) u) * Real.cos α := by
    rw [← Real.tan_arctan (lineProjCoord θ₀ u / lineProjCoord (θ₀ + Real.pi / 2) u),
      Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ (Real.cos_arctan_pos _).ne']
  rw [hlin, hsin, ← mul_assoc, mul_div_cancel₀ _ hu, sub_self]

private def radialStrip (F₀ : Set ℂ) (θ₀ : ℝ) (p : ℂ) (r H : ℝ) : Set ℂ :=
  {z ∈ F₀ | |lineProjCoord θ₀ (z - p)| ≤ 2 * r ∧
    H / 2 ≤ |lineProjCoord (θ₀ + Real.pi / 2) (z - p)| ∧
    |lineProjCoord (θ₀ + Real.pi / 2) (z - p)| ≤ 2 * H}

private noncomputable def zeroProjAngle (θ₀ : ℝ) (p z : ℂ) : ℝ :=
  θ₀ - Real.arctan (lineProjCoord θ₀ (z - p) / lineProjCoord (θ₀ + Real.pi / 2) (z - p))

private lemma radialStrip_norm_and_zeroProj {F₀ : Set ℂ} {θ₀ : ℝ} {p z : ℂ} {r H : ℝ}
    (hr : 0 < r) (hH : 0 < H) (hrH : 8 * r ≤ H) (hz : z ∈ radialStrip F₀ θ₀ p r H) :
    ‖z - p‖ ≤ 3 * H ∧ z ≠ p ∧ lineProjCoord (zeroProjAngle θ₀ p z) (z - p) = 0 ∧
      |zeroProjAngle θ₀ p z - θ₀| ≤ (8 * r / H) / 2 := by
  obtain ⟨-, hproj_le, horth_ge, horth_le⟩ := hz
  have horth_pos : 0 < |lineProjCoord (θ₀ + Real.pi / 2) (z - p)| := by linarith
  have horth_ne : lineProjCoord (θ₀ + Real.pi / 2) (z - p) ≠ 0 := abs_pos.mp horth_pos
  have hnorm_sq : ‖z - p‖ ^ 2 ≤ (3 * H) ^ 2 := by
    have hparseval := lineProjCoord_sq_add_orth_sq θ₀ (z - p)
    have h1 := sq_le_sq.mpr
      (show |lineProjCoord θ₀ (z - p)| ≤ |H| by rw [abs_of_pos hH]; linarith)
    have h2 := sq_le_sq.mpr (by rwa [abs_of_pos (mul_pos zero_lt_two hH)] :
      |lineProjCoord (θ₀ + Real.pi / 2) (z - p)| ≤ |2 * H|)
    nlinarith
  have hang_le : |zeroProjAngle θ₀ p z - θ₀| ≤ (8 * r / H) / 2 := by
    rw [show zeroProjAngle θ₀ p z - θ₀ =
        -Real.arctan (lineProjCoord θ₀ (z - p) / lineProjCoord (θ₀ + Real.pi / 2) (z - p)) by
      dsimp only [zeroProjAngle]; ring, abs_neg]
    refine Real.abs_arctan_le_abs.trans ?_
    rw [abs_div, div_le_iff₀ horth_pos]
    have hfrac : (8 * r / H) / 2 * (H / 2) = 2 * r := by field_simp [hH.ne']; ring
    exact hproj_le.trans (hfrac.symm.le.trans (mul_le_mul_of_nonneg_left horth_ge (by positivity)))
  refine ⟨by nlinarith [norm_nonneg (z - p)], fun heq ↦ horth_ne ?_,
    lineProjCoord_sub_arctan_div_orth_eq_zero θ₀ horth_ne, hang_le⟩
  rw [heq, sub_self, lineProjCoord_zero_right]

private lemma exists_zeroAngle_ball_radialStrip {K₀ F₀ : Set ℂ} (hF₀_sub : F₀ ⊆ K₀)
    {θ₀ : ℝ} {Sp : Set ℝ} (hSp_compact : IsCompact Sp) (hθ₀_Sp : θ₀ ∈ Sp)
    {p : ℂ} (hp : p ∈ F₀)
    (huniq_Sp : ∀ θ ∈ Sp, lineProjCoord θ p ∈ uniqueFiberSet K₀ θ)
    {r H : ℝ} (hr : 0 < r) (hH : 0 < H) (hrH : 8 * r ≤ H)
    {z : ℂ} (hz : z ∈ radialStrip F₀ θ₀ p r H) :
    0 < infDist (zeroProjAngle θ₀ p z) Sp / 2 ∧
      infDist (zeroProjAngle θ₀ p z) Sp / 2 ≤ (8 * r / H) / 4 ∧
      closedBall (zeroProjAngle θ₀ p z) (infDist (zeroProjAngle θ₀ p z) Sp / 2) ⊆
        closedBall θ₀ (8 * r / H) \ Sp ∧
      ∃ θ_z ∈ Sp, ∀ w ∈ radialStrip F₀ θ₀ p r H,
        zeroProjAngle θ₀ p w ∈
          ball (zeroProjAngle θ₀ p z) (infDist (zeroProjAngle θ₀ p z) Sp / 2) →
          |lineProjCoord θ_z (w - p)| ≤ 9 * H * (infDist (zeroProjAngle θ₀ p z) Sp / 2) := by
  set h : ℝ := 8 * r / H
  set r_z : ℝ := infDist (zeroProjAngle θ₀ p z) Sp / 2
  obtain ⟨-, hne, hzero, hang_le⟩ := radialStrip_norm_and_zeroProj hr hH hrH hz
  have hnot_Sp : zeroProjAngle θ₀ p z ∉ Sp := fun hmem ↦ by
    obtain ⟨z₀, -, hz₀_uniq⟩ := huniq_Sp _ hmem
    have hzp_eq := sub_eq_zero.mp ((lineProjCoord_sub _ z p).symm.trans hzero)
    exact hne ((hz₀_uniq z ⟨hF₀_sub hz.1, hzp_eq⟩).trans
      (hz₀_uniq p ⟨hF₀_sub hp, rfl⟩).symm)
  have hSp_ne : Sp.Nonempty := ⟨θ₀, hθ₀_Sp⟩
  have hρ_pos : 0 < infDist (zeroProjAngle θ₀ p z) Sp :=
    (hSp_compact.isClosed.notMem_iff_infDist_pos hSp_ne).mp hnot_Sp
  have hρ_le : infDist (zeroProjAngle θ₀ p z) Sp ≤ h / 2 :=
    (infDist_le_dist_of_mem hθ₀_Sp).trans (by rwa [Real.dist_eq])
  have hsub_ball :
      closedBall (zeroProjAngle θ₀ p z) r_z ⊆ closedBall θ₀ h \ Sp := fun u hu ↦ by
    rw [mem_closedBall, Real.dist_eq] at hu; refine ⟨?_, fun hu_Sp ↦ ?_⟩
    · rw [mem_closedBall, Real.dist_eq]
      have hrz_le : r_z ≤ h / 4 := by dsimp [r_z]; linarith
      linarith [abs_sub_le u (zeroProjAngle θ₀ p z) θ₀]
    · have hinf_le : infDist (zeroProjAngle θ₀ p z) Sp ≤ |u - zeroProjAngle θ₀ p z| := by
        rw [← Real.dist_eq, dist_comm]; exact infDist_le_dist_of_mem hu_Sp
      dsimp [r_z] at hu; linarith
  obtain ⟨θ_z, hθz_Sp, hθz_dist⟩ :=
    hSp_compact.exists_infDist_eq_dist hSp_ne (zeroProjAngle θ₀ p z)
  refine ⟨half_pos hρ_pos, by dsimp [r_z]; linarith, hsub_ball, θ_z, hθz_Sp,
    fun w hw hw_ball ↦ ?_⟩
  obtain ⟨hw_norm, -, hw_zero, -⟩ := radialStrip_norm_and_zeroProj hr hH hrH hw
  rw [mem_ball, Real.dist_eq, abs_sub_comm] at hw_ball
  rw [Real.dist_eq, abs_sub_comm] at hθz_dist
  have hang_w : |θ_z - zeroProjAngle θ₀ p w| ≤ 3 * r_z := by
    have htri := abs_sub_le θ_z (zeroProjAngle θ₀ p z) (zeroProjAngle θ₀ p w)
    dsimp [r_z] at hw_ball ⊢; linarith
  calc |lineProjCoord θ_z (w - p)|
    _ = |lineProjCoord θ_z (w - p) - lineProjCoord (zeroProjAngle θ₀ p w) (w - p)| := by
        rw [hw_zero, sub_zero]
    _ ≤ ‖w - p‖ * |θ_z - zeroProjAngle θ₀ p w| :=
        abs_lineProjCoord_sub_angle_le θ_z (zeroProjAngle θ₀ p w) (w - p)
    _ ≤ (3 * H) * (3 * r_z) := mul_le_mul hw_norm hang_w (abs_nonneg _) (by positivity)
    _ = 9 * H * r_z := by ring

private lemma hausdorffMeasure_radialStrip_le {K₀ F₀ : Set ℂ} (hF₀_sub : F₀ ⊆ K₀)
    {M N_δ k₀ : ℕ} {θ₀ : ℝ} {S : ℂ → Set ℝ} {p : ℂ} (hp : p ∈ F₀)
    (hSp_compact : IsCompact (S p)) (hθ₀_Sp : θ₀ ∈ S p)
    (hSp_good : ∀ θ ∈ S p, lineProjCoord θ p ∈ uniqueFiberSet K₀ θ ∧
      (θ, lineProjCoord θ p) ∉ badStripSet K₀ M N_δ) {ε₀ : ℝ}
    (hε₀_bound :
      72 * (Besicovitch.multiplicity ℝ : ℝ) * (4 * ((M : ℝ) + 1)) * ε₀ ≤ 1 / 2)
    (hSp_dens : ∀ h : ℝ, 0 < h → h ≤ ((k₀ : ℝ) + 1)⁻¹ →
      volume (closedBall θ₀ h \ S p) ≤ ENNReal.ofReal (2 * ε₀ * h))
    {r H : ℝ} (hr : 0 < r) (hH : 0 < H) (hrH : 8 * r ≤ H)
    (hh_le : 8 * r / H ≤ ((k₀ : ℝ) + 1)⁻¹)
    (hr_small : 18 * r < ((N_δ : ℝ) + 1)⁻¹ / 2) :
    μH[1] (radialStrip F₀ θ₀ p r H) ≤ ENNReal.ofReal (r / 2) := by
  set S_strip : Set ℂ := radialStrip F₀ θ₀ p r H
  set h : ℝ := 8 * r / H
  have hh_pos : 0 < h := by positivity
  have hHh : H * h = 8 * r := by dsimp [h]; field_simp [hH.ne']
  have hpack_prop (j : S_strip) := exists_zeroAngle_ball_radialStrip hF₀_sub hSp_compact
    hθ₀_Sp hp (fun θ hθ ↦ (hSp_good θ hθ).1) hr hH hrH j.2
  let q_pkg : Besicovitch.BallPackage S_strip ℝ :=
    { c := fun j ↦ zeroProjAngle θ₀ p j.1
      r := fun j ↦ infDist (zeroProjAngle θ₀ p j.1) (S p) / 2
      rpos := fun j ↦ (hpack_prop j).1
      r_bound := h / 4
      r_le := fun j ↦ (hpack_prop j).2.1 }
  let N_ℝ : ℕ := Besicovitch.multiplicity ℝ
  obtain ⟨s, hs_disj, hs_cov⟩ := Besicovitch.exist_disjoint_covering_families
    (Besicovitch.one_lt_goodτ ℝ) (Besicovitch.isEmpty_satelliteConfig_multiplicity ℝ) q_pkg
  set C_M : ℝ := 4 * ((M : ℝ) + 1)
  have hCM_pos : 0 < C_M := by positivity
  have hpiece_le (j : S_strip) :
      μH[1] {w ∈ S_strip | zeroProjAngle θ₀ p w ∈ ball (q_pkg.c j) (q_pkg.r j)} ≤
        ENNReal.ofReal ((9 / 2) * C_M * H) * ENNReal.ofReal (2 * q_pkg.r j) := by
    obtain ⟨θ_z, hθz_Sp, hθz_strip⟩ := (hpack_prop j).2.2.2
    set ρ : ℝ := 9 * H * q_pkg.r j
    have hρ_lt : ρ < ((N_δ : ℝ) + 1)⁻¹ / 2 :=
      (calc ρ ≤ 9 * H * (h / 4) := mul_le_mul_of_nonneg_left (q_pkg.r_le j) (by positivity)
        _ = 18 * r := by linear_combination (9 / 4) * hHh).trans_lt hr_small
    have hsub : {w ∈ S_strip | zeroProjAngle θ₀ p w ∈ ball (q_pkg.c j) (q_pkg.r j)} ⊆
        {w : ℂ | |lineProjCoord θ_z w - lineProjCoord θ_z p| ≤ ρ} ∩ K₀ :=
      fun w ⟨hwS, hwb⟩ ↦ by
        rw [mem_inter_iff, mem_ofPred_eq, ← lineProjCoord_sub]
        exact ⟨hθz_strip w hwS hwb, hF₀_sub hwS.1⟩
    calc μH[1] {w ∈ S_strip | zeroProjAngle θ₀ p w ∈ ball (q_pkg.c j) (q_pkg.r j)}
      _ ≤ ENNReal.ofReal (C_M * ρ) := (measure_mono hsub).trans
          (hausdorffMeasure_strip_le_of_notMem_badStripSet
            (hSp_good θ_z hθz_Sp).2 (mul_pos (by positivity) (q_pkg.rpos j)) hρ_lt)
      _ = ENNReal.ofReal ((9 / 2) * C_M * H) * ENNReal.ofReal (2 * q_pkg.r j) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp [ρ]; ring
  have hfam_le (i : Fin N_ℝ) :
      μH[1] (⋃ j ∈ s i,
          {w ∈ S_strip | zeroProjAngle θ₀ p w ∈ ball (q_pkg.c j) (q_pkg.r j)}) ≤
        ENNReal.ofReal (72 * C_M * ε₀ * r) := by
    have hs_count : (s i).Countable := (hs_disj i).countable_of_nonempty_interior fun j _ ↦
        (Metric.nonempty_ball.mpr (q_pkg.rpos j)).mono ball_subset_interior_closedBall
    have : Countable (s i) := hs_count.to_subtype
    have hdisj_sub : Pairwise
        (Function.onFun Disjoint fun j : s i ↦ closedBall (q_pkg.c j.1) (q_pkg.r j.1)) :=
      fun a b hab ↦ hs_disj i a.2 b.2 (Subtype.coe_ne_coe.mpr hab)
    have hsum_balls : ∑' j : s i, ENNReal.ofReal (2 * q_pkg.r j.1) ≤
        ENNReal.ofReal (2 * ε₀ * h) := by
      have hvol (j : s i) := (Real.volume_closedBall (q_pkg.c j.1) (q_pkg.r j.1)).symm
      simp_rw [hvol]; rw [← measure_iUnion hdisj_sub fun _ ↦ measurableSet_closedBall]
      refine (measure_mono ?_).trans (hSp_dens h hh_pos hh_le)
      exact iUnion_subset fun j ↦ (hpack_prop j.1).2.2.1
    rw [biUnion_eq_iUnion]
    calc μH[1] (⋃ j : s i,
          {w ∈ S_strip | zeroProjAngle θ₀ p w ∈ ball (q_pkg.c j.1) (q_pkg.r j.1)})
      _ ≤ ∑' j : s i,
          ENNReal.ofReal ((9 / 2) * C_M * H) * ENNReal.ofReal (2 * q_pkg.r j.1) :=
          (measure_iUnion_le _).trans (_root_.tsum_le_tsum fun j ↦ hpiece_le j.1)
      _ ≤ ENNReal.ofReal ((9 / 2) * C_M * H) * ENNReal.ofReal (2 * ε₀ * h) := by
          rw [ENNReal.tsum_mul_left]; exact mul_le_mul_right hsum_balls _
      _ = ENNReal.ofReal (72 * C_M * ε₀ * r) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; linear_combination 9 * C_M * ε₀ * hHh
  have hcov_strip : S_strip ⊆
      ⋃ i : Fin N_ℝ, ⋃ j ∈ s i,
        {w ∈ S_strip | zeroProjAngle θ₀ p w ∈ ball (q_pkg.c j) (q_pkg.r j)} :=
    fun w hw ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hs_cov ⟨⟨w, hw⟩, rfl⟩)
      obtain ⟨j, hj_si, hj_ball⟩ := mem_iUnion₂.mp hi
      exact mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨j, hj_si, hw, hj_ball⟩⟩
  calc μH[1] S_strip
    _ ≤ ∑' i : Fin N_ℝ, μH[1] (⋃ j ∈ s i,
          {w ∈ S_strip | zeroProjAngle θ₀ p w ∈ ball (q_pkg.c j) (q_pkg.r j)}) :=
        (measure_mono hcov_strip).trans (measure_iUnion_le _)
    _ = ∑ i : Fin N_ℝ, μH[1] (⋃ j ∈ s i,
          {w ∈ S_strip | zeroProjAngle θ₀ p w ∈ ball (q_pkg.c j) (q_pkg.r j)}) :=
        tsum_eq_sum fun i hi ↦ (hi (Finset.mem_univ i)).elim
    _ ≤ ∑ _i : Fin N_ℝ, ENNReal.ofReal (72 * C_M * ε₀ * r) :=
        Finset.sum_le_sum fun i _ ↦ hfam_le i
    _ = ENNReal.ofReal ((72 * (N_ℝ : ℝ) * C_M * ε₀) * r) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          show (N_ℝ : ℝ≥0∞) = ENNReal.ofReal (N_ℝ : ℝ) by rw [ENNReal.ofReal_natCast],
          ← ENNReal.ofReal_mul (Nat.cast_nonneg N_ℝ)]; congr 1; ring
    _ ≤ ENNReal.ofReal (r / 2) := ENNReal.ofReal_le_ofReal (by nlinarith)

private lemma exists_density_and_sector_point {F₀ : Set ℂ} (hF₀_compact : IsCompact F₀)
    (hpure_F₀ : PurelyUnrectifiable 1 F₀) {θ₀ : ℝ}
    (hvol_pos : 0 < volume (lineProjCoord θ₀ '' F₀)) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ z₀ ∈ F₀, (∃ k₁ : ℕ, ∀ r : ℝ, 0 < r → r ≤ ((k₁ : ℝ) + 1)⁻¹ →
        ENNReal.ofReal ((3 / 4) * (2 * r)) ≤
          volume ((lineProjCoord θ₀ '' F₀) ∩ closedBall (lineProjCoord θ₀ z₀) r)) ∧
      ∀ R > 0, 0 < μH[1] (F₀ ∩ planarUpperSector θ₀ s R z₀) := by
  set P₀ : Set ℝ := lineProjCoord θ₀ '' F₀
  have hP₀_meas : MeasurableSet P₀ :=
    (hF₀_compact.image (continuous_lineProjCoord θ₀)).isClosed.measurableSet
  let Bad₁ : Set ℝ :=
    {t ∈ P₀ | ¬ ∃ k₁ : ℕ, ∀ r : ℝ, 0 < r → r ≤ ((k₁ : ℝ) + 1)⁻¹ →
      ENNReal.ofReal ((3 / 4) * (2 * r)) ≤ volume (P₀ ∩ closedBall t r)}
  have hBad₁_null : volume Bad₁ = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_exists_nat_volume_inter_closedBall_ge hP₀_meas (3 / 4) (by norm_num)
      (by norm_num)] with t ht ⟨htP₀, hnot⟩ using hnot (ht htP₀)
  let Bad₂ : Set ℂ :=
    {z ∈ F₀ | ¬ ∀ R > 0, 0 < μH[1] (F₀ ∩ planarUpperSector θ₀ s R z)}
  have hBad₂_null : μH[1] Bad₂ = 0 := by
    have hae := ae_hausdorffMeasure_one_inter_planarUpperSector_pos hpure_F₀ θ₀ hs0 hs1
    rw [ae_iff] at hae; convert hae using 2; ext z; simp only [Bad₂, mem_ofPred_eq, not_imp]
  have hBad₂_proj := nonpos_iff_eq_zero.mp
    ((volume_image_lineProjCoord_le_hausdorffMeasure_one θ₀ Bad₂).trans_eq hBad₂_null)
  by_contra hall
  have hcov : P₀ ⊆ Bad₁ ∪ lineProjCoord θ₀ '' Bad₂ := by
    rintro _ ⟨z, hzF₀, rfl⟩
    by_cases h1 : ∃ k₁ : ℕ, ∀ r : ℝ, 0 < r → r ≤ ((k₁ : ℝ) + 1)⁻¹ →
        ENNReal.ofReal ((3 / 4) * (2 * r)) ≤
          volume (P₀ ∩ closedBall (lineProjCoord θ₀ z) r)
    · exact Or.inr ⟨z, ⟨hzF₀, fun hall_R ↦ hall ⟨z, hzF₀, h1, hall_R⟩⟩, rfl⟩
    · exact Or.inl ⟨⟨z, hzF₀, rfl⟩, h1⟩
  exact hvol_pos.ne' (measure_mono_null hcov (measure_union_null hBad₁_null hBad₂_proj))

private lemma orth_gt_of_mem_planarUpperSector {θ₀ α r₀ : ℝ} (hα_pos : 0 < α)
    (hα_le : α ≤ 1 / 16) {z₀ p_plus : ℂ}
    (hp : p_plus ∈ planarUpperSector θ₀ (α / 64) r₀ z₀) :
    0 < ‖p_plus - z₀‖ ∧ ‖p_plus - z₀‖ < r₀ ∧
      |lineProjCoord θ₀ (p_plus - z₀)| ≤ (α / 64) * ‖p_plus - z₀‖ ∧
      32 * ((α / 64) * ‖p_plus - z₀‖) / α <
        |lineProjCoord (θ₀ + Real.pi / 2) (p_plus - z₀)| := by
  rw [mem_planarUpperSector_iff, mem_planarTruncatedCone_iff, mem_planarDoubleCone_iff] at hp
  obtain ⟨⟨hp_cone, hp_dist⟩, hp_orth_pos⟩ := hp
  set d : ℝ := ‖p_plus - z₀‖; set s : ℝ := α / 64
  have hd_pos : 0 < d := hp_orth_pos.trans_le (le_of_abs_le (abs_lineProjCoord_le_norm _ _))
  have hs_lt : s ≤ 1 / 1024 := by dsimp [s]; linarith
  have hproj_sq : lineProjCoord θ₀ (p_plus - z₀) ^ 2 ≤ (d / 2) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_pos (half_pos hd_pos)]; nlinarith [hp_cone])
  have horth_sq : (d / 2) ^ 2 < lineProjCoord (θ₀ + Real.pi / 2) (p_plus - z₀) ^ 2 := by
    have hparseval := lineProjCoord_sq_add_orth_sq θ₀ (p_plus - z₀)
    have hd_sq_pos : 0 < d ^ 2 := sq_pos_of_pos hd_pos
    dsimp [d] at hproj_sq hd_sq_pos ⊢; nlinarith
  have hd_half_lt : d / 2 < |lineProjCoord (θ₀ + Real.pi / 2) (p_plus - z₀)| := by
    have h1 := sq_lt_sq.mp horth_sq; rwa [abs_of_pos (half_pos hd_pos)] at h1
  refine ⟨hd_pos, by rwa [dist_eq_norm] at hp_dist, hp_cone.le, ?_⟩
  rwa [show 32 * (s * d) / α = d / 2 by dsimp [s]; field_simp [hα_pos.ne']; ring]

private lemma sector_collision_false {K₀ F₀ : Set ℂ} (hF₀_compact : IsCompact F₀)
    (hF₀_sub : F₀ ⊆ K₀) (hpure_F₀ : PurelyUnrectifiable 1 F₀)
    {M N_δ k₀ : ℕ} {θ₀ : ℝ} {S : ℂ → Set ℝ}
    (hvol_F₀ : 0 < volume (lineProjCoord θ₀ '' F₀)) {ε₀ : ℝ}
    (hε₀_bound :
      72 * (Besicovitch.multiplicity ℝ : ℝ) * (4 * ((M : ℝ) + 1)) * ε₀ ≤ 1 / 2)
    (hS_prop : ∀ q ∈ F₀, IsCompact (S q) ∧ θ₀ ∈ S q ∧
      (∀ θ ∈ S q, lineProjCoord θ q ∈ uniqueFiberSet K₀ θ ∧
        (θ, lineProjCoord θ q) ∉ badStripSet K₀ M N_δ) ∧
      ∀ h : ℝ, 0 < h → h ≤ ((k₀ : ℝ) + 1)⁻¹ →
        volume (closedBall θ₀ h \ S q) ≤ ENNReal.ofReal (2 * ε₀ * h)) : False := by
  set α : ℝ := min (1 / 16) (((k₀ : ℝ) + 1)⁻¹)
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_le16 : α ≤ 1 / 16 := min_le_left _ _
  have hα_lek₀ : α ≤ ((k₀ : ℝ) + 1)⁻¹ := min_le_right _ _
  set s : ℝ := α / 64; have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  obtain ⟨z₀, hz₀_F₀, ⟨k₁, hdens_z₀⟩, hsec_z₀⟩ :=
    exists_density_and_sector_point hF₀_compact hpure_F₀ hvol_F₀ hs0 hs1
  set r₀ : ℝ := min (((k₁ : ℝ) + 1)⁻¹) (((N_δ : ℝ) + 1)⁻¹ / 40)
  obtain ⟨p_plus, hp_F₀, hp_sec⟩ :=
    nonempty_of_measure_ne_zero (hsec_z₀ r₀ (lt_min (by positivity) (by positivity))).ne'
  obtain ⟨hd_pos, hd_lt_r₀, hp_cone_le, horth_p_gt⟩ :=
    orth_gt_of_mem_planarUpperSector hα_pos hα_le16 hp_sec
  set r : ℝ := s * ‖p_plus - z₀‖; have hr_pos : 0 < r := mul_pos hs0 hd_pos
  have hr_lt_r₀ : r < r₀ := (mul_le_of_le_one_left hd_pos.le hs1).trans_lt hd_lt_r₀
  have hr_small : 18 * r < ((N_δ : ℝ) + 1)⁻¹ / 2 := by
    linarith [min_le_right (((k₁ : ℝ) + 1)⁻¹) (((N_δ : ℝ) + 1)⁻¹ / 40)]
  let F₀_slice : Set ℂ := {w ∈ F₀ | |lineProjCoord θ₀ (w - z₀)| ≤ r}
  have hF₀_slice_compact : IsCompact F₀_slice := hF₀_compact.inter_right
    (isClosed_le (f := fun w : ℂ ↦ |lineProjCoord θ₀ (w - z₀)|) (g := fun _ ↦ r)
      (by fun_prop) continuous_const)
  have hcont_orth :
      Continuous (fun w : ℂ ↦ |lineProjCoord (θ₀ + Real.pi / 2) (w - z₀)|) := by
    fun_prop
  obtain ⟨q, hq_slice, hq_max⟩ :=
    hF₀_slice_compact.exists_isMaxOn ⟨p_plus, hp_F₀, hp_cone_le⟩ hcont_orth.continuousOn
  set H_max : ℝ := |lineProjCoord (θ₀ + Real.pi / 2) (q - z₀)|
  have hH_gt : 32 * r / α < H_max := horth_p_gt.trans_le (hq_max ⟨hp_F₀, hp_cone_le⟩)
  have hH_pos : 0 < H_max := (by positivity : (0 : ℝ) < 32 * r / α).trans hH_gt
  have hrH : 8 * r ≤ H_max :=
    (show 8 * r ≤ 32 * r / α by rw [le_div_iff₀ hα_pos]; nlinarith).trans hH_gt.le
  have hh_le : 8 * r / H_max ≤ ((k₀ : ℝ) + 1)⁻¹ := by
    have hmul : 32 * r < H_max * α := (div_lt_iff₀ hα_pos).mp hH_gt
    exact (show 8 * r / H_max ≤ α by rw [div_le_iff₀ hH_pos]; linarith).trans hα_lek₀
  have hstrip_le (p : ℂ) (hp : p ∈ F₀) :
      μH[1] (radialStrip F₀ θ₀ p r H_max) ≤ ENNReal.ofReal (r / 2) :=
    let ⟨h1, h2, h3, h4⟩ := hS_prop p hp
    hausdorffMeasure_radialStrip_le hF₀_sub hp h1 h2 h3 hε₀_bound h4
      hr_pos hH_pos hrH hh_le hr_small
  have hslice_cov :
      F₀_slice ⊆ radialStrip F₀ θ₀ q r H_max ∪ radialStrip F₀ θ₀ z₀ r H_max := by
    intro w hw
    rcases le_or_gt |lineProjCoord (θ₀ + Real.pi / 2) (w - z₀)| (H_max / 2) with
      hw_low | hw_high
    · refine Or.inl ⟨hw.1, ?_, ?_, ?_⟩
      · rw [show w - q = (w - z₀) - (q - z₀) by abel, lineProjCoord_sub]
        have hsub := abs_sub (lineProjCoord θ₀ (w - z₀)) (lineProjCoord θ₀ (q - z₀))
        linarith [hw.2, hq_slice.2]
      · have htri := abs_sub (lineProjCoord (θ₀ + Real.pi / 2) (w - z₀))
          (lineProjCoord (θ₀ + Real.pi / 2) (w - q))
        rw [← lineProjCoord_sub, show (w - z₀) - (w - q) = q - z₀ by abel] at htri
        dsimp [H_max] at hw_low ⊢; linarith
      · rw [show w - q = (w - z₀) - (q - z₀) by abel, lineProjCoord_sub]
        have htri := abs_sub (lineProjCoord (θ₀ + Real.pi / 2) (w - z₀))
          (lineProjCoord (θ₀ + Real.pi / 2) (q - z₀))
        dsimp [H_max] at hw_low ⊢; linarith
    · exact Or.inr
        ⟨hw.1, hw.2.trans (by linarith), hw_high.le, (hq_max hw).trans (by linarith)⟩
  have himg_slice : (lineProjCoord θ₀ '' F₀) ∩ closedBall (lineProjCoord θ₀ z₀) r =
      lineProjCoord θ₀ '' F₀_slice := by
    ext t; simp only [F₀_slice, mem_inter_iff, mem_image, mem_closedBall, Real.dist_eq,
      mem_ofPred_eq]
    refine ⟨fun ⟨⟨w, hwF₀, hwt⟩, hdist⟩ ↦ ?_,
      fun ⟨w, ⟨hwF₀, hw_le⟩, hwt⟩ ↦ ?_⟩
    · subst hwt; exact ⟨w, ⟨hwF₀, by rwa [lineProjCoord_sub]⟩, rfl⟩
    · subst hwt; exact ⟨⟨w, hwF₀, rfl⟩, by rwa [← lineProjCoord_sub]⟩
  have hvol_le : ENNReal.ofReal ((3 / 4) * (2 * r)) ≤ ENNReal.ofReal r := by
    calc ENNReal.ofReal ((3 / 4) * (2 * r))
      _ ≤ volume ((lineProjCoord θ₀ '' F₀) ∩ closedBall (lineProjCoord θ₀ z₀) r) :=
          hdens_z₀ r hr_pos (hr_lt_r₀.le.trans (min_le_left _ _))
      _ ≤ μH[1] F₀_slice := by
          rw [himg_slice]; exact volume_image_lineProjCoord_le_hausdorffMeasure_one θ₀ F₀_slice
      _ ≤ ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) :=
          ((measure_mono hslice_cov).trans (measure_union_le _ _)).trans
            (add_le_add (hstrip_le q hq_slice.1) (hstrip_le z₀ hz₀_F₀))
      _ = ENNReal.ofReal r := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  linarith [(ENNReal.ofReal_le_ofReal_iff hr_pos.le).mp hvol_le]

private lemma prod_volume_goodLocus_eq_zero {K₀ : Set ℂ} (hK₀ : IsCompact K₀)
    (hpure₀ : PurelyUnrectifiable 1 K₀) (hfin₀ : μH[1] K₀ < ⊤) (M N_δ : ℕ) :
    ((volume : Measure ℝ).prod volume) (goodFiberLocus K₀ M N_δ) = 0 := by
  have hG_meas : MeasurableSet (goodFiberLocus K₀ M N_δ) :=
    (measurableSet_Icc.preimage measurable_fst).inter
      ((measurableSet_uniqueFiberLocus_of_isCompact hK₀).inter
        (measurableSet_badStripSet hfin₀ M N_δ).compl)
  by_contra hG_ne
  let N_ℝ : ℕ := Besicovitch.multiplicity ℝ; let C_M : ℝ := 4 * ((M : ℝ) + 1)
  have hCM_ge : (4 : ℝ) ≤ C_M := by dsimp [C_M]; linarith
  let ε₀ : ℝ := (200 * ((N_ℝ : ℝ) + 1) * C_M)⁻¹
  have hε₀_lt : ε₀ < 1 := by
    have hN : (1 : ℝ) ≤ (N_ℝ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N_ℝ]
    exact inv_lt_one_of_one_lt₀ (by nlinarith)
  have hε₀_bound : 72 * (N_ℝ : ℝ) * C_M * ε₀ ≤ 1 / 2 := by
    have hpos_den : (0 : ℝ) < 200 * ((N_ℝ : ℝ) + 1) * C_M := by positivity
    dsimp [ε₀]; rw [← div_eq_mul_inv, div_le_iff₀ hpos_den]
    nlinarith [Nat.cast_nonneg (α := ℝ) N_ℝ]
  obtain ⟨θ₀, k₀, S, F₀, hF₀_compact, hF₀_sub, hvol_F₀, hS_prop⟩ :=
    exists_compact_goodSlice_of_pos_prod_volume hK₀ hfin₀ hG_meas
      (fun p hp ↦ ⟨hp.1, hp.2.1⟩) (pos_iff_ne_zero.mpr hG_ne) (by positivity) hε₀_lt
  exact sector_collision_false hF₀_compact hF₀_sub (hpure₀.mono hF₀_sub)
    hvol_F₀ hε₀_bound fun q hq ↦
      let ⟨h1, h2, h3, h4⟩ := hS_prop q hq
      ⟨h1, h2, fun θ hθ ↦ ⟨(h3 θ hθ).2.1, (h3 θ hθ).2.2⟩, h4⟩

private lemma ae_volume_uniqueFiberSet_eq_zero_of_isCompact {K₀ : Set ℂ}
    (hK₀ : IsCompact K₀) (hpure₀ : PurelyUnrectifiable 1 K₀) (hfin₀ : μH[1] K₀ < ⊤) :
    ∀ᵐ θ ∂volume.restrict (Icc 0 Real.pi), volume (uniqueFiberSet K₀ θ) = 0 := by
  have hU_meas := measurableSet_uniqueFiberLocus_of_isCompact hK₀
  let badAll : Set (ℝ × ℝ) := {p : ℝ × ℝ | ∀ M N : ℕ, p ∈ badStripSet K₀ M N}
  have hbadAll_meas : MeasurableSet badAll := by
    rw [show badAll = ⋂ (M : ℕ) (N : ℕ), badStripSet K₀ M N by
      ext p; simp only [badAll, mem_ofPred_eq, mem_iInter]]
    exact MeasurableSet.iInter fun M ↦ MeasurableSet.iInter fun N ↦
      measurableSet_badStripSet hfin₀ M N
  have hbadAll_null : ((volume : Measure ℝ).prod volume) badAll = 0 :=
    Measure.measure_prod_null_of_ae_null hbadAll_meas
      (Eventually.of_forall fun θ ↦ volume_iInter_badStripSet_eq_zero hfin₀ θ)
  have hcov : uniqueFiberLocus K₀ ∩ (Icc 0 Real.pi ×ˢ (univ : Set ℝ)) ⊆
      badAll ∪ ⋃ q : ℕ × ℕ, goodFiberLocus K₀ q.1 q.2 := by
    rintro ⟨θ, t⟩ ⟨hU, hθ, -⟩
    by_cases hbad : (θ, t) ∈ badAll
    · exact Or.inl hbad
    · simp only [badAll, mem_ofPred_eq, not_forall] at hbad
      obtain ⟨M, N_δ, hnot⟩ := hbad
      exact Or.inr (mem_iUnion.mpr ⟨(M, N_δ), hθ, hU, hnot⟩)
  have hprod_U_null : ((volume.restrict (Icc 0 Real.pi)).prod volume) (uniqueFiberLocus K₀) = 0 :=
    by
      rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_apply hU_meas]
      exact measure_mono_null hcov (measure_union_null hbadAll_null (measure_iUnion_null fun q ↦
        prod_volume_goodLocus_eq_zero hK₀ hpure₀ hfin₀ q.1 q.2))
  exact (Measure.measure_prod_null hU_meas).mp hprod_U_null

/-- **Besicovitch's planar projection theorem for compact sets**: if $K \subseteq \mathbb{C}$ is
compact, purely $1$-unrectifiable, and satisfies $\mathcal{H}^1(K) < \infty$, then
$\lambda_1(\pi_\theta(K)) = 0$ for $\lambda_1$-almost every $\theta \in [0, \pi]$. -/
theorem ae_volume_image_lineProjCoord_eq_zero_of_isCompact {K : Set ℂ} (hK : IsCompact K)
    (hpure : PurelyUnrectifiable 1 K) (hfin : μH[1] K < ⊤) :
    ∀ᵐ θ ∂volume.restrict (Icc 0 Real.pi), volume (lineProjCoord θ '' K) = 0 := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq ℂ
  let K_piece : ℕ × ℕ → Set ℂ :=
    fun p ↦ K ∩ closedBall (d p.1) (((p.2 : ℝ) + 1)⁻¹)
  have hae_pieces : ∀ᵐ θ ∂volume.restrict (Icc 0 Real.pi),
      ∀ p : ℕ × ℕ, volume (uniqueFiberSet (K_piece p) θ) = 0 :=
    ae_all_iff.mpr fun p ↦ ae_volume_uniqueFiberSet_eq_zero_of_isCompact
      (hK.inter_right isClosed_closedBall)
      (hpure.mono inter_subset_left) ((measure_mono inter_subset_left).trans_lt hfin)
  filter_upwards [hae_pieces] with θ hθ_null
  have hfin_null : volume {t : ℝ | ¬ (K ∩ lineProjCoord θ ⁻¹' {t}).Finite} = 0 := by
    rw [← ae_iff]; exact ae_finite_inter_preimage_lineProjCoord hfin θ
  have hcov : lineProjCoord θ '' K ⊆
      {t : ℝ | ¬ (K ∩ lineProjCoord θ ⁻¹' {t}).Finite} ∪
        ⋃ p : ℕ × ℕ, uniqueFiberSet (K_piece p) θ := fun t ht ↦
    (em (K ∩ lineProjCoord θ ⁻¹' {t}).Finite).elim
      (fun hfin_t ↦ Or.inr (mem_iUnion.mpr (mem_iUnion_uniqueFiberSet_of_finite hd ht hfin_t)))
      Or.inl
  exact measure_mono_null hcov (measure_union_null hfin_null (measure_iUnion_null hθ_null))

end RadialStripAndSectorCollision

section SharpnessWitnesses

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

/-- Sharpness witness for `ae_restrict_hausdorffMeasure_one_inter_planarUpperSector_pos`: on the
compact rectifiable unit segment $\mathrm{ofReal}([0, 1]) \subseteq \mathbb{C}$ (which has
$\mathcal{H}^1 = 1 < \infty$ but is not purely $1$-unrectifiable), the upper-sector positivity
conclusion fails everywhere at angle $\theta = 0$ and aperture $s = 1 / 2$. -/
theorem not_ae_restrict_hausdorffMeasure_one_inter_planarUpperSector_pos_ofReal_Icc :
    ¬ (∀ᵐ z ∂(μH[1] : Measure ℂ).restrict (Complex.ofReal '' Icc (0 : ℝ) 1),
      ∀ R > 0, 0 < μH[1] ((Complex.ofReal '' Icc (0 : ℝ) 1) ∩
        planarUpperSector 0 (1 / 2) R z)) := by
  intro hae; set seg : Set ℂ := Complex.ofReal '' Icc (0 : ℝ) 1
  have hae_imp := ae_imp_of_ae_restrict hae
  have hemp : ∀ z ∈ seg, seg ∩ planarUpperSector 0 (1 / 2) 1 z = ∅ := by
    rintro _ ⟨x, -, rfl⟩; refine eq_empty_iff_forall_notMem.mpr ?_
    rintro _ ⟨⟨y, -, rfl⟩, hw_sec⟩
    rw [mem_planarUpperSector_iff, zero_add, lineProjCoord_pi_div_two] at hw_sec
    have him : ((y : ℂ) - (x : ℂ)).im = 0 := by
      rw [Complex.sub_im, Complex.ofReal_im, Complex.ofReal_im, sub_zero]
    linarith [hw_sec.2, him]
  have hseg_null : μH[1] seg = 0 := by
    rw [ae_iff] at hae_imp; refine measure_mono_null (fun z hz ↦ ?_) hae_imp
    rw [mem_ofPred_eq, not_imp]; refine ⟨hz, fun hall ↦ ?_⟩
    have h0 := hall 1 zero_lt_one; rw [hemp z hz, measure_empty] at h0; exact lt_irrefl 0 h0
  have hseg_one : μH[1] seg = 1 := by
    rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl zero_le_one),
      hausdorffMeasure_real, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  exact one_ne_zero (hseg_one.symm.trans hseg_null)

/-- Sharpness witness for `ae_volume_image_lineProjCoord_eq_zero_of_isCompact`: the compact segment
$\mathrm{ofReal}([0, 1]) \subseteq \mathbb{C}$ satisfies $\mathcal{H}^1 = 1 < \infty$, is not
purely $1$-unrectifiable, and projects onto positive-length intervals for every angle in
$[0, \pi / 3]$. -/
theorem not_ae_volume_image_lineProjCoord_eq_zero_ofReal_Icc :
    ¬ (∀ᵐ θ ∂volume.restrict (Icc 0 Real.pi),
      volume (lineProjCoord θ '' (Complex.ofReal '' Icc (0 : ℝ) 1)) = 0) := by
  intro hae; set seg : Set ℂ := Complex.ofReal '' Icc (0 : ℝ) 1
  have hpos_on (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 3)) :
      0 < volume (lineProjCoord θ '' seg) := by
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos, hθ.1], by linarith [Real.pi_pos, hθ.2]⟩
    have himg : lineProjCoord θ '' seg = (fun x : ℝ ↦ x * Real.cos θ) '' Icc 0 1 := by
      rw [← image_comp]; refine congrArg (· '' Icc 0 1) (funext fun x ↦ ?_)
      rw [Function.comp_apply, lineProjCoord_eq_inner_polarUnitVec]
      simp only [complexEuclideanEquiv_apply, polarUnitVec_apply_zero, polarUnitVec_apply_one,
        Complex.ofReal_re, Complex.ofReal_im, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]; ring
    have hIcc : Icc 0 (Real.cos θ) ⊆ (fun x : ℝ ↦ x * Real.cos θ) '' Icc 0 1 :=
      fun y hy ↦ ⟨y / Real.cos θ,
        ⟨div_nonneg hy.1 hcos_pos.le, (div_le_one hcos_pos).mpr hy.2⟩,
        div_mul_cancel₀ y hcos_pos.ne'⟩
    have hvol_pos : (0 : ℝ≥0∞) < volume (Icc 0 (Real.cos θ)) := by
      rw [Real.volume_Icc, sub_zero]; exact ENNReal.ofReal_pos.mpr hcos_pos
    rw [himg]; exact hvol_pos.trans_le (measure_mono hIcc)
  have hae_imp := (ae_restrict_iff' measurableSet_Icc).mp hae
  have hsub_null : volume (Icc (0 : ℝ) (Real.pi / 3)) = 0 := by
    rw [ae_iff] at hae_imp; refine measure_mono_null (fun θ hθ ↦ ?_) hae_imp
    rw [mem_ofPred_eq, not_imp]
    exact ⟨⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩, (hpos_on θ hθ).ne'⟩
  rw [Real.volume_Icc, sub_zero] at hsub_null
  exact (ENNReal.ofReal_pos.mpr (by positivity : 0 < Real.pi / 3)).ne' hsub_null

end SharpnessWitnesses
