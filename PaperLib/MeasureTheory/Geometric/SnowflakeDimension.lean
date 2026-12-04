module

public import PaperLib.Analysis.TwoEndsFurstenberg.Frostman
public import PaperLib.MeasureTheory.Geometric.FrostmanLemma
public import PaperLib.MeasureTheory.Geometric.PackingMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.MetricSpace.Snowflaking

public import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Topology.MetricSpace.Bounded

/-!
# Product Metric Dimensions and Snowflaked Metric Spaces

Graduate fractal geometry of Cartesian products and Hölder-snowflaked metric spaces, following
Tricot (1982), Falconer (1990), and Bishop and Peres (2017).

Given metric spaces $X$ and $Y$, the Hausdorff dimension of a Cartesian product $A \times B$ is
not determined by $\dim_{\mathrm{H}}(A)$ and $\dim_{\mathrm{H}}(B)$ alone, because optimal
multi-scale coverings on the two factors need not align at common scales. Replacing one factor by
its Tricot–Sullivan packing dimension restores scale alignment from above, yielding Tricot's upper
bounds
\[
  \dim_{\mathrm{H}}(A \times B) \le
    \min\bigl(\dim_{\mathrm{P}}(A) + \dim_{\mathrm{H}}(B),\,
      \dim_{\mathrm{H}}(A) + \dim_{\mathrm{P}}(B)\bigr).
\]
In the opposite direction, product measures of Frostman measures satisfy additive ball-growth
exponents, which together with Frostman's lemma for analytic and Borel sets in Euclidean spaces
yields the Marstrand–Frostman lower bound
$\dim_{\mathrm{H}}(A) + \dim_{\mathrm{H}}(B) \le \dim_{\mathrm{H}}(A \times B)$ for nonempty
analytic (or Borel measurable) factors, and equality whenever at least one factor has equal
Hausdorff and packing dimensions.

We also extend the dimension theory of Mathlib's $H$-snowflaked space
`Metric.Snowflaking X H hH₀ hH₁` ($0 < H \le 1$), proving exact Hausdorff and packing dimension
rescaling by $1 / H$ together with Borel measurable embedding and Frostman pushforward scaling,
and combine both ingredients to establish sharp parabolic product dimension bounds on
`Metric.Snowflaking ℝ≥0 H hH₀ hH₁ × EuclideanSpace ℝ (Fin d)`.

## Main declarations

- `Metric.dimH_prod_symm`, `Metric.dimH_prod_le_dimH_add_packingDim`,
  `Metric.dimH_prod_le_packingDim_add_dimH`, `Metric.dimH_prod_le_min_packingDim`:
  isometry symmetry of product Hausdorff dimension and Tricot's upper bounds on general metric
  spaces.
- `MeasureTheory.IsFrostmanMeasure.prod_maxMetric`,
  `MeasureTheory.ofReal_add_le_dimH_prod_of_isFrostmanMeasure`: product closure of Frostman
  measures and the resulting Hausdorff dimension lower bound on second-countable Borel metric
  products.
- `Metric.dimH_add_dimH_le_dimH_prod_euclidean`,
  `Metric.dimH_add_dimH_le_dimH_prod_euclidean_of_measurableSet`,
  `Metric.dimH_prod_euclidean_eq_of_dimH_eq_packingDim_left`,
  `Metric.dimH_prod_euclidean_eq_of_dimH_eq_packingDim_right`,
  `Metric.dimH_add_dimH_le_dimH_prod_real_euclidean`,
  `Metric.dimH_add_dimH_le_dimH_prod_real_euclidean_of_measurableSet`,
  `Metric.dimH_add_dimH_le_dimH_prod_nnreal_euclidean`,
  `Metric.dimH_add_dimH_le_dimH_prod_nnreal_euclidean_of_measurableSet`: Marstrand–Frostman
  product lower bounds and dimension-regularity equality corollaries on Euclidean spaces,
  $\mathbb{R}$, and $\mathbb{R}_{\ge 0}$.
- `Metric.Snowflaking.measurableEmbedding_toSnowflaking`,
  `Metric.Snowflaking.measurableSet_image_toSnowflaking_iff`,
  `Metric.Snowflaking.holderWith_one_toSnowflaking`,
  `MeasureTheory.hausdorffMeasure_image_toSnowflaking`, `Metric.dimH_image_toSnowflaking`,
  `Metric.packingDim_image_toSnowflaking`, `MeasureTheory.IsFrostmanMeasure.map_toSnowflaking`:
  Borel measurable embedding and Hölder regularity on `Metric.Snowflaking`, exact Hausdorff and
  packing dimension scaling by $1 / H$, and Frostman pushforward scaling.
- `Metric.dimH_div_add_dimH_le_dimH_snowflaking_prod_euclidean`,
  `Metric.dimH_div_add_dimH_le_dimH_snowflaking_prod_euclidean_of_measurableSet`,
  `Metric.dimH_snowflaking_prod_le_min_packingDim`,
  `Metric.dimH_snowflaking_prod_euclidean_eq_of_measurableSet`,
  `Metric.dimH_Icc_zero_one_prod_Icc_zero_one`,
  `Metric.dimH_snowflaking_Icc_zero_one_one_half`: parabolic product dimension bounds on
  `Metric.Snowflaking ℝ≥0 H hH₀ hH₁ × EuclideanSpace ℝ (Fin d)` and concrete benchmarks.
-/

public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal MeasureTheory NNReal Topology Uniformity

/-! ### 1. Tricot's Product Dimension Upper Bounds -/

namespace Metric

section TricotUpperBounds

private lemma exists_closedBall_cover_of_dimH_lt {X : Type*} [MetricSpace X] {A : Set X}
    (hAne : A.Nonempty) {σ : ℝ≥0} (hσ : 0 < σ) (hA : dimH A < σ) {δ : ℝ} (hδ : 0 < δ)
    {ε : ℝ≥0∞} (hε : 0 < ε) (hε_top : ε ≠ ⊤) :
    ∃ (c : ℕ → X) (r : ℕ → ℝ), (∀ n, 0 < r n ∧ r n ≤ δ) ∧
      A ⊆ ⋃ n, closedBall (c n) (r n) ∧ (∑' n, ENNReal.ofReal (r n) ^ (σ : ℝ)) ≤ ε := by
  borelize X
  obtain ⟨x₀, hx₀⟩ := hAne
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := NNReal.coe_pos.mpr hσ
  have hH0 : μH[(σ : ℝ)] A = 0 := hausdorffMeasure_of_dimH_lt hA
  have hε2_pos : 0 < ε / 2 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  let g : ℝ≥0∞ → ℝ≥0∞ := fun ρ ↦
    ⨅ (t : ℕ → Set X) (_ : A ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ ρ),
      ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (σ : ℝ)
  have hlt : g (ENNReal.ofReal δ) < ε / 2 := by
    have hsup_le : g (ENNReal.ofReal δ) ≤ μH[(σ : ℝ)] A := by
      rw [Measure.hausdorffMeasure_apply]
      exact le_iSup₂ (f := fun ρ (_ : 0 < ρ) ↦ g ρ)
        (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
    exact (hsup_le.trans_eq hH0).trans_lt hε2_pos
  dsimp only [g] at hlt
  simp only [iInf_lt_iff, exists_prop] at hlt
  obtain ⟨t, hAt, htdiam, htsum⟩ := hlt
  have hterm_eq : ∀ n, (⨆ _ : (t n).Nonempty, ediam (t n) ^ (σ : ℝ)) = ediam (t n) ^ (σ : ℝ) :=
    fun n ↦ by
      rcases (t n).eq_empty_or_nonempty with he | hne
      · simp [he, ENNReal.zero_rpow_of_pos hσ_pos]
      · simp [hne]
  simp_rw [hterm_eq] at htsum
  have hε2_top : ε / 2 ≠ ⊤ := ENNReal.div_ne_top hε_top (by norm_num)
  have hε2_real_pos : 0 < (ε / 2).toReal := ENNReal.toReal_pos hε2_pos.ne' hε2_top
  let e4 : ℝ := (ε / 2).toReal / 2
  have he4_pos : 0 < e4 := half_pos hε2_real_pos
  let η₀ : ℝ := min δ (e4 ^ (σ : ℝ)⁻¹)
  have hη₀_pos : 0 < η₀ := lt_min hδ (Real.rpow_pos_of_pos he4_pos _)
  let q : ℝ := (1 / 2 : ℝ) ^ (σ : ℝ)⁻¹
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_le_one : q ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (inv_nonneg.mpr hσ_pos.le)
  let η : ℕ → ℝ := fun n ↦ η₀ * q ^ n
  have hη_pos : ∀ n, 0 < η n := fun n ↦ mul_pos hη₀_pos (pow_pos hq_pos n)
  have hη_le_δ : ∀ n, η n ≤ δ := fun n ↦
    (mul_le_of_le_one_right hη₀_pos.le (pow_le_one₀ hq_pos.le hq_le_one)).trans (min_le_left _ _)
  let r : ℕ → ℝ := fun n ↦ max (diam (t n)) (η n)
  classical
  let c : ℕ → X := fun n ↦ if h : (t n).Nonempty then h.some else x₀
  refine ⟨c, r, fun n ↦ ⟨(hη_pos n).trans_le (le_max_right _ _),
    max_le (ENNReal.toReal_le_of_le_ofReal hδ.le (htdiam n)) (hη_le_δ n)⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨n, hxn⟩ := mem_iUnion.mp (hAt hx)
    refine mem_iUnion.mpr ⟨n, ?_⟩
    have hne : (t n).Nonempty := ⟨x, hxn⟩
    simp only [c, hne, ↓reduceDIte, mem_closedBall]
    have hed : edist x hne.some ≤ ediam (t n) := edist_le_ediam_of_mem hxn hne.some_mem
    have hed_top : ediam (t n) ≠ ⊤ := ((htdiam n).trans_lt ENNReal.ofReal_lt_top).ne
    exact (show dist x hne.some ≤ diam (t n) by
      rw [dist_edist, diam]; exact ENNReal.toReal_mono hed_top hed).trans (le_max_left _ _)
  · have hr_bound : ∀ n, ENNReal.ofReal (r n) ^ (σ : ℝ) ≤
        ediam (t n) ^ (σ : ℝ) + ENNReal.ofReal (η n) ^ (σ : ℝ) := fun n ↦ by
      have hed_top : ediam (t n) ≠ ⊤ := ((htdiam n).trans_lt ENNReal.ofReal_lt_top).ne
      have hof_diam : ENNReal.ofReal (diam (t n)) = ediam (t n) := ENNReal.ofReal_toReal hed_top
      rcases le_total (diam (t n)) (η n) with hle | hle
      · rw [show r n = η n from max_eq_right hle]; exact le_add_self
      · rw [show r n = diam (t n) from max_eq_left hle, hof_diam]; exact le_self_add
    have hη_sum : (∑' n, ENNReal.ofReal (η n) ^ (σ : ℝ)) ≤ ε / 2 := by
      have hq_pow : q ^ (σ : ℝ) = (1 / 2 : ℝ) := by
        dsimp [q]; rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hσ_pos.ne', Real.rpow_one]
      have hη_term : ∀ n, ENNReal.ofReal (η n) ^ (σ : ℝ) =
          ENNReal.ofReal (η₀ ^ (σ : ℝ)) * ((1 / 2 : ℝ≥0∞) ^ n) := fun n ↦ by
        rw [ENNReal.ofReal_rpow_of_pos (hη_pos n)]
        dsimp [η]
        rw [Real.mul_rpow hη₀_pos.le (pow_nonneg hq_pos.le n),
          ENNReal.ofReal_mul (Real.rpow_nonneg hη₀_pos.le _)]
        congr 1
        have hqn : (q ^ n) ^ (σ : ℝ) = (1 / 2 : ℝ) ^ n := by
          rw [← Real.rpow_natCast q n, ← Real.rpow_mul hq_pos.le, mul_comm (n : ℝ) (σ : ℝ),
            Real.rpow_mul hq_pos.le, Real.rpow_natCast, hq_pow]
        rw [hqn, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos two_pos,
          ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      simp_rw [hη_term, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, one_div,
        ENNReal.one_sub_inv_two, inv_inv]
      have hη₀_pow : η₀ ^ (σ : ℝ) * 2 ≤ (ε / 2).toReal := by
        have h1 : η₀ ^ (σ : ℝ) ≤ e4 :=
          (Real.rpow_le_rpow hη₀_pos.le (min_le_right _ _) hσ_pos.le).trans_eq
            (by rw [← Real.rpow_mul he4_pos.le, inv_mul_cancel₀ hσ_pos.ne', Real.rpow_one])
        dsimp [e4] at h1; linarith
      calc ENNReal.ofReal (η₀ ^ (σ : ℝ)) * 2
          = ENNReal.ofReal (η₀ ^ (σ : ℝ) * 2) := by
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg hη₀_pos.le _), ENNReal.ofReal_ofNat]
        _ ≤ ENNReal.ofReal ((ε / 2).toReal) := ENNReal.ofReal_le_ofReal hη₀_pow
        _ = ε / 2 := ENNReal.ofReal_toReal hε2_top
    calc (∑' n, ENNReal.ofReal (r n) ^ (σ : ℝ))
        ≤ ∑' n, (ediam (t n) ^ (σ : ℝ) + ENNReal.ofReal (η n) ^ (σ : ℝ)) := tsum_le_tsum hr_bound
      _ = (∑' n, ediam (t n) ^ (σ : ℝ)) + ∑' n, ENNReal.ofReal (η n) ^ (σ : ℝ) := tsum_add
      _ ≤ ε / 2 + ε / 2 := add_le_add htsum.le hη_sum
      _ = ε := ENNReal.add_halves ε

private lemma exists_finset_cover_of_packingPreMeasureAux_lt_one {Y : Type*}
    [PseudoMetricSpace Y] {E : Set Y} {τ : ℝ≥0} {δ₀ : ℝ}
    (hM : packingPreMeasureAux (τ : ℝ) δ₀ E < 1) {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ δ₀) :
    ∃ F : Finset Y, E ⊆ ⋃ y ∈ F, closedBall y (2 * ρ) ∧
      (F.card : ℝ≥0∞) * ENNReal.ofReal (2 * ρ) ^ (τ : ℝ) ≤ 1 := by
  let ρnn : ℝ≥0 := Real.toNNReal ρ
  have hρnn_coe : (ρnn : ℝ) = ρ := Real.coe_toNNReal ρ hρ_pos.le
  have hρnn_pos : 0 < ρnn := Real.toNNReal_pos.mpr hρ_pos
  have hfin_sep : ∀ F : Finset Y, (F : Set Y) ⊆ E →
      IsSeparated ((2 * ρnn : ℝ≥0) : ℝ≥0∞) (F : Set Y) →
      (F.card : ℝ≥0∞) * ENNReal.ofReal (2 * ρ) ^ (τ : ℝ) ≤ 1 := by
    intro F hFE hF_sep
    let e : Fin F.card ≃ F := (Finset.equivFin F).symm
    let y : Fin F.card → Y := fun i ↦ (e i).1
    have hp : IsClosedBallPacking δ₀ E y (fun _ ↦ ρ) := by
      refine ⟨fun i ↦ hFE (e i).2, fun _ ↦ ⟨hρ_pos, hρ_le⟩,
        fun i j hij ↦ disjoint_left.mpr fun z hzi hzj ↦ ?_⟩
      rw [mem_closedBall] at hzi hzj
      have hy_ne : y i ≠ y j := (Subtype.val_injective.comp e.injective).ne hij
      have hsep_ij : ((2 * ρnn : ℝ≥0) : ℝ≥0∞) < edist (y i) (y j) :=
        hF_sep (e i).2 (e j).2 hy_ne
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, NNReal.coe_ofNat,
        hρnn_coe] at hsep_ij
      have h2ρ_pos : 0 < dist (y i) (y j) := by
        by_contra! hle; simp [ENNReal.ofReal_of_nonpos hle] at hsep_ij
      have h2ρ_lt := (ENNReal.ofReal_lt_ofReal_iff h2ρ_pos).mp hsep_ij
      have htri := dist_triangle (y i) z (y j)
      rw [dist_comm (y i) z] at htri; linarith
    have hsum : (F.card : ℝ≥0∞) * ENNReal.ofReal (2 * ρ) ^ (τ : ℝ) =
        ∑ _ : Fin F.card, ENNReal.ofReal (2 * ρ) ^ (τ : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (hsum ▸ le_packingPreMeasureAux_of_isClosedBallPacking hp).trans hM.le
  have h2ρ_pos : 0 < 2 * ρ := mul_pos two_pos hρ_pos
  have hp_ne_top : packingNumber (2 * ρnn) E ≠ ⊤ := by
    let B : ℕ := ⌊((2 * ρ) ^ (τ : ℝ))⁻¹⌋₊
    suffices hle_B : packingNumber (2 * ρnn) E ≤ B from
      (hle_B.trans_lt (ENat.natCast_lt_top B)).ne
    refine iSup₂_le fun S hSE ↦ iSup_le fun hS_sep ↦ ?_
    have hcard_le_B : ∀ F : Finset Y, (F : Set Y) ⊆ S → F.card ≤ B := fun F hFS ↦ by
      have hmul_le := hfin_sep F (hFS.trans hSE) (hS_sep.subset hFS)
      rw [ENNReal.ofReal_rpow_of_pos h2ρ_pos, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hmul_le
      refine Nat.le_floor ?_
      rw [inv_eq_one_div, le_div_iff₀ (Real.rpow_pos_of_pos h2ρ_pos _)]
      exact ENNReal.ofReal_le_one.mp hmul_le
    by_cases hS_fin : S.Finite
    · rw [hS_fin.encard_eq_coe_toFinset_card]
      exact Nat.cast_le.mpr (hcard_le_B hS_fin.toFinset (by simp))
    · obtain ⟨F, hFS, hFcard⟩ := Set.Infinite.exists_subset_card_eq hS_fin (B + 1)
      exact absurd (hFcard ▸ hcard_le_B F hFS) (by omega)
  have hC_fin : (maximalSeparatedSet (2 * ρnn) E).Finite :=
    Set.encard_ne_top_iff.mp (encard_maximalSeparatedSet hp_ne_top ▸ hp_ne_top)
  let F : Finset Y := hC_fin.toFinset
  have hFC : (F : Set Y) = maximalSeparatedSet (2 * ρnn) E := hC_fin.coe_toFinset
  have hF_cov : IsCover (2 * ρnn) E (F : Set Y) := hFC ▸ isCover_maximalSeparatedSet hp_ne_top
  refine ⟨F, ?_, hfin_sep F (hFC ▸ maximalSeparatedSet_subset)
    (hFC ▸ isSeparated_maximalSeparatedSet)⟩
  rw [isCover_iff_subset_iUnion_closedBall] at hF_cov
  intro y hy
  rcases mem_iUnion₂.mp (hF_cov hy) with ⟨z, hzF, hyz⟩
  exact mem_iUnion₂.mpr ⟨z, hzF, by simpa [NNReal.coe_mul, hρnn_coe] using hyz⟩

private lemma dimH_prod_le_of_dimH_lt_of_packingPreMeasure_lt_one {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] {A : Set X} {E : Set Y} {σ τ : ℝ≥0}
    (hσ : 0 < σ) (hA : dimH A < σ) (hE : packingPreMeasure (τ : ℝ) E < 1) :
    dimH (A ×ˢ E) ≤ ((σ + τ : ℝ≥0) : ℝ≥0∞) := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  borelize (X × Y)
  refine dimH_le_of_hausdorffMeasure_ne_top (d := σ + τ) ?_
  suffices h0 : μH[((σ + τ : ℝ≥0) : ℝ)] (A ×ˢ E) = 0 by rw [h0]; exact ENNReal.zero_ne_top
  obtain ⟨δ₀, hδ₀_pos, hM⟩ := packingPreMeasure_lt_iff.mp hE
  have hK_pos : 0 < (4 : ℝ) ^ (σ : ℝ) * (2 : ℝ) ^ (τ : ℝ) := by positivity
  let K : ℝ≥0∞ := ENNReal.ofReal ((4 : ℝ) ^ (σ : ℝ) * (2 : ℝ) ^ (τ : ℝ))
  have hK_ne_zero : K ≠ 0 := (ENNReal.ofReal_pos.mpr hK_pos).ne'
  have hK_ne_top : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcover_step : ∀ k : ℕ, ∃ (ι : Type _) (_ : Countable ι) (U : ι → Set (X × Y)),
      (∀ i, ediam (U i) ≤ ENNReal.ofReal (4 / (k + 1 : ℝ))) ∧
        A ×ˢ E ⊆ ⋃ i, U i ∧
        (∑' i, ediam (U i) ^ (((σ + τ : ℝ≥0) : ℝ))) ≤ (k + 1 : ℝ≥0∞)⁻¹ := by
    intro k
    let δk : ℝ := min δ₀ (1 / (k + 1 : ℝ))
    have hδk_pos : 0 < δk := lt_min hδ₀_pos (by positivity)
    let εk : ℝ≥0∞ := (k + 1 : ℝ≥0∞)⁻¹ / K
    have hεk_pos : 0 < εk :=
      ENNReal.div_pos (ENNReal.inv_ne_zero.mpr (by finiteness)) hK_ne_top
    have hεk_ne_top : εk ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.inv_ne_top.mpr (by positivity)) hK_ne_zero
    obtain ⟨c, r, hr, hAcov, hrsum⟩ :=
      exists_closedBall_cover_of_dimH_lt hAne hσ hA hδk_pos hεk_pos hεk_ne_top
    choose F hFcov hFcard using fun n ↦
      exists_finset_cover_of_packingPreMeasureAux_lt_one hM (hr n).1
        ((hr n).2.trans (min_le_left _ _))
    let ι := Σ n : ℕ, F n
    refine ⟨ι, inferInstance, fun p ↦ closedBall (c p.1, p.2.1) (2 * r p.1), ?_, ?_, ?_⟩
    · intro p
      refine (ediam_closedBall_le _ _).trans (ENNReal.ofReal_le_ofReal ?_)
      have hr_le : r p.1 ≤ 1 / (k + 1 : ℝ) := (hr p.1).2.trans (min_le_right _ _)
      calc 2 * (2 * r p.1) = 4 * r p.1 := by ring
        _ ≤ 4 * (1 / (k + 1 : ℝ)) := by gcongr
        _ = 4 / (k + 1 : ℝ) := by ring
    · rintro ⟨x, y⟩ ⟨hxA, hyE⟩
      obtain ⟨n, hxn⟩ := mem_iUnion.mp (hAcov hxA)
      have hxn' : dist x (c n) ≤ 2 * r n := by rw [mem_closedBall] at hxn; linarith [(hr n).1]
      rcases mem_iUnion₂.mp (hFcov n hyE) with ⟨z, hzF, hyz⟩
      refine mem_iUnion.mpr ⟨⟨n, ⟨z, hzF⟩⟩, ?_⟩
      rw [mem_closedBall, Prod.dist_eq]
      exact max_le hxn' (mem_closedBall.mp hyz)
    · rw [tsum_sigma']
      have hinner : ∀ n, (∑' y : F n,
            ediam (closedBall (c n, y.1) (2 * r n)) ^ (((σ + τ : ℝ≥0) : ℝ))) ≤
          K * ENNReal.ofReal (r n) ^ (σ : ℝ) := fun n ↦ by
        rw [tsum_fintype]
        have hrn_pos : 0 < r n := (hr n).1
        have hpow_le : ∀ y : F n,
            ediam (closedBall (c n, y.1) (2 * r n)) ^ (((σ + τ : ℝ≥0) : ℝ)) ≤
              ENNReal.ofReal (4 * r n) ^ (((σ + τ : ℝ≥0) : ℝ)) := fun _ ↦
          ENNReal.rpow_le_rpow
            ((ediam_closedBall_le _ _).trans_eq (by ring_nf)) (σ + τ).coe_nonneg
        refine (Finset.sum_le_sum fun y _ ↦ hpow_le y).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        have hsplit : ENNReal.ofReal (4 * r n) ^ (((σ + τ : ℝ≥0) : ℝ)) =
            K * ENNReal.ofReal (r n) ^ (σ : ℝ) * ENNReal.ofReal (2 * r n) ^ (τ : ℝ) := by
          dsimp [K]
          rw [ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos hrn_pos,
            ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          calc (4 * r n) ^ ((σ : ℝ) + (τ : ℝ))
              = (4 * r n) ^ (σ : ℝ) * (2 * (2 * r n)) ^ (τ : ℝ) := by
                rw [Real.rpow_add (by positivity)]; ring_nf
            _ = (4 : ℝ) ^ (σ : ℝ) * r n ^ (σ : ℝ) *
                  ((2 : ℝ) ^ (τ : ℝ) * (2 * r n) ^ (τ : ℝ)) := by
                rw [Real.mul_rpow (by norm_num) hrn_pos.le,
                  Real.mul_rpow zero_le_two (by positivity)]
            _ = (4 : ℝ) ^ (σ : ℝ) * (2 : ℝ) ^ (τ : ℝ) * r n ^ (σ : ℝ) *
                  (2 * r n) ^ (τ : ℝ) := by ring
        rw [hsplit]
        calc ((F n).card : ℝ≥0∞) *
              (K * ENNReal.ofReal (r n) ^ (σ : ℝ) * ENNReal.ofReal (2 * r n) ^ (τ : ℝ))
            = (K * ENNReal.ofReal (r n) ^ (σ : ℝ)) *
                (((F n).card : ℝ≥0∞) * ENNReal.ofReal (2 * r n) ^ (τ : ℝ)) := by ring
          _ ≤ (K * ENNReal.ofReal (r n) ^ (σ : ℝ)) * 1 := mul_le_mul_right (hFcard n) _
          _ = K * ENNReal.ofReal (r n) ^ (σ : ℝ) := mul_one _
      calc (∑' n, ∑' y : F n,
              ediam (closedBall (c n, y.1) (2 * r n)) ^ (((σ + τ : ℝ≥0) : ℝ)))
          ≤ ∑' n, K * ENNReal.ofReal (r n) ^ (σ : ℝ) := tsum_le_tsum hinner
        _ = K * ∑' n, ENNReal.ofReal (r n) ^ (σ : ℝ) := ENNReal.tsum_mul_left
        _ ≤ K * εk := mul_le_mul_right hrsum K
        _ = (k + 1 : ℝ≥0∞)⁻¹ := ENNReal.mul_div_cancel hK_ne_zero hK_ne_top
  choose ι hι U hUdiam hUcov hUsum using hcover_step
  have : ∀ k, Countable (ι k) := hι
  have hrad0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (4 / (k + 1 : ℝ))) atTop (𝓝 0) := by
    have hreal : Tendsto (fun k : ℕ ↦ 4 * (1 / (k + 1 : ℝ))) atTop (𝓝 (4 * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 4
    simp only [mul_one_div, mul_zero] at hreal
    simpa using ENNReal.tendsto_ofReal hreal
  have hinv0 : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  refine le_antisymm ?_ zero_le
  calc μH[((σ + τ : ℝ≥0) : ℝ)] (A ×ˢ E)
      ≤ liminf (fun k : ℕ ↦ ∑' i : ι k, ediam (U k i) ^ (((σ + τ : ℝ≥0) : ℝ))) atTop :=
        Measure.hausdorffMeasure_le_liminf_tsum _ _ _ hrad0 U
          (Eventually.of_forall hUdiam) (Eventually.of_forall hUcov)
    _ ≤ liminf (fun k : ℕ ↦ (k + 1 : ℝ≥0∞)⁻¹) atTop :=
        liminf_le_liminf (Eventually.of_forall hUsum)
    _ = 0 := hinv0.liminf_eq

/-- Coordinate swap preserves the Hausdorff dimension of a Cartesian product:
$\dim_{\mathrm{H}}(A \times B) = \dim_{\mathrm{H}}(B \times A)$. -/
theorem dimH_prod_symm {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (A : Set X) (B : Set Y) :
    dimH (A ×ˢ B) = dimH (B ×ˢ A) := by
  have hiso : Isometry (Prod.swap : Y × X → X × Y) :=
    Isometry.of_dist_eq fun p q ↦ by simp [Prod.dist_eq, max_comm]
  rw [← Set.image_swap_prod B A, hiso.dimH_image]

/-- **Tricot's Product Dimension Upper Bound (Right Packing Form)**: for any subsets $A \subseteq X$
and $B \subseteq Y$ of metric spaces $X$ and $Y$,
$\dim_{\mathrm{H}}(A \times B) \le \dim_{\mathrm{H}}(A) + \dim_{\mathrm{P}}(B)$. -/
theorem dimH_prod_le_dimH_add_packingDim {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (A : Set X) (B : Set Y) :
    dimH (A ×ˢ B) ≤ dimH A + packingDim B := by
  by_contra! hlt
  obtain ⟨u, hu_gt, hu_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have hA_top : dimH A ≠ ⊤ := (le_self_add.trans_lt hu_gt).ne_top
  have hB_top : packingDim B ≠ ⊤ := (le_add_self.trans_lt hu_gt).ne_top
  let a₀ : ℝ≥0 := (dimH A).toNNReal
  let b₀ : ℝ≥0 := (packingDim B).toNNReal
  have ha₀ : (a₀ : ℝ≥0∞) = dimH A := ENNReal.coe_toNNReal hA_top
  have hb₀ : (b₀ : ℝ≥0∞) = packingDim B := ENNReal.coe_toNNReal hB_top
  have hab_lt : a₀ + b₀ < u := by
    exact_mod_cast (by rwa [ENNReal.coe_add, ha₀, hb₀] : ((a₀ + b₀ : ℝ≥0) : ℝ≥0∞) < u)
  let ε : ℝ≥0 := (u - (a₀ + b₀)) / 2
  have hε_pos : 0 < ε := by
    rw [← NNReal.coe_lt_coe]
    have hab_real : (a₀ : ℝ) + (b₀ : ℝ) < (u : ℝ) := by exact_mod_cast hab_lt
    simp only [ε, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_sub hab_lt.le, NNReal.coe_add,
      NNReal.coe_zero]
    linarith
  let σ : ℝ≥0 := a₀ + ε
  let τ : ℝ≥0 := b₀ + ε
  have hσ_pos : 0 < σ := lt_of_lt_of_le hε_pos le_add_self
  have hA_lt : dimH A < σ := by rw [← ha₀, ENNReal.coe_lt_coe]; exact lt_add_of_pos_right a₀ hε_pos
  have hB_lt : packingDim B < τ := by
    rw [← hb₀, ENNReal.coe_lt_coe]; exact lt_add_of_pos_right b₀ hε_pos
  have hστ_eq : σ + τ = u := by
    ext; simp only [σ, τ, ε, NNReal.coe_add, NNReal.coe_div, NNReal.coe_ofNat,
      NNReal.coe_sub hab_lt.le]; ring
  obtain ⟨E, hBE, hE_sum⟩ :
      ∃ E : ℕ → Set Y, B ⊆ ⋃ m, E m ∧ (∑' m, packingPreMeasure (τ : ℝ) (E m)) < 1 := by
    simpa only [packingOuterMeasure_apply, iInf_lt_iff, exists_prop] using
      (show packingOuterMeasure (τ : ℝ) B < 1 by simp [packingOuterMeasure_of_packingDim_lt hB_lt])
  have hsub : A ×ˢ B ⊆ ⋃ m, A ×ˢ E m := fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ by
    obtain ⟨m, hym⟩ := mem_iUnion.mp (hBE hy); exact mem_iUnion.mpr ⟨m, hx, hym⟩
  have hle_u : dimH (A ×ˢ B) ≤ (u : ℝ≥0∞) := by
    calc dimH (A ×ˢ B)
        ≤ dimH (⋃ m, A ×ˢ E m) := dimH_mono hsub
      _ = ⨆ m, dimH (A ×ˢ E m) := dimH_iUnion _
      _ ≤ ((σ + τ : ℝ≥0) : ℝ≥0∞) := iSup_le fun m ↦
          dimH_prod_le_of_dimH_lt_of_packingPreMeasure_lt_one hσ_pos hA_lt
            ((le_tsum (fun k ↦ packingPreMeasure (τ : ℝ) (E k)) m).trans_lt hE_sum)
      _ = (u : ℝ≥0∞) := by rw [hστ_eq]
  exact hu_lt.not_ge hle_u

/-- **Tricot's Product Dimension Upper Bound (Left Packing Form)**: for any subsets $A \subseteq X$
and $B \subseteq Y$ of metric spaces $X$ and $Y$,
$\dim_{\mathrm{H}}(A \times B) \le \dim_{\mathrm{P}}(A) + \dim_{\mathrm{H}}(B)$. -/
theorem dimH_prod_le_packingDim_add_dimH {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (A : Set X) (B : Set Y) :
    dimH (A ×ˢ B) ≤ packingDim A + dimH B := by
  rw [dimH_prod_symm A B, add_comm]
  exact dimH_prod_le_dimH_add_packingDim B A

/-- **Tricot's Combined Product Dimension Upper Bound**: for any subsets $A \subseteq X$ and
$B \subseteq Y$ of metric spaces $X$ and $Y$,
$\dim_{\mathrm{H}}(A \times B) \le
\min\bigl(\dim_{\mathrm{P}}(A) + \dim_{\mathrm{H}}(B),\,
\dim_{\mathrm{H}}(A) + \dim_{\mathrm{P}}(B)\bigr)$. -/
theorem dimH_prod_le_min_packingDim {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (A : Set X) (B : Set Y) :
    dimH (A ×ˢ B) ≤ min (packingDim A + dimH B) (dimH A + packingDim B) :=
  le_min (dimH_prod_le_packingDim_add_dimH A B) (dimH_prod_le_dimH_add_packingDim A B)

end TricotUpperBounds

end Metric

/-! ### 2. Marstrand–Frostman Product Dimension Lower Bounds -/

namespace MeasureTheory

section FrostmanProduct

/-- The product `μ.prod ν` of an `(α, C₁, r₁)`-Frostman measure `μ` and an `SFinite`
`(β, C₂, r₂)`-Frostman measure `ν` with `0 ≤ α` and `0 ≤ β` is an
`(α + β, C₁ * C₂, min r₁ r₂)`-Frostman measure on `X × Y`. -/
theorem IsFrostmanMeasure.prod_maxMetric {X Y : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [PseudoEMetricSpace Y] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {C₁ r₁ C₂ r₂ : ℝ≥0∞}
    (hμ : IsFrostmanMeasure μ α C₁ r₁) (hν : IsFrostmanMeasure ν β C₂ r₂) :
    IsFrostmanMeasure (μ.prod ν) (α + β) (C₁ * C₂) (min r₁ r₂) := by
  refine ⟨lt_min hμ.r₀_pos hν.r₀_pos, ENNReal.mul_ne_top hμ.const_ne_top hν.const_ne_top,
    fun p r hr ↦ ?_⟩
  have hball : closedEBall p r = closedEBall p.1 r ×ˢ closedEBall p.2 r := by
    ext q
    simp only [mem_closedEBall, mem_prod, Prod.edist_eq, max_le_iff]
  have hrpow : r ^ α * r ^ β = r ^ (α + β) := by
    rcases eq_or_ne r 0 with rfl | hr0
    · rcases hα.eq_or_lt with rfl | hα_pos
      · simp
      · simp [ENNReal.zero_rpow_of_pos hα_pos,
          ENNReal.zero_rpow_of_pos (add_pos_of_pos_of_nonneg hα_pos hβ)]
    · rcases eq_or_ne r ⊤ with rfl | hrtop
      · rcases hα.eq_or_lt with rfl | hα_pos
        · simp
        · rcases hβ.eq_or_lt with rfl | hβ_pos
          · simp
          · simp [ENNReal.top_rpow_of_pos hα_pos, ENNReal.top_rpow_of_pos hβ_pos,
              ENNReal.top_rpow_of_pos (add_pos hα_pos hβ_pos)]
      · exact (ENNReal.rpow_add α β hr0 hrtop).symm
  rw [hball, Measure.prod_prod]
  calc μ (closedEBall p.1 r) * ν (closedEBall p.2 r)
      ≤ (C₁ * r ^ α) * (C₂ * r ^ β) :=
        mul_le_mul' (hμ.measure_closedEBall_le p.1 (hr.trans (min_le_left _ _)))
          (hν.measure_closedEBall_le p.2 (hr.trans (min_le_right _ _)))
    _ = (C₁ * C₂) * (r ^ α * r ^ β) := by ring
    _ = (C₁ * C₂) * r ^ (α + β) := by rw [hrpow]

/-- If `μ` is an `(α, C₁, r₁)`-Frostman measure on a Borel metric space `X` with `μ A ≠ 0` and
`ν` is an `SFinite` `(β, C₂, r₂)`-Frostman measure on a Borel metric space `Y` with `ν B ≠ 0`
(`0 ≤ α`, `0 ≤ β`), and at least one of `X` or `Y` is second-countable, then
`ENNReal.ofReal (α + β) ≤ dimH (A ×ˢ B)`. -/
theorem ofReal_add_le_dimH_prod_of_isFrostmanMeasure {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopologyEither X Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {C₁ r₁ C₂ r₂ : ℝ≥0∞} (hμ : IsFrostmanMeasure μ α C₁ r₁)
    (hν : IsFrostmanMeasure ν β C₂ r₂) {A : Set X} {B : Set Y}
    (hμA : μ A ≠ 0) (hνB : ν B ≠ 0) :
    ENNReal.ofReal (α + β) ≤ dimH (A ×ˢ B) := by
  refine (hμ.prod_maxMetric hα hβ hν).ofReal_le_dimH ?_
  rw [Measure.prod_prod]
  exact mul_ne_zero hμA hνB

end FrostmanProduct

end MeasureTheory

namespace Metric

section MarstrandFrostmanLowerBounds

private lemma add_le_dimH_prod_of_forall_frostman {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopologyEither X Y]
    {A : Set X} {B : Set Y} {d₁ d₂ : ℝ≥0∞}
    (hX : ∀ α : ℝ≥0, (α = 0 ∨ (α : ℝ≥0∞) < d₁) →
      ∃ (μ : Measure X) (C : ℝ≥0∞), IsFiniteMeasure μ ∧ μ A ≠ 0 ∧
        IsFrostmanMeasure μ (α : ℝ) C ⊤)
    (hY : ∀ β : ℝ≥0, (β = 0 ∨ (β : ℝ≥0∞) < d₂) →
      ∃ (ν : Measure Y) (C : ℝ≥0∞), IsFiniteMeasure ν ∧ ν B ≠ 0 ∧
        IsFrostmanMeasure ν (β : ℝ) C ⊤) :
    d₁ + d₂ ≤ dimH (A ×ˢ B) := by
  have hpair : ∀ (α β : ℝ≥0), (α = 0 ∨ (α : ℝ≥0∞) < d₁) → (β = 0 ∨ (β : ℝ≥0∞) < d₂) →
      (α : ℝ≥0∞) + (β : ℝ≥0∞) ≤ dimH (A ×ˢ B) := by
    intro α β hα hβ
    obtain ⟨μ, C₁, _, hμA, hμ⟩ := hX α hα
    obtain ⟨ν, C₂, hν_fin, hνB, hν⟩ := hY β hβ
    have hle := ofReal_add_le_dimH_prod_of_isFrostmanMeasure α.coe_nonneg β.coe_nonneg
      hμ hν hμA hνB
    rwa [ENNReal.ofReal_add α.coe_nonneg β.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_coe_nnreal] at hle
  by_contra! hlt
  have hc_top : dimH (A ×ˢ B) ≠ ⊤ := hlt.ne_top
  let c₀ : ℝ≥0 := (dimH (A ×ˢ B)).toNNReal
  have hc₀ : (c₀ : ℝ≥0∞) = dimH (A ×ˢ B) := ENNReal.coe_toNNReal hc_top
  rcases eq_or_ne d₁ 0 with rfl | hd₁_ne0
  · rw [zero_add] at hlt
    obtain ⟨β, hc_lt, hβ_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    exact hc_lt.not_ge (by simpa using hpair 0 β (Or.inl rfl) (Or.inr hβ_lt))
  rcases eq_or_ne d₂ 0 with rfl | hd₂_ne0
  · rw [add_zero] at hlt
    obtain ⟨α, hc_lt, hα_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    exact hc_lt.not_ge (by simpa using hpair α 0 (Or.inr hα_lt) (Or.inl rfl))
  rcases eq_or_ne d₁ ⊤ with rfl | hd₁_top
  · have hlt_top : ((c₀ + 1 : ℝ≥0) : ℝ≥0∞) < ⊤ := ENNReal.coe_lt_top
    have hle := hpair (c₀ + 1) 0 (Or.inr hlt_top) (Or.inl rfl)
    rw [ENNReal.coe_zero, add_zero, ← hc₀, ENNReal.coe_le_coe] at hle
    exact (lt_add_one c₀).not_ge hle
  rcases eq_or_ne d₂ ⊤ with rfl | hd₂_top
  · have hlt_top : ((c₀ + 1 : ℝ≥0) : ℝ≥0∞) < ⊤ := ENNReal.coe_lt_top
    have hle := hpair 0 (c₀ + 1) (Or.inl rfl) (Or.inr hlt_top)
    rw [ENNReal.coe_zero, zero_add, ← hc₀, ENNReal.coe_le_coe] at hle
    exact (lt_add_one c₀).not_ge hle
  let a₀ : ℝ≥0 := d₁.toNNReal
  let b₀ : ℝ≥0 := d₂.toNNReal
  have ha₀ : (a₀ : ℝ≥0∞) = d₁ := ENNReal.coe_toNNReal hd₁_top
  have hb₀ : (b₀ : ℝ≥0∞) = d₂ := ENNReal.coe_toNNReal hd₂_top
  have ha₀_pos : (0 : ℝ) < a₀ := NNReal.coe_pos.mpr (ENNReal.toNNReal_pos hd₁_ne0 hd₁_top)
  have hb₀_pos : (0 : ℝ) < b₀ := NNReal.coe_pos.mpr (ENNReal.toNNReal_pos hd₂_ne0 hd₂_top)
  have hc_lt_ab : c₀ < a₀ + b₀ := by
    exact_mod_cast
      (by rwa [hc₀, ENNReal.coe_add, ha₀, hb₀] : (c₀ : ℝ≥0∞) < ((a₀ + b₀ : ℝ≥0) : ℝ≥0∞))
  have hc_real : (c₀ : ℝ) < (a₀ : ℝ) + (b₀ : ℝ) := by exact_mod_cast hc_lt_ab
  let δ_real : ℝ := min (min ((a₀ : ℝ) / 2) ((b₀ : ℝ) / 2)) (((a₀ : ℝ) + (b₀ : ℝ) - (c₀ : ℝ)) / 3)
  have hδ_real_pos : 0 < δ_real := by
    dsimp [δ_real]
    refine lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  let δ : ℝ≥0 := Real.toNNReal δ_real
  have hδ_coe : (δ : ℝ) = δ_real := Real.coe_toNNReal _ hδ_real_pos.le
  have hδ_le_a : δ ≤ a₀ := by
    rw [← NNReal.coe_le_coe, hδ_coe]
    exact ((min_le_left _ _).trans (min_le_left _ _)).trans (by linarith)
  have hδ_le_b : δ ≤ b₀ := by
    rw [← NNReal.coe_le_coe, hδ_coe]
    exact ((min_le_left _ _).trans (min_le_right _ _)).trans (by linarith)
  let α : ℝ≥0 := a₀ - δ
  let β : ℝ≥0 := b₀ - δ
  have hα_lt : (α : ℝ≥0∞) < d₁ := by
    rw [← ha₀, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_sub hδ_le_a, hδ_coe]
    linarith
  have hβ_lt : (β : ℝ≥0∞) < d₂ := by
    rw [← hb₀, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_sub hδ_le_b, hδ_coe]
    linarith
  have hle := hpair α β (Or.inr hα_lt) (Or.inr hβ_lt)
  rw [← hc₀, ← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hle
  simp only [α, β, NNReal.coe_add, NNReal.coe_sub hδ_le_a, NNReal.coe_sub hδ_le_b,
    hδ_coe] at hle
  have hδ_le3 : δ_real ≤ ((a₀ : ℝ) + (b₀ : ℝ) - (c₀ : ℝ)) / 3 := min_le_right _ _
  linarith

private lemma exists_frostman_euclidean {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : AnalyticSet A) (hAne : A.Nonempty) (α : ℝ≥0)
    (hα : α = 0 ∨ (α : ℝ≥0∞) < dimH A) :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin d))) (C : ℝ≥0∞),
      IsFiniteMeasure μ ∧ μ A ≠ 0 ∧ IsFrostmanMeasure μ (α : ℝ) C ⊤ := by
  rcases hα with rfl | hlt
  · obtain ⟨x₀, hx₀⟩ := hAne
    refine ⟨Measure.dirac x₀, 1, inferInstance, ?_, ENNReal.zero_lt_top, ENNReal.one_ne_top,
      fun x r _ ↦ ?_⟩
    · have h1 : (1 : ℝ≥0∞) ≤ Measure.dirac x₀ A := by
        calc (1 : ℝ≥0∞) = Measure.dirac x₀ {x₀} :=
              (Measure.dirac_apply_of_mem (mem_singleton x₀)).symm
          _ ≤ Measure.dirac x₀ A := measure_mono (singleton_subset_iff.mpr hx₀)
      exact (zero_lt_one.trans_le h1).ne'
    · rw [NNReal.coe_zero, ENNReal.rpow_zero, mul_one]
      exact (measure_mono (subset_univ _)).trans_eq (by simp)
  · have hpos : 0 < μH[(α : ℝ)] A := by
      rw [hausdorffMeasure_of_lt_dimH hlt]
      exact ENNReal.zero_lt_top
    obtain ⟨μ, C, hfin, _, hμA, hμ⟩ := exists_frostmanMeasure_of_analyticSet α.coe_nonneg hA hpos
    exact ⟨μ, C, hfin, hμA.ne', hμ⟩

private lemma exists_frostman_of_isometry_measurableEmbedding {X : Type*}
    [MetricSpace X] [MeasurableSpace X]
    {d : ℕ} {φ : X → EuclideanSpace ℝ (Fin d)} (hφ_iso : Isometry φ)
    (hφ_emb : MeasurableEmbedding φ) {A : Set X} (hA : AnalyticSet A) (hAne : A.Nonempty)
    (α : ℝ≥0) (hα : α = 0 ∨ (α : ℝ≥0∞) < dimH A) :
    ∃ (μ : Measure X) (C : ℝ≥0∞),
      IsFiniteMeasure μ ∧ μ A ≠ 0 ∧ IsFrostmanMeasure μ (α : ℝ) C ⊤ := by
  have hφA_an : AnalyticSet (φ '' A) := hA.image_of_continuous hφ_iso.continuous
  have hφA_ne : (φ '' A).Nonempty := hAne.image φ
  have hα' : α = 0 ∨ (α : ℝ≥0∞) < dimH (φ '' A) := by rwa [hφ_iso.dimH_image]
  obtain ⟨ν, C, hν_fin, hνA, hν⟩ := exists_frostman_euclidean hφA_an hφA_ne α hα'
  let μ : Measure X := Measure.comap φ ν
  have hμ_apply : ∀ S : Set X, μ S = ν (φ '' S) := hφ_emb.comap_apply ν
  have hμ_fin : IsFiniteMeasure μ :=
    ⟨by rw [hμ_apply]; exact (measure_mono (subset_univ _)).trans_lt (measure_lt_top ν univ)⟩
  refine ⟨μ, C, hμ_fin, by rwa [hμ_apply], ENNReal.zero_lt_top, hν.const_ne_top, fun x r _ ↦ ?_⟩
  rw [hμ_apply]
  have hsub : φ '' closedEBall x r ⊆ closedEBall (φ x) r := by
    rintro _ ⟨y, hy, rfl⟩
    simpa [mem_closedEBall, hφ_iso.edist_eq] using hy
  exact (measure_mono hsub).trans (hν.measure_closedEBall_le (φ x) le_top)

private noncomputable def realIsometryEquivEuclideanOne : ℝ ≃ᵢ EuclideanSpace ℝ (Fin 1) where
  toFun t := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i; rfl
  isometry_toFun := Isometry.of_dist_eq fun s t ↦ by
    rw [EuclideanSpace.dist_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Real.sqrt_sq_eq_abs]
    exact abs_of_nonneg dist_nonneg

private lemma isClosedEmbedding_nnreal_toReal :
    Topology.IsClosedEmbedding (NNReal.toReal : ℝ≥0 → ℝ) :=
  ⟨NNReal.isometry_coe.isEmbedding, by
    have hrng : range (NNReal.toReal : ℝ≥0 → ℝ) = Ici (0 : ℝ) := by
      ext x
      exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ t.coe_nonneg, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
    exact hrng ▸ isClosed_Ici⟩

private lemma isometry_nnreal_to_euclideanOne :
    Isometry (realIsometryEquivEuclideanOne ∘ (NNReal.toReal : ℝ≥0 → ℝ)) :=
  realIsometryEquivEuclideanOne.isometry.comp NNReal.isometry_coe

private lemma measurableEmbedding_nnreal_to_euclideanOne :
    MeasurableEmbedding (realIsometryEquivEuclideanOne ∘ (NNReal.toReal : ℝ≥0 → ℝ)) :=
  realIsometryEquivEuclideanOne.toHomeomorph.measurableEmbedding.comp
    isClosedEmbedding_nnreal_toReal.measurableEmbedding

/-- **Marstrand–Frostman Product Dimension Lower Bound (Analytic Sets)**: for nonempty analytic
subsets $A \subseteq \mathbb{R}^m$ and $B \subseteq \mathbb{R}^n$,
$\dim_{\mathrm{H}}(A) + \dim_{\mathrm{H}}(B) \le \dim_{\mathrm{H}}(A \times B)$. -/
theorem dimH_add_dimH_le_dimH_prod_euclidean {m n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin m))} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : AnalyticSet A) (hB : AnalyticSet B) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    dimH A + dimH B ≤ dimH (A ×ˢ B) :=
  add_le_dimH_prod_of_forall_frostman
    (exists_frostman_euclidean hA hAne) (exists_frostman_euclidean hB hBne)

/-- **Marstrand–Frostman Product Dimension Lower Bound (Borel Sets)**: for nonempty Borel
measurable subsets $A \subseteq \mathbb{R}^m$ and $B \subseteq \mathbb{R}^n$,
$\dim_{\mathrm{H}}(A) + \dim_{\mathrm{H}}(B) \le \dim_{\mathrm{H}}(A \times B)$. -/
theorem dimH_add_dimH_le_dimH_prod_euclidean_of_measurableSet {m n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin m))} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    dimH A + dimH B ≤ dimH (A ×ˢ B) :=
  dimH_add_dimH_le_dimH_prod_euclidean hA.analyticSet hB.analyticSet hAne hBne

/-- Product Hausdorff dimension equality on $\mathbb{R}^m \times \mathbb{R}^n$ when $A$ has equal
Hausdorff and packing dimensions ($\dim_{\mathrm{H}}(A) = \dim_{\mathrm{P}}(A)$). -/
theorem dimH_prod_euclidean_eq_of_dimH_eq_packingDim_left {m n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin m))} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hEq : dimH A = packingDim A) :
    dimH (A ×ˢ B) = dimH A + dimH B :=
  le_antisymm ((dimH_prod_le_packingDim_add_dimH A B).trans_eq (by rw [← hEq]))
    (dimH_add_dimH_le_dimH_prod_euclidean_of_measurableSet hA hB hAne hBne)

/-- Product Hausdorff dimension equality on $\mathbb{R}^m \times \mathbb{R}^n$ when $B$ has equal
Hausdorff and packing dimensions ($\dim_{\mathrm{H}}(B) = \dim_{\mathrm{P}}(B)$). -/
theorem dimH_prod_euclidean_eq_of_dimH_eq_packingDim_right {m n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin m))} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hEq : dimH B = packingDim B) :
    dimH (A ×ˢ B) = dimH A + dimH B :=
  le_antisymm ((dimH_prod_le_dimH_add_packingDim A B).trans_eq (by rw [← hEq]))
    (dimH_add_dimH_le_dimH_prod_euclidean_of_measurableSet hA hB hAne hBne)

/-- Marstrand–Frostman product lower bound for nonempty analytic subsets $A \subseteq \mathbb{R}$
and $B \subseteq \mathbb{R}^d$. -/
theorem dimH_add_dimH_le_dimH_prod_real_euclidean {d : ℕ}
    {A : Set ℝ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : AnalyticSet A) (hB : AnalyticSet B) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    dimH A + dimH B ≤ dimH (A ×ˢ B) :=
  add_le_dimH_prod_of_forall_frostman
    (exists_frostman_of_isometry_measurableEmbedding realIsometryEquivEuclideanOne.isometry
      realIsometryEquivEuclideanOne.toHomeomorph.measurableEmbedding hA hAne)
    (exists_frostman_euclidean hB hBne)

/-- Marstrand–Frostman product lower bound for nonempty Borel measurable subsets
$A \subseteq \mathbb{R}$ and $B \subseteq \mathbb{R}^d$. -/
theorem dimH_add_dimH_le_dimH_prod_real_euclidean_of_measurableSet {d : ℕ}
    {A : Set ℝ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    dimH A + dimH B ≤ dimH (A ×ˢ B) :=
  dimH_add_dimH_le_dimH_prod_real_euclidean hA.analyticSet hB.analyticSet hAne hBne

/-- Marstrand–Frostman product lower bound for nonempty analytic subsets
$A \subseteq \mathbb{R}_{\ge 0}$ and $B \subseteq \mathbb{R}^d$. -/
theorem dimH_add_dimH_le_dimH_prod_nnreal_euclidean {d : ℕ}
    {A : Set ℝ≥0} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : AnalyticSet A) (hB : AnalyticSet B) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    dimH A + dimH B ≤ dimH (A ×ˢ B) :=
  add_le_dimH_prod_of_forall_frostman
    (exists_frostman_of_isometry_measurableEmbedding isometry_nnreal_to_euclideanOne
      measurableEmbedding_nnreal_to_euclideanOne hA hAne)
    (exists_frostman_euclidean hB hBne)

/-- Marstrand–Frostman product lower bound for nonempty Borel measurable subsets
$A \subseteq \mathbb{R}_{\ge 0}$ and $B \subseteq \mathbb{R}^d$. -/
theorem dimH_add_dimH_le_dimH_prod_nnreal_euclidean_of_measurableSet {d : ℕ}
    {A : Set ℝ≥0} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    dimH A + dimH B ≤ dimH (A ×ˢ B) :=
  dimH_add_dimH_le_dimH_prod_nnreal_euclidean hA.analyticSet hB.analyticSet hAne hBne

end MarstrandFrostmanLowerBounds

end Metric

/-! ### 3. Snowflaked Metric Spaces (`Metric.Snowflaking`) and Dimension Scaling -/

namespace Metric.Snowflaking

section MeasurableAndHolder

/-- `Snowflaking.toSnowflaking` is a Borel measurable embedding whenever the target `Snowflaking`
carries a Borel measurable structure. -/
theorem measurableEmbedding_toSnowflaking {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (H : ℝ) (hH₀ : 0 < H) (hH₁ : H ≤ 1)
    [MeasurableSpace (Snowflaking X H hH₀ hH₁)] [BorelSpace (Snowflaking X H hH₀ hH₁)] :
    MeasurableEmbedding (toSnowflaking : X → Snowflaking X H hH₀ hH₁) :=
  (homeomorph (X := X) (α := H) (hα₀ := hH₀) (hα₁ := hH₁)).symm.measurableEmbedding

/-- Under Borel measurable structures on `X` and `Metric.Snowflaking X H hH₀ hH₁`, image
measurability under `Snowflaking.toSnowflaking` coincides with measurability in `X`. -/
@[simp]
theorem measurableSet_image_toSnowflaking_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {H : ℝ} (hH₀ : 0 < H) (hH₁ : H ≤ 1)
    [MeasurableSpace (Snowflaking X H hH₀ hH₁)] [BorelSpace (Snowflaking X H hH₀ hH₁)]
    {S : Set X} :
    MeasurableSet (toSnowflaking '' S : Set (Snowflaking X H hH₀ hH₁)) ↔ MeasurableSet S :=
  (measurableEmbedding_toSnowflaking H hH₀ hH₁).measurableSet_image

/-- The canonical map `Snowflaking.toSnowflaking : X → Metric.Snowflaking X H hH₀ hH₁` is
`1`-Hölder with exponent `H`. -/
theorem holderWith_one_toSnowflaking {X : Type*} [PseudoEMetricSpace X] {H : ℝ}
    (hH₀ : 0 < H) (hH₁ : H ≤ 1) :
    HolderWith 1 (Real.toNNReal H) (toSnowflaking : X → Snowflaking X H hH₀ hH₁) := fun x y ↦ by
  rw [ENNReal.coe_one, one_mul, edist_toSnowflaking_toSnowflaking, Real.coe_toNNReal H hH₀.le]

end MeasurableAndHolder

end Metric.Snowflaking

namespace MeasureTheory

section SnowflakeMeasureScaling

private lemma ennreal_rpow_mul_of_pos {H : ℝ} (hH : 0 < H) (x : ℝ≥0∞) (s : ℝ) :
    (x ^ H) ^ s = x ^ (s * H) := by
  rw [mul_comm s H]
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [ENNReal.zero_rpow_of_pos hH]
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · rw [ENNReal.zero_rpow_of_neg hs, ENNReal.zero_rpow_of_neg (mul_neg_of_pos_of_neg hH hs)]
    · simp
    · rw [ENNReal.zero_rpow_of_pos hs, ENNReal.zero_rpow_of_pos (mul_pos hH hs)]
  · rcases eq_or_ne x ⊤ with rfl | hxtop
    · rw [ENNReal.top_rpow_of_pos hH]
      rcases lt_trichotomy s 0 with hs | rfl | hs
      · rw [ENNReal.top_rpow_of_neg hs, ENNReal.top_rpow_of_neg (mul_neg_of_pos_of_neg hH hs)]
      · simp
      · rw [ENNReal.top_rpow_of_pos hs, ENNReal.top_rpow_of_pos (mul_pos hH hs)]
    · exact (ENNReal.rpow_mul x H s).symm

/-- Exact Hausdorff measure rescaling under `Snowflaking.toSnowflaking`: for any `0 < H ≤ 1`,
any exponent `s : ℝ`, and any subset `S ⊆ X` of a Borel metric space `X` (with Borel structure
on `Metric.Snowflaking X H hH₀ hH₁`),
$\mathcal{H}^s(\mathrm{toSnowflaking}(S)) = \mathcal{H}^{s H}(S)$. -/
theorem hausdorffMeasure_image_toSnowflaking {X : Type*} {H : ℝ} (hH₀ : 0 < H) (hH₁ : H ≤ 1)
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (Metric.Snowflaking X H hH₀ hH₁)]
    [BorelSpace (Metric.Snowflaking X H hH₀ hH₁)] (s : ℝ) (S : Set X) :
    μH[s] (Metric.Snowflaking.toSnowflaking '' S : Set (Metric.Snowflaking X H hH₀ hH₁)) =
      μH[s * H] S := by
  let e : X ≃ Metric.Snowflaking X H hH₀ hH₁ := Metric.Snowflaking.toSnowflaking
  let o := ENNReal.orderIsoRpow H hH₀
  rw [Measure.hausdorffMeasure_apply, Measure.hausdorffMeasure_apply]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun r hr ↦ ?_
    have hr' : 0 < o.symm r := by
      change ⊥ < o.symm r
      rw [← o.symm.map_bot]
      exact o.symm.lt_iff_lt.mpr hr
    let g₁ : ℝ≥0∞ → ℝ≥0∞ := fun ρ ↦
      ⨅ (t : ℕ → Set X) (_ : S ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ ρ),
        ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (s * H)
    refine le_trans ?_ (le_iSup₂ (f := fun ρ (_ : 0 < ρ) ↦ g₁ ρ) (o.symm r) hr')
    dsimp only [g₁]
    refine le_iInf₂ fun u hSu ↦ le_iInf fun hudiam ↦ ?_
    have hcov' : (Metric.Snowflaking.toSnowflaking '' S : Set (Metric.Snowflaking X H hH₀ hH₁)) ⊆
        ⋃ n, Metric.Snowflaking.toSnowflaking '' u n := by
      rw [← image_iUnion]
      exact image_mono hSu
    have hdiam' : ∀ n,
        ediam (Metric.Snowflaking.toSnowflaking '' u n : Set (Metric.Snowflaking X H hH₀ hH₁)) ≤
          r := by
      intro n
      rw [Metric.Snowflaking.ediam_image_toSnowflaking]
      exact o.le_symm_apply.mp (hudiam n)
    refine (iInf₂_le (fun n ↦ (Metric.Snowflaking.toSnowflaking '' u n :
        Set (Metric.Snowflaking X H hH₀ hH₁))) hcov').trans ((iInf_le _ hdiam').trans ?_)
    refine tsum_le_tsum fun n ↦ ?_
    rw [Metric.Snowflaking.ediam_image_toSnowflaking, ennreal_rpow_mul_of_pos hH₀]
    rcases (u n).eq_empty_or_nonempty with he | hne
    · simp [he]
    · simp [hne]
  · refine iSup₂_le fun r' hr' ↦ ?_
    have hr : 0 < o r' := by
      change ⊥ < o r'
      rw [← o.map_bot]
      exact o.lt_iff_lt.mpr hr'
    let g₂ : ℝ≥0∞ → ℝ≥0∞ := fun ρ ↦
      ⨅ (t : ℕ → Set (Metric.Snowflaking X H hH₀ hH₁))
        (_ : (Metric.Snowflaking.toSnowflaking '' S : Set (Metric.Snowflaking X H hH₀ hH₁)) ⊆
          ⋃ n, t n)
        (_ : ∀ n, ediam (t n) ≤ ρ),
        ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ s
    refine le_trans ?_ (le_iSup₂ (f := fun ρ (_ : 0 < ρ) ↦ g₂ ρ) (o r') hr)
    dsimp only [g₂]
    refine le_iInf₂ fun t hSt ↦ le_iInf fun htdiam ↦ ?_
    let u : ℕ → Set X := fun n ↦ Metric.Snowflaking.toSnowflaking ⁻¹' t n
    have htu : ∀ n,
        (Metric.Snowflaking.toSnowflaking '' u n : Set (Metric.Snowflaking X H hH₀ hH₁)) =
          t n := fun n ↦ e.image_preimage (t n)
    have hSu : S ⊆ ⋃ n, u n := by
      intro x hx
      obtain ⟨n, hxn⟩ := mem_iUnion.mp (hSt (mem_image_of_mem _ hx))
      exact mem_iUnion.mpr ⟨n, hxn⟩
    have hudiam : ∀ n, ediam (u n) ≤ r' := by
      intro n
      have hd := htdiam n
      rw [← htu n, Metric.Snowflaking.ediam_image_toSnowflaking] at hd
      exact o.le_iff_le.mp hd
    refine (iInf₂_le u hSu).trans ((iInf_le _ hudiam).trans ?_)
    refine tsum_le_tsum fun n ↦ ?_
    rw [← htu n, Metric.Snowflaking.ediam_image_toSnowflaking, ennreal_rpow_mul_of_pos hH₀]
    rcases (u n).eq_empty_or_nonempty with he | hne
    · simp [he]
    · simp [hne]

/-- Pushing a global `(α, C, ⊤)`-Frostman measure forward along `Snowflaking.toSnowflaking`
produces a global `(α / H, C, ⊤)`-Frostman measure on `Metric.Snowflaking X H hH₀ hH₁`. -/
theorem IsFrostmanMeasure.map_toSnowflaking {X : Type*} {H : ℝ} (hH₀ : 0 < H) (hH₁ : H ≤ 1)
    [PseudoEMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (Metric.Snowflaking X H hH₀ hH₁)]
    [BorelSpace (Metric.Snowflaking X H hH₀ hH₁)]
    {μ : Measure X} {α : ℝ} {C : ℝ≥0∞} (hμ : IsFrostmanMeasure μ α C ⊤) :
    IsFrostmanMeasure
      (Measure.map (Metric.Snowflaking.toSnowflaking : X → Metric.Snowflaking X H hH₀ hH₁) μ)
      (α / H) C ⊤ := by
  have hemb := Metric.Snowflaking.measurableEmbedding_toSnowflaking (X := X) H hH₀ hH₁
  refine ⟨ENNReal.zero_lt_top, hμ.const_ne_top, fun y R _ ↦ ?_⟩
  have hm : MeasurableSet (closedEBall y R) := Metric.isClosed_closedEBall.measurableSet
  rw [Measure.map_apply hemb.measurable hm, Metric.Snowflaking.preimage_toSnowflaking_closedEBall]
  calc μ (closedEBall y.ofSnowflaking (R ^ H⁻¹))
      ≤ C * (R ^ H⁻¹) ^ α := hμ.measure_closedEBall_le y.ofSnowflaking le_top
    _ = C * R ^ (α / H) := by
        rw [ennreal_rpow_mul_of_pos (inv_pos.mpr hH₀), div_eq_mul_inv]

end SnowflakeMeasureScaling

end MeasureTheory

namespace Metric

section SnowflakeDimensionScaling

private lemma exists_nnreal_of_pos {H : ℝ} (hH : 0 < H) :
    ∃ h : ℝ≥0, 0 < h ∧ (h : ℝ) = H ∧ (h : ℝ≥0∞) = ENNReal.ofReal H :=
  ⟨Real.toNNReal H, Real.toNNReal_pos.mpr hH, Real.coe_toNNReal H hH.le,
    ENNReal.ofReal_coe_nnreal.symm.trans (by rw [Real.coe_toNNReal H hH.le])⟩

/-- **Hausdorff Dimension Scaling on `Metric.Snowflaking`**: for `0 < H ≤ 1` and any subset
`S ⊆ X` of an extended metric space `X`,
$\dim_{\mathrm{H}}(\mathrm{toSnowflaking}(S)) = \dim_{\mathrm{H}}(S) / H$. -/
theorem dimH_image_toSnowflaking {X : Type*} [EMetricSpace X] {H : ℝ}
    (hH₀ : 0 < H) (hH₁ : H ≤ 1) (S : Set X) :
    dimH (Snowflaking.toSnowflaking '' S : Set (Snowflaking X H hH₀ hH₁)) =
      dimH S / ENNReal.ofReal H := by
  borelize X
  let _ : MeasurableSpace (Snowflaking X H hH₀ hH₁) := borel _
  let _ : BorelSpace (Snowflaking X H hH₀ hH₁) := ⟨rfl⟩
  obtain ⟨h, hh_pos, hh_coe, hh_enn⟩ := exists_nnreal_of_pos hH₀
  rw [dimH_def, dimH_def, ← hh_enn, ENNReal.div_eq_inv_mul, ENNReal.mul_iSup]
  refine le_antisymm (iSup₂_le fun d hd ↦ ?_) (iSup_le fun d' ↦ ?_)
  · rw [hausdorffMeasure_image_toSnowflaking hH₀ hH₁, ← hh_coe, ← NNReal.coe_mul] at hd
    refine le_trans ?_ (le_iSup _ (d * h))
    rw [ENNReal.mul_iSup]
    refine le_iSup_of_le hd ?_
    rw [ENNReal.coe_mul, mul_comm (d : ℝ≥0∞) (h : ℝ≥0∞), ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hh_pos.ne') ENNReal.coe_ne_top, one_mul]
  · rw [ENNReal.mul_iSup]
    refine iSup_le fun hd' ↦ ?_
    let d : ℝ≥0 := d' / h
    have hd_mul : (d : ℝ) * H = (d' : ℝ) := by
      simp only [d, NNReal.coe_div, hh_coe, div_mul_cancel₀ _ hH₀.ne']
    have hd_top :
        μH[(d : ℝ)] (Snowflaking.toSnowflaking '' S : Set (Snowflaking X H hH₀ hH₁)) = ⊤ := by
      rwa [hausdorffMeasure_image_toSnowflaking hH₀ hH₁, hd_mul]
    refine le_trans ?_
      (le_iSup₂ (f := fun (q : ℝ≥0)
        (_ : μH[(q : ℝ)] (Snowflaking.toSnowflaking '' S : Set (Snowflaking X H hH₀ hH₁)) = ⊤) ↦
          (q : ℝ≥0∞)) d hd_top)
    rw [show (d : ℝ≥0∞) = (h : ℝ≥0∞)⁻¹ * (d' : ℝ≥0∞) by
      rw [← ENNReal.div_eq_inv_mul, ← ENNReal.coe_div hh_pos.ne']]

private lemma isClosedBallPacking_of_toSnowflaking {X : Type*} [PseudoMetricSpace X] {H : ℝ}
    (hH₀ : 0 < H) (hH₁ : H ≤ 1) {Δ : ℝ} {S : Set X} {n : ℕ}
    {y : Fin n → Snowflaking X H hH₀ hH₁} {R : Fin n → ℝ}
    (hp : IsClosedBallPacking Δ (Snowflaking.toSnowflaking '' S : Set (Snowflaking X H hH₀ hH₁))
      y R) :
    IsClosedBallPacking (Δ ^ H⁻¹) S (fun i ↦ (y i).ofSnowflaking) (fun i ↦ R i ^ H⁻¹) := by
  refine ⟨fun i ↦ by rcases hp.center_mem i with ⟨x, hx, hxy⟩; simpa [← hxy] using hx,
    fun i ↦ ⟨Real.rpow_pos_of_pos (hp.radius_pos i) _,
      Real.rpow_le_rpow (hp.radius_pos i).le (hp.radius_le i) (inv_pos.mpr hH₀).le⟩,
    fun i j hij ↦ disjoint_left.mpr fun z hzi hzj ↦ ?_⟩
  have hzi' : Snowflaking.toSnowflaking (α := H) (hα₀ := hH₀) (hα₁ := hH₁) z ∈
      closedBall (y i) (R i) := by
    have hpre : z ∈ Snowflaking.toSnowflaking ⁻¹'
        closedBall (y i) (R i) := by
      rw [Snowflaking.preimage_toSnowflaking_closedBall (y i) (hp.radius_pos i).le]
      exact hzi
    exact hpre
  have hzj' : Snowflaking.toSnowflaking (α := H) (hα₀ := hH₀) (hα₁ := hH₁) z ∈
      closedBall (y j) (R j) := by
    have hpre : z ∈ Snowflaking.toSnowflaking ⁻¹'
        closedBall (y j) (R j) := by
      rw [Snowflaking.preimage_toSnowflaking_closedBall (y j) (hp.radius_pos j).le]
      exact hzj
    exact hpre
  exact disjoint_left.mp (hp.pairwise_disjoint hij) hzi' hzj'

private lemma isClosedBallPacking_toSnowflaking {X : Type*} [PseudoMetricSpace X] {H : ℝ}
    (hH₀ : 0 < H) (hH₁ : H ≤ 1) {Δ : ℝ} (hΔ : 0 < Δ) {S : Set X} {n : ℕ}
    {x : Fin n → X} {r : Fin n → ℝ} (hp : IsClosedBallPacking (Δ ^ H⁻¹) S x r) :
    IsClosedBallPacking Δ (Snowflaking.toSnowflaking '' S : Set (Snowflaking X H hH₀ hH₁))
      (fun i ↦ Snowflaking.toSnowflaking (x i)) (fun i ↦ r i ^ H) := by
  refine ⟨fun i ↦ mem_image_of_mem _ (hp.center_mem i), fun i ↦ ⟨Real.rpow_pos_of_pos
      (hp.radius_pos i) _, (Real.rpow_le_rpow (hp.radius_pos i).le (hp.radius_le i) hH₀.le).trans_eq
      (by rw [← Real.rpow_mul hΔ.le, inv_mul_cancel₀ hH₀.ne', Real.rpow_one])⟩,
    fun i j hij ↦ disjoint_left.mpr fun z hzi hzj ↦ ?_⟩
  have hzi' : z.ofSnowflaking ∈ closedBall (x i) (r i) := by
    have hpre : z.ofSnowflaking ∈ Snowflaking.ofSnowflaking '' closedBall
        (Snowflaking.toSnowflaking (x i) : Snowflaking X H hH₀ hH₁) (r i ^ H) :=
      mem_image_of_mem _ hzi
    rw [Snowflaking.image_ofSnowflaking_closedBall _ (Real.rpow_nonneg (hp.radius_pos i).le H),
      Snowflaking.ofSnowflaking_toSnowflaking, Real.rpow_rpow_inv (hp.radius_pos i).le hH₀.ne']
      at hpre
    exact hpre
  have hzj' : z.ofSnowflaking ∈ closedBall (x j) (r j) := by
    have hpre : z.ofSnowflaking ∈ Snowflaking.ofSnowflaking '' closedBall
        (Snowflaking.toSnowflaking (x j) : Snowflaking X H hH₀ hH₁) (r j ^ H) :=
      mem_image_of_mem _ hzj
    rw [Snowflaking.image_ofSnowflaking_closedBall _ (Real.rpow_nonneg (hp.radius_pos j).le H),
      Snowflaking.ofSnowflaking_toSnowflaking, Real.rpow_rpow_inv (hp.radius_pos j).le hH₀.ne']
      at hpre
    exact hpre
  exact disjoint_left.mp (hp.pairwise_disjoint hij) hzi' hzj'

private lemma packingPreMeasure_image_toSnowflaking {X : Type*} [PseudoMetricSpace X] {H : ℝ}
    (hH₀ : 0 < H) (hH₁ : H ≤ 1) (s : ℝ) (S : Set X) :
    packingPreMeasure s (Snowflaking.toSnowflaking '' S : Set (Snowflaking X H hH₀ hH₁)) =
      ENNReal.ofReal ((2 : ℝ) ^ (s * (1 - H))) * packingPreMeasure (s * H) S := by
  let c : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (s * (1 - H)))
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hc_ne_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have haux : ∀ Δ : ℝ, 0 < Δ →
      packingPreMeasureAux s Δ
          (Snowflaking.toSnowflaking '' S : Set (Snowflaking X H hH₀ hH₁)) =
        c * packingPreMeasureAux (s * H) (Δ ^ H⁻¹) S := by
    intro Δ hΔ
    have hterm_eq : ∀ {r : ℝ}, 0 < r →
        ENNReal.ofReal (2 * r ^ H) ^ s = c * ENNReal.ofReal (2 * r) ^ (s * H) := by
      intro r hr
      dsimp [c]
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      calc (2 * r ^ H) ^ s = (2 : ℝ) ^ s * (r ^ H) ^ s := Real.mul_rpow zero_le_two (by positivity)
        _ = (2 : ℝ) ^ (s * (1 - H) + s * H) * r ^ (s * H) := by
            rw [← Real.rpow_mul hr.le, mul_comm H s]; congr 2; ring
        _ = (2 : ℝ) ^ (s * (1 - H)) * ((2 : ℝ) ^ (s * H) * r ^ (s * H)) := by
            rw [Real.rpow_add two_pos, mul_assoc]
        _ = (2 : ℝ) ^ (s * (1 - H)) * (2 * r) ^ (s * H) := by rw [Real.mul_rpow zero_le_two hr.le]
    refine le_antisymm (packingPreMeasureAux_le fun n y R hp ↦ ?_) ?_
    · have hp' := isClosedBallPacking_of_toSnowflaking hH₀ hH₁ hp
      have hR_eq : ∀ i, ENNReal.ofReal (2 * R i) ^ s =
          c * ENNReal.ofReal (2 * (R i ^ H⁻¹)) ^ (s * H) := fun i ↦ by
        have hRi : R i = (R i ^ H⁻¹) ^ H := by
          rw [← Real.rpow_mul (hp.radius_pos i).le, inv_mul_cancel₀ hH₀.ne', Real.rpow_one]
        conv_lhs => rw [hRi]
        exact hterm_eq (hp'.radius_pos i)
      simp_rw [hR_eq, ← Finset.mul_sum]
      exact mul_le_mul_right (le_packingPreMeasureAux_of_isClosedBallPacking hp') c
    · rw [packingPreMeasureAux_def, ENNReal.mul_iSup]
      refine iSup_le fun n ↦ ?_; rw [ENNReal.mul_iSup]; refine iSup_le fun x ↦ ?_
      rw [ENNReal.mul_iSup]; refine iSup_le fun r ↦ ?_; rw [ENNReal.mul_iSup]
      refine iSup_le fun hp ↦ ?_
      rw [Finset.mul_sum]
      simp_rw [← hterm_eq (hp.radius_pos _)]
      exact le_packingPreMeasureAux_of_isClosedBallPacking
        (isClosedBallPacking_toSnowflaking hH₀ hH₁ hΔ hp)
  refine le_antisymm ?_ ?_
  · rw [mul_comm c, ← ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hc_ne_top),
      le_packingPreMeasure_iff]
    intro δ hδ
    have hΔ : 0 < δ ^ H := Real.rpow_pos_of_pos hδ _
    have hinv : (δ ^ H) ^ H⁻¹ = δ := by
      rw [← Real.rpow_mul hδ.le, mul_inv_cancel₀ hH₀.ne', Real.rpow_one]
    rw [ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hc_ne_top), mul_comm _ c]
    exact (packingPreMeasure_le_packingPreMeasureAux hΔ _).trans_eq
      ((haux (δ ^ H) hΔ).trans (by rw [hinv]))
  · rw [packingPreMeasure_def]
    refine le_iInf₂ fun Δ hΔ ↦ ?_
    rw [haux Δ hΔ]
    exact mul_le_mul_right
      (packingPreMeasure_le_packingPreMeasureAux (Real.rpow_pos_of_pos hΔ _) S) c

/-- **Packing Dimension Scaling on `Metric.Snowflaking`**: for `0 < H ≤ 1` and any subset
`S ⊆ X` of a pseudometric space `X`,
$\dim_{\mathrm{P}}(\mathrm{toSnowflaking}(S)) = \dim_{\mathrm{P}}(S) / H$. -/
theorem packingDim_image_toSnowflaking {X : Type*} [PseudoMetricSpace X] {H : ℝ}
    (hH₀ : 0 < H) (hH₁ : H ≤ 1) (S : Set X) :
    packingDim (Snowflaking.toSnowflaking '' S : Set (Snowflaking X H hH₀ hH₁)) =
      packingDim S / ENNReal.ofReal H := by
  obtain ⟨h, hh_pos, hh_coe, hh_enn⟩ := exists_nnreal_of_pos hH₀
  have houter_iff : ∀ s : ℝ,
      packingOuterMeasure s
          (Snowflaking.toSnowflaking '' S : Set (Snowflaking X H hH₀ hH₁)) = 0 ↔
        packingOuterMeasure (s * H) S = 0 := by
    intro s
    let c : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (s * (1 - H)))
    have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
    have houter_eq :
        packingOuterMeasure s
            (Snowflaking.toSnowflaking '' S : Set (Snowflaking X H hH₀ hH₁)) =
          c * packingOuterMeasure (s * H) S := by
      let e : X ≃ Snowflaking X H hH₀ hH₁ := Snowflaking.toSnowflaking
      refine le_antisymm ?_ ?_
      · rw [mul_comm c, ← ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hctop),
          packingOuterMeasure_apply (s * H) S]
        refine le_iInf₂ fun u hSu ↦ ?_
        rw [ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hctop), mul_comm _ c,
          packingOuterMeasure_apply s
            (Snowflaking.toSnowflaking '' S : Set (Snowflaking X H hH₀ hH₁))]
        have hcov : (Snowflaking.toSnowflaking '' S : Set (Snowflaking X H hH₀ hH₁)) ⊆
            ⋃ n, Snowflaking.toSnowflaking '' u n := by
          rw [← image_iUnion]; exact image_mono hSu
        refine (iInf₂_le (fun n ↦ (Snowflaking.toSnowflaking '' u n :
            Set (Snowflaking X H hH₀ hH₁))) hcov).trans ?_
        simp_rw [packingPreMeasure_image_toSnowflaking hH₀ hH₁, ENNReal.tsum_mul_left]
        exact le_rfl
      · rw [packingOuterMeasure_apply s
              (Snowflaking.toSnowflaking '' S : Set (Snowflaking X H hH₀ hH₁)),
            packingOuterMeasure_apply (s * H) S]
        refine le_iInf₂ fun t hSt ↦ ?_
        let u : ℕ → Set X := fun n ↦ Snowflaking.toSnowflaking ⁻¹' t n
        have htu : ∀ n,
            (Snowflaking.toSnowflaking '' u n : Set (Snowflaking X H hH₀ hH₁)) = t n := fun n ↦
          e.image_preimage (t n)
        have hSu : S ⊆ ⋃ n, u n := fun x hx ↦ by
          obtain ⟨n, hxn⟩ := mem_iUnion.mp (hSt (mem_image_of_mem _ hx))
          exact mem_iUnion.mpr ⟨n, hxn⟩
        calc c * (⨅ (u' : ℕ → Set X) (_ : S ⊆ ⋃ n, u' n), ∑' n, packingPreMeasure (s * H) (u' n))
            ≤ c * ∑' n, packingPreMeasure (s * H) (u n) := mul_le_mul_right (iInf₂_le u hSu) c
          _ = ∑' n, c * packingPreMeasure (s * H) (u n) := ENNReal.tsum_mul_left.symm
          _ = ∑' n, packingPreMeasure s (t n) := by
              congr 1; ext n; rw [← htu n, packingPreMeasure_image_toSnowflaking hH₀ hH₁]
    rw [houter_eq, mul_eq_zero, or_iff_right hc0]
  have hh_ne0 : (h : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hh_pos.ne'
  have hh_top : (h : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  refine le_antisymm ?_ ?_
  · rw [← hh_enn, ENNReal.le_div_iff_mul_le (Or.inl hh_ne0) (Or.inl hh_top), packingDim_def S]
    refine le_iInf₂ fun s' hs' ↦ ?_
    rw [← ENNReal.le_div_iff_mul_le (Or.inl hh_ne0) (Or.inl hh_top)]
    let s : ℝ≥0 := s' / h
    have hs_mul : (s : ℝ) * H = (s' : ℝ) := by
      simp only [s, NNReal.coe_div, hh_coe, div_mul_cancel₀ _ hH₀.ne']
    have hs0 : packingOuterMeasure (s : ℝ)
        (Snowflaking.toSnowflaking '' S : Set (Snowflaking X H hH₀ hH₁)) = 0 := by
      rwa [houter_iff, hs_mul]
    exact (packingDim_le_of_packingOuterMeasure_eq_zero hs0).trans_eq (ENNReal.coe_div hh_pos.ne')
  · rw [packingDim_def (Snowflaking.toSnowflaking '' S : Set (Snowflaking X H hH₀ hH₁)),
      ← hh_enn]
    refine le_iInf₂ fun s hs ↦ ?_
    rw [houter_iff, ← hh_coe, ← NNReal.coe_mul] at hs
    rw [ENNReal.div_le_iff_le_mul (Or.inl hh_ne0) (Or.inl hh_top), ← ENNReal.coe_mul]
    exact packingDim_le_of_packingOuterMeasure_eq_zero hs

/-! ### 4. Parabolic Product Dimension Bounds and Benchmarks -/

/-- Parabolic product Hausdorff dimension upper bound on
`Metric.Snowflaking X H hH₀ hH₁ × Y`: for `0 < H ≤ 1` and subsets `E ⊆ X` and `F ⊆ Y`,
\[
  \dim_{\mathrm{H}}(\mathrm{toSnowflaking}(E) \times F) \le
    \min\!\left(\frac{\dim_{\mathrm{P}}(E)}{H} + \dim_{\mathrm{H}}(F),\,
      \frac{\dim_{\mathrm{H}}(E)}{H} + \dim_{\mathrm{P}}(F)\right).
\] -/
theorem dimH_snowflaking_prod_le_min_packingDim {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {H : ℝ} (hH₀ : 0 < H) (hH₁ : H ≤ 1) (E : Set X) (F : Set Y) :
    dimH ((Snowflaking.toSnowflaking '' E : Set (Snowflaking X H hH₀ hH₁)) ×ˢ F) ≤
      min (packingDim E / ENNReal.ofReal H + dimH F)
        (dimH E / ENNReal.ofReal H + packingDim F) := by
  rw [← dimH_image_toSnowflaking hH₀ hH₁ E, ← packingDim_image_toSnowflaking hH₀ hH₁ E]
  exact dimH_prod_le_min_packingDim
    (Snowflaking.toSnowflaking '' E : Set (Snowflaking X H hH₀ hH₁)) F

/-- Parabolic Marstrand–Frostman lower bound on
`Metric.Snowflaking ℝ≥0 H hH₀ hH₁ × EuclideanSpace ℝ (Fin d)` for nonempty analytic factors
`E` and `F`. -/
theorem dimH_div_add_dimH_le_dimH_snowflaking_prod_euclidean {d : ℕ} {H : ℝ}
    (hH₀ : 0 < H) (hH₁ : H ≤ 1) {E : Set ℝ≥0} {F : Set (EuclideanSpace ℝ (Fin d))}
    (hE : AnalyticSet E) (hF : AnalyticSet F) (hEne : E.Nonempty) (hFne : F.Nonempty) :
    dimH E / ENNReal.ofReal H + dimH F ≤
      dimH ((Snowflaking.toSnowflaking '' E : Set (Snowflaking ℝ≥0 H hH₀ hH₁)) ×ˢ F) := by
  let _ : MeasurableSpace (Snowflaking ℝ≥0 H hH₀ hH₁) := borel _
  let _ : BorelSpace (Snowflaking ℝ≥0 H hH₀ hH₁) := ⟨rfl⟩
  obtain ⟨h, hh_pos, hh_coe, hh_enn⟩ := exists_nnreal_of_pos hH₀
  refine add_le_dimH_prod_of_forall_frostman ?_ (exists_frostman_euclidean hF hFne)
  intro α hα
  have hα' : α * h = 0 ∨ ((α * h : ℝ≥0) : ℝ≥0∞) < dimH E := by
    rcases hα with rfl | hlt
    · exact Or.inl (zero_mul h)
    · right
      rw [← hh_enn] at hlt
      rw [ENNReal.coe_mul]
      exact (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.coe_ne_zero.mpr hh_pos.ne'))
        (Or.inl ENNReal.coe_ne_top)).mp hlt
  obtain ⟨μ₀, C, hμ₀_fin, hμ₀E, hμ₀⟩ :=
    exists_frostman_of_isometry_measurableEmbedding isometry_nnreal_to_euclideanOne
      measurableEmbedding_nnreal_to_euclideanOne hE hEne (α * h) hα'
  let hemb := Snowflaking.measurableEmbedding_toSnowflaking (X := ℝ≥0) H hH₀ hH₁
  let μ : Measure (Snowflaking ℝ≥0 H hH₀ hH₁) := Measure.map Snowflaking.toSnowflaking μ₀
  have hμ_mass : μ (Snowflaking.toSnowflaking '' E : Set (Snowflaking ℝ≥0 H hH₀ hH₁)) ≠ 0 := by
    rwa [hemb.map_apply, preimage_image_eq E Snowflaking.toSnowflaking.injective]
  have hexp : ((α * h : ℝ≥0) : ℝ) / H = (α : ℝ) := by
    rw [NNReal.coe_mul, hh_coe, mul_div_cancel_right₀ _ hH₀.ne']
  exact ⟨μ, C, inferInstance, hμ_mass, hexp ▸ hμ₀.map_toSnowflaking hH₀ hH₁⟩

/-- Parabolic Marstrand–Frostman lower bound on
`Metric.Snowflaking ℝ≥0 H hH₀ hH₁ × EuclideanSpace ℝ (Fin d)` for nonempty Borel measurable
factors `E ⊆ ℝ≥0` and `F ⊆ ℝ^d`. -/
theorem dimH_div_add_dimH_le_dimH_snowflaking_prod_euclidean_of_measurableSet {d : ℕ} {H : ℝ}
    (hH₀ : 0 < H) (hH₁ : H ≤ 1) {E : Set ℝ≥0} {F : Set (EuclideanSpace ℝ (Fin d))}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hEne : E.Nonempty) (hFne : F.Nonempty) :
    dimH E / ENNReal.ofReal H + dimH F ≤
      dimH ((Snowflaking.toSnowflaking '' E : Set (Snowflaking ℝ≥0 H hH₀ hH₁)) ×ˢ F) :=
  dimH_div_add_dimH_le_dimH_snowflaking_prod_euclidean hH₀ hH₁
    hE.analyticSet hF.analyticSet hEne hFne

/-- Exact parabolic product Hausdorff dimension formula on
`Metric.Snowflaking ℝ≥0 H hH₀ hH₁ × EuclideanSpace ℝ (Fin d)` when `dimH E = packingDim E` or
`dimH F = packingDim F`. -/
theorem dimH_snowflaking_prod_euclidean_eq_of_measurableSet {d : ℕ} {H : ℝ}
    (hH₀ : 0 < H) (hH₁ : H ≤ 1) {E : Set ℝ≥0} {F : Set (EuclideanSpace ℝ (Fin d))}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hEne : E.Nonempty) (hFne : F.Nonempty)
    (hEq : dimH E = packingDim E ∨ dimH F = packingDim F) :
    dimH ((Snowflaking.toSnowflaking '' E : Set (Snowflaking ℝ≥0 H hH₀ hH₁)) ×ˢ F) =
      dimH E / ENNReal.ofReal H + dimH F := by
  refine le_antisymm ?_
    (dimH_div_add_dimH_le_dimH_snowflaking_prod_euclidean_of_measurableSet hH₀ hH₁
      hE hF hEne hFne)
  rcases hEq with hEqE | hEqF
  · exact ((dimH_snowflaking_prod_le_min_packingDim hH₀ hH₁ E F).trans
      (min_le_left _ _)).trans_eq (by rw [← hEqE])
  · exact ((dimH_snowflaking_prod_le_min_packingDim hH₀ hH₁ E F).trans
      (min_le_right _ _)).trans_eq (by rw [← hEqF])

/-- Benchmark evaluation: `dimH ([0, 1] × [0, 1]) = 2` in `ℝ × ℝ`. -/
theorem dimH_Icc_zero_one_prod_Icc_zero_one :
    dimH (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 2 := by
  have hne : (interior (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)).Nonempty := by
    rw [interior_prod_eq, interior_Icc]
    exact (nonempty_Ioo.mpr zero_lt_one).prod (nonempty_Ioo.mpr zero_lt_one)
  rw [Real.dimH_of_nonempty_interior hne, Module.finrank_prod, Module.finrank_self,
    Nat.cast_add, Nat.cast_one]
  norm_num

/-- Parabolic `H = 1 / 2` snowflake benchmark: the unit time interval `[0, 1] ⊆ ℝ≥0` equipped
with the square-root metric `|t - s|^{1/2}` via `Metric.Snowflaking` has Hausdorff dimension `2`. -/
theorem dimH_snowflaking_Icc_zero_one_one_half :
    dimH (Snowflaking.toSnowflaking '' Set.Icc (0 : ℝ≥0) 1 :
      Set (Snowflaking ℝ≥0 (1 / 2) (by norm_num) (by norm_num))) = 2 := by
  rw [dimH_image_toSnowflaking]
  have himg : (NNReal.toReal '' Set.Icc (0 : ℝ≥0) 1 : Set ℝ) = Set.Icc (0 : ℝ) 1 := by
    ext x; simp only [mem_image, mem_Icc]
    exact ⟨fun ⟨t, ⟨_, ht1⟩, htx⟩ ↦ ⟨htx ▸ t.coe_nonneg, htx ▸ (by exact_mod_cast ht1)⟩,
      fun ⟨hx0, hx1⟩ ↦ ⟨⟨x, hx0⟩, ⟨zero_le, by exact_mod_cast hx1⟩, rfl⟩⟩
  have hdim1 : dimH (Set.Icc (0 : ℝ≥0) 1) = 1 := by
    rw [← NNReal.isometry_coe.dimH_image, himg]
    have hne : (interior (Set.Icc (0 : ℝ) 1)).Nonempty := by
      rw [interior_Icc]; exact nonempty_Ioo.mpr zero_lt_one
    rw [Real.dimH_of_nonempty_interior hne, Module.finrank_self, Nat.cast_one]
  rw [hdim1, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
    ENNReal.div_eq_inv_mul, ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    mul_one, div_one]

/-- Nonemptiness sharpness witness: without `B.Nonempty`, the product lower bound
`dimH A + dimH B ≤ dimH (A ×ˢ B)` fails on `A = [0, 1] ⊆ ℝ` and `B = ∅ ⊆ ℝ`. -/
theorem dimH_Icc_prod_empty_lt_add :
    dimH (Set.Icc (0 : ℝ) 1 ×ˢ (∅ : Set ℝ)) = 0 ∧
      dimH (Set.Icc (0 : ℝ) 1) + dimH (∅ : Set ℝ) = 1 := by
  refine ⟨by simp, ?_⟩
  have hne : (interior (Set.Icc (0 : ℝ) 1)).Nonempty := by
    rw [interior_Icc]; exact nonempty_Ioo.mpr zero_lt_one
  rw [dimH_empty, add_zero, Real.dimH_of_nonempty_interior hne, Module.finrank_self, Nat.cast_one]

end SnowflakeDimensionScaling

end Metric

end
