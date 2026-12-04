module

public import PaperLib.Analysis.SeveralComplexVariables.PolydiscBoundary.BoundaryAlgebra
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Linear-Measure-Zero Peak-Interpolation on the Polytorus

This module develops metric sets of linear measure zero, their equivalence with vanishing
one-dimensional Hausdorff measure $\mathcal{H}^1(E) = 0$ and Hausdorff dimension lower bounds,
the universal exponential covering homomorphism $\Phi \colon \mathbb{R}^n \to \mathbb{T}^n$, and
Rudin's peak-interpolation theorem for compact subsets of linear measure zero on the distinguished
boundary polytorus $\mathbb{T}^n$.

## Main declarations

* `PaperLib.PolydiscBoundary.HasLinearMeasureZero`,
  `PaperLib.PolydiscBoundary.hasLinearMeasureZero_iff_exists_bounded_diam`,
  `PaperLib.PolydiscBoundary.hasLinearMeasureZero_iff_hausdorffMeasure_one_eq_zero`,
  `PaperLib.PolydiscBoundary.one_le_dimH_of_hausdorffMeasure_one_ne_zero`,
  `PaperLib.PolydiscBoundary.one_le_dimH_of_not_hasLinearMeasureZero`.
* Permanence of `PaperLib.PolydiscBoundary.HasLinearMeasureZero`:
  `PaperLib.PolydiscBoundary.HasLinearMeasureZero.mono`,
  `PaperLib.PolydiscBoundary.hasLinearMeasureZero_empty`,
`PaperLib.PolydiscBoundary.hasLinearMeasureZero_singleton`,
  `PaperLib.PolydiscBoundary.HasLinearMeasureZero.iUnion`,
`PaperLib.PolydiscBoundary.HasLinearMeasureZero.countable`,
  `PaperLib.PolydiscBoundary.LipschitzWith.hasLinearMeasureZero_image`,
`PaperLib.PolydiscBoundary.Isometry.hasLinearMeasureZero_image_iff`,
  `PaperLib.PolydiscBoundary.IsometryEquiv.hasLinearMeasureZero_image_iff`,
  `PaperLib.PolydiscBoundary.IsometryEquiv.hasLinearMeasureZero_preimage_iff`.
* `PaperLib.PolydiscBoundary.polytorusExpCover`,
  `PaperLib.PolydiscBoundary.continuous_polytorusExpCover`,
  `PaperLib.PolydiscBoundary.lipschitzWith_one_polytorusExpCover`.
* `PaperLib.PolydiscBoundary.exists_polydiscBoundaryAlg_peaking_seq_of_hasLinearMeasureZero`,
  and its $\mathcal{H}^1$-variant
  `PaperLib.PolydiscBoundary.exists_polydiscBoundaryAlg_peaking_seq_of_hausdorffMeasure_one_eq_zero`
* `PaperLib.PolydiscBoundary.isAnnihilatorNullSet_polydiscBoundaryAlg_of_hasLinearMeasureZero`,
  `PaperLib.PolydiscBoundary.isInterpolationSet_polydiscBoundaryAlg_of_hasLinearMeasureZero`,
  and their $\mathcal{H}^1 = 0$ variants.
* `PaperLib.PolydiscBoundary.isAnnihilatorNullSet_polydiscBoundaryAlg_of_countable`,
  `PaperLib.PolydiscBoundary.isInterpolationSet_polydiscBoundaryAlg_of_isCompact_of_countable`,
  `PaperLib.PolydiscBoundary.not_hasLinearMeasureZero_polytorus_univ_one`,
  `PaperLib.PolydiscBoundary.hausdorffMeasure_one_polytorus_univ_one_ne_zero`,
  `PaperLib.PolydiscBoundary.one_le_dimH_polytorus_univ_one`.

## References

* W. Rudin, *Function Theory in Polydisks*, W. A. Benjamin, New York, 1969, p. 149.
* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised
  Edition, CRC Press, 2015, doi:10.1201/b18333.
-/

public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### Sets of Linear Measure Zero and Hausdorff Measure -/

namespace PaperLib.PolydiscBoundary

open Complex

/-- A subset $E$ of a metric space $X$ has linear measure zero if for every $\varepsilon > 0$ there
exists a countable open cover $\{V_k\}_{k \in \mathbb{N}}$ of $E$ with
$\sum_{k \in \mathbb{N}} \mathrm{diam}(V_k) < \varepsilon$, formulated with extended diameter
`Metric.ediam` so unbounded sets contribute $\infty$ rather than $0$. -/
@[expose] def HasLinearMeasureZero {X : Type*} [MetricSpace X] (E : Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ V : ℕ → Set X,
    (∀ k, IsOpen (V k)) ∧ E ⊆ ⋃ k, V k ∧ (∑' k, ediam (V k)) < ENNReal.ofReal ε

lemma hasLinearMeasureZero_def {X : Type*} [MetricSpace X] (E : Set X) :
    HasLinearMeasureZero E =
      ∀ ε : ℝ, 0 < ε → ∃ V : ℕ → Set X,
        (∀ k, IsOpen (V k)) ∧ E ⊆ ⋃ k, V k ∧ (∑' k, ediam (V k)) < ENNReal.ofReal ε := rfl

@[grind =] lemma hasLinearMeasureZero_iff {X : Type*} [MetricSpace X] {E : Set X} :
    HasLinearMeasureZero E ↔
      ∀ ε : ℝ, 0 < ε → ∃ V : ℕ → Set X,
        (∀ k, IsOpen (V k)) ∧ E ⊆ ⋃ k, V k ∧ (∑' k, ediam (V k)) < ENNReal.ofReal ε := Iff.rfl

/-- Guarded real-diameter characterization of linear measure zero: $E$ has linear measure zero if
and only if for every $\varepsilon > 0$ there exists a countable cover of $E$ by bounded open sets
whose real diameters `Metric.diam` form a summable series with sum strictly less than
$\varepsilon$. -/
theorem hasLinearMeasureZero_iff_exists_bounded_diam {X : Type*} [MetricSpace X] {E : Set X} :
    HasLinearMeasureZero E ↔
      ∀ ε : ℝ, 0 < ε → ∃ V : ℕ → Set X,
        (∀ k, IsOpen (V k)) ∧ (∀ k, Bornology.IsBounded (V k)) ∧ E ⊆ ⋃ k, V k ∧
          Summable (fun k ↦ diam (V k)) ∧ (∑' k, diam (V k)) < ε := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨V, hVo, hEV, hsum_lt⟩ := h ε hε
    have hne_top : ∀ k, ediam (V k) ≠ ⊤ := fun k ↦
      ((le_tsum (fun m ↦ ediam (V m)) k).trans_lt (hsum_lt.trans_le le_top)).ne
    have hbdd : ∀ k, Bornology.IsBounded (V k) := fun k ↦ isBounded_iff_ediam_ne_top.mpr (hne_top k)
    let d : ℕ → ℝ≥0 := fun k ↦ ⟨diam (V k), diam_nonneg⟩
    have hediam_eq : ∀ k, ediam (V k) = (d k : ℝ≥0∞) := fun k ↦ by
      rw [← ENNReal.ofReal_toReal (hne_top k), ← diam, ENNReal.ofReal_eq_coe_nnreal diam_nonneg]
      rfl
    have htsum_ne_top : (∑' k, (d k : ℝ≥0∞)) ≠ ⊤ := by
      simp_rw [← hediam_eq]
      exact (hsum_lt.trans ENNReal.ofReal_lt_top).ne
    have hsummable : Summable (fun k ↦ diam (V k)) :=
      NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp htsum_ne_top)
    have hofReal_tsum : ENNReal.ofReal (∑' k, diam (V k)) = ∑' k, ediam (V k) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ diam_nonneg) hsummable]
      exact tsum_congr fun k ↦ ENNReal.ofReal_toReal (hne_top k)
    refine ⟨V, hVo, hbdd, hEV, hsummable, ?_⟩
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp (hofReal_tsum.trans_lt hsum_lt)
  · obtain ⟨V, hVo, hbdd, hEV, hsummable, htsum_lt⟩ := h ε hε
    refine ⟨V, hVo, hEV, ?_⟩
    have hediam_eq : ∀ k, ediam (V k) = ENNReal.ofReal (diam (V k)) := fun k ↦
      (ENNReal.ofReal_toReal (hbdd k).ediam_ne_top).symm
    simp_rw [hediam_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ diam_nonneg) hsummable]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr htsum_lt

private lemma iSup_nonempty_ediam_rpow_one {X : Type*} [MetricSpace X] (A : Set X) :
    (⨆ _ : A.Nonempty, ediam A ^ (1 : ℝ)) = ediam A := by
  by_cases hA : A.Nonempty
  · rw [ciSup_pos hA, ENNReal.rpow_one]
  · rw [not_nonempty_iff_eq_empty.mp hA]; simp

/-- A subset $E$ of a metric space $X$ has linear measure zero if and only if its one-dimensional
Hausdorff measure vanishes: $\mathcal{H}^1(E) = 0$. -/
theorem hasLinearMeasureZero_iff_hausdorffMeasure_one_eq_zero {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {E : Set X} :
    HasLinearMeasureZero E ↔ μH[1] E = 0 := by
  refine ⟨fun hE ↦ ?_, fun hμ ε hε ↦ ?_⟩
  · rw [← nonpos_iff_eq_zero, Measure.hausdorffMeasure_apply]
    refine iSup₂_le fun r hr ↦ le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    have hr1_ne_top : min r 1 ≠ ⊤ := ((min_le_right r 1).trans_lt ENNReal.one_lt_top).ne
    have hc1_ne_top : min c 1 ≠ ⊤ := ((min_le_right c 1).trans_lt ENNReal.one_lt_top).ne
    let δ : ℝ := (min r 1).toReal
    have hδ_pos : 0 < δ := ENNReal.toReal_pos (lt_min hr zero_lt_one).ne' hr1_ne_top
    let η₀ : ℝ := (min c 1).toReal
    have hη₀_pos : 0 < η₀ := ENNReal.toReal_pos (lt_min hc zero_lt_one).ne' hc1_ne_top
    let η : ℝ := min η₀ δ
    obtain ⟨V, _, hEV, hV_sum⟩ := hE η (lt_min hη₀_pos hδ_pos)
    have hV_diam : ∀ k, ediam (V k) ≤ r := fun k ↦ by
      calc ediam (V k) ≤ ∑' m, ediam (V m) := le_tsum (fun m ↦ ediam (V m)) k
        _ ≤ ENNReal.ofReal η := hV_sum.le
        _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (min_le_right _ _)
        _ = min r 1 := ENNReal.ofReal_toReal hr1_ne_top
        _ ≤ r := min_le_left _ _
    refine iInf₂_le_of_le V hEV (iInf_le_of_le hV_diam ?_)
    simp_rw [iSup_nonempty_ediam_rpow_one]
    calc (∑' k, ediam (V k)) ≤ ENNReal.ofReal η := hV_sum.le
      _ ≤ ENNReal.ofReal η₀ := ENNReal.ofReal_le_ofReal (min_le_left _ _)
      _ = min c 1 := ENNReal.ofReal_toReal hc1_ne_top
      _ ≤ c := min_le_left _ _
  · have h_iInf_eq : (⨅ (t : ℕ → Set X) (_ : E ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ 1),
        ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (1 : ℝ)) = 0 := by
      rw [← nonpos_iff_eq_zero]
      have hle := le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) ↦
        ⨅ (t : ℕ → Set X) (_ : E ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ r),
          ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (1 : ℝ)) 1 zero_lt_one
      rwa [← Measure.hausdorffMeasure_apply, hμ] at hle
    have h_lt : (⨅ (t : ℕ → Set X) (_ : E ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ 1),
        ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (1 : ℝ)) < ENNReal.ofReal (ε / 2) := by
      rw [h_iInf_eq]; exact ENNReal.ofReal_pos.mpr (half_pos hε)
    simp only [iInf_lt_iff, iSup_nonempty_ediam_rpow_one] at h_lt
    obtain ⟨S, hES, _, hS_sum⟩ := h_lt
    let δ : ℕ → ℝ≥0 := fun k ↦ ⟨ε / 16 * (2⁻¹ : ℝ) ^ k, by positivity⟩
    have hδ_val : ∀ k, (δ k : ℝ) = ε / 16 * (2⁻¹ : ℝ) ^ k := fun _ ↦ rfl
    let V : ℕ → Set X := fun k ↦ thickening (δ k) (S k)
    refine ⟨V, fun _ ↦ isOpen_thickening,
      hES.trans (iUnion_mono fun k ↦ self_subset_thickening (by rw [hδ_val]; positivity) (S k)), ?_⟩
    have h2δ : ∀ k, 2 * (δ k : ℝ≥0∞) = ENNReal.ofReal (ε / 8) * (2⁻¹ : ℝ≥0∞) ^ k := fun k ↦ by
      have h1 : (2 : ℝ≥0∞) * (δ k : ℝ≥0∞) = ENNReal.ofReal (2 * (δ k : ℝ)) := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
      rw [h1, hδ_val, show 2 * (ε / 16 * (2⁻¹ : ℝ) ^ k) = ε / 8 * (2⁻¹ : ℝ) ^ k by ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    calc (∑' k, ediam (V k))
        ≤ ∑' k, (ediam (S k) + 2 * (δ k : ℝ≥0∞)) :=
          tsum_le_tsum fun k ↦ ediam_thickening_le (δ k)
      _ = (∑' k, ediam (S k)) + ∑' k, 2 * (δ k : ℝ≥0∞) := tsum_add
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 8) * ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k :=
          add_le_add hS_sum.le (by simp_rw [h2δ, ENNReal.tsum_mul_left]; rfl)
      _ = ENNReal.ofReal (3 * ε / 4) := by
          rw [ENNReal.tsum_geometric_two, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
              (by positivity)]
          congr 1; ring
      _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)

/-- If $\mathcal{H}^1(E) \ne 0$, then the Hausdorff dimension of $E$ satisfies
$1 \le \dim_{\mathrm{H}}(E)$. -/
theorem one_le_dimH_of_hausdorffMeasure_one_ne_zero {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {E : Set X} (h : μH[1] E ≠ 0) :
    1 ≤ dimH E := by
  simpa using le_dimH_of_hausdorffMeasure_ne_zero (d := 1) (by simpa using h)

/-- Any subset $E$ of a metric space that does not have linear measure zero has Hausdorff dimension
at least $1$. -/
theorem one_le_dimH_of_not_hasLinearMeasureZero {X : Type*} [MetricSpace X] {E : Set X}
    (h : ¬ HasLinearMeasureZero E) :
    1 ≤ dimH E := by
  borelize X
  exact one_le_dimH_of_hausdorffMeasure_one_ne_zero
    (mt hasLinearMeasureZero_iff_hausdorffMeasure_one_eq_zero.mpr h)

/-- Monotonicity of `PaperLib.PolydiscBoundary.HasLinearMeasureZero` under set inclusion. -/
theorem HasLinearMeasureZero.mono {X : Type*} [MetricSpace X] {E F : Set X}
    (hF : HasLinearMeasureZero F) (hEF : E ⊆ F) :
    HasLinearMeasureZero E := fun ε hε ↦ by
  obtain ⟨V, hVo, hFV, hsum⟩ := hF ε hε
  exact ⟨V, hVo, hEF.trans hFV, hsum⟩

/-- The empty set in any metric space has linear measure zero. -/
theorem hasLinearMeasureZero_empty {X : Type*} [MetricSpace X] :
    HasLinearMeasureZero (∅ : Set X) := fun ε hε ↦
  ⟨fun _ ↦ ∅, fun _ ↦ isOpen_empty, empty_subset _, by simp [ENNReal.ofReal_pos.mpr hε]⟩

/-- Every singleton in a metric space has linear measure zero. -/
theorem hasLinearMeasureZero_singleton {X : Type*} [MetricSpace X] (x : X) :
    HasLinearMeasureZero ({x} : Set X) := by
  borelize X
  rw [hasLinearMeasureZero_iff_hausdorffMeasure_one_eq_zero]
  have := Measure.nullSingletonClass_hausdorff X zero_lt_one
  exact measure_singleton x

/-- A countable union of sets of linear measure zero has linear measure zero. -/
theorem HasLinearMeasureZero.iUnion {X : Type*} [MetricSpace X] {ι : Sort*} [Countable ι]
    {E : ι → Set X} (h : ∀ i, HasLinearMeasureZero (E i)) :
    HasLinearMeasureZero (⋃ i, E i) := by
  borelize X
  simp only [hasLinearMeasureZero_iff_hausdorffMeasure_one_eq_zero] at h ⊢
  exact measure_iUnion_null h

/-- Every countable subset of a metric space has linear measure zero. -/
theorem HasLinearMeasureZero.countable {X : Type*} [MetricSpace X] {E : Set X}
    (hE : E.Countable) : HasLinearMeasureZero E := by
  have := hE.to_subtype
  rw [← biUnion_of_singleton E, biUnion_eq_iUnion]
  exact HasLinearMeasureZero.iUnion fun x ↦ hasLinearMeasureZero_singleton x.1

/-- Every Lipschitz map between metric spaces preserves sets of linear measure zero. -/
theorem LipschitzWith.hasLinearMeasureZero_image {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) {E : Set X}
    (hE : HasLinearMeasureZero E) :
    HasLinearMeasureZero (f '' E) := by
  borelize X Y
  rw [hasLinearMeasureZero_iff_hausdorffMeasure_one_eq_zero] at hE ⊢
  exact le_bot_iff.mp ((hf.hausdorffMeasure_image_le zero_le_one E).trans_eq (by simp [hE]))

/-- An isometry between metric spaces preserves and reflects linear measure zero on images. -/
theorem Isometry.hasLinearMeasureZero_image_iff {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf : Isometry f) {E : Set X} :
    HasLinearMeasureZero (f '' E) ↔ HasLinearMeasureZero E := by
  borelize X Y
  simp only [hasLinearMeasureZero_iff_hausdorffMeasure_one_eq_zero,
    hf.hausdorffMeasure_image (Or.inl zero_le_one)]

/-- An isometric equivalence preserves and reflects linear measure zero on images. -/
theorem IsometryEquiv.hasLinearMeasureZero_image_iff {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) {E : Set X} :
    HasLinearMeasureZero (e '' E) ↔ HasLinearMeasureZero E :=
  Isometry.hasLinearMeasureZero_image_iff e.isometry

/-- An isometric equivalence preserves and reflects linear measure zero on preimages. -/
theorem IsometryEquiv.hasLinearMeasureZero_preimage_iff {X Y : Type*} [MetricSpace X]
    [MetricSpace Y] (e : X ≃ᵢ Y) {E : Set Y} :
    HasLinearMeasureZero (e ⁻¹' E) ↔ HasLinearMeasureZero E := by
  rw [← e.image_symm, IsometryEquiv.hasLinearMeasureZero_image_iff e.symm]

/-! ### Universal Exponential Covering Homomorphism of the Polytorus -/

section ExpCover

/-- Universal exponential covering homomorphism $\Phi \colon \mathbb{R}^n \to \mathbb{T}^n$,
$\Phi(x)_i = e^{ix_i}$. -/
@[expose] def polytorusExpCover (n : ℕ) (x : Fin n → ℝ) : Fin n → Circle :=
  fun i ↦ Circle.exp (x i)

lemma polytorusExpCover_def (n : ℕ) (x : Fin n → ℝ) :
    polytorusExpCover n x = fun i ↦ Circle.exp (x i) := rfl

@[simp, grind =] lemma polytorusExpCover_apply (n : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    polytorusExpCover n x i = Circle.exp (x i) := rfl

@[simp] lemma polytorusExpCover_zero (n : ℕ) :
    polytorusExpCover n 0 = 1 := by
  ext i; simp

lemma polytorusExpCover_add (n : ℕ) (x y : Fin n → ℝ) :
    polytorusExpCover n (x + y) = polytorusExpCover n x * polytorusExpCover n y := by
  ext i; simp

lemma polytorusExpCover_neg (n : ℕ) (x : Fin n → ℝ) :
    polytorusExpCover n (-x) = (polytorusExpCover n x)⁻¹ := by
  ext i; simp

/-- The exponential covering homomorphism `PaperLib.PolydiscBoundary.polytorusExpCover` is
continuous. -/
@[fun_prop]
theorem continuous_polytorusExpCover (n : ℕ) : Continuous (polytorusExpCover n) :=
  continuous_pi fun i ↦ Circle.exp.continuous.comp (continuous_apply i)

private lemma dist_circle_eq_norm_sub (z w : Circle) : dist z w = ‖(z : ℂ) - (w : ℂ)‖ := by
  rw [show dist z w = dist (z : ℂ) (w : ℂ) from rfl, dist_eq_norm]

private lemma dist_circle_exp_le (t s : ℝ) : dist (Circle.exp t) (Circle.exp s) ≤ dist t s := by
  rw [dist_circle_eq_norm_sub]
  have hfac : (Circle.exp t : ℂ) - (Circle.exp s : ℂ) =
      (Circle.exp s : ℂ) * (Complex.exp (Complex.I * ((t - s : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, show Complex.I * ((t - s : ℝ) : ℂ) =
      ((t - s : ℝ) : ℂ) * Complex.I from mul_comm _ _, ← Circle.coe_exp (t - s),
      ← Circle.coe_mul, ← Circle.exp_add, add_sub_cancel]
  rw [hfac, norm_mul, Circle.norm_coe, one_mul, Real.dist_eq, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The exponential covering homomorphism $\Phi \colon \mathbb{R}^n \to \mathbb{T}^n$ is
$1$-Lipschitz with respect to the supremum metrics. -/
theorem lipschitzWith_one_polytorusExpCover (n : ℕ) : LipschitzWith 1 (polytorusExpCover n) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul]
    exact (dist_pi_le_iff dist_nonneg).mpr fun i ↦
      (dist_circle_exp_le (x i) (y i)).trans (dist_le_pi_dist x y i)

end ExpCover

/-! ### Rudin's Rational/Exponential Peaking Sequence and Linear-Measure-Zero Interpolation -/

section LinearMeasureZeroPeaking

private lemma exists_ball_cover_of_isCompact_hasLinearMeasureZero {n : ℕ}
    {E : Set (Fin n → Circle)} (hE : IsCompact E)
    (hlmz : HasLinearMeasureZero E) (m : ℕ) :
    ∃ (L : ℕ) (p : Fin L → Fin n → Circle) (r : Fin L → ℝ),
      (∀ l, p l ∈ E) ∧ (∀ l, 0 < r l) ∧ E ⊆ ⋃ l, ball (p l) (r l) ∧
        (∑ l, r l) < 2 * (4 : ℝ)⁻¹ ^ m := by
  classical
  have h4m : (0 : ℝ) < (4 : ℝ)⁻¹ ^ m := by positivity
  obtain ⟨V, hVo, hVbdd, hEV, hVsum, hVlt⟩ :=
    hasLinearMeasureZero_iff_exists_bounded_diam.mp hlmz ((4 : ℝ)⁻¹ ^ m) h4m
  obtain ⟨F, hEF⟩ := hE.elim_finite_subcover V hVo hEV
  let F' : Finset ℕ := F.filter fun k ↦ (E ∩ V k).Nonempty
  have hEF' : E ⊆ ⋃ k ∈ F', V k := fun ζ hζ ↦ by
    obtain ⟨k, hkF, hζV⟩ := mem_iUnion₂.mp (hEF hζ)
    exact mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨hkF, ⟨ζ, hζ, hζV⟩⟩, hζV⟩
  let e : Fin F'.card ≃ F' := F'.equivFin.symm
  let p : Fin F'.card → Fin n → Circle := fun l ↦ (Finset.mem_filter.mp (e l).2).2.some
  let δ : ℝ := (4 : ℝ)⁻¹ ^ m / ((F'.card : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  let r : Fin F'.card → ℝ := fun l ↦ diam (V (e l).1) + δ
  refine ⟨F'.card, p, r, fun l ↦ (Finset.mem_filter.mp (e l).2).2.some_mem.1,
    fun l ↦ add_pos_of_nonneg_of_pos diam_nonneg hδ_pos, fun ζ hζ ↦ ?_, ?_⟩
  · obtain ⟨k, hkF', hζV⟩ := mem_iUnion₂.mp (hEF' hζ)
    let l : Fin F'.card := e.symm ⟨k, hkF'⟩
    have hel : (e l).1 = k := congrArg Subtype.val (e.apply_symm_apply ⟨k, hkF'⟩)
    refine mem_iUnion.mpr ⟨l, mem_ball.mpr ?_⟩
    have hpV : p l ∈ V (e l).1 := (Finset.mem_filter.mp (e l).2).2.some_mem.2
    have hζV' : ζ ∈ V (e l).1 := hel ▸ hζV
    exact (dist_le_diam_of_mem (hVbdd _) hζV' hpV).trans_lt (lt_add_of_pos_right _ hδ_pos)
  · have hsum_diam : ∑ l : Fin F'.card, diam (V (e l).1) ≤ ∑' k, diam (V k) := by
      have heq : ∑ l : Fin F'.card, diam (V (e l).1) = ∑ k ∈ F', diam (V k) := by
        rw [← Finset.sum_coe_sort F']
        exact e.sum_comp (fun x : F' ↦ diam (V x.1))
      rw [heq]
      exact hVsum.sum_le_tsum F' fun _ _ ↦ diam_nonneg
    have hsum_δ : (∑ _ : Fin F'.card, δ) < (4 : ℝ)⁻¹ ^ m := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [δ]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      linarith
    calc ∑ l : Fin F'.card, r l
        = (∑ l : Fin F'.card, diam (V (e l).1)) + ∑ _ : Fin F'.card, δ := Finset.sum_add_distrib
      _ < 2 * (4 : ℝ)⁻¹ ^ m := by linarith

private def linKer {n : ℕ} (p : Fin n → Circle) (z : Fin n → ℂ) : ℂ :=
  ∑ j : Fin n, (1 - star (p j : ℂ) * z j)

private lemma differentiable_linKer {n : ℕ} (p : Fin n → Circle) :
    Differentiable ℂ (linKer p) :=
  Differentiable.fun_sum fun j _ ↦ (differentiable_const 1).sub
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).differentiable).const_mul
      (star (p j : ℂ)))

private lemma re_linKer_nonneg_of_mem_closedPolydisc {n : ℕ} (p : Fin n → Circle)
    {z : Fin n → ℂ} (hz : z ∈ closure (ball (0 : Fin n → ℂ) 1)) :
    0 ≤ (linKer p z).re := by
  have hz_cb := mem_closedBall_zero_iff.mp
    (closure_minimal ball_subset_closedBall isClosed_closedBall hz)
  rw [linKer, re_sum]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have h1 := Complex.re_le_norm (star (p j : ℂ) * z j)
  have h2 : ‖star (p j : ℂ) * z j‖ ≤ 1 := by
    rw [norm_mul, norm_star, Circle.norm_coe, one_mul]
    exact (norm_le_pi_norm z j).trans hz_cb
  simp only [sub_re, one_re]; linarith

private lemma re_linKer_polytorusCoe {n : ℕ} (p ζ : Fin n → Circle) :
    (linKer p (polytorusCoe n ζ)).re =
      (1 / 2 : ℝ) * ∑ j : Fin n, ‖(ζ j : ℂ) - (p j : ℂ)‖ ^ 2 := by
  rw [linKer, re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [polytorusCoe_apply]
  set u : ℂ := (ζ j : ℂ); set v : ℂ := (p j : ℂ)
  have hu : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  have hv : v.re * v.re + v.im * v.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  have huv : ‖u - v‖ ^ 2 = (u.re - v.re) * (u.re - v.re) + (u.im - v.im) * (u.im - v.im) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, sub_im]
  have hre : (1 - star v * u).re = 1 - (v.re * u.re + v.im * u.im) := by simp [mul_re]
  linarith

private lemma dist_sq_le_two_mul_re_linKer {n : ℕ} (p ζ : Fin n → Circle) :
    dist ζ p ^ 2 ≤ 2 * (linKer p (polytorusCoe n ζ)).re := by
  have hsum : 2 * (linKer p (polytorusCoe n ζ)).re =
      ∑ j : Fin n, ‖(ζ j : ℂ) - (p j : ℂ)‖ ^ 2 := by
    rw [re_linKer_polytorusCoe]; ring
  have hnonneg : 0 ≤ 2 * (linKer p (polytorusCoe n ζ)).re := by
    rw [hsum]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle_sqrt : dist ζ p ≤ Real.sqrt (2 * (linKer p (polytorusCoe n ζ)).re) :=
    (dist_pi_le_iff (Real.sqrt_nonneg _)).mpr fun j ↦ by
      rw [dist_circle_eq_norm_sub, ← Real.sqrt_sq (norm_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      rw [hsum]
      exact Finset.single_le_sum (f := fun i : Fin n ↦ ‖(ζ i : ℂ) - (p i : ℂ)‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  exact (pow_le_pow_left₀ dist_nonneg hle_sqrt 2).trans_eq (Real.sq_sqrt hnonneg)

private lemma norm_linKer_polytorusCoe_le {n : ℕ} (p ζ : Fin n → Circle) :
    ‖linKer p (polytorusCoe n ζ)‖ ≤ (n : ℝ) * dist ζ p := by
  rw [linKer]
  calc ‖∑ j : Fin n, (1 - star (p j : ℂ) * polytorusCoe n ζ j)‖
      ≤ ∑ j : Fin n, ‖1 - star (p j : ℂ) * polytorusCoe n ζ j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin n, dist ζ p := Finset.sum_le_sum fun j _ ↦ by
        rw [polytorusCoe_apply]
        have hfac : (1 : ℂ) - star (p j : ℂ) * (ζ j : ℂ) =
            star (p j : ℂ) * ((p j : ℂ) - (ζ j : ℂ)) := by
          rw [mul_sub, Complex.star_def, Complex.conj_mul', Circle.norm_coe]; norm_num
        rw [hfac, norm_mul, norm_star, Circle.norm_coe, one_mul, ← dist_circle_eq_norm_sub,
          dist_comm]
        exact dist_le_pi_dist ζ p j
    _ = (n : ℝ) * dist ζ p := by simp

private def ratTerm {n : ℕ} (p : Fin n → Circle) (r : ℝ) (z : Fin n → ℂ) : ℂ :=
  ((n * r : ℝ) : ℂ) / (linKer p z + ((n * r : ℝ) : ℂ))

private lemma linKer_add_ne_zero {n : ℕ} (hn : 0 < n) (p : Fin n → Circle) {r : ℝ} (hr : 0 < r)
    {z : Fin n → ℂ} (hz : z ∈ closure (ball (0 : Fin n → ℂ) 1)) :
    linKer p z + ((n * r : ℝ) : ℂ) ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp only [add_re, ofReal_re, zero_re] at hre
  have hpos : 0 < (n : ℝ) * r := mul_pos (Nat.cast_pos.mpr hn) hr
  linarith [re_linKer_nonneg_of_mem_closedPolydisc p hz]

private lemma re_ratTerm_nonneg {n : ℕ} (p : Fin n → Circle) {r : ℝ} (hr : 0 < r)
    {z : Fin n → ℂ} (hz : z ∈ closure (ball (0 : Fin n → ℂ) 1)) :
    0 ≤ (ratTerm p r z).re := by
  dsimp [ratTerm]
  rw [div_re, ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
  have hpos : 0 ≤ (n : ℝ) * r := mul_nonneg (Nat.cast_nonneg n) hr.le
  have hre : 0 ≤ (linKer p z + ((n * r : ℝ) : ℂ)).re := by
    simp only [add_re, ofReal_re]
    linarith [re_linKer_nonneg_of_mem_closedPolydisc p hz]
  exact div_nonneg (mul_nonneg hpos hre) (Complex.normSq_nonneg _)

private lemma quarter_le_re_ratTerm_of_mem_ball {n : ℕ} (hn : 0 < n) (p : Fin n → Circle)
    {r : ℝ} (hr : 0 < r) {ζ : Fin n → Circle} (hζ : ζ ∈ ball p r) :
    (1 / 4 : ℝ) ≤ (ratTerm p r (polytorusCoe n ζ)).re := by
  set c : ℝ := (n : ℝ) * r
  have hc_pos : 0 < c := mul_pos (Nat.cast_pos.mpr hn) hr
  set w : ℂ := linKer p (polytorusCoe n ζ) + (c : ℂ)
  have hw_re : c ≤ w.re := by
    simp only [w, add_re, ofReal_re]
    linarith [re_linKer_nonneg_of_mem_closedPolydisc p (polytorusCoe_mem_closedPolydisc n ζ)]
  have hw_norm : ‖w‖ ≤ 2 * c := by
    calc ‖w‖ ≤ ‖linKer p (polytorusCoe n ζ)‖ + ‖(c : ℂ)‖ := norm_add_le _ _
      _ ≤ (n : ℝ) * dist ζ p + c := by
          rw [Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
          gcongr; exact norm_linKer_polytorusCoe_le p ζ
      _ ≤ c + c := by
          gcongr; exact mul_le_mul_of_nonneg_left (mem_ball.mp hζ).le (Nat.cast_nonneg n)
      _ = 2 * c := (two_mul c).symm
  have hw_sq_pos : 0 < Complex.normSq w :=
    Complex.normSq_pos.mpr (linKer_add_ne_zero hn p hr (polytorusCoe_mem_closedPolydisc n ζ))
  have hw_sq_le : Complex.normSq w ≤ 4 * c ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact (pow_le_pow_left₀ (norm_nonneg w) hw_norm 2).trans_eq (by ring)
  change (1 / 4 : ℝ) ≤ ((c : ℂ) / w).re
  rw [div_re, ofReal_re, ofReal_im, zero_mul, zero_div, add_zero, le_div_iff₀ hw_sq_pos]
  nlinarith

private lemma norm_ratTerm_le_of_pos_dist {n : ℕ} (hn : 0 < n) (p : Fin n → Circle)
    {r : ℝ} (hr : 0 < r) {ζ : Fin n → Circle} {δ : ℝ} (hδ_pos : 0 < δ) (hδ : δ ≤ dist ζ p) :
    ‖ratTerm p r (polytorusCoe n ζ)‖ ≤ (2 * (n : ℝ) / δ ^ 2) * r := by
  set c : ℝ := (n : ℝ) * r
  have hc_pos : 0 < c := mul_pos (Nat.cast_pos.mpr hn) hr
  set φ : ℂ := linKer p (polytorusCoe n ζ)
  have hφ_re : 0 ≤ φ.re :=
    re_linKer_nonneg_of_mem_closedPolydisc p (polytorusCoe_mem_closedPolydisc n ζ)
  have hδ_le_w : δ ^ 2 / 2 ≤ ‖φ + (c : ℂ)‖ := by
    have h1 : δ ^ 2 ≤ 2 * φ.re :=
      (pow_le_pow_left₀ hδ_pos.le hδ 2).trans (dist_sq_le_two_mul_re_linKer p ζ)
    have h2 : φ.re ≤ (φ + (c : ℂ)).re := by simp [hc_pos.le]
    have h3 := Complex.re_le_norm (φ + (c : ℂ))
    linarith
  change ‖(c : ℂ) / (φ + (c : ℂ))‖ ≤ _
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
  calc c / ‖φ + (c : ℂ)‖
      ≤ c / (δ ^ 2 / 2) := div_le_div_of_nonneg_left hc_pos.le (by positivity) hδ_le_w
    _ = (2 * (n : ℝ) / δ ^ 2) * r := by dsimp [c]; ring

private lemma exists_peaking_element_step {n : ℕ} (hn : 0 < n)
    {E : Set (Fin n → Circle)} (hE : IsCompact E) (hE_ne : E.Nonempty)
    (hlmz : HasLinearMeasureZero E) (m : ℕ) :
    ∃ g ∈ polydiscBoundaryAlg n, ‖g‖ ≤ 2 ∧
      (∀ ζ ∈ E, ‖g ζ - 1‖ ≤ Real.exp (-(2 : ℝ) ^ m / 4)) ∧
      (∀ ζ ∉ E, ∃ H : ℂ, g ζ = 1 - Complex.exp (-H) ∧
        ‖H‖ ≤ (4 * (n : ℝ) / infDist ζ E ^ 2) * (2⁻¹ : ℝ) ^ m) := by
  obtain ⟨L, p, r, hpE, hr_pos, hE_sub, hr_sum⟩ :=
    exists_ball_cover_of_isCompact_hasLinearMeasureZero hE hlmz m
  let H_raw : (Fin n → ℂ) → ℂ := fun z ↦ (2 ^ m : ℂ) * ∑ l : Fin L, ratTerm (p l) (r l) z
  let G_raw : (Fin n → ℂ) → ℂ := fun z ↦ 1 - Complex.exp (-H_raw z)
  have hH_cont : ContinuousOn H_raw (closure (ball (0 : Fin n → ℂ) 1)) :=
    continuousOn_const.mul (continuousOn_finsetSum _ fun l _ ↦
      continuousOn_const.div
        (((differentiable_linKer (p l)).continuous.add continuous_const).continuousOn)
        fun z hz ↦ linKer_add_ne_zero hn (p l) (hr_pos l) hz)
  have hrat_diff : ∀ l : Fin L,
      DifferentiableOn ℂ (ratTerm (p l) (r l)) (ball (0 : Fin n → ℂ) 1) := fun l ↦ by
    have hden : DifferentiableOn ℂ (fun z ↦ linKer (p l) z + ((n * r l : ℝ) : ℂ))
        (ball (0 : Fin n → ℂ) 1) :=
      ((differentiable_linKer (p l)).fun_add
        (differentiable_const ((n * r l : ℝ) : ℂ))).differentiableOn
    exact ((hden.fun_inv fun z hz ↦
      linKer_add_ne_zero hn (p l) (hr_pos l) (subset_closure hz)).const_smul
      ((n * r l : ℝ) : ℂ)).congr fun _ _ ↦ div_eq_mul_inv _ _
  have hH_diff : DifferentiableOn ℂ H_raw (ball (0 : Fin n → ℂ) 1) :=
    ((DifferentiableOn.fun_sum (u := Finset.univ) fun l _ ↦ hrat_diff l).const_smul
      ((2 : ℂ) ^ m)).congr fun _ _ ↦ rfl
  have hG_cont : ContinuousOn G_raw (closure (ball (0 : Fin n → ℂ) 1)) :=
    continuousOn_const.sub (Complex.continuous_exp.comp_continuousOn hH_cont.neg)
  have hG_diff : DifferentiableOn ℂ G_raw (ball (0 : Fin n → ℂ) 1) :=
    ((differentiable_const (1 : ℂ)).differentiableOn).sub
      (Complex.differentiable_exp.comp_differentiableOn hH_diff.neg)
  have hH_re_nonneg : ∀ z ∈ closure (ball (0 : Fin n → ℂ) 1), 0 ≤ (H_raw z).re := fun z hz ↦ by
    have h2 : H_raw z = (((2 : ℝ) ^ m : ℝ) : ℂ) * ∑ l : Fin L, ratTerm (p l) (r l) z := by
      dsimp [H_raw]; push_cast; rfl
    rw [h2, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, re_sum]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun l _ ↦ re_ratTerm_nonneg (p l) (hr_pos l) hz)
  have hG_bdd : ∀ z ∈ closure (ball (0 : Fin n → ℂ) 1), ‖G_raw z‖ ≤ 2 := fun z hz ↦ by
    calc ‖1 - Complex.exp (-H_raw z)‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-H_raw z)‖ := norm_sub_le _ _
      _ = 1 + Real.exp (-(H_raw z).re) := by rw [norm_one, Complex.norm_exp, neg_re]
      _ ≤ 1 + 1 := add_le_add_right
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hH_re_nonneg z hz))) 1
      _ = 2 := one_add_one_eq_two
  let f : DomainAlg (ball (0 : Fin n → ℂ) 1) := DomainAlg.of _ hG_cont hG_diff hG_bdd
  refine ⟨polydiscToBoundary n f, ⟨f, rfl⟩,
    (ContinuousMap.norm_le _ zero_le_two).mpr fun ζ ↦
      hG_bdd _ (polytorusCoe_mem_closedPolydisc n ζ), fun ζ hζ ↦ ?_, fun ζ hζ ↦ ?_⟩
  · obtain ⟨l₀, hl₀⟩ := mem_iUnion.mp (hE_sub hζ)
    have hre_ge : (2 : ℝ) ^ m / 4 ≤ (H_raw (polytorusCoe n ζ)).re := by
      have h2 : H_raw (polytorusCoe n ζ) =
          (((2 : ℝ) ^ m : ℝ) : ℂ) * ∑ l : Fin L, ratTerm (p l) (r l) (polytorusCoe n ζ) := by
        dsimp [H_raw]; push_cast; rfl
      rw [h2, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, re_sum]
      have hterm := Finset.single_le_sum (f := fun l ↦ (ratTerm (p l) (r l) (polytorusCoe n ζ)).re)
        (fun l _ ↦ re_ratTerm_nonneg (p l) (hr_pos l) (polytorusCoe_mem_closedPolydisc n ζ))
        (Finset.mem_univ l₀)
      have hq := quarter_le_re_ratTerm_of_mem_ball hn (p l₀) (hr_pos l₀) hl₀
      have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
      nlinarith
    change ‖(1 - Complex.exp (-H_raw (polytorusCoe n ζ))) - 1‖ ≤ _
    rw [sub_sub_cancel_left, norm_neg, Complex.norm_exp, neg_re]
    exact Real.exp_le_exp.mpr (by linarith)
  · refine ⟨H_raw (polytorusCoe n ζ), rfl, ?_⟩
    have hδ_pos : 0 < infDist ζ E := (hE.isClosed.notMem_iff_infDist_pos hE_ne).mp hζ
    calc ‖H_raw (polytorusCoe n ζ)‖
        = (2 : ℝ) ^ m * ‖∑ l : Fin L, ratTerm (p l) (r l) (polytorusCoe n ζ)‖ := by
          rw [norm_mul, norm_pow, norm_ofNat]
      _ ≤ (2 : ℝ) ^ m * ∑ l : Fin L, ‖ratTerm (p l) (r l) (polytorusCoe n ζ)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (2 : ℝ) ^ m * ∑ l : Fin L, (2 * (n : ℝ) / infDist ζ E ^ 2) * r l :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦
            norm_ratTerm_le_of_pos_dist hn (p l) (hr_pos l) hδ_pos (infDist_le_dist_of_mem (hpE l)))
            (by positivity)
      _ = (2 : ℝ) ^ m * ((2 * (n : ℝ) / infDist ζ E ^ 2) * ∑ l : Fin L, r l) := by
          rw [← Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ m * ((2 * (n : ℝ) / infDist ζ E ^ 2) * (2 * (4 : ℝ)⁻¹ ^ m)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hr_sum.le (by positivity)) (by positivity)
      _ = (4 * (n : ℝ) / infDist ζ E ^ 2) * (2⁻¹ : ℝ) ^ m := by
          have h24 : (2 : ℝ) ^ m * (4 : ℝ)⁻¹ ^ m = (2⁻¹ : ℝ) ^ m := by
            rw [← mul_pow]; norm_num
          calc (2 : ℝ) ^ m * ((2 * (n : ℝ) / infDist ζ E ^ 2) * (2 * (4 : ℝ)⁻¹ ^ m))
              = (4 * (n : ℝ) / infDist ζ E ^ 2) * ((2 : ℝ) ^ m * (4 : ℝ)⁻¹ ^ m) := by ring
            _ = (4 * (n : ℝ) / infDist ζ E ^ 2) * (2⁻¹ : ℝ) ^ m := by rw [h24]

/-- **Rudin's peaking-sequence theorem for compact sets of linear measure zero**: for any
$n \in \mathbb{N}$ and any compact subset $E \subseteq \mathbb{T}^n$ of linear measure zero, there
exists a sequence $(g_m)_{m \in \mathbb{N}}$ in $A(\mathbb{T}^n)$ with $\|g_m\| \le 2$ that
converges pointwise to $1$ on $E$ and to $0$ on $\mathbb{T}^n \setminus E$. -/
theorem exists_polydiscBoundaryAlg_peaking_seq_of_hasLinearMeasureZero {n : ℕ}
    {E : Set (Fin n → Circle)} (hE : IsCompact E) (hlmz : HasLinearMeasureZero E) :
    ∃ g : ℕ → C(Fin n → Circle, ℂ),
      (∀ m, g m ∈ polydiscBoundaryAlg n) ∧ (∀ m, ‖g m‖ ≤ 2) ∧
        (∀ ζ ∈ E, Tendsto (fun m ↦ g m ζ) atTop (𝓝 1)) ∧
        (∀ ζ ∉ E, Tendsto (fun m ↦ g m ζ) atTop (𝓝 0)) := by
  rcases E.eq_empty_or_nonempty with rfl | hE_ne
  · exact ⟨fun _ ↦ 0, fun _ ↦ (polydiscBoundaryAlg n).zero_mem,
      fun _ ↦ by rw [norm_zero]; exact zero_le_two, fun _ h ↦ h.elim,
      fun _ _ ↦ tendsto_const_nhds⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨ζ₀, hζ₀⟩ := hE_ne
    refine ⟨fun _ ↦ 1, fun _ ↦ (polydiscBoundaryAlg 0).one_mem,
      fun _ ↦ (ContinuousMap.norm_le _ zero_le_two).mpr fun _ ↦ by simp,
      fun _ _ ↦ tendsto_const_nhds, fun ζ hζ ↦ (hζ (Subsingleton.elim ζ ζ₀ ▸ hζ₀)).elim⟩
  choose g hg_mem hg_norm hg_on hg_off using
    fun m ↦ exists_peaking_element_step hn hE hE_ne hlmz m
  refine ⟨g, hg_mem, hg_norm, fun ζ hζ ↦ ?_, fun ζ hζ ↦ ?_⟩
  · rw [← tendsto_sub_nhds_zero_iff]
    have h2_top : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have hneg_bot : Tendsto (fun m : ℕ ↦ (-4⁻¹ : ℝ) * (2 : ℝ) ^ m) atTop atBot :=
      h2_top.const_mul_atTop_of_neg (by norm_num)
    have hexp : Tendsto (fun m : ℕ ↦ Real.exp (-(2 : ℝ) ^ m / 4)) atTop (𝓝 0) := by
      have hcongr : (fun m : ℕ ↦ Real.exp (-(2 : ℝ) ^ m / 4)) =
          fun m : ℕ ↦ Real.exp ((-4⁻¹ : ℝ) * (2 : ℝ) ^ m) := by ext m; congr 1; ring
      rw [hcongr]
      exact Real.tendsto_exp_atBot.comp hneg_bot
    exact squeeze_zero_norm (fun m ↦ hg_on m ζ hζ) hexp
  · choose H hH_eq hH_norm using fun m ↦ hg_off m ζ hζ
    have hH_zero : Tendsto H atTop (𝓝 0) :=
      squeeze_zero_norm hH_norm (by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul (4 * (n : ℝ) / infDist ζ E ^ 2))
    have hcont : Continuous fun w : ℂ ↦ 1 - Complex.exp (-w) := by fun_prop
    have hlim := (hcont.tendsto 0).comp hH_zero
    simp only [Function.comp_def, neg_zero, Complex.exp_zero, sub_self] at hlim
    exact hlim.congr fun m ↦ (hH_eq m).symm

/-- **Rudin's peaking-sequence theorem** formulated via one-dimensional Hausdorff measure
$\mathcal{H}^1(E) = 0$. -/
theorem exists_polydiscBoundaryAlg_peaking_seq_of_hausdorffMeasure_one_eq_zero {n : ℕ}
    {E : Set (Fin n → Circle)} (hE : IsCompact E) (hμ : μH[1] E = 0) :
    ∃ g : ℕ → C(Fin n → Circle, ℂ),
      (∀ m, g m ∈ polydiscBoundaryAlg n) ∧ (∀ m, ‖g m‖ ≤ 2) ∧
        (∀ ζ ∈ E, Tendsto (fun m ↦ g m ζ) atTop (𝓝 1)) ∧
        (∀ ζ ∉ E, Tendsto (fun m ↦ g m ζ) atTop (𝓝 0)) :=
  exists_polydiscBoundaryAlg_peaking_seq_of_hasLinearMeasureZero hE
    (hasLinearMeasureZero_iff_hausdorffMeasure_one_eq_zero.mpr hμ)

end LinearMeasureZeroPeaking

/-! ### Annihilator-Null Sets and Interpolation Sets of Linear Measure Zero -/

section LinearMeasureZeroAnnihilator

private lemma signedMeasure_variation_eq_zero_of_forall_isCompact_eq_zero {n : ℕ}
    (σ : SignedMeasure (Fin n → Circle)) {K : Set (Fin n → Circle)} (hK : IsCompact K)
    (hcomp : ∀ E, E ⊆ K → IsCompact E → σ E = 0) :
    σ.variation K = 0 := by
  obtain ⟨P, hP, hpos, hneg, hposPart, hnegPart⟩ := σ.toJordanDecomposition_spec
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have hpos_K : σ.toJordanDecomposition.posPart K = 0 := by
    have hKP : σ.toJordanDecomposition.posPart (K ∩ P) = 0 := by
      rw [(hK_meas.inter hP).measure_eq_iSup_isCompact, ← nonpos_iff_eq_zero]
      refine iSup_le fun E ↦ iSup_le fun hEKP ↦ iSup_le fun hE ↦ ?_
      rw [hposPart, σ.toMeasureOfZeroLE_apply hpos hP hE.isClosed.measurableSet,
        ← ENNReal.ofReal_eq_coe_nnreal,
        inter_eq_self_of_subset_right (hEKP.trans inter_subset_right),
        hcomp E (hEKP.trans inter_subset_left) hE, ENNReal.ofReal_zero]
    have hKPc : σ.toJordanDecomposition.posPart (K ∩ Pᶜ) = 0 := by
      rw [hposPart, σ.toMeasureOfZeroLE_apply hpos hP (hK_meas.inter hP.compl),
        ← ENNReal.ofReal_eq_coe_nnreal,
        show P ∩ (K ∩ Pᶜ) = ∅ by ext x; simp; tauto, σ.empty, ENNReal.ofReal_zero]
    exact nonpos_iff_eq_zero.mp (by
      calc σ.toJordanDecomposition.posPart K
          = σ.toJordanDecomposition.posPart ((K ∩ P) ∪ (K ∩ Pᶜ)) := by
              rw [← inter_union_distrib_left, union_compl_self, inter_univ]
        _ ≤ σ.toJordanDecomposition.posPart (K ∩ P) +
              σ.toJordanDecomposition.posPart (K ∩ Pᶜ) := measure_union_le _ _
        _ = 0 := by rw [hKP, hKPc, add_zero])
  have hneg_K : σ.toJordanDecomposition.negPart K = 0 := by
    have hKPc : σ.toJordanDecomposition.negPart (K ∩ Pᶜ) = 0 := by
      rw [(hK_meas.inter hP.compl).measure_eq_iSup_isCompact, ← nonpos_iff_eq_zero]
      refine iSup_le fun E ↦ iSup_le fun hEKPc ↦ iSup_le fun hE ↦ ?_
      rw [hnegPart, σ.toMeasureOfLEZero_apply hneg hP.compl hE.isClosed.measurableSet,
        ← ENNReal.ofReal_eq_coe_nnreal,
        inter_eq_self_of_subset_right (hEKPc.trans inter_subset_right),
        hcomp E (hEKPc.trans inter_subset_left) hE, neg_zero, ENNReal.ofReal_zero]
    have hKP : σ.toJordanDecomposition.negPart (K ∩ P) = 0 := by
      rw [hnegPart, σ.toMeasureOfLEZero_apply hneg hP.compl (hK_meas.inter hP),
        ← ENNReal.ofReal_eq_coe_nnreal,
        show Pᶜ ∩ (K ∩ P) = ∅ by ext x; simp; tauto, σ.empty, neg_zero, ENNReal.ofReal_zero]
    exact nonpos_iff_eq_zero.mp (by
      calc σ.toJordanDecomposition.negPart K
          = σ.toJordanDecomposition.negPart ((K ∩ P) ∪ (K ∩ Pᶜ)) := by
              rw [← inter_union_distrib_left, union_compl_self, inter_univ]
        _ ≤ σ.toJordanDecomposition.negPart (K ∩ P) +
              σ.toJordanDecomposition.negPart (K ∩ Pᶜ) := measure_union_le _ _
        _ = 0 := by rw [hKP, hKPc, add_zero])
  rw [← SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation,
    add_apply, hpos_K, hneg_K, add_zero]

private lemma complexMeasure_variation_eq_zero_of_forall_isCompact_eq_zero {n : ℕ}
    (μ : ComplexMeasure (Fin n → Circle)) {K : Set (Fin n → Circle)} (hK : IsCompact K)
    (hcomp : ∀ E, E ⊆ K → IsCompact E → μ E = 0) :
    μ.variation K = 0 := by
  have hre_var : (VectorMeasure.scalarMeasureRealPart μ).variation K = 0 :=
    signedMeasure_variation_eq_zero_of_forall_isCompact_eq_zero _ hK fun E hEK hE ↦ by
      simp [hcomp E hEK hE]
  have him_var : (VectorMeasure.scalarMeasureImagPart μ).variation K = 0 :=
    signedMeasure_variation_eq_zero_of_forall_isCompact_eq_zero _ hK fun E hEK hE ↦ by
      simp [hcomp E hEK hE]
  rw [VectorMeasure.variation_apply_eq_zero hK.isClosed.measurableSet]
  intro B hBK hBm
  have hre_B := (VectorMeasure.variation_apply_eq_zero hK.isClosed.measurableSet).mp
    hre_var B hBK hBm
  have him_B := (VectorMeasure.variation_apply_eq_zero hK.isClosed.measurableSet).mp
    him_var B hBK hBm
  exact Complex.ext (by simpa using hre_B) (by simpa using him_B)

/-- Every compact subset $K \subseteq \mathbb{T}^n$ of linear measure zero is an annihilator-null
set for $A(\mathbb{T}^n)$: $|\mu|(K) = 0$ for every $\mu \in A(\mathbb{T}^n)^\perp$. -/
theorem isAnnihilatorNullSet_polydiscBoundaryAlg_of_hasLinearMeasureZero {n : ℕ}
    {K : Set (Fin n → Circle)} (hK : IsCompact K) (hlmz : HasLinearMeasureZero K) :
    IsAnnihilatorNullSet (polydiscBoundaryAlg n : Set C(Fin n → Circle, ℂ)) K := by
  intro μ hμ
  refine complexMeasure_variation_eq_zero_of_forall_isCompact_eq_zero μ hK fun E hEK hE ↦ ?_
  obtain ⟨g, hg_mem, hg_norm, hg_on, hg_off⟩ :=
    exists_polydiscBoundaryAlg_peaking_seq_of_hasLinearMeasureZero hE (hlmz.mono hEK)
  set u := VectorMeasure.scalarRNDeriv μ μ.variation
  have hu_int : Integrable u μ.variation := VectorMeasure.integrable_scalarRNDeriv μ μ.variation
  have hdens : μ.variation.withDensityᵥ u = μ :=
    VectorMeasure.withDensityᵥ_scalarRNDeriv μ μ.variation Measure.AbsolutelyContinuous.rfl
  have hzero_seq : ∀ m, ∫ ζ, g m ζ * u ζ ∂μ.variation = 0 := fun m ↦ by
    rw [← VectorMeasure.integral_mul_withDensityᵥ hu_int, hdens]
    exact hμ (g m) (hg_mem m)
  have htend : Tendsto (fun m ↦ ∫ ζ, g m ζ * u ζ ∂μ.variation) atTop
      (𝓝 (∫ ζ, E.indicator u ζ ∂μ.variation)) := by
    refine tendsto_integral_of_dominated_convergence (fun ζ ↦ 2 * ‖u ζ‖)
      (fun m ↦ ((g m).continuous.aestronglyMeasurable).mul hu_int.aestronglyMeasurable)
      (hu_int.norm.const_mul 2)
      (fun m ↦ ae_of_all _ fun ζ ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (((g m).norm_coe_le_norm ζ).trans (hg_norm m))
          (norm_nonneg _))
      (ae_of_all _ fun ζ ↦ ?_)
    by_cases hζ : ζ ∈ E
    · rw [indicator_of_mem hζ]
      simpa using (hg_on ζ hζ).mul_const (u ζ)
    · rw [indicator_of_notMem hζ]
      simpa using (hg_off ζ hζ).mul_const (u ζ)
  have hint_ind : ∫ ζ, E.indicator u ζ ∂μ.variation = 0 :=
    tendsto_nhds_unique htend (by simp_rw [hzero_seq]; exact tendsto_const_nhds)
  rw [← hdens, withDensityᵥ_apply hu_int hE.isClosed.measurableSet,
    ← integral_indicator hE.isClosed.measurableSet]
  exact hint_ind

/-- Every compact subset $K \subseteq \mathbb{T}^n$ with $\mathcal{H}^1(K) = 0$ is an
annihilator-null set for $A(\mathbb{T}^n)$. -/
theorem isAnnihilatorNullSet_polydiscBoundaryAlg_of_hausdorffMeasure_one_eq_zero {n : ℕ}
    {K : Set (Fin n → Circle)} (hK : IsCompact K) (hμ : μH[1] K = 0) :
    IsAnnihilatorNullSet (polydiscBoundaryAlg n : Set C(Fin n → Circle, ℂ)) K :=
  isAnnihilatorNullSet_polydiscBoundaryAlg_of_hasLinearMeasureZero hK
    (hasLinearMeasureZero_iff_hausdorffMeasure_one_eq_zero.mpr hμ)

/-- Every countable subset $E \subseteq \mathbb{T}^n$ is an annihilator-null set for
$A(\mathbb{T}^n)$. -/
theorem isAnnihilatorNullSet_polydiscBoundaryAlg_of_countable {n : ℕ}
    {E : Set (Fin n → Circle)} (hE : E.Countable) :
    IsAnnihilatorNullSet (polydiscBoundaryAlg n : Set C(Fin n → Circle, ℂ)) E := by
  intro μ hμ
  have := hE.to_subtype
  rw [← biUnion_of_singleton E, biUnion_eq_iUnion]
  exact measure_iUnion_null fun x ↦
    isAnnihilatorNullSet_polydiscBoundaryAlg_of_hasLinearMeasureZero isCompact_singleton
      (hasLinearMeasureZero_singleton x.1) μ hμ

end LinearMeasureZeroAnnihilator

section LinearMeasureZeroInterpolation

/-- **Rudin's linear-measure-zero interpolation theorem on the polytorus**: every compact subset
$K \subseteq \mathbb{T}^n$ of linear measure zero is an interpolation set for $A(\mathbb{T}^n)$. -/
theorem isInterpolationSet_polydiscBoundaryAlg_of_hasLinearMeasureZero {n : ℕ}
    {K : Set (Fin n → Circle)} (hK : IsCompact K) (hlmz : HasLinearMeasureZero K) :
    IsInterpolationSet (polydiscBoundaryAlg n : Set C(Fin n → Circle, ℂ)) K :=
  (isInterpolationSet_polydiscBoundaryAlg_iff_isAnnihilatorNullSet hK).mpr
    (isAnnihilatorNullSet_polydiscBoundaryAlg_of_hasLinearMeasureZero hK hlmz)

/-- **Rudin's linear-measure-zero interpolation theorem** formulated via one-dimensional Hausdorff
measure $\mathcal{H}^1(K) = 0$. -/
theorem isInterpolationSet_polydiscBoundaryAlg_of_hausdorffMeasure_one_eq_zero {n : ℕ}
    {K : Set (Fin n → Circle)} (hK : IsCompact K) (hμ : μH[1] K = 0) :
    IsInterpolationSet (polydiscBoundaryAlg n : Set C(Fin n → Circle, ℂ)) K :=
  isInterpolationSet_polydiscBoundaryAlg_of_hasLinearMeasureZero hK
    (hasLinearMeasureZero_iff_hausdorffMeasure_one_eq_zero.mpr hμ)

/-! ### Countable Positive Witness and Full-Circle Sharpness Witness -/

/-- Positive witness: every countable compact subset $K \subseteq \mathbb{T}^n$ (for instance a
convergent sequence together with its limit point) is an interpolation set for
$A(\mathbb{T}^n)$. -/
theorem isInterpolationSet_polydiscBoundaryAlg_of_isCompact_of_countable {n : ℕ}
    {K : Set (Fin n → Circle)} (hK : IsCompact K) (hc : K.Countable) :
    IsInterpolationSet (polydiscBoundaryAlg n : Set C(Fin n → Circle, ℂ)) K :=
  isInterpolationSet_polydiscBoundaryAlg_of_hasLinearMeasureZero hK
    (HasLinearMeasureZero.countable hc)

/-- Sharpness witness: the unit circle $\mathbb{T}^1$ is compact in `Fin 1 → Circle` and fails to
have linear measure zero, matching the failure of interpolation on $\mathbb{T}^1$. -/
theorem not_hasLinearMeasureZero_polytorus_univ_one :
    ¬ HasLinearMeasureZero (Set.univ : Set (Fin 1 → Circle)) := fun h ↦
  not_isInterpolationSet_polydiscBoundaryAlg_univ_one
    (isInterpolationSet_polydiscBoundaryAlg_of_hasLinearMeasureZero isCompact_univ h)

/-- The one-dimensional Hausdorff measure of $\mathbb{T}^1$ is strictly positive
($\mathcal{H}^1(\mathbb{T}^1) \ne 0$). -/
theorem hausdorffMeasure_one_polytorus_univ_one_ne_zero :
    μH[1] (Set.univ : Set (Fin 1 → Circle)) ≠ 0 :=
  mt hasLinearMeasureZero_iff_hausdorffMeasure_one_eq_zero.mpr
    not_hasLinearMeasureZero_polytorus_univ_one

/-- The Hausdorff dimension of $\mathbb{T}^1$ is at least $1$. -/
theorem one_le_dimH_polytorus_univ_one :
    1 ≤ dimH (Set.univ : Set (Fin 1 → Circle)) :=
  one_le_dimH_of_not_hasLinearMeasureZero not_hasLinearMeasureZero_polytorus_univ_one

end LinearMeasureZeroInterpolation

end PaperLib.PolydiscBoundary
