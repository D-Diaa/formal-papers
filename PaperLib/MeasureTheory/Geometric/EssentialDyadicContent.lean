module

public import PaperLib.MeasureTheory.Geometric.DyadicContent
public import PaperLib.MeasureTheory.Geometric.OneLipschitzContent

/-!
# Essential Dyadic Hausdorff Content, Comparability, and Increasing Continuity

This module transfers the `μ`-essential Hausdorff content on a metric/measurable space `E` to the
unit dyadic grid on `[0, 1)^d` via a chart `Ψ : E → EuclideanSpace ℝ (Fin d)`. All results are
proved under standard Lean axioms.

## Main definitions

- `PaperLib.MeasureTheory.essentialDyadicContent`: the `s`-dimensional `μ`-essential dyadic
  content `⨅ (A' ⊆ A) (_ : μ A' = μ A), dyadicUnitContent d s (Ψ '' A')`.

## Main results

- `PaperLib.MeasureTheory.essentialDyadicContent_mono`: monotonicity of essential dyadic content
  under inclusion `A ⊆ B` for measurable `A` and `μ B ≠ ⊤`.
- `PaperLib.MeasureTheory.dyadicUnitContent_comparable_hausdorffContent`: two-sided comparability
  between `dyadicUnitContent d s (Ψ '' A')` and `hausdorffContent s A'` under a bi-Lipschitz
  chart `Ψ`.
- `PaperLib.MeasureTheory.essentialDyadicContent_comparable_essentialHausdorffContent`: two-sided
  comparability between `essentialDyadicContent μ Ψ s A` and the `μ`-essential Hausdorff content
  of `A`.
- `PaperLib.MeasureTheory.essentialDyadicContent_iUnion_of_monotone`: upward continuity of
  `essentialDyadicContent` along monotone sequences of measurable subsets of `Ψ ⁻¹' [0, 1)^d` for
  finite measures, deduced from Davies's increasing-sets theorem for `dyadicUnitContent`.
- `PaperLib.MeasureTheory.exists_boundary_null_shrunk_ball_essentialDyadicContent`: existence of
  a slightly shrunken radius `R' ∈ (R / 2, R)` whose sphere is `μ`-null, whose open and closed
  balls have equal essential dyadic content, and which retains at least half of the essential
  dyadic content of the original ball.

## References

- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics 44, Cambridge University Press, 1995. DOI: `10.1017/CBO9780511623813`.
- É. Daviaud, *A dimensional mass transference principle for Borel probability measures and
  applications*, Advances in Mathematics **474** (2025), 110304.
  DOI: `10.1016/j.aim.2025.110304`.
-/

public section

open Filter Set
open _root_.MeasureTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### Definition and Basic API -/

/-- The `s`-dimensional `μ`-essential dyadic Hausdorff content of `A ⊆ E` relative to a chart
`Ψ : E → EuclideanSpace ℝ (Fin d)`, defined as the infimum of `dyadicUnitContent d s (Ψ '' A')`
over full-measure subsets `A' ⊆ A`. -/
noncomputable def essentialDyadicContent {E : Type*} [MeasurableSpace E] {d : ℕ}
    (μ : Measure E) (Ψ : E → EuclideanSpace ℝ (Fin d)) (s : ℝ) (A : Set E) : ℝ≥0∞ :=
  ⨅ (A' : Set E) (_ : A' ⊆ A) (_ : μ A' = μ A), dyadicUnitContent d s (Ψ '' A')

/-- Upper bound on `essentialDyadicContent` from any full-measure subset `A' ⊆ A`. -/
theorem essentialDyadicContent_le_of_subset {E : Type*} [MeasurableSpace E] {d : ℕ}
    {μ : Measure E} {Ψ : E → EuclideanSpace ℝ (Fin d)} (s : ℝ) {A A' : Set E}
    (hA' : A' ⊆ A) (hμ : μ A' = μ A) :
    essentialDyadicContent μ Ψ s A ≤ dyadicUnitContent d s (Ψ '' A') :=
  iInf₂_le_of_le A' hA' (iInf_le _ hμ)

/-- The essential dyadic content of `A` is bounded above by the dyadic content of `Ψ '' A`. -/
theorem essentialDyadicContent_le_dyadicUnitContent {E : Type*} [MeasurableSpace E] {d : ℕ}
    (μ : Measure E) (Ψ : E → EuclideanSpace ℝ (Fin d)) (s : ℝ) (A : Set E) :
    essentialDyadicContent μ Ψ s A ≤ dyadicUnitContent d s (Ψ '' A) :=
  essentialDyadicContent_le_of_subset s Subset.rfl rfl

/-- Every subset of `Ψ ⁻¹' [0, 1)^d` has essential dyadic content at most `1`. -/
theorem essentialDyadicContent_le_one {E : Type*} [MeasurableSpace E] {d : ℕ}
    {μ : Measure E} {Ψ : E → EuclideanSpace ℝ (Fin d)} (s : ℝ) {A : Set E}
    (hA : A ⊆ Ψ ⁻¹' halfOpenUnitCube d) :
    essentialDyadicContent μ Ψ s A ≤ 1 :=
  (essentialDyadicContent_le_dyadicUnitContent μ Ψ s A).trans
    (dyadicUnitContent_le_one s (image_subset_iff.mpr hA))

/-- The empty set has zero essential dyadic content. -/
@[simp]
theorem essentialDyadicContent_empty {E : Type*} [MeasurableSpace E] {d : ℕ}
    (μ : Measure E) (Ψ : E → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    essentialDyadicContent μ Ψ s ∅ = 0 :=
  nonpos_iff_eq_zero.mp <| (essentialDyadicContent_le_dyadicUnitContent μ Ψ s ∅).trans <| by simp

/-- Lower-bound characterization of `essentialDyadicContent`. -/
theorem le_essentialDyadicContent_iff {E : Type*} [MeasurableSpace E] {d : ℕ}
    {μ : Measure E} {Ψ : E → EuclideanSpace ℝ (Fin d)} {s : ℝ} {A : Set E} {c : ℝ≥0∞} :
    c ≤ essentialDyadicContent μ Ψ s A ↔
      ∀ A' ⊆ A, μ A' = μ A → c ≤ dyadicUnitContent d s (Ψ '' A') := by
  simp only [essentialDyadicContent, le_iInf_iff]

/-- Strict upper-bound characterization of `essentialDyadicContent`. -/
theorem essentialDyadicContent_lt_iff {E : Type*} [MeasurableSpace E] {d : ℕ}
    {μ : Measure E} {Ψ : E → EuclideanSpace ℝ (Fin d)} {s : ℝ} {A : Set E} {c : ℝ≥0∞} :
    essentialDyadicContent μ Ψ s A < c ↔
      ∃ A' ⊆ A, μ A' = μ A ∧ dyadicUnitContent d s (Ψ '' A') < c := by
  simp only [essentialDyadicContent, iInf_lt_iff, exists_prop]

/-- Monotonicity of essential dyadic content under inclusion `A ⊆ B` when `A` is measurable and
`μ B ≠ ⊤`. -/
theorem essentialDyadicContent_mono {E : Type*} [MeasurableSpace E] {d : ℕ}
    {μ : Measure E} {Ψ : E → EuclideanSpace ℝ (Fin d)} (s : ℝ)
    {A B : Set E} (hAB : A ⊆ B) (hA : MeasurableSet A) (hB : μ B ≠ ⊤) :
    essentialDyadicContent μ Ψ s A ≤ essentialDyadicContent μ Ψ s B := by
  refine le_essentialDyadicContent_iff.mpr fun B' hB' hμB' ↦ ?_
  have hcarB' : μ (B' ∩ A) + μ (B' \ A) = μ B' := measure_inter_add_sdiff B' hA
  have hcarB : μ (B ∩ A) + μ (B \ A) = μ B := measure_inter_add_sdiff B hA
  rw [inter_eq_right.mpr hAB] at hcarB
  have hle1 : μ (B' ∩ A) ≤ μ A := measure_mono inter_subset_right
  have hle2 : μ (B' \ A) ≤ μ (B \ A) := measure_mono (sdiff_subset_sdiff_left hB')
  have hdiff_ne_top : μ (B \ A) ≠ ⊤ := ne_top_of_le_ne_top hB (measure_mono sdiff_subset)
  have hμeq : μ (B' ∩ A) = μ A := by
    refine le_antisymm hle1 (le_of_not_gt fun hlt ↦ ?_)
    have hstrict : μ (B' ∩ A) + μ (B' \ A) < μ A + μ (B \ A) :=
      (add_le_add_right hle2 _).trans_lt (ENNReal.add_lt_add_right hdiff_ne_top hlt)
    rw [hcarB', hμB', hcarB] at hstrict
    exact lt_irrefl _ hstrict
  exact (essentialDyadicContent_le_of_subset s inter_subset_right hμeq).trans
    (dyadicUnitContent_mono (image_mono inter_subset_left))

/-! ### Countable Subadditivity and Two-Sided Comparability -/

private lemma dyadicUnitContent_iUnion_le {d : ℕ} (s : ℝ)
    (S : ℕ → Set (EuclideanSpace ℝ (Fin d))) :
    dyadicUnitContent d s (⋃ n, S n) ≤ ∑' n, dyadicUnitContent d s (S n) := by
  classical
  refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
  obtain ⟨η, hη_pos, hη_sum⟩ :=
    ENNReal.exists_pos_sum_of_countable (ENNReal.coe_pos.mpr hε).ne' ℕ
  have hpick : ∀ n : ℕ, ∃ 𝒰 : Set (UnitDyadicCube d),
      S n ⊆ ⋃ Q ∈ 𝒰, Q.toSet ∧
      ∑' Q : 𝒰, Q.1.weight s < dyadicUnitContent d s (S n) + η n := by
    intro n
    have hfin : dyadicUnitContent d s (S n) ≠ ⊤ :=
      ne_top_of_le_ne_top htop.ne (le_tsum (fun m ↦ dyadicUnitContent d s (S m)) n)
    have hlt : dyadicUnitContent d s (S n) < dyadicUnitContent d s (S n) + η n :=
      ENNReal.lt_add_right hfin (ENNReal.coe_pos.mpr (hη_pos n)).ne'
    rw [dyadicUnitContent_def] at hlt
    simp only [iInf_lt_iff, exists_prop] at hlt
    exact hlt
  choose 𝒰 h𝒰cov h𝒰sum using hpick
  have hcov : (⋃ n, S n) ⊆ ⋃ Q ∈ (⋃ n, 𝒰 n), Q.toSet :=
    iUnion_subset fun n ↦ (h𝒰cov n).trans (biUnion_subset_biUnion_left (subset_iUnion 𝒰 n))
  refine (iInf₂_le (⋃ n, 𝒰 n) hcov).trans ?_
  have hsub_tsum : ∀ T : Set (UnitDyadicCube d),
      ∑' Q : T, Q.1.weight s = ∑' Q : UnitDyadicCube d, if Q ∈ T then Q.weight s else 0 :=
    fun T ↦ by
      rw [tsum_subtype (s := T) (f := fun Q ↦ Q.weight s)]
      exact tsum_congr fun Q ↦ by by_cases h : Q ∈ T <;> simp [h]
  have hle_sum : ∑' Q : (⋃ n, 𝒰 n : Set (UnitDyadicCube d)), Q.1.weight s ≤
      ∑' n, ∑' Q : 𝒰 n, Q.1.weight s := by
    simp_rw [hsub_tsum]
    rw [tsum_comm]
    refine tsum_le_tsum fun Q ↦ ?_
    by_cases hQ : Q ∈ ⋃ n, 𝒰 n
    · obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hQ
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hQ).elim)]
      calc Q.weight s = if Q ∈ 𝒰 n₀ then Q.weight s else 0 :=
            (ite_eq_left_iff.mpr (fun h ↦ (h hn₀).elim)).symm
        _ ≤ ∑' n, if Q ∈ 𝒰 n then Q.weight s else 0 :=
            le_tsum (fun n ↦ if Q ∈ 𝒰 n then Q.weight s else 0) n₀
    · simp [hQ]
  calc ∑' Q : (⋃ n, 𝒰 n : Set (UnitDyadicCube d)), Q.1.weight s
      ≤ ∑' n, ∑' Q : 𝒰 n, Q.1.weight s := hle_sum
    _ ≤ ∑' n, (dyadicUnitContent d s (S n) + η n) :=
        tsum_le_tsum fun n ↦ (h𝒰sum n).le
    _ = (∑' n, dyadicUnitContent d s (S n)) + ∑' n, (η n : ℝ≥0∞) := tsum_add
    _ ≤ (∑' n, dyadicUnitContent d s (S n)) + ε := add_le_add_right hη_sum.le _

private lemma dyadicUnitContent_singleton_eq_zero {d : ℕ} {s : ℝ} (hs : 0 < s)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ halfOpenUnitCube d) :
    dyadicUnitContent d s ({p} : Set _) = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  have hr_lt : ((2 : ℝ≥0∞)⁻¹) ^ s < 1 := by
    have hhalf_lt : (2 : ℝ≥0∞)⁻¹ < 1 := by
      rw [ENNReal.inv_lt_one]; norm_num
    calc ((2 : ℝ≥0∞)⁻¹) ^ s < (1 : ℝ≥0∞) ^ s := ENNReal.rpow_lt_rpow hhalf_lt hs
      _ = 1 := ENNReal.one_rpow s
  have htend : Tendsto (fun k : ℕ ↦ (((2 : ℝ≥0∞)⁻¹) ^ s) ^ k) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr_lt
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds (ENNReal.coe_pos.mpr hε))).exists
  let Q : UnitDyadicCube d := UnitDyadicCube.ofPoint k hp
  have hcov : ({p} : Set _) ⊆ ⋃ R ∈ ({Q} : Set (UnitDyadicCube d)), R.toSet := by
    simpa [Q] using UnitDyadicCube.mem_ofPoint k hp
  refine (iInf₂_le ({Q} : Set (UnitDyadicCube d)) hcov).trans ?_
  have hsum : ∑' R : ({Q} : Set (UnitDyadicCube d)), R.1.weight s = Q.weight s := by
    rw [tsum_fintype]; simp
  rw [hsum, UnitDyadicCube.weight_def]
  have hQl : Q.level = k := rfl
  rw [hQl]
  have hpow : (ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℤ)))) ^ s = (((2 : ℝ≥0∞)⁻¹) ^ s) ^ k := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul, mul_comm, ENNReal.rpow_mul, ENNReal.rpow_natCast]
  rw [hpow]
  exact hk.le

private lemma dyadicUnitContent_le_mul_ediam_rpow {d : ℕ} {s : ℝ} (hs : 0 < s)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S ⊆ halfOpenUnitCube d) :
    dyadicUnitContent d s S ≤
      (5 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞) ^ s * (⨆ (_ : S.Nonempty), Metric.ediam S ^ s) := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  rw [iSup_pos hSne]
  by_cases htop : Metric.ediam S = ⊤
  · rw [htop, ENNReal.top_rpow_of_pos hs]
    have hpos : (5 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞) ^ s ≠ 0 :=
      mul_ne_zero (pow_ne_zero d (by norm_num))
        (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne'
    rw [ENNReal.mul_top hpos]
    exact le_top
  by_cases hzero : Metric.ediam S = 0
  · obtain ⟨p, hpS⟩ := hSne
    have hsub : S ⊆ {p} := fun y hyS ↦ by
      have hed : edist y p = 0 :=
        nonpos_iff_eq_zero.mp (hzero ▸ Metric.edist_le_ediam_of_mem hyS hpS)
      exact mem_singleton_iff.mpr (edist_eq_zero.mp hed)
    have h0 : dyadicUnitContent d s S = 0 := nonpos_iff_eq_zero.mp <|
      (dyadicUnitContent_mono hsub).trans (dyadicUnitContent_singleton_eq_zero hs (hS hpS)).le
    rw [h0]
    exact zero_le
  have hDpos : 0 < (Metric.ediam S).toReal := ENNReal.toReal_pos hzero htop
  obtain ⟨p, hpS⟩ := hSne
  have hSsub : S ⊆ halfOpenUnitCube d ∩ Metric.ball p (2 * (Metric.ediam S).toReal) := by
    intro y hyS
    refine ⟨hS hyS, Metric.mem_ball.mpr ?_⟩
    have hle : dist y p ≤ (Metric.ediam S).toReal := by
      have hed := Metric.edist_le_ediam_of_mem hyS hpS
      rw [edist_dist] at hed
      simpa [ENNReal.toReal_ofReal dist_nonneg] using ENNReal.toReal_mono htop hed
    linarith
  calc dyadicUnitContent d s S
      ≤ dyadicUnitContent d s (halfOpenUnitCube d ∩ Metric.ball p (2 * (Metric.ediam S).toReal)) :=
        dyadicUnitContent_mono hSsub
    _ ≤ (5 : ℝ≥0∞) ^ d * ENNReal.ofReal (2 * (Metric.ediam S).toReal) ^ s :=
        dyadicUnitContent_inter_ball_le hs.le p (by positivity)
    _ = (5 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞) ^ s * Metric.ediam S ^ s := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal htop,
          ENNReal.mul_rpow_of_nonneg _ _ hs.le, mul_assoc]

/-- Two-sided comparability between `dyadicUnitContent` of the chart image `Ψ '' A'` and
`hausdorffContent` of `A'` under a bi-Lipschitz chart `Ψ`. -/
theorem dyadicUnitContent_comparable_hausdorffContent
    {E : Type*} [MetricSpace E] {d : ℕ} (hd : 0 < d)
    {Ψ : E → EuclideanSpace ℝ (Fin d)} {lam L : ℝ} (hlam : 0 < lam) (hL : 1 ≤ L)
    (hlo : ∀ x y : E, lam * L⁻¹ * dist x y ≤ dist (Ψ x) (Ψ y))
    (hhi : ∀ x y : E, dist (Ψ x) (Ψ y) ≤ lam * L * dist x y)
    {s : ℝ} (hs : 0 < s) {A' : Set E} (hA' : A' ⊆ Ψ ⁻¹' halfOpenUnitCube d) :
    hausdorffContent s A' ≤
      ENNReal.ofReal (lam⁻¹ * L * Real.sqrt d) ^ s * dyadicUnitContent d s (Ψ '' A') ∧
    dyadicUnitContent d s (Ψ '' A') ≤
      (5 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞) ^ s * ENNReal.ofReal (lam * L) ^ s *
        hausdorffContent s A' := by
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  constructor
  · set c₁ : ℝ≥0∞ := ENNReal.ofReal (lam⁻¹ * L * Real.sqrt d) ^ s
    have hc₁_pos : 0 < c₁ := ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity))
      ENNReal.ofReal_ne_top
    have hc₁_top : c₁ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofReal_ne_top
    rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hc₁_pos.ne') (Or.inl hc₁_top),
      dyadicUnitContent_def]
    refine le_iInf₂ fun 𝒰 h𝒰 ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hc₁_pos.ne') (Or.inl hc₁_top), mul_comm]
    have hcov : A' ⊆ ⋃ Q : 𝒰, Ψ ⁻¹' Q.1.toSet := by
      intro x hxA'
      obtain ⟨Q, hQ, hxQ⟩ := mem_iUnion₂.mp (h𝒰 (mem_image_of_mem Ψ hxA'))
      exact mem_iUnion.mpr ⟨⟨Q, hQ⟩, hxQ⟩
    refine (hausdorffContent_le_tsum_of_countable s hcov).trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun Q ↦ iSup_le fun _ ↦ ?_
    have hdiam : Metric.ediam (Ψ ⁻¹' Q.1.toSet) ≤
        ENNReal.ofReal (lam⁻¹ * L * Real.sqrt d * (2 : ℝ) ^ (-(Q.1.level : ℤ))) := by
      refine Metric.ediam_le_of_forall_dist_le fun x hx y hy ↦ ?_
      have hΨed : edist (Ψ x) (Ψ y) ≤
          ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ (-(Q.1.level : ℤ))) :=
        (Metric.edist_le_ediam_of_mem (show Ψ x ∈ Q.1.toSet from hx)
          (show Ψ y ∈ Q.1.toSet from hy)).trans Q.1.ediam_toSet_le
      have hΨd : dist (Ψ x) (Ψ y) ≤ Real.sqrt d * (2 : ℝ) ^ (-(Q.1.level : ℤ)) := by
        rw [edist_dist] at hΨed
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hΨed
      have hstep : dist x y ≤ lam⁻¹ * L * dist (Ψ x) (Ψ y) := by
        have h1 := mul_le_mul_of_nonneg_left (hlo x y) (show (0 : ℝ) ≤ lam⁻¹ * L by positivity)
        have hcancel : lam⁻¹ * L * (lam * L⁻¹ * dist x y) = dist x y := by
          field_simp [hlam.ne', hLpos.ne']
        rwa [hcancel] at h1
      calc dist x y ≤ lam⁻¹ * L * dist (Ψ x) (Ψ y) := hstep
        _ ≤ lam⁻¹ * L * (Real.sqrt d * (2 : ℝ) ^ (-(Q.1.level : ℤ))) :=
            mul_le_mul_of_nonneg_left hΨd (by positivity)
        _ = lam⁻¹ * L * Real.sqrt d * (2 : ℝ) ^ (-(Q.1.level : ℤ)) := by ring
    calc Metric.ediam (Ψ ⁻¹' Q.1.toSet) ^ s
        ≤ ENNReal.ofReal (lam⁻¹ * L * Real.sqrt d * (2 : ℝ) ^ (-(Q.1.level : ℤ))) ^ s :=
          ENNReal.rpow_le_rpow hdiam hs.le
      _ = (ENNReal.ofReal (lam⁻¹ * L * Real.sqrt d) *
            ENNReal.ofReal ((2 : ℝ) ^ (-(Q.1.level : ℤ)))) ^ s := by
          rw [ENNReal.ofReal_mul (by positivity)]
      _ = c₁ * Q.1.weight s := ENNReal.mul_rpow_of_nonneg _ _ hs.le
  · set c₂ : ℝ≥0∞ := (5 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞) ^ s * ENNReal.ofReal (lam * L) ^ s
    have hc₂_pos : 0 < c₂ :=
      ENNReal.mul_pos
        (ENNReal.mul_pos (pow_ne_zero d (by norm_num))
          (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne').ne'
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top).ne'
    have hc₂_top : c₂ ≠ ⊤ :=
      ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
          (ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofNat_ne_top))
        (ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofReal_ne_top)
    rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hc₂_pos.ne') (Or.inl hc₂_top),
      hausdorffContent_def]
    refine le_iInf₂ fun t ht ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hc₂_pos.ne') (Or.inl hc₂_top), mul_comm]
    let S : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ Ψ '' (t n ∩ A')
    have hcov : Ψ '' A' ⊆ ⋃ n, S n := by
      rintro _ ⟨x, hxA', rfl⟩
      obtain ⟨n, hxn⟩ := mem_iUnion.mp (ht hxA')
      exact mem_iUnion.mpr ⟨n, x, ⟨hxn, hxA'⟩, rfl⟩
    refine (dyadicUnitContent_mono hcov).trans ((dyadicUnitContent_iUnion_le s S).trans ?_)
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n ↦ ?_
    have hSn_sub : S n ⊆ halfOpenUnitCube d := by
      rintro _ ⟨x, ⟨_, hxA'⟩, rfl⟩
      exact hA' hxA'
    refine (dyadicUnitContent_le_mul_ediam_rpow hs hSn_sub).trans ?_
    rcases (S n).eq_empty_or_nonempty with hSn_empty | hSn_ne
    · simp [hSn_empty]
    have htn_ne : (t n).Nonempty := by
      obtain ⟨_, x, ⟨hxn, _⟩, _⟩ := hSn_ne
      exact ⟨x, hxn⟩
    rw [iSup_pos hSn_ne, iSup_pos htn_ne]
    have hdiam : Metric.ediam (S n) ≤ ENNReal.ofReal (lam * L) * Metric.ediam (t n) := by
      refine Metric.ediam_le fun u hu v hv ↦ ?_
      obtain ⟨x, hx, rfl⟩ := hu
      obtain ⟨y, hy, rfl⟩ := hv
      calc edist (Ψ x) (Ψ y)
          = ENNReal.ofReal (dist (Ψ x) (Ψ y)) := edist_dist _ _
        _ ≤ ENNReal.ofReal (lam * L * dist x y) := ENNReal.ofReal_le_ofReal (hhi x y)
        _ = ENNReal.ofReal (lam * L) * ENNReal.ofReal (dist x y) :=
            ENNReal.ofReal_mul (by positivity)
        _ = ENNReal.ofReal (lam * L) * edist x y := by rw [edist_dist]
        _ ≤ ENNReal.ofReal (lam * L) * Metric.ediam (t n) :=
            mul_le_mul_right (Metric.edist_le_ediam_of_mem hx.1 hy.1) _
    calc (5 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞) ^ s * Metric.ediam (S n) ^ s
        ≤ (5 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞) ^ s *
            (ENNReal.ofReal (lam * L) * Metric.ediam (t n)) ^ s :=
          mul_le_mul_right (ENNReal.rpow_le_rpow hdiam hs.le) _
      _ = c₂ * Metric.ediam (t n) ^ s := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le]
          simp only [c₂]
          ac_rfl

/-- Two-sided comparability between `essentialDyadicContent` and the `μ`-essential Hausdorff
content under a bi-Lipschitz chart `Ψ`. -/
theorem essentialDyadicContent_comparable_essentialHausdorffContent
    {E : Type*} [MetricSpace E] [MeasurableSpace E] {d : ℕ} (hd : 0 < d)
    {μ : Measure E} {Ψ : E → EuclideanSpace ℝ (Fin d)}
    {lam L : ℝ} (hlam : 0 < lam) (hL : 1 ≤ L)
    (hlo : ∀ x y : E, lam * L⁻¹ * dist x y ≤ dist (Ψ x) (Ψ y))
    (hhi : ∀ x y : E, dist (Ψ x) (Ψ y) ≤ lam * L * dist x y)
    {s : ℝ} (hs : 0 < s) {A : Set E} (hA : A ⊆ Ψ ⁻¹' halfOpenUnitCube d) :
    (⨅ (A' : Set E) (_ : A' ⊆ A) (_ : μ A' = μ A), hausdorffContent s A') ≤
      ENNReal.ofReal (lam⁻¹ * L * Real.sqrt d) ^ s * essentialDyadicContent μ Ψ s A ∧
    essentialDyadicContent μ Ψ s A ≤
      (5 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞) ^ s * ENNReal.ofReal (lam * L) ^ s *
        (⨅ (A' : Set E) (_ : A' ⊆ A) (_ : μ A' = μ A), hausdorffContent s A') := by
  have : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  constructor
  · set c₁ : ℝ≥0∞ := ENNReal.ofReal (lam⁻¹ * L * Real.sqrt d) ^ s
    have hc₁_pos : 0 < c₁ := ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity))
      ENNReal.ofReal_ne_top
    have hc₁_top : c₁ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofReal_ne_top
    rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hc₁_pos.ne') (Or.inl hc₁_top)]
    refine le_essentialDyadicContent_iff.mpr fun A' hA' hμA' ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hc₁_pos.ne') (Or.inl hc₁_top), mul_comm]
    refine (iInf₂_le_of_le A' hA' (iInf_le _ hμA')).trans ?_
    exact (dyadicUnitContent_comparable_hausdorffContent hd hlam hL hlo hhi hs
      (hA'.trans hA)).1
  · set c₂ : ℝ≥0∞ := (5 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞) ^ s * ENNReal.ofReal (lam * L) ^ s
    have hc₂_pos : 0 < c₂ :=
      ENNReal.mul_pos
        (ENNReal.mul_pos (pow_ne_zero d (by norm_num))
          (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne').ne'
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top).ne'
    have hc₂_top : c₂ ≠ ⊤ :=
      ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
          (ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofNat_ne_top))
        (ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofReal_ne_top)
    rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hc₂_pos.ne') (Or.inl hc₂_top)]
    refine le_iInf fun A' ↦ le_iInf fun hA' ↦ le_iInf fun hμA' ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hc₂_pos.ne') (Or.inl hc₂_top), mul_comm]
    refine (essentialDyadicContent_le_of_subset s hA' hμA').trans ?_
    exact (dyadicUnitContent_comparable_hausdorffContent hd hlam hL hlo hhi hs
      (hA'.trans hA)).2

/-! ### Increasing Continuity and Boundary-Null Shrunken Balls -/

/-- Increasing-sets continuity of `essentialDyadicContent` along a monotone sequence of measurable
subsets of `Ψ ⁻¹' [0, 1)^d` for a finite measure `μ`. -/
theorem essentialDyadicContent_iUnion_of_monotone
    {E : Type*} [MeasurableSpace E] {d : ℕ} (hd : 0 < d)
    {μ : Measure E} [IsFiniteMeasure μ]
    {Ψ : E → EuclideanSpace ℝ (Fin d)} (hΨ : Measurable Ψ) (s : ℝ)
    {K : ℕ → Set E} (hmono : Monotone K) (hmeas : ∀ j, MeasurableSet (K j))
    (hsub : ∀ j, K j ⊆ Ψ ⁻¹' halfOpenUnitCube d) :
    essentialDyadicContent μ Ψ s (⋃ j, K j) = ⨆ j, essentialDyadicContent μ Ψ s (K j) := by
  classical
  refine le_antisymm ?_
    (iSup_le fun j ↦
      essentialDyadicContent_mono s (subset_iUnion K j) (hmeas j) (measure_ne_top μ _))
  refine le_of_forall_gt_imp_ge_of_dense fun α hα ↦ ?_
  have hpick : ∀ j : ℕ, ∃ E' : Set E, ∃ 𝒰 : Set (UnitDyadicCube d),
      E' ⊆ K j ∧ μ E' = μ (K j) ∧ Ψ '' E' ⊆ ⋃ Q ∈ 𝒰, Q.toSet ∧
      ∑' Q : 𝒰, Q.1.weight s < α := by
    intro j
    have hlt : essentialDyadicContent μ Ψ s (K j) < α := (le_iSup _ j).trans_lt hα
    obtain ⟨E', hE'sub, hE'μ, hE'lt⟩ := essentialDyadicContent_lt_iff.mp hlt
    rw [dyadicUnitContent_def] at hE'lt
    simp only [iInf_lt_iff, exists_prop] at hE'lt
    obtain ⟨𝒰, h𝒰cov, h𝒰sum⟩ := hE'lt
    exact ⟨E', 𝒰, hE'sub, hE'μ, h𝒰cov, h𝒰sum⟩
  choose Ej 𝒰j hEj_sub hEj_μ h𝒰j_cov h𝒰j_sum using hpick
  let Et : ℕ → Set E := fun j ↦ K j ∩ Ψ ⁻¹' (⋃ Q ∈ 𝒰j j, Q.toSet)
  have hEt_meas : ∀ j, MeasurableSet (Et j) := fun j ↦ by
    have hUmeas : MeasurableSet (⋃ Q ∈ 𝒰j j, Q.toSet) := by
      have heq : (⋃ Q ∈ 𝒰j j, Q.toSet) = ⋃ Q : 𝒰j j, Q.1.toSet := by
        ext x; simp
      rw [heq]
      exact MeasurableSet.iUnion fun Q ↦ Q.1.measurableSet_toSet
    exact (hmeas j).inter (hΨ hUmeas)
  have hEj_sub_Et : ∀ j, Ej j ⊆ Et j := fun j x hx ↦
    ⟨hEj_sub j hx, h𝒰j_cov j (mem_image_of_mem Ψ hx)⟩
  have hEt_μ : ∀ j, μ (Et j) = μ (K j) := fun j ↦
    le_antisymm (measure_mono inter_subset_left) (hEj_μ j ▸ measure_mono (hEj_sub_Et j))
  have hdiff_zero : ∀ j, μ (K j \ Et j) = 0 := fun j ↦ by
    rw [measure_sdiff inter_subset_left (hEt_meas j).nullMeasurableSet (measure_ne_top μ _),
      hEt_μ j, tsub_self]
  have hEt_content : ∀ j, dyadicUnitContent d s (Ψ '' Et j) ≤ α := fun j ↦ by
    have hcov : Ψ '' Et j ⊆ ⋃ Q ∈ 𝒰j j, Q.toSet := by
      rintro _ ⟨x, ⟨_, hxU⟩, rfl⟩; exact hxU
    exact (iInf₂_le (𝒰j j) hcov).trans (h𝒰j_sum j).le
  let A : ℕ → Set E := fun M ↦ ⋂ j, ⋂ (_ : M ≤ j), Et j
  have hA_mono : Monotone A := fun M₁ M₂ hM x hx ↦
    mem_iInter₂.mpr fun j hj ↦ mem_iInter₂.mp hx j (hM.trans hj)
  have hA_sub_Et : ∀ M, A M ⊆ Et M := fun M x hx ↦ mem_iInter₂.mp hx M le_rfl
  have hA_sub_K : ∀ M, A M ⊆ K M := fun M ↦ (hA_sub_Et M).trans inter_subset_left
  have hA_sub_cube : ∀ M, Ψ '' A M ⊆ halfOpenUnitCube d := fun M ↦
    image_subset_iff.mpr ((hA_sub_K M).trans (hsub M))
  have hKM_diff_zero : ∀ M, μ (K M \ A M) = 0 := fun M ↦ by
    have hinc : K M \ A M ⊆ ⋃ j, (K j \ Et j) := by
      intro x ⟨hxKM, hxnot⟩
      simp only [A, mem_iInter, not_forall] at hxnot
      obtain ⟨j, hMj, hxnotEt⟩ := hxnot
      exact mem_iUnion.mpr ⟨j, hmono hMj hxKM, hxnotEt⟩
    exact measure_mono_null hinc (measure_iUnion_null hdiff_zero)
  have hUnion_sub : (⋃ M, A M) ⊆ ⋃ j, K j :=
    iUnion_mono hA_sub_K
  have hUnion_diff_zero : μ ((⋃ j, K j) \ ⋃ M, A M) = 0 := by
    have hinc : (⋃ j, K j) \ (⋃ M, A M) ⊆ ⋃ M, (K M \ A M) := by
      intro x ⟨hxU, hxnot⟩
      obtain ⟨M, hxKM⟩ := mem_iUnion.mp hxU
      refine mem_iUnion.mpr ⟨M, hxKM, fun hxAM ↦ hxnot (mem_iUnion.mpr ⟨M, hxAM⟩)⟩
    exact measure_mono_null hinc (measure_iUnion_null hKM_diff_zero)
  have hUnion_μ : μ (⋃ M, A M) = μ (⋃ j, K j) := by
    refine le_antisymm (measure_mono hUnion_sub) ?_
    calc μ (⋃ j, K j)
        ≤ μ ((⋃ M, A M) ∪ ((⋃ j, K j) \ ⋃ M, A M)) := measure_mono (by intro x hx; tauto)
      _ ≤ μ (⋃ M, A M) + μ ((⋃ j, K j) \ ⋃ M, A M) := measure_union_le _ _
      _ = μ (⋃ M, A M) := by rw [hUnion_diff_zero, add_zero]
  calc essentialDyadicContent μ Ψ s (⋃ j, K j)
      ≤ dyadicUnitContent d s (Ψ '' ⋃ M, A M) :=
        essentialDyadicContent_le_of_subset s hUnion_sub hUnion_μ
    _ = dyadicUnitContent d s (⋃ M, Ψ '' A M) := by rw [image_iUnion]
    _ = ⨆ M, dyadicUnitContent d s (Ψ '' A M) :=
        dyadicUnitContent_iUnion_of_monotone hd (fun _ _ h ↦ image_mono (hA_mono h)) hA_sub_cube
    _ ≤ α := iSup_le fun M ↦ (dyadicUnitContent_mono (image_mono (hA_sub_Et M))).trans
        (hEt_content M)

private lemma not_countable_Ioo_real {a b : ℝ} (hab : a < b) : ¬ (Set.Ioo a b).Countable := by
  intro hcount
  have hne : (Set.Ioo a b).Nonempty := ⟨(a + b) / 2, by linarith, by linarith⟩
  obtain ⟨f, hf⟩ := hcount.exists_eq_range hne
  have hdense : Dense (⋂ n : ℕ, ({f n}ᶜ : Set ℝ)) := by
    refine dense_iInter_of_isOpen (fun n ↦ isClosed_singleton.isOpen_compl) (fun n ↦ ?_)
    rw [Metric.dense_iff]
    intro x r hr
    by_cases hx : x = f n
    · refine ⟨x + r / 2, ?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq]
        have : |x + r / 2 - x| = r / 2 := by rw [add_sub_cancel_left, abs_of_pos (half_pos hr)]
        linarith
      · simp only [mem_compl_iff, mem_singleton_iff, hx]
        linarith
    · exact ⟨x, Metric.mem_ball_self hr, hx⟩
  obtain ⟨y, hyI, hycompl⟩ := hdense.inter_open_nonempty (Set.Ioo a b) isOpen_Ioo hne
  rw [hf] at hyI
  obtain ⟨n, rfl⟩ := hyI
  exact mem_iInter.mp hycompl n rfl

private lemma countable_pos_measure_spheres {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ] (x : E) :
    {ρ : ℝ | 0 < μ (Metric.closedBall x ρ \ Metric.ball x ρ)}.Countable := by
  let S : ℝ → Set E := fun ρ ↦ Metric.closedBall x ρ \ Metric.ball x ρ
  have hS_meas : ∀ ρ, MeasurableSet (S ρ) := fun ρ ↦
    Metric.isClosed_closedBall.measurableSet.diff Metric.isOpen_ball.measurableSet
  have hS_disj : ∀ ⦃ρ₁ ρ₂ : ℝ⦄, ρ₁ ≠ ρ₂ → Disjoint (S ρ₁) (S ρ₂) := fun ρ₁ ρ₂ hne ↦ by
    refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ hne ?_
    have h1 : dist y x = ρ₁ := le_antisymm (Metric.mem_closedBall.mp hy₁.1)
      (not_lt.mp (by simpa [Metric.mem_ball] using hy₁.2))
    have h2 : dist y x = ρ₂ := le_antisymm (Metric.mem_closedBall.mp hy₂.1)
      (not_lt.mp (by simpa [Metric.mem_ball] using hy₂.2))
    exact h1.symm.trans h2
  let Pk : ℕ → Set ℝ := fun k ↦ {ρ : ℝ | ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ μ (S ρ)}
  have hsub : {ρ : ℝ | 0 < μ (S ρ)} ⊆ ⋃ k : ℕ, Pk k := by
    intro ρ hρ
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hρ.ne'
    refine mem_iUnion.mpr ⟨k, ?_⟩
    exact (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ k)).trans hk.le
  refine (Set.countable_iUnion fun k ↦ ?_).mono hsub
  have hfin : (Pk k).Finite := by
    by_contra hinf
    set M : ℕ := Nat.floor ((μ Set.univ).toReal * ((k + 1 : ℕ) : ℝ)) + 1
    obtain ⟨F, hFsub, hFcard⟩ := (Set.Infinite.exists_subset_card_eq hinf (M + 1))
    have hcard_bound : (F.card : ℝ≥0∞) * ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ μ Set.univ := by
      calc (F.card : ℝ≥0∞) * ((k + 1 : ℕ) : ℝ≥0∞)⁻¹
          = ∑ _ρ ∈ F, ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by simp
        _ ≤ ∑ ρ ∈ F, μ (S ρ) := Finset.sum_le_sum fun ρ hρ ↦ hFsub hρ
        _ = μ (⋃ ρ ∈ F, S ρ) :=
            (measure_biUnion_finset (fun ρ₁ _ ρ₂ _ hne ↦ hS_disj hne)
              (fun ρ _ ↦ hS_meas ρ)).symm
        _ ≤ μ Set.univ := measure_mono (subset_univ _)
    have hmul : (F.card : ℝ≥0∞) ≤ μ Set.univ * ((k + 1 : ℕ) : ℝ≥0∞) := by
      have hk0 : ((k + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
      have hktop : ((k + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have h1 := mul_le_mul_left hcard_bound ((k + 1 : ℕ) : ℝ≥0∞)
      rw [mul_assoc, ENNReal.inv_mul_cancel hk0 hktop, mul_one] at h1
      exact h1
    have hreal : (F.card : ℝ) ≤ (μ Set.univ).toReal * ((k + 1 : ℕ) : ℝ) := by
      have htoReal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (measure_ne_top μ _) (ENNReal.natCast_ne_top _)) hmul
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at htoReal
    have hnat : F.card ≤ M := by
      have hle : (F.card : ℝ) ≤ (M : ℝ) := by
        have hfl := Nat.lt_floor_add_one ((μ Set.univ).toReal * ((k + 1 : ℕ) : ℝ))
        have hM : (M : ℝ) = (Nat.floor ((μ Set.univ).toReal * ((k + 1 : ℕ) : ℝ)) : ℝ) + 1 := by
          simp [M]
        linarith
      exact_mod_cast hle
    omega
  exact hfin.countable

/-- Existence of a slightly shrunken radius `R' ∈ (R / 2, R)` whose boundary sphere is `μ`-null,
whose closed and open balls have equal essential dyadic content, and whose open ball retains at
least half of the essential dyadic content of `Metric.ball x R`. -/
theorem exists_boundary_null_shrunk_ball_essentialDyadicContent
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] {d : ℕ} (hd : 0 < d)
    {μ : Measure E} [IsFiniteMeasure μ]
    {Ψ : E → EuclideanSpace ℝ (Fin d)} (hΨ : Measurable Ψ) (s : ℝ)
    (x : E) {R : ℝ} (hR : 0 < R)
    (hball : Metric.ball x R ⊆ Ψ ⁻¹' halfOpenUnitCube d) :
    ∃ R' : ℝ, R / 2 < R' ∧ R' < R ∧
      μ (Metric.closedBall x R' \ Metric.ball x R') = 0 ∧
      essentialDyadicContent μ Ψ s (Metric.closedBall x R') =
        essentialDyadicContent μ Ψ s (Metric.ball x R') ∧
      essentialDyadicContent μ Ψ s (Metric.ball x R) / 2 ≤
        essentialDyadicContent μ Ψ s (Metric.ball x R') := by
  let r : ℕ → ℝ := fun j ↦ (1 - (2 : ℝ)⁻¹ ^ (j + 1)) * R
  have hr_ge : ∀ j, R / 2 ≤ r j := fun j ↦ by
    have hpow : (2 : ℝ)⁻¹ ^ (j + 1) ≤ 1 / 2 := by
      have : (2 : ℝ)⁻¹ ^ (j + 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_succ (Nat.zero_le j))
      simpa using this
    dsimp only [r]
    nlinarith
  have hr_lt : ∀ j, r j < R := fun j ↦ by
    have hpos : 0 < (2 : ℝ)⁻¹ ^ (j + 1) := by positivity
    dsimp only [r]
    nlinarith
  have hr_mono : Monotone r := fun i j hij ↦ by
    have hpow : (2 : ℝ)⁻¹ ^ (j + 1) ≤ (2 : ℝ)⁻¹ ^ (i + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hij 1)
    dsimp only [r]
    nlinarith
  let K : ℕ → Set E := fun j ↦ Metric.ball x (r j)
  have hK_union : (⋃ j, K j) = Metric.ball x R := by
    refine Subset.antisymm (iUnion_subset fun j ↦ Metric.ball_subset_ball (hr_lt j).le) ?_
    intro y hy
    have hgap : 0 < R - dist y x := sub_pos.mpr (Metric.mem_ball.mp hy)
    have htend : Tendsto (fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ (j + 1) * R) atTop (𝓝 0) := by
      have h0 : Tendsto (fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ (j + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      simpa using h0.mul_const R
    obtain ⟨j, hj⟩ := (htend.eventually (gt_mem_nhds hgap)).exists
    refine mem_iUnion.mpr ⟨j, Metric.mem_ball.mpr ?_⟩
    dsimp only [r]
    linarith
  have hsup : essentialDyadicContent μ Ψ s (Metric.ball x R) =
      ⨆ j, essentialDyadicContent μ Ψ s (K j) := by
    rw [← hK_union]
    exact essentialDyadicContent_iUnion_of_monotone hd hΨ s
      (fun i j hij ↦ Metric.ball_subset_ball (hr_mono hij))
      (fun _ ↦ Metric.isOpen_ball.measurableSet)
      (fun j ↦ (Metric.ball_subset_ball (hr_lt j).le).trans hball)
  have hj₀ : ∃ j₀ : ℕ, essentialDyadicContent μ Ψ s (Metric.ball x R) / 2 ≤
      essentialDyadicContent μ Ψ s (K j₀) := by
    set c := essentialDyadicContent μ Ψ s (Metric.ball x R)
    by_cases hc0 : c = 0
    · exact ⟨0, by simp [hc0]⟩
    have hctop : c ≠ ⊤ := ((essentialDyadicContent_le_one s hball).trans_lt ENNReal.one_lt_top).ne
    have hhalf : c / 2 < ⨆ j, essentialDyadicContent μ Ψ s (K j) := by
      rw [← hsup]
      exact ENNReal.half_lt_self hc0 hctop
    obtain ⟨j₀, hj₀⟩ := lt_iSup_iff.mp hhalf
    exact ⟨j₀, hj₀.le⟩
  obtain ⟨j₀, hj₀⟩ := hj₀
  have hnot_sub : ¬ Set.Ioo (r j₀) R ⊆
      {ρ : ℝ | 0 < μ (Metric.closedBall x ρ \ Metric.ball x ρ)} := fun hsub ↦
    not_countable_Ioo_real (hr_lt j₀) ((countable_pos_measure_spheres (μ := μ) x).mono hsub)
  obtain ⟨R', hR'mem, hR'not⟩ := Set.not_subset.mp hnot_sub
  have hnull : μ (Metric.closedBall x R' \ Metric.ball x R') = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp hR'not)
  have hμeq : μ (Metric.closedBall x R') = μ (Metric.ball x R') := by
    refine le_antisymm ?_ (measure_mono Metric.ball_subset_closedBall)
    calc μ (Metric.closedBall x R')
        ≤ μ (Metric.ball x R' ∪ (Metric.closedBall x R' \ Metric.ball x R')) :=
          measure_mono (by intro y hy; tauto)
      _ ≤ μ (Metric.ball x R') + μ (Metric.closedBall x R' \ Metric.ball x R') :=
          measure_union_le _ _
      _ = μ (Metric.ball x R') := by rw [hnull, add_zero]
  have hcontent_eq : essentialDyadicContent μ Ψ s (Metric.closedBall x R') =
      essentialDyadicContent μ Ψ s (Metric.ball x R') := by
    refine le_antisymm ?_
      (essentialDyadicContent_mono s Metric.ball_subset_closedBall
        Metric.isOpen_ball.measurableSet (measure_ne_top μ _))
    refine le_essentialDyadicContent_iff.mpr fun A' hA' hμA' ↦ ?_
    exact essentialDyadicContent_le_of_subset s (hA'.trans Metric.ball_subset_closedBall)
      (hμA'.trans hμeq.symm)
  have hcontent_ge : essentialDyadicContent μ Ψ s (Metric.ball x R) / 2 ≤
      essentialDyadicContent μ Ψ s (Metric.ball x R') :=
    hj₀.trans (essentialDyadicContent_mono s (Metric.ball_subset_ball hR'mem.1.le)
      Metric.isOpen_ball.measurableSet (measure_ne_top μ _))
  exact ⟨R', lt_of_le_of_lt (hr_ge j₀) hR'mem.1, hR'mem.2, hnull, hcontent_eq, hcontent_ge⟩

end PaperLib.MeasureTheory
