module

public import PaperLib.Analysis.Kakeya.DirSeparation

/-!
# Planar $L^2$ Kakeya Bound, Bush Sharpness, and $\mathbb{R}^3$ Slab Multiplicity

This module develops the $L^2$ incidence method for Euclidean tubes and 3-dimensional slabs on top
of `PaperLib.Analysis.Kakeya.DirSeparation`:

1. **Euclidean tube $L^2$ method, 2D Córdoba theorem, and bush sharpness**:
   - Second-moment identity (`MeasureTheory.integral_sum_indicator_sq_eq`,
     `MeasureTheory.integral_sum_indicator_tube_sq_eq`) and Cauchy–Schwarz multiplicity bound
     (`MeasureTheory.typicalMultiplicity_le_sum_inter_div`).
   - Convex-packing incidence cardinality bound `MeasureTheory.card_inter_tube_dirSine_le`.
   - Unconditional 2D Córdoba $L^2$ bound (`MeasureTheory.integral_sum_indicator_tube_sq_le_two`),
     logarithmic typical multiplicity (`MeasureTheory.typicalMultiplicity_tube_two_le_log`),
     `MeasureTheory.hasConvexWolffKakeyaAt_two`, and `MeasureTheory.kakeyaVolumeConjectureAt_two`.
   - Higher-dimensional ($n \ge 3$) $L^2$ tube upper bound
     `MeasureTheory.integral_sum_indicator_tube_sq_le` and explicit bush sharpness lower bound
     `MeasureTheory.exists_bush_tube_l2_lower_bound`.
2. **$L^2$ method for $\delta \times 1 \times 1$ slabs in $\mathbb{R}^3$**:
   - Slab predicate `MeasureTheory.IsEuclideanSlab3` and exact volume.
   - Transverse slab intersection volume `MeasureTheory.volume_real_inter_slab3_le` and
     convex-packing incidence cardinality bounds
     (`MeasureTheory.card_inter_slab3_dirSine_le_of_le`,
     `MeasureTheory.card_inter_slab3_dirSine_le`).
   - Logarithmic $L^2$ and typical-multiplicity bounds
     (`MeasureTheory.integral_sum_indicator_slab3_sq_le`,
     `MeasureTheory.typicalMultiplicity_slab3_le`) with non-degenerate 3-slab orthogonal witness
     `MeasureTheory.stdBasisSlab3`.

## Main declarations

- **Tube $L^2$ method & 2D Córdoba**: `MeasureTheory.integral_sum_indicator_sq_eq`,
  `MeasureTheory.integral_sum_indicator_tube_sq_eq`,
  `MeasureTheory.typicalMultiplicity_le_sum_inter_div`, `MeasureTheory.card_inter_tube_dirSine_le`,
  `MeasureTheory.integral_sum_indicator_tube_sq_le_two`,
  `MeasureTheory.typicalMultiplicity_tube_two_le_log`, `MeasureTheory.hasConvexWolffKakeyaAt_two`,
  `MeasureTheory.kakeyaVolumeConjectureAt_two`, `MeasureTheory.integral_sum_indicator_tube_sq_le`,
  `MeasureTheory.exists_bush_tube_l2_lower_bound`.
- **Three-dimensional slabs**: `MeasureTheory.IsEuclideanSlab3`,
  `MeasureTheory.volume_real_inter_slab3_le`, `MeasureTheory.card_inter_slab3_dirSine_le_of_le`,
  `MeasureTheory.card_inter_slab3_dirSine_le`, `MeasureTheory.integral_sum_indicator_slab3_sq_le`,
  `MeasureTheory.typicalMultiplicity_slab3_le`, `MeasureTheory.stdBasisSlab3`,
  `MeasureTheory.stdBasisSlab3_witness_bounds`.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace MeasureTheory

/-! ### 1. Euclidean tube $L^2$ method, 2D Córdoba theorem, and bush sharpness -/

section TubeL2Method

private lemma volume_real_closedBall_one_pos (d : ℕ) :
    0 < volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ENNReal.toReal_pos (measure_closedBall_pos volume 0 zero_lt_one).ne'
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).measure_lt_top.ne

private lemma sq_sum_indicator_eq {ι E : Type*} (𝕋 : Finset ι) (toSet : ι → Set E) (x : E) :
    (∑ T ∈ 𝕋, (toSet T).indicator (fun _ ↦ (1 : ℝ)) x) ^ 2 =
      ∑ T₁ ∈ 𝕋, ∑ T₂ ∈ 𝕋, (toSet T₁ ∩ toSet T₂).indicator (fun _ ↦ (1 : ℝ)) x := by
  rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun T₁ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T₂ _ ↦ ?_
  by_cases h₁ : x ∈ toSet T₁ <;> by_cases h₂ : x ∈ toSet T₂ <;> simp [h₁, h₂]

private lemma card_filter_le_of_convex_container {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasureSpace E] {𝕋 S : Finset ι} (hS : S ⊆ 𝕋)
    (toSet : ι → Set E) {K : Set E} (hK_conv : Convex ℝ K) (hK_pos : 0 < volume.real K)
    {v₀ : ℝ} (hv₀ : 0 < v₀) (hvol : ∀ T ∈ S, volume.real (toSet T) = v₀)
    (hsub : ∀ T ∈ S, toSet T ⊆ K) :
    (S.card : ℝ) ≤ maxConvexDensity 𝕋 toSet * volume.real K / v₀ := by
  have hdens := convexPackDensity_le_maxConvexDensity (𝕋 := 𝕋) (toSet := toSet) hK_conv hK_pos
  rw [convexPackDensity_def, div_le_iff₀ hK_pos] at hdens
  have hle : ∑ T ∈ S, volume.real (toSet T) ≤
      ∑ T ∈ 𝕋, indicator {T | toSet T ⊆ K} (fun T ↦ volume.real (toSet T)) T :=
    (Finset.sum_congr rfl fun T hT ↦
      (indicator_of_mem (hsub T hT) (fun T ↦ volume.real (toSet T))).symm).trans_le <|
      Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦ indicator_nonneg (fun _ _ ↦
        measureReal_nonneg) _
  rw [Finset.sum_congr rfl hvol, Finset.sum_const, nsmul_eq_mul] at hle
  exact (le_div_iff₀ hv₀).mpr (hle.trans hdens)

private lemma norm_orthReject_dirSine_le {n : ℕ} {u v w : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {L R θ : ℝ} (hL : |⟪w, v⟫_ℝ| ≤ L)
    (hR : ‖orthReject v w‖ ≤ R) (hsin : dirSine u v ≤ θ) : ‖orthReject u w‖ ≤ L * θ + R := by
  have hrej : orthReject u w = ⟪w, v⟫_ℝ • orthReject u v + orthReject u (orthReject v w) := by
    conv_lhs => rw [show w = ⟪w, v⟫_ℝ • v + orthReject v w by simp [orthReject_apply]]
    rw [orthReject_add, orthReject_smul]
  rw [hrej]; refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_orthReject_le hu _).trans hR))
  rw [norm_smul, Real.norm_eq_abs, norm_orthReject_unit_eq_dirSine hv hu, dirSine_comm v u]
  exact mul_le_mul hL hsin (dirSine_nonneg _ _) (le_trans (abs_nonneg _) hL)

private lemma abs_inner_dirSine_le {n : ℕ} {u v w : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {δ R θ : ℝ} (hδ : |⟪w, v⟫_ℝ| ≤ δ) (hw : ‖w‖ ≤ R)
    (hsin : dirSine u v ≤ θ) : |⟪w, u⟫_ℝ| ≤ δ + R * θ := by
  have hcs_n : |⟪u, v⟫_ℝ| ≤ 1 := by simpa [hu, hv] using abs_real_inner_le_norm u v
  have hcs_r : |⟪w, orthReject v u⟫_ℝ| ≤ R * θ := by
    have h1 := abs_real_inner_le_norm w (orthReject v u)
    rw [norm_orthReject_unit_eq_dirSine hu hv] at h1
    exact h1.trans (mul_le_mul hw hsin (dirSine_nonneg _ _) (le_trans (norm_nonneg _) hw))
  conv_lhs => rw [show u = ⟪u, v⟫_ℝ • v + orthReject v u by simp [orthReject_apply],
    inner_add_right, real_inner_smul_right]
  exact (by rw [← abs_mul]; exact abs_add_le _ _ : _ ≤ |⟪u, v⟫_ℝ| * |⟪w, v⟫_ℝ| +
    |⟪w, orthReject v u⟫_ℝ|).trans ((add_le_add (mul_le_mul hcs_n hδ (abs_nonneg _) zero_le_one)
    hcs_r).trans_eq (by ring))

/-- Second-moment identity for a finite family of measurable finite-measure sets: the integral of
the squared multiplicity function equals the sum of pairwise intersection volumes. -/
theorem integral_sum_indicator_sq_eq {ι E : Type*} [MeasureSpace E] (𝕋 : Finset ι)
    (toSet : ι → Set E) (hmeas : ∀ T ∈ 𝕋, MeasurableSet (toSet T))
    (hfin : ∀ T ∈ 𝕋, volume (toSet T) < ⊤) :
    ∫ x, (∑ T ∈ 𝕋, (toSet T).indicator (fun _ ↦ (1 : ℝ)) x) ^ 2 ∂volume =
      ∑ T₁ ∈ 𝕋, ∑ T₂ ∈ 𝕋, volume.real (toSet T₁ ∩ toSet T₂) := by
  have hg_int {T₁ T₂ : ι} (h₁ : T₁ ∈ 𝕋) (h₂ : T₂ ∈ 𝕋) :
      Integrable (fun x ↦ (toSet T₁ ∩ toSet T₂).indicator (fun _ ↦ (1 : ℝ)) x) volume :=
    (integrable_indicator_iff ((hmeas T₁ h₁).inter (hmeas T₂ h₂))).2
      (integrableOn_const (lt_of_le_of_lt (measure_mono inter_subset_left) (hfin T₁ h₁)).ne)
  simp_rw [sq_sum_indicator_eq 𝕋 toSet]
  rw [integral_finsetSum _ fun T₁ h₁ ↦ integrable_finsetSum _ fun T₂ h₂ ↦ hg_int h₁ h₂]
  refine Finset.sum_congr rfl fun T₁ h₁ ↦ ?_
  rw [integral_finsetSum _ fun T₂ h₂ ↦ hg_int h₁ h₂]
  exact Finset.sum_congr rfl fun T₂ h₂ ↦ integral_indicator_one ((hmeas T₁ h₁).inter (hmeas T₂ h₂))

/-- Second-moment identity for a finite family of Euclidean tubes in `ℝ^n`. -/
theorem integral_sum_indicator_tube_sq_eq {n : ℕ} (𝕋 : Finset (EuclideanTube n)) :
    ∫ x, (∑ T ∈ 𝕋, T.toSet.indicator (fun _ ↦ (1 : ℝ)) x) ^ 2 ∂volume =
      ∑ T₁ ∈ 𝕋, ∑ T₂ ∈ 𝕋, volume.real (T₁.toSet ∩ T₂.toSet) :=
  integral_sum_indicator_sq_eq 𝕋 EuclideanTube.toSet (fun T _ ↦ T.measurableSet_toSet)
    (fun T _ ↦ T.volume_toSet_lt_top)

/-- Cauchy–Schwarz $L^2$ upper bound on `MeasureTheory.typicalMultiplicity`:
`typicalMultiplicity 𝕋 toSet ≤`
`(∑ T₁ ∈ 𝕋, ∑ T₂ ∈ 𝕋, volume.real (toSet T₁ ∩ toSet T₂)) / ∑ T ∈ 𝕋, volume.real (toSet T)`. -/
theorem typicalMultiplicity_le_sum_inter_div {ι E : Type*} [MeasureSpace E]
    (𝕋 : Finset ι) (toSet : ι → Set E) (hmeas : ∀ T ∈ 𝕋, MeasurableSet (toSet T))
    (hfin : ∀ T ∈ 𝕋, volume (toSet T) < ⊤) :
    typicalMultiplicity 𝕋 toSet ≤
      (∑ T₁ ∈ 𝕋, ∑ T₂ ∈ 𝕋, volume.real (toSet T₁ ∩ toSet T₂)) /
        ∑ T ∈ 𝕋, volume.real (toSet T) := by
  have hsum_nonneg : 0 ≤ ∑ T ∈ 𝕋, volume.real (toSet T) :=
    Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  rcases hsum_nonneg.eq_or_lt with h0 | hpos
  · rw [typicalMultiplicity_def, ← h0, zero_div, div_zero]
  let c := typicalMultiplicity 𝕋 toSet; let U := unionTubeSet 𝕋 toSet
  have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion 𝕋 hmeas
  have hU_fin : volume U < ⊤ :=
    (measure_biUnion_finset_le 𝕋 toSet).trans_lt (ENNReal.sum_lt_top.mpr hfin)
  let f (x : E) := ∑ T ∈ 𝕋, (toSet T).indicator (fun _ ↦ (1 : ℝ)) x
  let g (x : E) := U.indicator (fun _ ↦ (1 : ℝ)) x
  have hf_int : Integrable f volume := integrable_finsetSum _ fun T hT ↦
    (integrable_indicator_iff (hmeas T hT)).2 (integrableOn_const (hfin T hT).ne)
  have hg_int : Integrable g volume :=
    (integrable_indicator_iff hU_meas).2 (integrableOn_const hU_fin.ne)
  have hf2_int : Integrable (fun x ↦ f x ^ 2) volume := by
    simp_rw [f, sq_sum_indicator_eq 𝕋 toSet]
    exact integrable_finsetSum _ fun T₁ h₁ ↦ integrable_finsetSum _ fun T₂ h₂ ↦
      (integrable_indicator_iff ((hmeas T₁ h₁).inter (hmeas T₂ h₂))).2
        (integrableOn_const (lt_of_le_of_lt (measure_mono inter_subset_left) (hfin T₁ h₁)).ne)
  have hquad_eq (x) : (f x - c * g x) ^ 2 = (f x ^ 2 - 2 * c * f x) + c ^ 2 * g x := by
    by_cases hxU : x ∈ U
    · dsimp [g]; rw [indicator_of_mem hxU]; ring
    · have hfx : f x = 0 := Finset.sum_eq_zero fun T hT ↦
        indicator_of_notMem (fun hxT ↦ hxU (subset_unionTubeSet hT hxT)) _
      have hgx : g x = 0 := indicator_of_notMem hxU _; rw [hfx, hgx]; ring
  have hint_nonneg : 0 ≤ ∫ x, ((f x ^ 2 - 2 * c * f x) + c ^ 2 * g x) ∂volume :=
    integral_nonneg fun x ↦ by rw [← hquad_eq x]; exact sq_nonneg _
  have hint_f : ∫ x, f x ∂volume = ∑ T ∈ 𝕋, volume.real (toSet T) := by
    dsimp [f]; rw [integral_finsetSum _ fun T hT ↦
      (integrable_indicator_iff (hmeas T hT)).2 (integrableOn_const (hfin T hT).ne)]
    exact Finset.sum_congr rfl fun T hT ↦ integral_indicator_one (hmeas T hT)
  have hsq_rel : c ^ 2 * volume.real U = c * ∑ T ∈ 𝕋, volume.real (toSet T) := by
    rw [sum_volume_real_eq_typicalMultiplicity_mul_volume_real_union hfin]; ring
  have hsub_int : Integrable (fun x ↦ f x ^ 2 - 2 * c * f x) volume :=
    hf2_int.sub (hf_int.const_mul (2 * c))
  rw [integral_add hsub_int (hg_int.const_mul (c ^ 2)),
    integral_sub hf2_int (hf_int.const_mul (2 * c)), integral_const_mul, integral_const_mul,
    hint_f, show ∫ x, g x ∂volume = volume.real U from integral_indicator_one hU_meas,
    hsq_rel] at hint_nonneg
  rw [← integral_sum_indicator_sq_eq 𝕋 toSet hmeas hfin]; exact (le_div_iff₀ hpos).mpr (by linarith)

private lemma typicalMultiplicity_le_of_uniform_vol {ι E : Type*} [MeasureSpace E]
    (𝕋 : Finset ι) (toSet : ι → Set E) (hmeas : ∀ T ∈ 𝕋, MeasurableSet (toSet T))
    (hfin : ∀ T ∈ 𝕋, volume (toSet T) < ⊤) {v₀ B : ℝ} (hv₀ : 0 < v₀) (hB : 0 ≤ B)
    (hvol : ∀ T ∈ 𝕋, volume.real (toSet T) = v₀)
    (hL2 : ∫ x, (∑ T ∈ 𝕋, (toSet T).indicator (fun _ ↦ (1 : ℝ)) x) ^ 2 ∂volume ≤
      B * (𝕋.card : ℝ) * v₀) : typicalMultiplicity 𝕋 toSet ≤ B := by
  rcases 𝕋.eq_empty_or_nonempty with rfl | h𝕋ne
  · simp [typicalMultiplicity_empty, hB]
  have hcs := typicalMultiplicity_le_sum_inter_div 𝕋 toSet hmeas hfin
  rw [← integral_sum_indicator_sq_eq 𝕋 toSet hmeas hfin,
    Finset.sum_congr rfl hvol, Finset.sum_const, nsmul_eq_mul] at hcs
  have hcard_pos : (0 : ℝ) < 𝕋.card := Nat.cast_pos.mpr (Finset.Nonempty.card_pos h𝕋ne)
  refine hcs.trans ((div_le_div_of_nonneg_right hL2 (mul_pos hcard_pos hv₀).le).trans_eq ?_)
  have hcard_ne : (𝕋.card : ℝ) ≠ 0 := hcard_pos.ne'; field_simp

/-- Convex-packing cardinality bound on the number of unit-length `δ`-tubes in `𝕋` intersecting
a fixed unit-length `δ`-tube `T₁` at projective sine at most `θ ≥ δ`. -/
theorem card_inter_tube_dirSine_le {n : ℕ} {δ θ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hθ : δ ≤ θ)
    {𝕋 : Finset (EuclideanTube n)} (h𝕋 : ∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1)
    {T₁ : EuclideanTube n} (hT₁ : T₁.radius = δ ∧ T₁.length = 1) :
    ({T₂ : EuclideanTube n | T₂ ∈ 𝕋 ∧ (T₁.toSet ∩ T₂.toSet).Nonempty ∧
        dirSine T₁.dir T₂.dir ≤ θ}.ncard : ℝ) ≤
      7 * 4 ^ (n - 1) * maxConvexDensity 𝕋 EuclideanTube.toSet * (θ / δ) ^ (n - 1) := by
  classical
  have hθ_pos : 0 < θ := lt_of_lt_of_le hδ hθ
  let K : EuclideanTube n :=
    { center := T₁.center, dir := T₁.dir, radius := 3 * δ + θ, length := 7,
      norm_dir := T₁.norm_dir, radius_pos := by positivity, length_pos := by norm_num }
  let 𝕋_θ := 𝕋.filter (fun T₂ : EuclideanTube n ↦
    (T₁.toSet ∩ T₂.toSet).Nonempty ∧ dirSine T₁.dir T₂.dir ≤ θ)
  rw [show ({T₂ : EuclideanTube n | T₂ ∈ 𝕋 ∧ (T₁.toSet ∩ T₂.toSet).Nonempty ∧
      dirSine T₁.dir T₂.dir ≤ θ}.ncard : ℝ) = (𝕋_θ.card : ℝ) by
    norm_cast; rw [← ncard_coe_finset 𝕋_θ]; congr 1; ext T₂; simp [𝕋_θ]]
  have hsub : ∀ T₂ ∈ 𝕋_θ, T₂.toSet ⊆ K.toSet := fun T₂ hT₂ x hx ↦ by
    rcases (Finset.mem_filter.mp hT₂).2 with ⟨⟨x₀, hx₀₁, hx₀₂⟩, hsin⟩
    have hT₂_p := h𝕋 T₂ (Finset.mem_filter.mp hT₂).1
    rw [EuclideanTube.mem_toSet_iff] at hx hx₀₁ hx₀₂ ⊢
    have hnb (z : EuclideanSpace ℝ (Fin n)) (hz : ‖orthReject T₂.dir (z - T₂.center)‖ ≤ T₂.radius ∧
        |⟪z - T₂.center, T₂.dir⟫_ℝ| ≤ T₂.length / 2) : ‖z - T₂.center‖ ≤ 1 / 2 + δ := by
      have hpyth := norm_sq_eq_inner_sq_add_norm_orthReject_sq T₂.norm_dir (z - T₂.center)
      have h1 : ⟪z - T₂.center, T₂.dir⟫_ℝ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hT₂_p.2 ▸ hz.2) 2
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (hT₂_p.1 ▸ hz.1) 2
      nlinarith [norm_nonneg (z - T₂.center), hδ.le]
    have hxx₀ : ‖x - x₀‖ ≤ 1 + 2 * δ := by
      rw [show x - x₀ = (x - T₂.center) - (x₀ - T₂.center) by abel]
      exact (norm_sub_le _ _).trans (by linarith [hnb x hx, hnb x₀ hx₀₂])
    have hax2 : |⟪x - x₀, T₂.dir⟫_ℝ| ≤ 1 := by
      rw [show x - x₀ = (x - T₂.center) - (x₀ - T₂.center) by abel, inner_sub_left]
      exact (abs_sub _ _).trans (by linarith [hT₂_p.2 ▸ hx.2, hT₂_p.2 ▸ hx₀₂.2])
    have hrej2 : ‖orthReject T₂.dir (x - x₀)‖ ≤ 2 * δ := by
      rw [show x - x₀ = (x - T₂.center) - (x₀ - T₂.center) by abel, orthReject_sub]
      exact (norm_sub_le _ _).trans (by linarith [hT₂_p.1 ▸ hx.1, hT₂_p.1 ▸ hx₀₂.1])
    refine ⟨?_, ?_⟩
    · have h2 := norm_orthReject_dirSine_le T₁.norm_dir T₂.norm_dir hax2 hrej2 hsin
      rw [show x - T₁.center = (x₀ - T₁.center) + (x - x₀) by abel, orthReject_add]
      exact (norm_add_le _ _).trans (by linarith [hT₁.1 ▸ hx₀₁.1])
    · have hcs : |⟪x - x₀, T₁.dir⟫_ℝ| ≤ 1 + 2 * δ := by
        have h1 := abs_real_inner_le_norm (x - x₀) T₁.dir; rw [T₁.norm_dir, mul_one] at h1
        exact h1.trans hxx₀
      dsimp [K]; rw [show x - T₁.center = (x₀ - T₁.center) + (x - x₀) by abel, inner_add_left]
      exact (abs_add_le _ _).trans (by linarith [hT₁.2 ▸ hx₀₁.2])
  let ω := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)
  have hω_pos : 0 < ω := volume_real_closedBall_one_pos (n - 1)
  have hcard := card_filter_le_of_convex_container (Finset.filter_subset _ 𝕋) EuclideanTube.toSet
    K.convex_toSet K.volume_real_toSet_pos (mul_pos (pow_pos hδ _) hω_pos)
    (fun T hT ↦ by
      have hTm := (Finset.mem_filter.mp hT).1
      rw [T.volume_real_toSet, (h𝕋 T hTm).1, (h𝕋 T hTm).2, one_mul]) hsub
  have hK_vol : volume.real K.toSet ≤ 7 * (4 * θ) ^ (n - 1) * ω := by
    rw [K.volume_real_toSet]; dsimp [K]; gcongr; linarith
  exact hcard.trans <| (by gcongr; exact maxConvexDensity_nonneg _ _ :
    _ ≤ maxConvexDensity 𝕋 EuclideanTube.toSet * (7 * (4 * θ) ^ (n - 1) * ω) / (δ ^ (n - 1) * ω))
    |>.trans_eq (by rw [mul_pow, div_pow]; field_simp)

private lemma dyadic_band_cover {δ s : ℝ} (hδ : 0 < δ) (hs : s ≤ 1) :
    let N := ⌊Real.log (1 / δ) / Real.log 2⌋₊ + 1
    s ≤ δ ∨ ∃ k ∈ Finset.range N, (2 : ℝ) ^ k * δ < s ∧ s ≤ (2 : ℝ) ^ (k + 1) * δ := by
  classical
  intro N; by_cases h0 : s ≤ δ
  · exact Or.inl h0
  · right; have hs_gt : δ < s := not_le.mp h0
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlt_N : Real.log (1 / δ) / Real.log 2 < (N : ℝ) := by
      dsimp [N]; push_cast; exact Nat.lt_floor_add_one (Real.log (1 / δ) / Real.log 2)
    have hexp_lt : 1 / δ < (2 : ℝ) ^ N := by
      have h1 := Real.exp_lt_exp.mpr ((div_lt_iff₀ hlog2).mp hlt_N)
      rwa [Real.exp_log (one_div_pos.mpr hδ), Real.exp_nat_mul, Real.exp_log two_pos] at h1
    have hs_lt_N : s < (2 : ℝ) ^ N * δ := by linarith [(div_lt_iff₀ hδ).mp hexp_lt]
    have hex : ∃ m : ℕ, s ≤ (2 : ℝ) ^ (m + 1) * δ :=
      ⟨N - 1, by rw [Nat.sub_add_cancel (by omega : 1 ≤ N)]; exact hs_lt_N.le⟩
    let k := Nat.find hex
    refine ⟨k, Finset.mem_range.mpr (by
      have hk_le := Nat.find_min' hex
        (by rw [Nat.sub_add_cancel (by omega : 1 ≤ N)]; exact hs_lt_N.le); omega),
      ?_, Nat.find_spec hex⟩
    cases hk : k with
    | zero => simpa using hs_gt
    | succ m => have hlt : m < k := hk ▸ Nat.lt_succ_self m; exact not_le.mp (Nat.find_min hex hlt)

private lemma dyadic_steps_le_log {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let N := ⌊Real.log (1 / δ) / Real.log 2⌋₊ + 1
    (N : ℝ) ≤ Real.log (2 / δ) / Real.log 2 ∧ 1 ≤ Real.log (2 / δ) / Real.log 2 ∧
      (2 : ℝ) ^ N ≤ 2 / δ := by
  intro N; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hfl : ((⌊Real.log (1 / δ) / Real.log 2⌋₊ : ℕ) : ℝ) ≤ Real.log (1 / δ) / Real.log 2 :=
    Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div hδ).mpr hδ1)) hlog2.le)
  have hlog_eq : Real.log (2 / δ) = Real.log 2 + Real.log (1 / δ) := by
    rw [show 2 / δ = 2 * (1 / δ) by ring, Real.log_mul two_ne_zero (one_div_ne_zero hδ.ne')]
  have hN_le : (N : ℝ) ≤ Real.log (2 / δ) / Real.log 2 := by
    dsimp [N]; push_cast
    exact (by linarith : ((⌊Real.log (1 / δ) / Real.log 2⌋₊ : ℕ) : ℝ) + 1 ≤
      Real.log (1 / δ) / Real.log 2 + 1).trans_eq (by rw [hlog_eq]; field_simp; ring)
  have hpow_le : (2 : ℝ) ^ (N - 1) ≤ 1 / δ := by
    have hmul : ((N - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (1 / δ) := by
      rw [show ((N - 1 : ℕ) : ℝ) = (⌊Real.log (1 / δ) / Real.log 2⌋₊ : ℝ) by simp [N]]
      exact (le_div_iff₀ hlog2).mp hfl
    have hexp := Real.exp_le_exp.mpr hmul
    rwa [Real.exp_nat_mul, Real.exp_log two_pos, Real.exp_log (one_div_pos.mpr hδ)] at hexp
  have hpow_N : (2 : ℝ) ^ N ≤ 2 / δ :=
    (show (2 : ℝ) ^ N = 2 * (2 : ℝ) ^ (N - 1) by
      rw [← pow_succ', Nat.sub_add_cancel (by dsimp [N]; omega)]).trans_le <|
      (mul_le_mul_of_nonneg_left hpow_le zero_le_two).trans_eq (by ring)
  exact ⟨hN_le, le_trans (by norm_cast; omega : (1 : ℝ) ≤ N) hN_le, hpow_N⟩

private lemma sum_dyadic_bands_le {ι : Type*} (𝕋 : Finset ι) {δ : ℝ} (hδ : 0 < δ)
    (s : ι → ℝ) (hs1 : ∀ T ∈ 𝕋, s T ≤ 1) (f : ι → ℝ) (hf0 : ∀ T ∈ 𝕋, 0 ≤ f T)
    {B₀ : ℝ} (hB₀ : ∑ T ∈ 𝕋 with s T ≤ δ, f T ≤ B₀)
    {Bk : ℕ → ℝ} (hBk : ∀ k ∈ Finset.range (⌊Real.log (1 / δ) / Real.log 2⌋₊ + 1),
      ∑ T ∈ 𝕋 with (2 : ℝ) ^ k * δ < s T ∧ s T ≤ (2 : ℝ) ^ (k + 1) * δ, f T ≤ Bk k) :
    ∑ T ∈ 𝕋, f T ≤ B₀ + ∑ k ∈ Finset.range (⌊Real.log (1 / δ) / Real.log 2⌋₊ + 1), Bk k := by
  classical
  let N := ⌊Real.log (1 / δ) / Real.log 2⌋₊ + 1
  have hpw : ∀ T ∈ 𝕋, f T ≤ (if s T ≤ δ then f T else 0) + ∑ k ∈ Finset.range N,
      if (2 : ℝ) ^ k * δ < s T ∧ s T ≤ (2 : ℝ) ^ (k + 1) * δ then f T else 0 := fun T hT ↦ by
    rcases dyadic_band_cover hδ (hs1 T hT) with hle | ⟨k, hk, hk1, hk2⟩
    · simp only [hle, ↓reduceIte]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> [exact hf0 T hT; exact le_rfl])
    · have hsing := Finset.single_le_sum (f := fun j ↦
          if (2 : ℝ) ^ j * δ < s T ∧ s T ≤ (2 : ℝ) ^ (j + 1) * δ then f T else 0)
        (fun _ _ ↦ by split_ifs <;> [exact hf0 T hT; exact le_rfl]) hk
      simp only [hk1, hk2, and_self, ↓reduceIte] at hsing
      exact le_add_of_nonneg_of_le (by split_ifs <;> [exact hf0 T hT; exact le_rfl]) hsing
  exact (Finset.sum_le_sum hpw).trans <|
    (by rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_comm]; congr 1
        exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_filter _ _).symm : _ =
      (∑ T ∈ 𝕋 with s T ≤ δ, f T) + ∑ k ∈ Finset.range N,
        ∑ T ∈ 𝕋 with (2 : ℝ) ^ k * δ < s T ∧ s T ≤ (2 : ℝ) ^ (k + 1) * δ, f T).trans_le
    (add_le_add hB₀ (Finset.sum_le_sum hBk))

private lemma sum_volume_real_inter_dyadic_gen {ι E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasureSpace E] [FiniteDimensional ℝ E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] (𝕋 : Finset ι) (toSet : ι → Set E) (dir : ι → E')
    (hfin : ∀ T ∈ 𝕋, volume (toSet T) < ⊤) {p : ℕ} (hp : 1 ≤ p) {δ A B c₀ : ℝ}
    (hδ : 0 < δ) (hB : 0 ≤ B) (hc₀ : 0 ≤ c₀)
    (hvol0 : ∀ T ∈ 𝕋, volume.real (toSet T) ≤ c₀ * δ ^ p)
    (hcard : ∀ T₁ ∈ 𝕋, ∀ θ, δ ≤ θ →
      ({T₂ : ι | T₂ ∈ 𝕋 ∧ (toSet T₁ ∩ toSet T₂).Nonempty ∧
        dirSine (dir T₁) (dir T₂) ≤ θ}.ncard : ℝ) ≤ A * maxConvexDensity 𝕋 toSet * (θ / δ) ^ p)
    (hinter : ∀ T₁ ∈ 𝕋, ∀ T₂ ∈ 𝕋, 0 < dirSine (dir T₁) (dir T₂) →
      volume.real (toSet T₁ ∩ toSet T₂) ≤ B * δ ^ (p + 1) / dirSine (dir T₁) (dir T₂))
    {T₁ : ι} (hT₁ : T₁ ∈ 𝕋) :
    ∑ T₂ ∈ 𝕋, volume.real (toSet T₁ ∩ toSet T₂) ≤
      c₀ * A * maxConvexDensity 𝕋 toSet * δ ^ p +
        2 ^ p * A * B * maxConvexDensity 𝕋 toSet * δ ^ p *
          ∑ k ∈ Finset.range (⌊Real.log (1 / δ) / Real.log 2⌋₊ + 1),
            ((2 : ℝ) ^ (p - 1)) ^ k := by
  classical
  let M := maxConvexDensity 𝕋 toSet; have hM_nonneg : 0 ≤ M := maxConvexDensity_nonneg 𝕋 toSet
  let 𝕋_ne := 𝕋.filter (fun T₂ : ι ↦ (toSet T₁ ∩ toSet T₂).Nonempty)
  have hfilt : ∑ T₂ ∈ 𝕋, volume.real (toSet T₁ ∩ toSet T₂) =
      ∑ T₂ ∈ 𝕋_ne, volume.real (toSet T₁ ∩ toSet T₂) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun T₂ _ ↦ ?_
    split_ifs with hne
    · rfl
    · rw [not_nonempty_iff_eq_empty.mp hne, measureReal_empty]
  rw [hfilt]
  have hdy := sum_dyadic_bands_le 𝕋_ne hδ (fun T₂ ↦ dirSine (dir T₁) (dir T₂))
    (fun _ _ ↦ dirSine_le_one _ _) (fun T₂ ↦ volume.real (toSet T₁ ∩ toSet T₂))
    (fun _ _ ↦ measureReal_nonneg) (B₀ := c₀ * A * M * δ ^ p)
    (Bk := fun k ↦ 2 ^ p * A * B * M * δ ^ p * ((2 : ℝ) ^ (p - 1)) ^ k)
  rw [← Finset.mul_sum] at hdy; refine hdy ?_ ?_
  · have hsub0 : ((𝕋_ne.filter (fun T₂ : ι ↦ dirSine (dir T₁) (dir T₂) ≤ δ)).card : ℝ) ≤
        ({T₂ : ι | T₂ ∈ 𝕋 ∧ (toSet T₁ ∩ toSet T₂).Nonempty ∧
          dirSine (dir T₁) (dir T₂) ≤ δ}.ncard : ℝ) := by
      rw [← ncard_coe_finset]
      exact Nat.cast_le.mpr (ncard_le_ncard (fun T₂ hT₂ ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, 𝕋_ne] at hT₂
        exact ⟨hT₂.1.1, hT₂.1.2, hT₂.2⟩) (𝕋.finite_toSet.subset fun _ h ↦ h.1))
    have hcard0 := hsub0.trans (hcard T₁ hT₁ δ (le_refl δ))
    rw [div_self hδ.ne', one_pow, mul_one] at hcard0
    refine (Finset.sum_le_sum fun T₂ hT₂ ↦ (measureReal_mono inter_subset_right
      (hfin T₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hT₂).1).1).ne).trans
      (hvol0 T₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hT₂).1).1)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard0 (mul_nonneg hc₀ (pow_nonneg hδ.le p))).trans_eq
      (by ring)
  · intro k _
    have hθ : δ ≤ (2 : ℝ) ^ (k + 1) * δ := le_mul_of_one_le_left hδ.le (one_le_pow₀ one_le_two)
    let S_k := 𝕋_ne.filter (fun T₂ : ι ↦ (2 : ℝ) ^ k * δ < dirSine (dir T₁) (dir T₂) ∧
      dirSine (dir T₁) (dir T₂) ≤ (2 : ℝ) ^ (k + 1) * δ)
    have hcardk : (S_k.card : ℝ) ≤ A * M * ((2 : ℝ) ^ (k + 1)) ^ p := by
      have hsub : (S_k.card : ℝ) ≤ ({T₂ : ι | T₂ ∈ 𝕋 ∧ (toSet T₁ ∩ toSet T₂).Nonempty ∧
          dirSine (dir T₁) (dir T₂) ≤ (2 : ℝ) ^ (k + 1) * δ}.ncard : ℝ) := by
        rw [← ncard_coe_finset]
        exact Nat.cast_le.mpr (ncard_le_ncard (fun T₂ hT₂ ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, S_k, 𝕋_ne] at hT₂
          exact ⟨hT₂.1.1, hT₂.1.2, hT₂.2.2⟩) (𝕋.finite_toSet.subset fun _ h ↦ h.1))
      have h1 := hsub.trans (hcard T₁ hT₁ ((2 : ℝ) ^ (k + 1) * δ) hθ)
      rwa [show (2 : ℝ) ^ (k + 1) * δ / δ = (2 : ℝ) ^ (k + 1) by field_simp] at h1
    have hvolk : ∀ T₂ ∈ S_k, volume.real (toSet T₁ ∩ toSet T₂) ≤ B * δ ^ p / (2 : ℝ) ^ k :=
      fun T₂ hT₂ ↦ by
        have hTm := (Finset.mem_filter.mp (Finset.mem_filter.mp hT₂).1).1
        have hsin_gt := (Finset.mem_filter.mp hT₂).2.1
        exact (hinter T₁ hT₁ T₂ hTm (lt_trans (by positivity) hsin_gt)).trans
          ((div_le_div_of_nonneg_left (mul_nonneg hB (pow_nonneg hδ.le _)) (by positivity)
            hsin_gt.le).trans_eq (by rw [pow_succ]; field_simp))
    have h2pow_eq : ((2 : ℝ) ^ (k + 1)) ^ p = (2 : ℝ) ^ p * ((2 : ℝ) ^ p) ^ k := by
      rw [pow_succ', mul_pow, ← pow_mul, ← pow_mul, mul_comm k p]
    have h2split : ((2 : ℝ) ^ p) ^ k / (2 : ℝ) ^ k = ((2 : ℝ) ^ (p - 1)) ^ k := by
      rw [← div_pow]; congr 1; nth_rw 1 [← Nat.sub_add_cancel hp]; rw [pow_succ]; field_simp
    refine (Finset.sum_le_sum hvolk).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcardk
      (div_nonneg (mul_nonneg hB (pow_nonneg hδ.le p)) (by positivity))).trans_eq
      (by rw [h2pow_eq, ← h2split]; ring)

private lemma integral_sum_indicator_sq_dyadic_log_le {ι E E' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [FiniteDimensional ℝ E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    (𝕋 : Finset ι) (toSet : ι → Set E) (dir : ι → E')
    (hmeas : ∀ T ∈ 𝕋, MeasurableSet (toSet T)) (hfin : ∀ T ∈ 𝕋, volume (toSet T) < ⊤)
    {δ A B c₀ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hc₀ : 0 ≤ c₀)
    (hvol0 : ∀ T ∈ 𝕋, volume.real (toSet T) ≤ c₀ * δ)
    (hcard : ∀ T₁ ∈ 𝕋, ∀ θ, δ ≤ θ →
      ({T₂ : ι | T₂ ∈ 𝕋 ∧ (toSet T₁ ∩ toSet T₂).Nonempty ∧
        dirSine (dir T₁) (dir T₂) ≤ θ}.ncard : ℝ) ≤ A * maxConvexDensity 𝕋 toSet * (θ / δ))
    (hinter : ∀ T₁ ∈ 𝕋, ∀ T₂ ∈ 𝕋, 0 < dirSine (dir T₁) (dir T₂) →
      volume.real (toSet T₁ ∩ toSet T₂) ≤ B * δ ^ 2 / dirSine (dir T₁) (dir T₂)) :
    ∫ x, (∑ T ∈ 𝕋, (toSet T).indicator (fun _ ↦ (1 : ℝ)) x) ^ 2 ∂volume ≤
      ((c₀ * A + 2 * A * B) / Real.log 2) * maxConvexDensity 𝕋 toSet * (𝕋.card : ℝ) * δ *
        Real.log (2 / δ) := by
  rw [integral_sum_indicator_sq_eq 𝕋 toSet hmeas hfin]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨hN_le, h1_le, _⟩ := dyadic_steps_le_log hδ hδ1
  let M := maxConvexDensity 𝕋 toSet; have hM_nonneg : 0 ≤ M := maxConvexDensity_nonneg 𝕋 toSet
  have hinner (T₁ : ι) (hT₁ : T₁ ∈ 𝕋) : ∑ T₂ ∈ 𝕋, volume.real (toSet T₁ ∩ toSet T₂) ≤
      ((c₀ * A + 2 * A * B) / Real.log 2) * M * δ * Real.log (2 / δ) := by
    have hdy := sum_volume_real_inter_dyadic_gen 𝕋 toSet dir hfin (p := 1) le_rfl hδ hB hc₀
      (fun T hT ↦ by simpa using hvol0 T hT) (fun T₁ hT₁ θ hθ ↦ by simpa using hcard T₁ hT₁ θ hθ)
      (fun T₁ hT₁ T₂ hT₂ hs ↦ by simpa using hinter T₁ hT₁ T₂ hT₂ hs) hT₁
    simp only [pow_one, Nat.sub_self, pow_zero, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] at hdy
    have h1 := (mul_le_mul_of_nonneg_left h1_le (by positivity : 0 ≤ c₀ * A * M * δ)).trans_eq
      (show c₀ * A * M * δ * (Real.log (2 / δ) / Real.log 2) =
        (c₀ * A / Real.log 2) * M * δ * Real.log (2 / δ) by ring)
    have h2 := (mul_le_mul_of_nonneg_left hN_le (by positivity : 0 ≤ 2 * A * B * M * δ)).trans_eq
      (show 2 * A * B * M * δ * (Real.log (2 / δ) / Real.log 2) =
        (2 * A * B / Real.log 2) * M * δ * Real.log (2 / δ) by ring)
    rw [mul_one] at h1; exact (hdy.trans (add_le_add h1 h2)).trans_eq (by ring)
  exact (Finset.sum_le_sum hinner).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring)

/-- **Planar Córdoba $L^2$ inequality.** For any finite collection `𝕋` of unit-length `δ`-tubes
(`0 < δ ≤ 1`) in `ℝ^2`, `∫ x, (∑ T ∈ 𝕋, T.toSet.indicator 1 x)^2` is at most
`(952 / Real.log 2) * maxConvexDensity 𝕋 EuclideanTube.toSet * #𝕋 * δ * Real.log (2 / δ)`. -/
theorem integral_sum_indicator_tube_sq_le_two {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {𝕋 : Finset (EuclideanTube 2)} (h𝕋 : ∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1) :
    ∫ x, (∑ T ∈ 𝕋, T.toSet.indicator (fun _ ↦ (1 : ℝ)) x) ^ 2 ∂volume ≤
      (952 / Real.log 2) * maxConvexDensity 𝕋 EuclideanTube.toSet * (𝕋.card : ℝ) * δ *
        Real.log (2 / δ) := by
  have hω2 : volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) = 2 := by
    let T₀ : EuclideanTube 2 :=
      { center := 0, dir := EuclideanSpace.single 0 1, radius := 1, length := 1,
        norm_dir := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0,
        radius_pos := one_pos, length_pos := one_pos }
    have hv1 := T₀.volume_real_toSet; have hv2 := T₀.volume_real_toSet_two
    dsimp [T₀] at hv1 hv2; linarith
  exact (integral_sum_indicator_sq_dyadic_log_le 𝕋 EuclideanTube.toSet EuclideanTube.dir
    (fun T _ ↦ T.measurableSet_toSet) (fun T _ ↦ T.volume_toSet_lt_top)
    hδ hδ1 (A := 28) (B := 16) (c₀ := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun T hT ↦ by rw [T.volume_real_toSet_two, (h𝕋 T hT).1, (h𝕋 T hT).2, mul_one])
    (fun T₁ hT₁ θ hθ ↦ by
      have h1 := card_inter_tube_dirSine_le hδ hδ1 hθ h𝕋 (h𝕋 T₁ hT₁)
      simpa only [Nat.reduceSub, pow_one] using h1.trans_eq (by ring))
    (fun T₁ hT₁ T₂ hT₂ hs ↦ by
      have h1 := volume_real_inter_tube_le hδ (h𝕋 T₁ hT₁).1 (h𝕋 T₂ hT₂).1 hs
      rw [hω2] at h1; exact h1.trans_eq (by ring))).trans_eq (by norm_num)

/-- Logarithmic typical-multiplicity bound in `ℝ^2` (Córdoba's theorem):
`typicalMultiplicity 𝕋 ≤ (476 / Real.log 2) * maxConvexDensity 𝕋 * Real.log (2 / δ)`. -/
theorem typicalMultiplicity_tube_two_le_log {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {𝕋 : Finset (EuclideanTube 2)} (h𝕋 : ∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1) :
    typicalMultiplicity 𝕋 EuclideanTube.toSet ≤
      (476 / Real.log 2) * maxConvexDensity 𝕋 EuclideanTube.toSet * Real.log (2 / δ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2d : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hM := maxConvexDensity_nonneg 𝕋 EuclideanTube.toSet
  exact typicalMultiplicity_le_of_uniform_vol 𝕋 EuclideanTube.toSet
    (fun T _ ↦ T.measurableSet_toSet) (fun T _ ↦ T.volume_toSet_lt_top)
    (mul_pos zero_lt_two hδ) (by positivity)
    (fun T hT ↦ by rw [T.volume_real_toSet_two, (h𝕋 T hT).1, (h𝕋 T hT).2, mul_one])
    ((integral_sum_indicator_tube_sq_le_two hδ hδ1 h𝕋).trans_eq (by ring))

/-- **Unconditional 2-dimensional case of `MeasureTheory.HasConvexWolffKakeyaAt`.** -/
theorem hasConvexWolffKakeyaAt_two : HasConvexWolffKakeyaAt 2 := fun ε hε ↦ by
  refine ⟨(476 / Real.log 2) * (2 ^ ε / ε), by positivity, fun δ hδ hδ1 𝕋 h𝕋 ↦ ?_⟩
  have hlog_bound : Real.log (2 / δ) ≤ (2 ^ ε / ε) * δ ^ (-ε) := by
    have h2d_pos : 0 < 2 / δ := div_pos zero_lt_two hδ
    have hlog_le : Real.log ((2 / δ) ^ ε) ≤ (2 / δ) ^ ε :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2d_pos ε)).trans (by linarith)
    rw [Real.log_rpow h2d_pos] at hlog_le
    refine ((le_div_iff₀' hε).mpr hlog_le).trans_eq ?_
    rw [Real.div_rpow zero_le_two hδ.le, Real.rpow_neg hδ.le]; ring
  exact (typicalMultiplicity_tube_two_le_log hδ hδ1 h𝕋).trans
    ((mul_le_mul_of_nonneg_left hlog_bound (mul_nonneg
      (div_nonneg (by norm_num) (Real.log_pos one_lt_two).le)
      (maxConvexDensity_nonneg _ _))).trans_eq (by ring))

/-- **Córdoba's 2-dimensional Kakeya theorem:** `MeasureTheory.KakeyaVolumeConjectureAt 2` holds
unconditionally. -/
theorem kakeyaVolumeConjectureAt_two : KakeyaVolumeConjectureAt 2 :=
  kakeyaVolumeConjectureAt_of_hasConvexWolffKakeyaAt hasConvexWolffKakeyaAt_two

/-- Higher-dimensional ($n \ge 3$) $L^2$ upper bound for unit-length `δ`-tubes:
`∫ x, (∑ T ∈ 𝕋, T.toSet.indicator 1 x)^2` is at most
`63 * 16^(n-1) * ω_{n-1} * maxConvexDensity 𝕋 EuclideanTube.toSet * #𝕋 * δ`. -/
theorem integral_sum_indicator_tube_sq_le {n : ℕ} (hn : 3 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {𝕋 : Finset (EuclideanTube n)} (h𝕋 : ∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1) :
    ∫ x, (∑ T ∈ 𝕋, T.toSet.indicator (fun _ ↦ (1 : ℝ)) x) ^ 2 ∂volume ≤
      63 * 16 ^ (n - 1) * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) *
        maxConvexDensity 𝕋 EuclideanTube.toSet * (𝕋.card : ℝ) * δ := by
  rw [integral_sum_indicator_tube_sq_eq]
  let ω := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)
  let M := maxConvexDensity 𝕋 EuclideanTube.toSet
  have hω_pos : 0 < ω := volume_real_closedBall_one_pos (n - 1)
  have hM_nonneg : 0 ≤ M := maxConvexDensity_nonneg 𝕋 EuclideanTube.toSet
  let N := ⌊Real.log (1 / δ) / Real.log 2⌋₊ + 1
  obtain ⟨_, _, h2N⟩ := dyadic_steps_le_log hδ hδ1
  have hgeom_sum : ∑ k ∈ Finset.range N, ((2 : ℝ) ^ (n - 2)) ^ k ≤ ((2 : ℝ) ^ N) ^ (n - 2) := by
    let r : ℝ := (2 : ℝ) ^ (n - 2)
    have hr2 : 2 ≤ r := by
      simpa only [pow_one] using pow_le_pow_right₀ one_le_two (by omega : 1 ≤ n - 2)
    have hmul_le : ∑ k ∈ Finset.range N, r ^ k ≤ (∑ k ∈ Finset.range N, r ^ k) * (r - 1) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ r - 1)
        (Finset.sum_nonneg fun _ _ ↦ by positivity)
    linarith [hmul_le, geom_sum_mul r N,
      show r ^ N = ((2 : ℝ) ^ N) ^ (n - 2) by dsimp [r]; rw [← pow_mul, mul_comm, pow_mul]]
  have hrpow_bound : δ ^ (n - 1) * ((2 : ℝ) ^ N) ^ (n - 2) ≤ 2 ^ (n - 2) * δ :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2N (n - 2))
      (by positivity)).trans_eq (by
        rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, div_pow]; field_simp)
  have hinner (T₁ : EuclideanTube n) (hT₁ : T₁ ∈ 𝕋) :
      ∑ T₂ ∈ 𝕋, volume.real (T₁.toSet ∩ T₂.toSet) ≤ 63 * 16 ^ (n - 1) * ω * M * δ := by
    have hdy := sum_volume_real_inter_dyadic_gen 𝕋 EuclideanTube.toSet EuclideanTube.dir
      (fun T _ ↦ T.volume_toSet_lt_top) (p := n - 1) (by omega) hδ
      (A := 7 * 4 ^ (n - 1)) (B := 8 * ω) (c₀ := ω) (by positivity) hω_pos.le
      (fun T hT ↦ by rw [T.volume_real_toSet, (h𝕋 T hT).1, (h𝕋 T hT).2, one_mul, mul_comm])
      (fun T₁ hT₁ θ hθ ↦ card_inter_tube_dirSine_le hδ hδ1 hθ h𝕋 (h𝕋 T₁ hT₁))
      (fun T₁ hT₁ T₂ hT₂ hs ↦ by
        have h1 := volume_real_inter_tube_le hδ (h𝕋 T₁ hT₁).1 (h𝕋 T₂ hT₂).1 hs
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]; exact h1.trans_eq (by ring)) hT₁
    rw [show (n - 1 - 1 : ℕ) = n - 2 by omega] at hdy
    have hδ_pow : δ ^ (n - 1) ≤ δ :=
      (pow_le_pow_of_le_one hδ.le hδ1 (by omega : 1 ≤ n - 1)).trans_eq (pow_one δ)
    have h416 : (4 : ℝ) ^ (n - 1) ≤ 16 ^ (n - 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h2pow : (2 : ℝ) ^ (n - 2) ≤ 2 ^ (n - 1) := pow_le_pow_right₀ one_le_two (by omega)
    have hterm1 : ω * (7 * 4 ^ (n - 1)) * M * δ ^ (n - 1) ≤ 7 * 16 ^ (n - 1) * ω * M * δ :=
      (show ω * (7 * 4 ^ (n - 1)) * M * δ ^ (n - 1) = 7 * 4 ^ (n - 1) * ω * M * δ ^ (n - 1) by
        ring).trans_le (by gcongr)
    have hterm2 : 2 ^ (n - 1) * (7 * 4 ^ (n - 1)) * (8 * ω) * M * δ ^ (n - 1) *
          ∑ k ∈ Finset.range N, ((2 : ℝ) ^ (n - 2)) ^ k ≤ 56 * 16 ^ (n - 1) * ω * M * δ := by
      have hconst : 2 ^ (n - 1) * (7 * 4 ^ (n - 1)) * (8 * ω) = 56 * 8 ^ (n - 1) * ω := by
        rw [show (8 : ℝ) ^ (n - 1) = (2 * 4) ^ (n - 1) by norm_num, mul_pow]; ring
      rw [hconst]
      exact (show _ = 56 * 8 ^ (n - 1) * ω * M *
          (δ ^ (n - 1) * ∑ k ∈ Finset.range N, ((2 : ℝ) ^ (n - 2)) ^ k) by ring).trans_le <|
        (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hgeom_sum (by positivity)).trans
          hrpow_bound) (by positivity)).trans <|
          (show _ = 56 * (8 ^ (n - 1) * 2 ^ (n - 2)) * ω * M * δ by ring).trans_le <|
            (by gcongr : _ ≤ 56 * (8 ^ (n - 1) * 2 ^ (n - 1)) * ω * M * δ).trans_eq
              (by rw [← mul_pow]; norm_num)
    linarith
  exact (Finset.sum_le_sum hinner).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring)

private lemma exists_dirSine_separated_grid {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    let A : ℝ := 2 * √(2 * (n : ℝ))
    let M : ℕ := max 1 ⌊(A * δ)⁻¹⌋₊
    ∃ u : (Fin (n - 1) → Fin M) → EuclideanSpace ℝ (Fin n),
      (∀ k, ‖u k‖ = 1) ∧ (∀ k₁ k₂, k₁ ≠ k₂ → δ ≤ dirSine (u k₁) (u k₂)) ∧
      (2 * A * δ)⁻¹ ≤ (M : ℝ) := by
  intro A M; let m := n - 1
  let eFin : Fin (m + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel (by omega))
  have hsum_snoc (f : Fin (m + 1) → ℝ) :
      ∑ j : Fin n, f (eFin.symm j) = (∑ i : Fin m, f i.castSucc) + f (Fin.last m) := by
    rw [eFin.symm.sum_comp f, Fin.sum_univ_castSucc]
  have hM_ge : (2 * A * δ)⁻¹ ≤ (M : ℝ) := by
    rcases lt_or_ge (A * δ)⁻¹ 1 with hlt | hge
    · exact ((inv_lt_one₀ (by positivity)).mpr
        (by linarith [(inv_lt_one₀ (by positivity)).mp hlt])).le.trans
        (by exact_mod_cast le_max_left 1 ⌊(A * δ)⁻¹⌋₊)
    · have h1 : (1 : ℝ) ≤ ⌊(A * δ)⁻¹⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hge
      calc (2 * A * δ)⁻¹ = (A * δ)⁻¹ / 2 := by ring
        _ ≤ (⌊(A * δ)⁻¹⌋₊ : ℝ) := (div_le_iff₀ zero_lt_two).mpr
            (by linarith [Nat.lt_floor_add_one (A * δ)⁻¹])
        _ ≤ (M : ℝ) := by exact_mod_cast le_max_right 1 ⌊(A * δ)⁻¹⌋₊
  let y (k : Fin m → Fin M) (i : Fin m) : ℝ := ((k i : ℕ) : ℝ) * (√2 * δ)
  have hy_bound (k) (i) : 0 ≤ y k i ∧ y k i ≤ 1 / (2 * √(n : ℝ)) := by
    refine ⟨by positivity, ?_⟩
    rcases Nat.eq_zero_or_pos ⌊(A * δ)⁻¹⌋₊ with hfl0 | hfl_pos
    · have hM1 : M = 1 := max_eq_left (by omega)
      have hk0 : (k i : ℕ) = 0 := by have := (k i).isLt; omega
      simp [y, hk0]
    · have hM_eq : (M : ℝ) = ⌊(A * δ)⁻¹⌋₊ := by
        exact_mod_cast max_eq_right (Nat.succ_le_of_lt hfl_pos)
      have hk_lt : ((k i : ℕ) : ℝ) ≤ (A * δ)⁻¹ :=
        hM_eq ▸ (by exact_mod_cast (k i).isLt.le : ((k i : ℕ) : ℝ) ≤ (M : ℝ)) |>.trans
          (Nat.floor_le (by positivity))
      have hsq2 : √(2 * (n : ℝ)) = √2 * √(n : ℝ) := Real.sqrt_mul zero_le_two n
      have h2_ne : (√2 : ℝ) ≠ 0 := by positivity
      have hn_ne : (√(n : ℝ) : ℝ) ≠ 0 := by positivity
      exact (mul_le_mul_of_nonneg_right hk_lt (by positivity)).trans_eq
        (by dsimp [A]; rw [hsq2]; field_simp)
  have hy_sum_le (k) : ∑ i : Fin m, y k i ^ 2 ≤ 1 / 4 := by
    have hn_pos : (0 : ℝ) < n := by positivity
    refine (Finset.sum_le_sum fun i _ ↦
      pow_le_pow_left₀ (hy_bound k i).1 (hy_bound k i).2 2).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, one_pow,
      mul_pow, Real.sq_sqrt hn_pos.le]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1 : (m : ℝ) ≤ n)
      (by positivity)).trans_eq (by field_simp; norm_num)
  let zlast (k : Fin m → Fin M) : ℝ := √(1 - ∑ i : Fin m, y k i ^ 2)
  have hzlast_ge (k) : √3 / 2 ≤ zlast k :=
    (show √3 / 2 = √(3 / 4) by rw [Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]) ▸
      Real.sqrt_le_sqrt (by linarith [hy_sum_le k])
  let u (k : Fin m → Fin M) : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (y k) (zlast k) ∘ eFin.symm)
  have hu_norm (k) : ‖u k‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; convert Real.sqrt_one
    simp only [Real.norm_eq_abs, sq_abs, u, Function.comp_apply]
    rw [hsum_snoc (fun x ↦ Fin.snoc (α := fun _ ↦ ℝ) (y k) (zlast k) x ^ 2)]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, zlast]
    rw [Real.sq_sqrt (by linarith [hy_sum_le k])]; ring
  refine ⟨u, hu_norm, ?_, hM_ge⟩; intro k₁ k₂ hne
  have hinner_ge : 3 / 4 ≤ ⟪u k₁, u k₂⟫_ℝ := by
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, u, Function.comp_apply]
    rw [hsum_snoc (fun x ↦ Fin.snoc (α := fun _ ↦ ℝ) (y k₂) (zlast k₂) x *
      Fin.snoc (α := fun _ ↦ ℝ) (y k₁) (zlast k₁) x)]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hsum_nonneg : 0 ≤ ∑ i : Fin m, y k₂ i * y k₁ i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy_bound k₂ i).1 (hy_bound k₁ i).1
    have hprod_ge : 3 / 4 ≤ zlast k₂ * zlast k₁ :=
      (show 3 / 4 = (√3 / 2) * (√3 / 2) by
        rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num) ▸
        mul_le_mul (hzlast_ge k₂) (hzlast_ge k₁) (by positivity) (by positivity)
    linarith
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin m, k₁ i ≠ k₂ i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have hy_diff : 2 * δ ^ 2 ≤ ‖u k₁ - u k₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hsum : ∑ j : Fin n, ‖(u k₁ - u k₂) j‖ ^ 2 =
        ∑ i : Fin m, (y k₁ i - y k₂ i) ^ 2 + (zlast k₁ - zlast k₂) ^ 2 := by
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, u, Function.comp_apply]
      rw [hsum_snoc (fun x ↦ (Fin.snoc (α := fun _ ↦ ℝ) (y k₁) (zlast k₁) x -
        Fin.snoc (α := fun _ ↦ ℝ) (y k₂) (zlast k₂) x) ^ 2)]; simp
    rw [hsum]
    have h1 : (1 : ℝ) ≤ |((k₁ i₀ : ℕ) : ℝ) - ((k₂ i₀ : ℕ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr (Fin.val_ne_of_ne hi₀)))
    have hterm : 2 * δ ^ 2 ≤ (y k₁ i₀ - y k₂ i₀) ^ 2 := by
      rw [show (y k₁ i₀ - y k₂ i₀) ^ 2 = (|((k₁ i₀ : ℕ) : ℝ) - ((k₂ i₀ : ℕ) : ℝ)| *
          (√2 * δ)) ^ 2 by dsimp [y]; rw [mul_pow, sq_abs, ← mul_pow]; ring]
      exact (show 2 * δ ^ 2 = (1 * (√2 * δ)) ^ 2 by
        rw [one_mul, mul_pow, Real.sq_sqrt zero_le_two]).trans_le (by gcongr)
    linarith [Finset.single_le_sum (f := fun i : Fin m ↦ (y k₁ i - y k₂ i) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀), sq_nonneg (zlast k₁ - zlast k₂)]
  have hnorm_sub_sq : ‖u k₁ - u k₂‖ ^ 2 = 2 - 2 * ⟪u k₁, u k₂⟫_ℝ := by
    rw [norm_sub_sq_real, hu_norm k₁, hu_norm k₂]; ring
  have hnonneg : 0 ≤ 1 - ⟪u k₁, u k₂⟫_ℝ ^ 2 := by
    have hcs := abs_real_inner_le_norm (u k₁) (u k₂); rw [hu_norm k₁, hu_norm k₂, mul_one] at hcs
    nlinarith [sq_abs ⟪u k₁, u k₂⟫_ℝ, abs_nonneg ⟪u k₁, u k₂⟫_ℝ]
  have hsin_sq : δ ^ 2 ≤ dirSine (u k₁) (u k₂) ^ 2 := by
    rw [dirSine_of_norm_eq_one (hu_norm k₁) (hu_norm k₂), Real.sq_sqrt hnonneg]
    have h1sub : δ ^ 2 ≤ 1 - ⟪u k₁, u k₂⟫_ℝ := by linarith
    have h1add : 1 ≤ 1 + ⟪u k₁, u k₂⟫_ℝ := by linarith
    calc δ ^ 2 = δ ^ 2 * 1 := (mul_one _).symm
      _ ≤ (1 - ⟪u k₁, u k₂⟫_ℝ) * (1 + ⟪u k₁, u k₂⟫_ℝ) :=
          mul_le_mul h1sub h1add zero_le_one (le_trans (sq_nonneg δ) h1sub)
      _ = 1 - ⟪u k₁, u k₂⟫_ℝ ^ 2 := by ring
  nlinarith [dirSine_nonneg (u k₁) (u k₂)]

/-- **Bush sharpness lower bound.** In every dimension `2 ≤ n`, there exist constants `c, c' > 0`
such that for every scale `0 < δ ≤ 1`, there is an explicit `δ`-separated family `𝕋` of unit-length
`δ`-tubes centered at the origin with `#𝕋 ≥ c * δ ^ (-(n - 1))` and
`∫ x, (∑ T ∈ 𝕋, T.toSet.indicator 1 x)^2 ≥ c' * δ ^ (-(n - 2))`. -/
theorem exists_bush_tube_l2_lower_bound {n : ℕ} (hn : 2 ≤ n) :
    ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ∃ 𝕋 : Finset (EuclideanTube n),
          (∀ T ∈ 𝕋, T.center = 0 ∧ T.radius = δ ∧ T.length = 1) ∧
          (𝕋 : Set (EuclideanTube n)).Pairwise (fun T₁ T₂ ↦ δ ≤ dirSine T₁.dir T₂.dir) ∧
          c * δ ^ (-((n : ℝ) - 1)) ≤ (𝕋.card : ℝ) ∧
          c' * δ ^ (-((n : ℝ) - 2)) ≤
            ∫ x, (∑ T ∈ 𝕋, T.toSet.indicator (fun _ ↦ (1 : ℝ)) x) ^ 2 ∂volume := by
  classical
  let A := 2 * √(2 * (n : ℝ)); let c := (2 * A) ^ (-((n : ℝ) - 1))
  let ω_n := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω_pos : 0 < ω_n := volume_real_closedBall_one_pos n
  let c' := c ^ 2 * (2 : ℝ) ^ (-(n : ℝ)) * ω_n
  refine ⟨c, c', Real.rpow_pos_of_pos (by positivity) _, by positivity, fun δ hδ hδ1 ↦ ?_⟩
  obtain ⟨u, hu_norm, hu_dirSine, hM_ge⟩ := exists_dirSine_separated_grid hn hδ
  let T : (Fin (n - 1) → Fin (max 1 ⌊(A * δ)⁻¹⌋₊)) → EuclideanTube n := fun k ↦
    { center := 0, dir := u k, radius := δ, length := 1,
      norm_dir := hu_norm k, radius_pos := hδ, length_pos := one_pos }
  have hT_inj : Function.Injective T := fun k₁ k₂ heq ↦ by
    by_contra hne; have h1 := hu_dirSine k₁ k₂ hne
    have hdir : (T k₁).dir = (T k₂).dir := congrArg EuclideanTube.dir heq
    dsimp [T] at hdir; rw [hdir, dirSine_self_of_norm_eq_one (hu_norm k₂)] at h1; linarith
  let 𝕋 : Finset (EuclideanTube n) := Finset.univ.map ⟨T, hT_inj⟩
  have h𝕋_prop : ∀ T' ∈ 𝕋, T'.center = 0 ∧ T'.radius = δ ∧ T'.length = 1 := fun T' hT' ↦ by
    rcases Finset.mem_map.mp hT' with ⟨k, _, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  have h𝕋_sep : (𝕋 : Set (EuclideanTube n)).Pairwise
      (fun T₁ T₂ ↦ δ ≤ dirSine T₁.dir T₂.dir) := by
    intro T₁ hT₁ T₂ hT₂ hne
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hT₁) with ⟨k₁, _, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hT₂) with ⟨k₂, _, rfl⟩
    exact hu_dirSine k₁ k₂ fun h ↦ hne (congrArg T h)
  have hcard_ge : c * δ ^ (-((n : ℝ) - 1)) ≤ (𝕋.card : ℝ) := by
    rw [show (𝕋.card : ℝ) = ((max 1 ⌊(A * δ)⁻¹⌋₊ : ℕ) : ℝ) ^ (n - 1) by
      simp [𝕋, Finset.card_map, Fintype.card_fin]]
    have hM_le : (2 * A * δ)⁻¹ ≤ ((max 1 ⌊(A * δ)⁻¹⌋₊ : ℕ) : ℝ) := by dsimp [A]; exact hM_ge
    exact (show c * δ ^ (-((n : ℝ) - 1)) = ((2 * A * δ)⁻¹) ^ (n - 1) by
      dsimp [c]; rw [← Real.mul_rpow (by positivity) hδ.le, mul_assoc,
        ← (by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] :
          ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1),
        Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]).trans_le
      (pow_le_pow_left₀ (by positivity) hM_le _)
  have hball_sub : ∀ T' ∈ 𝕋, closedBall (0 : EuclideanSpace ℝ (Fin n)) (δ / 2) ⊆ T'.toSet :=
    fun T' hT' ↦ by
      have hp := h𝕋_prop T' hT'; simpa [hp.1] using closedBall_half_subset_tube hp.2.1 hp.2.2 hδ1
  let f (x : EuclideanSpace ℝ (Fin n)) := ∑ T' ∈ 𝕋, T'.toSet.indicator (fun _ ↦ (1 : ℝ)) x
  let b_ind (x : EuclideanSpace ℝ (Fin n)) :=
    (𝕋.card : ℝ) ^ 2 * (closedBall 0 (δ / 2)).indicator (fun _ ↦ (1 : ℝ)) x
  have hf_int : Integrable (fun x ↦ f x ^ 2) volume := by
    simp_rw [f, sq_sum_indicator_eq 𝕋 EuclideanTube.toSet]
    exact integrable_finsetSum _ fun T₁ _ ↦ integrable_finsetSum _ fun T₂ _ ↦
      (integrable_indicator_iff (T₁.measurableSet_toSet.inter T₂.measurableSet_toSet)).2
        (integrableOn_const
          (lt_of_le_of_lt (measure_mono inter_subset_left) T₁.volume_toSet_lt_top).ne)
  have hb_int : Integrable b_ind volume := ((integrable_indicator_iff measurableSet_closedBall).2
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)).const_mul _
  have hpw (x) : b_ind x ≤ f x ^ 2 := by
    by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (δ / 2)
    · have hfx : f x = (𝕋.card : ℝ) := by
        dsimp [f]; rw [Finset.sum_congr rfl fun T' hT' ↦ indicator_of_mem (hball_sub T' hT' hx) _]
        simp
      dsimp [b_ind]; rw [indicator_of_mem hx, mul_one, hfx]
    · dsimp [b_ind]; rw [indicator_of_notMem hx, mul_zero]; exact sq_nonneg _
  have hint_ge : (𝕋.card : ℝ) ^ 2 *
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) (δ / 2)) ≤ ∫ x, f x ^ 2 ∂volume := by
    refine (show _ = ∫ x, b_ind x ∂volume by
      dsimp [b_ind]; rw [integral_const_mul]
      change _ = _ * ∫ a, (closedBall (0 : EuclideanSpace ℝ (Fin n)) (δ / 2)).indicator
        (1 : EuclideanSpace ℝ (Fin n) → ℝ) a ∂volume
      rw [integral_indicator_one measurableSet_closedBall]).trans_le
        (integral_mono hb_int hf_int hpw)
  have hrpow_l2 : c' * δ ^ (-((n : ℝ) - 2)) ≤ (𝕋.card : ℝ) ^ 2 *
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) (δ / 2)) := by
    rw [show volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) (δ / 2)) =
        (2 : ℝ) ^ (-(n : ℝ)) * δ ^ (n : ℝ) * ω_n by
      rw [Measure.addHaar_real_closedBall' volume 0 (half_pos hδ).le, finrank_euclideanSpace_fin,
        div_pow, Real.rpow_neg zero_le_two, Real.rpow_natCast, Real.rpow_natCast]; ring]
    have hcard_sq : c ^ 2 * δ ^ (-2 * ((n : ℝ) - 1)) ≤ (𝕋.card : ℝ) ^ 2 :=
      (show (c * δ ^ (-((n : ℝ) - 1))) ^ 2 = c ^ 2 * δ ^ (-2 * ((n : ℝ) - 1)) by
        rw [mul_pow, ← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul hδ.le]; ring_nf) ▸
        pow_le_pow_left₀ (by positivity) hcard_ge 2
    exact (show c' * δ ^ (-((n : ℝ) - 2)) = (c ^ 2 * δ ^ (-2 * ((n : ℝ) - 1))) *
        ((2 : ℝ) ^ (-(n : ℝ)) * δ ^ (n : ℝ) * ω_n) by
      dsimp [c']; rw [show δ ^ (-((n : ℝ) - 2)) = δ ^ (-2 * ((n : ℝ) - 1)) * δ ^ (n : ℝ) by
        rw [← Real.rpow_add hδ]; congr 1; ring]; ring).trans_le
      (mul_le_mul_of_nonneg_right hcard_sq (by positivity))
  exact ⟨𝕋, h𝕋_prop, h𝕋_sep, hcard_ge, hrpow_l2.trans hint_ge⟩

end TubeL2Method

/-! ### 2. $L^2$ method for $\delta \times 1 \times 1$ slabs in $\mathbb{R}^3$ -/

section Slab3L2

/-- Predicate characterizing a 3-dimensional `EuclideanBox 3` of thickness `δ` along `frame 0`
and width `r` along `frame 1` and `frame 2`. -/
def IsEuclideanSlab3 (δ r : ℝ) (B : EuclideanBox 3) : Prop :=
  B.halfWidth 0 = δ / 2 ∧ B.halfWidth 1 = r / 2 ∧ B.halfWidth 2 = r / 2

/-- Definitional unfolding of `MeasureTheory.IsEuclideanSlab3`. -/
lemma isEuclideanSlab3_def (δ r : ℝ) (B : EuclideanBox 3) :
    IsEuclideanSlab3 δ r B =
      (B.halfWidth 0 = δ / 2 ∧ B.halfWidth 1 = r / 2 ∧ B.halfWidth 2 = r / 2) := rfl

/-- Characterization of `MeasureTheory.IsEuclideanSlab3`. -/
@[simp, grind =]
lemma isEuclideanSlab3_iff {δ r : ℝ} {B : EuclideanBox 3} :
    IsEuclideanSlab3 δ r B ↔
      B.halfWidth 0 = δ / 2 ∧ B.halfWidth 1 = r / 2 ∧ B.halfWidth 2 = r / 2 := Iff.rfl

/-- Exact 3-dimensional Lebesgue volume of a `δ × r × r` slab: `δ * r ^ 2`. -/
theorem IsEuclideanSlab3.volume_real_toSet {δ r : ℝ} {B : EuclideanBox 3}
    (hB : IsEuclideanSlab3 δ r B) : volume.real B.toSet = δ * r ^ 2 := by
  rw [B.volume_real_toSet, Fin.prod_univ_three, hB.1, hB.2.1, hB.2.2]; ring

/-- Upper bound on the intersection volume of two transverse `δ × r × r` slabs in `ℝ^3`:
`volume.real (S₁.toSet ∩ S₂.toSet) ≤ 32 * r * δ^2 / dirSine (S₁.frame 0) (S₂.frame 0)`. -/
theorem volume_real_inter_slab3_le {δ r : ℝ} {S₁ S₂ : EuclideanBox 3} (hδ : 0 < δ)
    (hS₁ : IsEuclideanSlab3 δ r S₁) (hS₂ : IsEuclideanSlab3 δ r S₂)
    (hs : 0 < dirSine (S₁.frame 0) (S₂.frame 0)) :
    volume.real (S₁.toSet ∩ S₂.toSet) ≤ 32 * r * δ ^ 2 / dirSine (S₁.frame 0) (S₂.frame 0) := by
  have hr : 0 < r := by have hhw := S₁.halfWidth_pos 1; rw [hS₁.2.1] at hhw; linarith
  rcases (S₁.toSet ∩ S₂.toSet).eq_empty_or_nonempty with h_empty | ⟨x₀, hx₀₁, hx₀₂⟩
  · rw [h_empty, measureReal_empty]; positivity
  let n₁ := S₁.frame 0; let f₁ := S₁.frame 1; let f₂ := S₁.frame 2; let n₂ := S₂.frame 0
  let s := dirSine n₁ n₂; let e₁ := s⁻¹ • orthReject n₁ n₂
  have hn₁ : ‖n₁‖ = 1 := S₁.frame.orthonormal.1 0; have hf₁ : ‖f₁‖ = 1 := S₁.frame.orthonormal.1 1
  have hf₂ : ‖f₂‖ = 1 := S₁.frame.orthonormal.1 2; have hn₂ : ‖n₂‖ = 1 := S₂.frame.orthonormal.1 0
  have hn₁f₁ : ⟪n₁, f₁⟫_ℝ = 0 := S₁.frame.orthonormal.2 (by decide)
  have hn₁f₂ : ⟪n₁, f₂⟫_ℝ = 0 := S₁.frame.orthonormal.2 (by decide)
  have hf₁f₂ : ⟪f₁, f₂⟫_ℝ = 0 := S₁.frame.orthonormal.2 (by decide)
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
      norm_orthReject_unit_eq_dirSine hn₂ hn₁, dirSine_comm n₂ n₁]; exact inv_mul_cancel₀ hs.ne'
  have he₁_n₁ : ⟪e₁, n₁⟫_ℝ = 0 := by
    rw [real_inner_smul_left, inner_orthReject_self hn₁, mul_zero]
  let a := ⟪e₁, f₁⟫_ℝ; let b := ⟪e₁, f₂⟫_ℝ; let e₂ := (-b) • f₁ + a • f₂
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have hsum := S₁.frame.sum_sq_inner_right e₁; rw [Fin.sum_univ_three] at hsum
    rw [show ⟪S₁.frame 0, e₁⟫_ℝ = 0 by rw [real_inner_comm]; exact he₁_n₁,
      show ⟪S₁.frame 1, e₁⟫_ℝ = a from real_inner_comm _ _,
      show ⟪S₁.frame 2, e₁⟫_ℝ = b from real_inner_comm _ _, he₁_norm] at hsum; linarith
  have he₂_n₁ : ⟪e₂, n₁⟫_ℝ = 0 := by
    dsimp [e₂]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      show ⟪f₁, n₁⟫_ℝ = 0 by rw [real_inner_comm]; exact hn₁f₁,
      show ⟪f₂, n₁⟫_ℝ = 0 by rw [real_inner_comm]; exact hn₁f₂]; ring
  have he₂_e₁ : ⟪e₂, e₁⟫_ℝ = 0 := by
    dsimp [e₂]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      show ⟪f₁, e₁⟫_ℝ = a from real_inner_comm _ _,
      show ⟪f₂, e₁⟫_ℝ = b from real_inner_comm _ _]; ring
  have he₂_norm : ‖e₂‖ = 1 := by
    have hsq : ‖e₂‖ ^ 2 = 1 := by
      dsimp [e₂]; rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        hf₁, hf₂, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
        hf₁f₂]; linarith
    nlinarith [norm_nonneg e₂]
  let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![n₁, e₁, e₂]
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;> dsimp [v]
    · rw [real_inner_self_eq_norm_sq, hn₁, one_pow]
    · rw [real_inner_comm]; exact he₁_n₁
    · rw [real_inner_comm]; exact he₂_n₁
    · exact he₁_n₁
    · rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow]
    · rw [real_inner_comm]; exact he₂_e₁
    · exact he₂_n₁
    · exact he₂_e₁
    · rw [real_inner_self_eq_norm_sq, he₂_norm, one_pow]
  obtain ⟨fr, hfr0, hfr1, hfr2⟩ : ∃ fr : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
      fr 0 = n₁ ∧ fr 1 = e₁ ∧ fr 2 = e₂ := by
    let fr₀ := (basisOfOrthonormalOfCardEqFinrank hv_ortho (by simp)).toOrthonormalBasis
      (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hv_ortho)
    have hcoe : ⇑fr₀ = v := by ext i; simp [fr₀]
    exact ⟨fr₀, by simp [hcoe, v], by simp [hcoe, v], by simp [hcoe, v]⟩
  let B : EuclideanBox 3 :=
    { center := S₁.center + ⟪x₀ - S₁.center, e₁⟫_ℝ • e₁, frame := fr,
      halfWidth := ![δ / 2, 2 * δ / s, r], halfWidth_pos := fun i ↦ by
        fin_cases i; exacts [half_pos hδ, div_pos (by positivity) hs, hr] }
  have hsub : S₁.toSet ∩ S₂.toSet ⊆ B.toSet := fun x ⟨hx₁, hx₂⟩ ↦ by
    rw [EuclideanBox.mem_toSet_iff] at hx₁ hx₂ hx₀₁ hx₀₂ ⊢
    intro i; have hc_eq : B.center = S₁.center + ⟪x₀ - S₁.center, e₁⟫_ℝ • e₁ := rfl
    have h0 : ⟪x - B.center, n₁⟫_ℝ = ⟪x - S₁.center, n₁⟫_ℝ := by
      rw [hc_eq, show x - (S₁.center + ⟪x₀ - S₁.center, e₁⟫_ℝ • e₁) =
          (x - S₁.center) - ⟪x₀ - S₁.center, e₁⟫_ℝ • e₁ by abel,
        inner_sub_left, real_inner_smul_left, he₁_n₁, mul_zero, sub_zero]
    have h1 : ⟪x - B.center, e₁⟫_ℝ = ⟪x - x₀, e₁⟫_ℝ := by
      rw [hc_eq, show x - (S₁.center + ⟪x₀ - S₁.center, e₁⟫_ℝ • e₁) =
          (x - x₀) + (x₀ - S₁.center) - ⟪x₀ - S₁.center, e₁⟫_ℝ • e₁ by abel,
        inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        he₁_norm, one_pow, mul_one, inner_sub_left]; ring
    have h2 : ⟪x - B.center, e₂⟫_ℝ = ⟪x - S₁.center, e₂⟫_ℝ := by
      rw [hc_eq, show x - (S₁.center + ⟪x₀ - S₁.center, e₁⟫_ℝ • e₁) =
          (x - S₁.center) - ⟪x₀ - S₁.center, e₁⟫_ℝ • e₁ by abel, inner_sub_left,
        real_inner_smul_left, show ⟪e₁, e₂⟫_ℝ = 0 by rw [real_inner_comm]; exact he₂_e₁,
        mul_zero, sub_zero]
    fin_cases i
    · change |⟪x - B.center, fr 0⟫_ℝ| ≤ δ / 2; rw [hfr0, h0]; exact hS₁.1 ▸ hx₁ 0
    · change |⟪x - B.center, fr 1⟫_ℝ| ≤ 2 * δ / s; rw [hfr1, h1]
      have hw₁ : |⟪x - x₀, n₁⟫_ℝ| ≤ δ := by
        rw [show x - x₀ = (x - S₁.center) - (x₀ - S₁.center) by abel, inner_sub_left]
        exact (abs_sub _ _).trans (by linarith [hS₁.1 ▸ hx₁ 0, hS₁.1 ▸ hx₀₁ 0])
      have hw₂ : |⟪x - x₀, n₂⟫_ℝ| ≤ δ := by
        rw [show x - x₀ = (x - S₂.center) - (x₀ - S₂.center) by abel, inner_sub_left]
        exact (abs_sub _ _).trans (by linarith [hS₂.1 ▸ hx₂ 0, hS₂.1 ▸ hx₀₂ 0])
      have hcs : |⟪n₂, n₁⟫_ℝ| ≤ 1 := by simpa [hn₂, hn₁] using abs_real_inner_le_norm n₂ n₁
      rw [show ⟪x - x₀, e₁⟫_ℝ = s⁻¹ * (⟪x - x₀, n₂⟫_ℝ - ⟪n₂, n₁⟫_ℝ * ⟪x - x₀, n₁⟫_ℝ) by
        simp [e₁, orthReject_apply, inner_smul_right, inner_sub_right], abs_mul,
        abs_of_pos (inv_pos.mpr hs), inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ hs.le
      exact (by rw [← abs_mul]; exact abs_sub _ _ : _ ≤ |⟪x - x₀, n₂⟫_ℝ| +
        |⟪n₂, n₁⟫_ℝ| * |⟪x - x₀, n₁⟫_ℝ|).trans ((add_le_add hw₂
        (mul_le_mul hcs hw₁ (abs_nonneg _) zero_le_one)).trans_eq (by ring))
    · change |⟪x - B.center, fr 2⟫_ℝ| ≤ r; rw [hfr2, h2]
      have ha : |a| ≤ 1 := by nlinarith [abs_nonneg a, sq_abs a, sq_nonneg b]
      have hb : |b| ≤ 1 := by nlinarith [abs_nonneg b, sq_abs b, sq_nonneg a]
      rw [show ⟪x - S₁.center, e₂⟫_ℝ = (-b) * ⟪x - S₁.center, f₁⟫_ℝ + a * ⟪x - S₁.center, f₂⟫_ℝ by
        dsimp [e₂]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]]
      exact ((abs_add_le _ _).trans_eq (by simp only [abs_mul, abs_neg])).trans
        ((add_le_add (mul_le_mul hb (show |⟪x - S₁.center, f₁⟫_ℝ| ≤ r / 2 from hS₁.2.1 ▸ hx₁ 1)
          (abs_nonneg _) zero_le_one) (mul_le_mul ha (show |⟪x - S₁.center, f₂⟫_ℝ| ≤ r / 2 from
          hS₁.2.2 ▸ hx₁ 2) (abs_nonneg _) zero_le_one)).trans_eq (by ring))
  have hvol := (measureReal_mono hsub B.volume_toSet_lt_top.ne).trans_eq B.volume_real_toSet
  have hB0 : B.halfWidth 0 = δ / 2 := rfl
  have hB1 : B.halfWidth 1 = 2 * δ / s := rfl; have hB2 : B.halfWidth 2 = r := rfl
  rw [Fin.prod_univ_three, hB0, hB1, hB2,
    show (2 * (δ / 2)) * (2 * (2 * δ / s)) * (2 * r) = 8 * r * δ ^ 2 / s by ring] at hvol
  exact hvol.trans (div_le_div_of_nonneg_right (by linarith [mul_nonneg hr.le (sq_nonneg δ)]) hs.le)

/-- General convex-packing cardinality bound for intersecting `δ × r × r` slabs in `ℝ^3`. -/
theorem card_inter_slab3_dirSine_le_of_le {δ r θ : ℝ} (hδ : 0 < δ) (hr : δ ≤ r) (hθ : 0 ≤ θ)
    {𝕊 : Finset (EuclideanBox 3)} (h𝕊 : ∀ S ∈ 𝕊, IsEuclideanSlab3 δ r S)
    {S₁ : EuclideanBox 3} (hS₁ : IsEuclideanSlab3 δ r S₁) :
    ({S₂ : EuclideanBox 3 | S₂ ∈ 𝕊 ∧ (S₁.toSet ∩ S₂.toSet).Nonempty ∧
        dirSine (S₁.frame 0) (S₂.frame 0) ≤ θ}.ncard : ℝ) ≤
      144 * maxConvexDensity 𝕊 EuclideanBox.toSet * (1 + r * θ / δ) := by
  classical
  have hr_pos : 0 < r := lt_of_lt_of_le hδ hr
  let K : EuclideanBox 3 :=
    { center := S₁.center, frame := S₁.frame,
      halfWidth := ![(3 / 2) * δ + 2 * r * θ, 3 * r, 3 * r],
      halfWidth_pos := fun i ↦ by
        fin_cases i
        · exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) hδ) (by positivity)
        · exact mul_pos (by norm_num) hr_pos
        · exact mul_pos (by norm_num) hr_pos }
  let 𝕊_θ := 𝕊.filter (fun S₂ : EuclideanBox 3 ↦
    (S₁.toSet ∩ S₂.toSet).Nonempty ∧ dirSine (S₁.frame 0) (S₂.frame 0) ≤ θ)
  rw [show ({S₂ : EuclideanBox 3 | S₂ ∈ 𝕊 ∧ (S₁.toSet ∩ S₂.toSet).Nonempty ∧
      dirSine (S₁.frame 0) (S₂.frame 0) ≤ θ}.ncard : ℝ) = (𝕊_θ.card : ℝ) by
    norm_cast; rw [← ncard_coe_finset 𝕊_θ]; congr 1; ext S₂; simp [𝕊_θ]]
  have hsub : ∀ S₂ ∈ 𝕊_θ, S₂.toSet ⊆ K.toSet := fun S₂ hS₂ x hx ↦ by
    rcases (Finset.mem_filter.mp hS₂).2 with ⟨⟨x₀, hx₀₁, hx₀₂⟩, hsin⟩
    have hS₂_slab := h𝕊 S₂ (Finset.mem_filter.mp hS₂).1
    rw [EuclideanBox.mem_toSet_iff] at hx hx₀₁ hx₀₂ ⊢
    have hnb (z : EuclideanSpace ℝ (Fin 3))
        (hz : ∀ i, |⟪z - S₂.center, S₂.frame i⟫_ℝ| ≤ S₂.halfWidth i) : ‖z - S₂.center‖ ≤ r := by
      have hsq : ‖z - S₂.center‖ ^ 2 ≤ r ^ 2 := by
        rw [← S₂.frame.sum_sq_inner_right (z - S₂.center), Fin.sum_univ_three]
        have hb (i : Fin 3) (hi : S₂.halfWidth i ≤ r / 2) :
            ⟪S₂.frame i, z - S₂.center⟫_ℝ ^ 2 ≤ (r / 2) ^ 2 := by
          rw [real_inner_comm, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((hz i).trans hi) 2
        nlinarith [sq_nonneg r, hb 0 (by rw [hS₂_slab.1]; linarith),
          hb 1 (by rw [hS₂_slab.2.1]), hb 2 (by rw [hS₂_slab.2.2])]
      nlinarith [norm_nonneg (z - S₂.center), hr_pos.le]
    have hxx₀ : ‖x - x₀‖ ≤ 2 * r := by
      rw [show x - x₀ = (x - S₂.center) - (x₀ - S₂.center) by abel]
      exact (norm_sub_le _ _).trans (by linarith [hnb x hx, hnb x₀ hx₀₂])
    have hperp (k : Fin 3) (hk : |⟪x₀ - S₁.center, S₁.frame k⟫_ℝ| ≤ r / 2) :
        |⟪x - S₁.center, S₁.frame k⟫_ℝ| ≤ 3 * r := by
      have hcs : |⟪x - x₀, S₁.frame k⟫_ℝ| ≤ 2 * r := by
        have h1 := abs_real_inner_le_norm (x - x₀) (S₁.frame k)
        rw [S₁.frame.orthonormal.1 k, mul_one] at h1; exact h1.trans hxx₀
      rw [show x - S₁.center = (x₀ - S₁.center) + (x - x₀) by abel, inner_add_left]
      exact (abs_add_le _ _).trans (by linarith)
    intro i; fin_cases i
    · change |⟪x - S₁.center, S₁.frame 0⟫_ℝ| ≤ (3 / 2) * δ + 2 * r * θ
      have hw₂ : |⟪x - x₀, S₂.frame 0⟫_ℝ| ≤ δ := by
        rw [show x - x₀ = (x - S₂.center) - (x₀ - S₂.center) by abel, inner_sub_left]
        exact (abs_sub _ _).trans (by linarith [hS₂_slab.1 ▸ hx₀₂ 0, hS₂_slab.1 ▸ hx 0])
      have hxx₀_n₁ := abs_inner_dirSine_le (S₁.frame.orthonormal.1 0) (S₂.frame.orthonormal.1 0)
        hw₂ hxx₀ hsin
      rw [show x - S₁.center = (x₀ - S₁.center) + (x - x₀) by abel, inner_add_left]
      exact (abs_add_le _ _).trans (by linarith [hS₁.1 ▸ hx₀₁ 0])
    · exact hperp 1 (hS₁.2.1 ▸ hx₀₁ 1)
    · exact hperp 2 (hS₁.2.2 ▸ hx₀₁ 2)
  have hcard := card_filter_le_of_convex_container (Finset.filter_subset _ 𝕊) EuclideanBox.toSet
    K.convex_toSet K.volume_real_toSet_pos (mul_pos hδ (sq_pos_of_pos hr_pos))
    (fun S hS ↦ (h𝕊 S (Finset.mem_filter.mp hS).1).volume_real_toSet) hsub
  have hK0 : K.halfWidth 0 = (3 / 2) * δ + 2 * r * θ := rfl
  have hK1 : K.halfWidth 1 = 3 * r := rfl; have hK2 : K.halfWidth 2 = 3 * r := rfl
  have hK_vol : volume.real K.toSet = (3 * δ + 4 * r * θ) * 36 * r ^ 2 := by
    rw [K.volume_real_toSet, Fin.prod_univ_three, hK0, hK1, hK2]; ring
  have hM := maxConvexDensity_nonneg 𝕊 EuclideanBox.toSet
  exact hcard.trans <| (show _ = 36 * maxConvexDensity 𝕊 EuclideanBox.toSet *
      (3 + 4 * (r * θ / δ)) by rw [hK_vol]; field_simp).trans_le <|
    (by gcongr; linarith : _ ≤ 36 * maxConvexDensity 𝕊 EuclideanBox.toSet *
      (4 * (1 + r * θ / δ))).trans_eq (by ring)

/-- Convex-packing cardinality bound for intersecting `δ × 1 × 1` slabs in `ℝ^3` at projective
sine at most `θ ≥ δ`. -/
theorem card_inter_slab3_dirSine_le {δ θ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hθ : δ ≤ θ)
    {𝕊 : Finset (EuclideanBox 3)} (h𝕊 : ∀ S ∈ 𝕊, IsEuclideanSlab3 δ 1 S)
    {S₁ : EuclideanBox 3} (hS₁ : IsEuclideanSlab3 δ 1 S₁) :
    ({S₂ : EuclideanBox 3 | S₂ ∈ 𝕊 ∧ (S₁.toSet ∩ S₂.toSet).Nonempty ∧
        dirSine (S₁.frame 0) (S₂.frame 0) ≤ θ}.ncard : ℝ) ≤
      288 * maxConvexDensity 𝕊 EuclideanBox.toSet * (θ / δ) := by
  have hθd : 1 ≤ θ / δ := (one_le_div hδ).mpr hθ
  have hM := maxConvexDensity_nonneg 𝕊 EuclideanBox.toSet
  exact (card_inter_slab3_dirSine_le_of_le hδ hδ1 (hδ.le.trans hθ) h𝕊 hS₁).trans <|
    (by gcongr; linarith : _ ≤ 144 * maxConvexDensity 𝕊 EuclideanBox.toSet *
      (θ / δ + θ / δ)).trans_eq (by ring)

/-- **$L^2$ upper bound for `δ × 1 × 1` slabs in `ℝ^3`.** -/
theorem integral_sum_indicator_slab3_sq_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {𝕊 : Finset (EuclideanBox 3)} (h𝕊 : ∀ S ∈ 𝕊, IsEuclideanSlab3 δ 1 S) :
    ∫ x, (∑ S ∈ 𝕊, S.toSet.indicator (fun _ ↦ (1 : ℝ)) x) ^ 2 ∂volume ≤
      (18720 / Real.log 2) * maxConvexDensity 𝕊 EuclideanBox.toSet * (𝕊.card : ℝ) * δ *
        Real.log (2 / δ) :=
  (integral_sum_indicator_sq_dyadic_log_le 𝕊 EuclideanBox.toSet (fun S ↦ S.frame 0)
    (fun S _ ↦ S.measurableSet_toSet) (fun S _ ↦ S.volume_toSet_lt_top)
    hδ hδ1 (A := 288) (B := 32) (c₀ := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun S hS ↦ by rw [(h𝕊 S hS).volume_real_toSet, one_pow, mul_one, one_mul])
    (fun S₁ hS₁ θ hθ ↦ card_inter_slab3_dirSine_le hδ hδ1 hθ h𝕊 (h𝕊 S₁ hS₁))
    (fun S₁ hS₁ S₂ hS₂ hs ↦ by
      simpa using volume_real_inter_slab3_le hδ (h𝕊 S₁ hS₁) (h𝕊 S₂ hS₂) hs)).trans_eq (by norm_num)

/-- Logarithmic typical-multiplicity bound for `δ × 1 × 1` slabs in `ℝ^3`:
`typicalMultiplicity 𝕊 ≤ (18720 / Real.log 2) * maxConvexDensity 𝕊 * Real.log (2 / δ)`. -/
theorem typicalMultiplicity_slab3_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {𝕊 : Finset (EuclideanBox 3)} (h𝕊 : ∀ S ∈ 𝕊, IsEuclideanSlab3 δ 1 S) :
    typicalMultiplicity 𝕊 EuclideanBox.toSet ≤
      (18720 / Real.log 2) * maxConvexDensity 𝕊 EuclideanBox.toSet * Real.log (2 / δ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2d : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hM := maxConvexDensity_nonneg 𝕊 EuclideanBox.toSet
  exact typicalMultiplicity_le_of_uniform_vol 𝕊 EuclideanBox.toSet
    (fun S _ ↦ S.measurableSet_toSet) (fun S _ ↦ S.volume_toSet_lt_top) hδ (by positivity)
    (fun S hS ↦ by rw [(h𝕊 S hS).volume_real_toSet, one_pow, mul_one])
    ((integral_sum_indicator_slab3_sq_le hδ hδ1 h𝕊).trans_eq (by ring))

/-- Non-degenerate 3-dimensional witness family of three orthogonal `(1 / 4) × 1 × 1` slabs
centered at the origin along the coordinate hyperplanes of `ℝ^3`. -/
noncomputable def stdBasisSlab3 (i : Fin 3) : EuclideanBox 3 where
  center := 0
  frame := (EuclideanSpace.basisFun (Fin 3) ℝ).reindex (Equiv.swap 0 i)
  halfWidth := ![1 / 8, 1 / 2, 1 / 2]
  halfWidth_pos := fun j ↦ by fin_cases j <;> norm_num

/-- `MeasureTheory.stdBasisSlab3` is injective on `Fin 3`. -/
lemma stdBasisSlab3_injective : Function.Injective stdBasisSlab3 := by
  intro i j hij; have hval := congrArg (fun S : EuclideanBox 3 ↦ S.frame 0 i) hij
  simp only [stdBasisSlab3, OrthonormalBasis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_left,
    EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply] at hval
  by_contra hne; simp [hne] at hval

/-- Each slab in `MeasureTheory.stdBasisSlab3` is a `(1 / 4) × 1 × 1` slab. -/
theorem isEuclideanSlab3_stdBasisSlab3 (i : Fin 3) :
    IsEuclideanSlab3 (1 / 4) 1 (stdBasisSlab3 i) := by
  rw [isEuclideanSlab3_iff]; change (1 / 8 : ℝ) = _ ∧ (1 / 2 : ℝ) = _ ∧ (1 / 2 : ℝ) = _; norm_num

/-- The 3-slab standard-basis witness family has pairwise projective normal-direction sine at least
`1 / 4` (in fact `1`). -/
theorem pairwise_dirSine_stdBasisSlab3 :
    (↑(Finset.univ.map ⟨stdBasisSlab3, stdBasisSlab3_injective⟩) :
      Set (EuclideanBox 3)).Pairwise
      (fun S₁ S₂ ↦ (1 / 4 : ℝ) ≤ dirSine (S₁.frame 0) (S₂.frame 0)) := by
  intro S₁ hS₁ S₂ hS₂ hne
  simp only [Finset.coe_map, Function.Embedding.coeFn_mk, mem_image, Finset.coe_univ,
    mem_univ, true_and] at hS₁ hS₂
  rcases hS₁ with ⟨i, rfl⟩; rcases hS₂ with ⟨j, rfl⟩
  have hij : i ≠ j := fun h ↦ hne (congrArg stdBasisSlab3 h)
  rw [dirSine_of_norm_eq_one ((stdBasisSlab3 i).frame.orthonormal.1 0)
    ((stdBasisSlab3 j).frame.orthonormal.1 0)]
  simp [stdBasisSlab3, OrthonormalBasis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_left,
    EuclideanSpace.basisFun_apply,
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).2 hij]; norm_num

/-- Positive witness: the 3-slab orthogonal witness family has `1 ≤ maxConvexDensity`,
`1 ≤ typicalMultiplicity`, and satisfies the logarithmic slab multiplicity bound. -/
theorem stdBasisSlab3_witness_bounds :
    let 𝕊 := Finset.univ.map ⟨stdBasisSlab3, stdBasisSlab3_injective⟩
    1 ≤ maxConvexDensity 𝕊 EuclideanBox.toSet ∧ 1 ≤ typicalMultiplicity 𝕊 EuclideanBox.toSet ∧
      typicalMultiplicity 𝕊 EuclideanBox.toSet ≤
        (18720 / Real.log 2) * maxConvexDensity 𝕊 EuclideanBox.toSet *
          Real.log (2 / (1 / 4)) := by
  intro 𝕊; exact ⟨one_le_maxConvexDensity
      (Finset.mem_map_of_mem ⟨stdBasisSlab3, stdBasisSlab3_injective⟩ (Finset.mem_univ (0 : Fin 3)))
      (stdBasisSlab3 0).convex_toSet (stdBasisSlab3 0).volume_real_toSet_pos,
    one_le_typicalMultiplicity ⟨stdBasisSlab3 0, Finset.mem_map_of_mem
        ⟨stdBasisSlab3, stdBasisSlab3_injective⟩ (Finset.mem_univ (0 : Fin 3))⟩
      fun S _ ↦ S.volume_real_toSet_pos,
    typicalMultiplicity_slab3_le (by norm_num) (by norm_num) fun S hS ↦ by
      rcases Finset.mem_map.mp hS with ⟨i, _, rfl⟩; exact isEuclideanSlab3_stdBasisSlab3 i⟩

end Slab3L2

end MeasureTheory
