module

public import PaperLib.Algebra.ContinuedFractions.Hurwitz.Cylinder
public import PaperLib.Algebra.ContinuedFractions.Hurwitz.Mobius

/-!
# Cylinder Distortion, One-Step Ratios, and Measure Partitions for Hurwitz Continued Fractions

Bridges the Möbius inverse branches (`HurwitzContFract.invBranch`, Jacobian, and area distortion
in `Hurwitz.Mobius`) with Hurwitz cylinders and regular range sets (`HurwitzContFract.cylinder`,
`range`, `IsRegularPrefix` in `Hurwitz.Cylinder`) and prefix continuants (`Hurwitz.Convergent`):

1. **Cylinder ↔ Range bijection via `invBranch`**: denominator nonvanishing and strict growth on
   nonempty/regular cylinders (`prefixDen_ne_zero_of_cylinder_nonempty`,
   `norm_prefixPrevDen_lt_norm_prefixDen_of_cylinder_nonempty`,
   `natCast_succ_le_norm_prefixDen_of_cylinder_nonempty`), two-sided inverse identities
   `invBranch_iterate_gaussMap_eq_self` and `iterate_gaussMap_invBranch_eq_self`, set bijection
   `image_invBranch_range_eq_cylinder`, `bijOn_invBranch_range_cylinder`, and exact preimage
   identity `preimage_iterate_gaussMap_inter_cylinder`.
2. **Cylinder diameter bounds and uniform decay**: `diam_cylinder_le`,
   `diam_cylinder_le_div_succ`, and uniform convergence `tendsto_diam_cylinder_zero` for disjoint
   cylinder coverings.
3. **Exact `lintegral` change-of-variables and Borel distortion on cylinders**:
   `lintegral_cylinder_eq_lintegral_range`, `lintegral_cylinder_comp_iterate_gaussMap`,
   `volume_preimage_iterate_gaussMap_inter_cylinder`, and two-sided Borel distortion bounds.
4. **Cylinder area scaling (`m(Cₙ(a)) ≍ |qₙ|⁻⁴`)**: `cylinderLowerConst`, finiteness/positivity
   guards, and two-sided cylinder measure bounds in `ℝ≥0∞` and `ℝ`.
5. **One-step transition ratio (Lemma 2.4)**: explicit uniform constants `cylinderRatioLowerConst`
   and `cylinderRatioUpperConst`, denominator step bounds `norm_add_denRatio_bounds`, and both
   ratio and multiplicative inequalities for `cylinder (n + 1) (Fin.snoc a b)`.
6. **Measure partitions into regular cylinders and full-range child**: countable additivity over
   regular children (`volume_cylinder_eq_tsum_snoc`, `volume_cylinder_eq_tsum_regular_snoc`,
   `hasSum_volume_real_cylinder_snoc`, `hasSum_volume_real_cylinder_regular_snoc`), full square
   partitions (`tsum_volume_cylinder_eq_one`, `tsum_volume_regular_cylinder_eq_one`,
   `lintegral_square_eq_tsum_regular_cylinder`), and explicit norm-8 full-range child
   `exists_full_range_child`.

## Main declarations

- `HurwitzContFract.prefixDen_ne_zero_of_cylinder_nonempty`,
  `HurwitzContFract.norm_prefixPrevDen_lt_norm_prefixDen_of_cylinder_nonempty`,
  `HurwitzContFract.norm_prefixPrevDen_lt_norm_prefixDen_of_isRegularPrefix`,
  `HurwitzContFract.natCast_succ_le_norm_prefixDen_of_cylinder_nonempty`,
  `HurwitzContFract.invBranch_iterate_gaussMap_eq_self`,
  `HurwitzContFract.iterate_gaussMap_invBranch_eq_self`,
  `HurwitzContFract.invBranch_mem_cylinder_of_mem_range`,
  `HurwitzContFract.image_invBranch_range_eq_cylinder`,
  `HurwitzContFract.bijOn_invBranch_range_cylinder`,
  `HurwitzContFract.preimage_iterate_gaussMap_inter_cylinder`.
- `HurwitzContFract.diam_cylinder_le`, `HurwitzContFract.diam_cylinder_le_div_succ`,
  `HurwitzContFract.tendsto_diam_cylinder_zero`.
- `HurwitzContFract.lintegral_cylinder_eq_lintegral_range`,
  `HurwitzContFract.lintegral_cylinder_comp_iterate_gaussMap`,
  `HurwitzContFract.volume_preimage_iterate_gaussMap_inter_cylinder`,
  `HurwitzContFract.distortionLowerConst_mul_volume_real_le_preimage`,
  `HurwitzContFract.volume_real_preimage_le_distortionUpperConst_mul`.
- `HurwitzContFract.cylinderLowerConst`, `HurwitzContFract.cylinderLowerConst_pos`,
  `HurwitzContFract.volume_cylinder_lt_top`, `HurwitzContFract.volume_real_cylinder_pos`,
  `HurwitzContFract.volume_cylinder_ne_zero`,
  `HurwitzContFract.cylinderLowerConst_div_le_volume_real_cylinder`,
  `HurwitzContFract.volume_real_cylinder_le_distortionUpperConst_div`,
  `HurwitzContFract.volume_cylinder_bounds`.
- `HurwitzContFract.cylinderRatioLowerConst`, `HurwitzContFract.cylinderRatioUpperConst`,
  `HurwitzContFract.cylinderRatioLowerConst_pos`, `HurwitzContFract.cylinderRatioUpperConst_pos`,
  `HurwitzContFract.norm_add_denRatio_bounds`,
  `HurwitzContFract.cylinderRatioLowerConst_div_le_volume_real_cylinder_snoc_div`,
  `HurwitzContFract.volume_real_cylinder_snoc_div_le_cylinderRatioUpperConst_div`,
  `HurwitzContFract.cylinderRatioLowerConst_mul_le_volume_real_cylinder_snoc`,
  `HurwitzContFract.volume_real_cylinder_snoc_le_cylinderRatioUpperConst_mul`.
- `HurwitzContFract.volume_cylinder_eq_tsum_snoc`,
  `HurwitzContFract.volume_cylinder_eq_tsum_regular_snoc`,
  `HurwitzContFract.hasSum_volume_real_cylinder_snoc`,
  `HurwitzContFract.hasSum_volume_real_cylinder_regular_snoc`,
  `HurwitzContFract.tsum_volume_cylinder_eq_one`,
  `HurwitzContFract.tsum_volume_regular_cylinder_eq_one`,
  `HurwitzContFract.lintegral_square_eq_tsum_regular_cylinder`,
  `HurwitzContFract.exists_full_range_child`.
-/

@[expose] public section

namespace HurwitzContFract

open Complex Filter MeasureTheory Set
open scoped ENNReal

private lemma sqrt_two_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma inv_sqrt_two_lt_one : 1 / Real.sqrt 2 < 1 :=
  (div_lt_one sqrt_two_pos).mpr one_lt_sqrt_two

private lemma one_sub_inv_sqrt_two_pos : 0 < 1 - 1 / Real.sqrt 2 := sub_pos.mpr inv_sqrt_two_lt_one

private lemma exists_mem_of_isRegularPrefix {n : ℕ} {a : Fin n → GaussianInt}
    (ha : IsRegularPrefix n a) : (cylinder n a).Nonempty :=
  ha.mono interior_subset

private lemma exists_quarter_le_volume_range {n : ℕ} {a : Fin n → GaussianInt}
    (ha : IsRegularPrefix n a) : (1 / 4 : ENNReal) ≤ MeasureTheory.volume (range n a) := by
  obtain ⟨k, hk⟩ := exists_pow_I_mul_interior_range_subset_range ha
  let f : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := (I ^ (k : ℕ) * ·), invFun := ((I ^ (k : ℕ))⁻¹ * ·),
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp,
      map_add' := fun _ _ ↦ mul_add _ _ _,
      map_smul' := fun _ _ ↦ by simp only [real_smul, RingHom.id_apply]; ring,
      norm_map' := fun _ ↦ by simp }
  have hvol : MeasureTheory.volume ((fun z : ℂ ↦ I ^ (k : ℕ) * z) '' openNegQuadrant) = 1 / 4 := by
    rw [show (fun z : ℂ ↦ I ^ (k : ℕ) * z) '' openNegQuadrant =
        f.symm ⁻¹' openNegQuadrant from f.image_eq_preimage_symm openNegQuadrant,
      f.symm.measurePreserving.measure_preimage
        isOpen_openNegQuadrant.measurableSet.nullMeasurableSet, volume_openNegQuadrant]
  exact hvol.symm.le.trans (measure_mono
    ((Set.image_mono openNegQuadrant_subset_interior_range_neg_one_sub_I).trans hk))

/-! ### Cylinder ↔ Range bijection via `invBranch` -/

/-- Any prefix `a` with nonempty cylinder has nonzero denominator `prefixDen n a`. -/
theorem prefixDen_ne_zero_of_cylinder_nonempty {n : ℕ} {a : Fin n → GaussianInt}
    (h : (cylinder n a).Nonempty) : prefixDen n a ≠ 0 := by
  obtain ⟨z, hz⟩ := h
  exact prefixDen_ne_zero_of_exists hz.1 hz.2

/-- Strict denominator inequality `‖qₙ₋₁(a)‖ < ‖qₙ(a)‖` whenever `cylinder n a` is nonempty. -/
theorem norm_prefixPrevDen_lt_norm_prefixDen_of_cylinder_nonempty {n : ℕ} {a : Fin n → GaussianInt}
    (h : (cylinder n a).Nonempty) : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖ := by
  obtain ⟨z, hz⟩ := h
  exact norm_prefixPrevDen_lt_norm_prefixDen_of_exists hz.1 hz.2

/-- Strict denominator inequality `‖qₙ₋₁(a)‖ < ‖qₙ(a)‖` for every regular prefix `a`. -/
theorem norm_prefixPrevDen_lt_norm_prefixDen_of_isRegularPrefix {n : ℕ} {a : Fin n → GaussianInt}
    (ha : IsRegularPrefix n a) : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖ :=
  norm_prefixPrevDen_lt_norm_prefixDen_of_cylinder_nonempty (exists_mem_of_isRegularPrefix ha)

/-- Linear algebraic norm lower bound `n + 1 ≤ Nm(qₙ(a))` whenever `cylinder n a` is nonempty. -/
theorem natCast_succ_le_norm_prefixDen_of_cylinder_nonempty {n : ℕ} {a : Fin n → GaussianInt}
    (h : (cylinder n a).Nonempty) : (n + 1 : ℤ) ≤ (prefixDen n a).norm := by
  obtain ⟨z, hz⟩ := h
  have hdig : (fun i : Fin n ↦ digit z (i.1 + 1)) = a := funext fun i ↦ (hz.2 i).2
  rw [← hdig, ← convDen_eq_prefixDen hz.1]
  exact natCast_succ_le_norm_convDen fun k hk ↦ (hz.2 ⟨k, hk⟩).1

/-- On `cylinder n a`, `invBranch n a` is a left inverse to `gaussMap^[n]`. -/
theorem invBranch_iterate_gaussMap_eq_self {n : ℕ} {a : Fin n → GaussianInt} {z : ℂ}
    (hz : z ∈ cylinder n a) : invBranch n a (gaussMap^[n] z) = z := by
  have hdig : (fun i : Fin n ↦ digit z (i.1 + 1)) = a := funext fun i ↦ (hz.2 i).2
  have hrem := rem_of_mem_square hz.1 n
  rw [← hrem, ← hdig]
  exact invBranch_rem_eq_self hz.1 fun k hk ↦ (hz.2 ⟨k, hk⟩).1

private lemma digit_mem_cylinder_aux {n : ℕ} {a : Fin n → GaussianInt} {w : ℂ}
    (hw : w ∈ range n a) :
    invBranch n a w ∈ cylinder n a ∧ gaussMap^[n] (invBranch n a w) = w := by
  obtain ⟨z, hz, rfl⟩ := hw
  rw [invBranch_iterate_gaussMap_eq_self hz]
  exact ⟨hz, rfl⟩

/-- On `range n a`, `invBranch n a` is a right inverse to `gaussMap^[n]`. -/
theorem iterate_gaussMap_invBranch_eq_self {n : ℕ} {a : Fin n → GaussianInt} {w : ℂ}
    (hw : w ∈ range n a) : gaussMap^[n] (invBranch n a w) = w :=
  (digit_mem_cylinder_aux hw).2

/-- Every point `w ∈ range n a` is mapped into `cylinder n a` by `invBranch n a`. -/
theorem invBranch_mem_cylinder_of_mem_range {n : ℕ} {a : Fin n → GaussianInt} {w : ℂ}
    (hw : w ∈ range n a) : invBranch n a w ∈ cylinder n a :=
  (digit_mem_cylinder_aux hw).1

/-- Exact set image `invBranch n a '' range n a = cylinder n a`. -/
@[simp]
theorem image_invBranch_range_eq_cylinder (n : ℕ) (a : Fin n → GaussianInt) :
    invBranch n a '' range n a = cylinder n a := by
  ext z
  exact ⟨fun ⟨_, hw, h⟩ ↦ h ▸ invBranch_mem_cylinder_of_mem_range hw,
    fun hz ↦ ⟨gaussMap^[n] z, ⟨z, hz, rfl⟩, invBranch_iterate_gaussMap_eq_self hz⟩⟩

/-- `invBranch n a` restricts to a bijection `range n a → cylinder n a`. -/
theorem bijOn_invBranch_range_cylinder (n : ℕ) (a : Fin n → GaussianInt) :
    Set.BijOn (invBranch n a) (range n a) (cylinder n a) := by
  refine ⟨fun _ hw ↦ invBranch_mem_cylinder_of_mem_range hw, ?_, fun z hz ↦
    ⟨gaussMap^[n] z, ⟨z, hz, rfl⟩, invBranch_iterate_gaussMap_eq_self hz⟩⟩
  intro w₁ hw₁ w₂ hw₂ heq
  have h1 := iterate_gaussMap_invBranch_eq_self hw₁
  have h2 := iterate_gaussMap_invBranch_eq_self hw₂
  rw [← h1, ← h2, heq]

/-- Preimage of any `B : Set ℂ` under `gaussMap^[n]` intersected with `cylinder n a` equals the
`invBranch n a`-image of `B ∩ range n a`. -/
theorem preimage_iterate_gaussMap_inter_cylinder (n : ℕ) (a : Fin n → GaussianInt) (B : Set ℂ) :
    (gaussMap^[n]) ⁻¹' B ∩ cylinder n a = invBranch n a '' (B ∩ range n a) := by
  ext z; constructor
  · rintro ⟨hzB, hzc⟩
    refine ⟨gaussMap^[n] z, ⟨hzB, z, hzc, rfl⟩, invBranch_iterate_gaussMap_eq_self hzc⟩
  · rintro ⟨w, ⟨hwB, hwr⟩, rfl⟩
    exact ⟨by simpa [iterate_gaussMap_invBranch_eq_self hwr] using hwB,
      invBranch_mem_cylinder_of_mem_range hwr⟩

/-! ### Cylinder diameter bounds and uniform decay -/

/-- Diameter bound for any nonempty cylinder in terms of `‖qₙ(a)‖⁻²`. -/
theorem diam_cylinder_le {n : ℕ} {a : Fin n → GaussianInt} (h : (cylinder n a).Nonempty) :
    Metric.diam (cylinder n a) ≤
      Real.sqrt 2 * (1 - 1 / Real.sqrt 2)⁻¹ ^ 2 / ‖(prefixDen n a : ℂ)‖ ^ 2 := by
  rw [← image_invBranch_range_eq_cylinder]
  exact diam_invBranch_image_le
    (norm_prefixPrevDen_lt_norm_prefixDen_of_cylinder_nonempty h) (range_subset_square n a)

/-- Explicit `O(1 / (n + 1))` diameter bound for any nonempty cylinder. -/
theorem diam_cylinder_le_div_succ {n : ℕ} {a : Fin n → GaussianInt}
    (h : (cylinder n a).Nonempty) :
    Metric.diam (cylinder n a) ≤
      Real.sqrt 2 * (1 - 1 / Real.sqrt 2)⁻¹ ^ 2 / (n + 1 : ℝ) := by
  have hq : (n + 1 : ℝ) ≤ ‖(prefixDen n a : ℂ)‖ ^ 2 := by
    rw [norm_toComplex_sq_eq_norm]
    exact_mod_cast natCast_succ_le_norm_prefixDen_of_cylinder_nonempty h
  have hcpos := one_sub_inv_sqrt_two_pos
  have hnum : 0 ≤ Real.sqrt 2 * (1 - 1 / Real.sqrt 2)⁻¹ ^ 2 := by positivity
  exact (diam_cylinder_le h).trans (div_le_div_of_nonneg_left hnum (by positivity) hq)

/-- Uniform convergence of cylinder diameters to `0` as `n → ∞`. -/
theorem tendsto_diam_cylinder_zero :
    ∀ ε > 0, ∃ N : ℕ, ∀ (n : ℕ), N ≤ n → ∀ a : Fin n → GaussianInt,
      (cylinder n a).Nonempty → Metric.diam (cylinder n a) < ε := by
  intro ε hε
  set C : ℝ := Real.sqrt 2 * (1 - 1 / Real.sqrt 2)⁻¹ ^ 2
  have hcpos := one_sub_inv_sqrt_two_pos
  have hC : 0 ≤ C := by positivity
  refine ⟨Nat.ceil (C / ε), fun n hn a ha ↦ ?_⟩
  have hceil : C / ε ≤ (n : ℝ) := (Nat.le_ceil (C / ε)).trans (by exact_mod_cast hn)
  have hn1 : C / (n + 1 : ℝ) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : C ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hceil
    linarith
  exact (diam_cylinder_le_div_succ ha).trans_lt hn1

/-! ### Exact `lintegral` change-of-variables and Borel distortion on cylinders -/

/-- Exact `lintegral` change-of-variables over a nonempty cylinder `cylinder n a`. -/
theorem lintegral_cylinder_eq_lintegral_range {n : ℕ} {a : Fin n → GaussianInt}
    (h : (cylinder n a).Nonempty) (g : ℂ → ℝ≥0∞) :
    ∫⁻ x in cylinder n a, g x =
      ∫⁻ w in range n a,
        ENNReal.ofReal ((‖(prefixPrevDen n a : ℂ) * w + (prefixDen n a : ℂ)‖ ^ 4)⁻¹) *
          g (invBranch n a w) := by
  rw [← image_invBranch_range_eq_cylinder]
  exact lintegral_image_invBranch
    (norm_prefixPrevDen_lt_norm_prefixDen_of_cylinder_nonempty h)
    (measurableSet_range n a) (range_subset_square n a) g

/-- Exact `lintegral` change-of-variables for functions composed with `gaussMap^[n]` on a nonempty
cylinder `cylinder n a`. -/
theorem lintegral_cylinder_comp_iterate_gaussMap {n : ℕ} {a : Fin n → GaussianInt}
    (h : (cylinder n a).Nonempty) (f : ℂ → ℝ≥0∞) :
    ∫⁻ x in cylinder n a, f (gaussMap^[n] x) =
      ∫⁻ w in range n a,
        ENNReal.ofReal ((‖(prefixPrevDen n a : ℂ) * w + (prefixDen n a : ℂ)‖ ^ 4)⁻¹) * f w := by
  rw [lintegral_cylinder_eq_lintegral_range h (fun x ↦ f (gaussMap^[n] x))]
  refine setLIntegral_congr_fun (measurableSet_range n a) ?_
  intro w hw
  dsimp only
  rw [iterate_gaussMap_invBranch_eq_self hw]

/-- Exact Lebesgue measure formula for `(gaussMap^[n]) ⁻¹' B ∩ cylinder n a`. -/
theorem volume_preimage_iterate_gaussMap_inter_cylinder {n : ℕ} {a : Fin n → GaussianInt}
    (h : (cylinder n a).Nonempty) {B : Set ℂ} (hB : MeasurableSet B) :
    MeasureTheory.volume ((gaussMap^[n]) ⁻¹' B ∩ cylinder n a) =
      ∫⁻ w in B ∩ range n a,
        ENNReal.ofReal ((‖(prefixPrevDen n a : ℂ) * w + (prefixDen n a : ℂ)‖ ^ 4)⁻¹) := by
  rw [preimage_iterate_gaussMap_inter_cylinder]
  exact volume_image_invBranch
    (norm_prefixPrevDen_lt_norm_prefixDen_of_cylinder_nonempty h)
    (hB.inter (measurableSet_range n a)) (Set.inter_subset_right.trans (range_subset_square n a))

/-- Lower uniform Borel measure distortion on `invBranch n a '' (B ∩ range n a)`. -/
theorem distortionLowerConst_mul_volume_real_le_preimage {n : ℕ} {a : Fin n → GaussianInt}
    (h : (cylinder n a).Nonempty) {B : Set ℂ} (hB : MeasurableSet B) :
    distortionLowerConst * MeasureTheory.volume.real (B ∩ range n a) /
        ‖(prefixDen n a : ℂ)‖ ^ 4 ≤
      MeasureTheory.volume.real (invBranch n a '' (B ∩ range n a)) :=
  distortionLowerConst_mul_volume_real_le_volume_real_image_invBranch
    (norm_prefixPrevDen_lt_norm_prefixDen_of_cylinder_nonempty h)
    (hB.inter (measurableSet_range n a)) (Set.inter_subset_right.trans (range_subset_square n a))

/-- Upper uniform Borel measure distortion on `invBranch n a '' (B ∩ range n a)`. -/
theorem volume_real_preimage_le_distortionUpperConst_mul {n : ℕ} {a : Fin n → GaussianInt}
    (h : (cylinder n a).Nonempty) {B : Set ℂ} (hB : MeasurableSet B) :
    MeasureTheory.volume.real (invBranch n a '' (B ∩ range n a)) ≤
      distortionUpperConst * MeasureTheory.volume.real (B ∩ range n a) /
        ‖(prefixDen n a : ℂ)‖ ^ 4 :=
  volume_real_image_invBranch_le_distortionUpperConst_mul_volume_real
    (norm_prefixPrevDen_lt_norm_prefixDen_of_cylinder_nonempty h)
    (hB.inter (measurableSet_range n a)) (Set.inter_subset_right.trans (range_subset_square n a))

/-- `ENNReal` lower Borel distortion bound on `invBranch n a '' (B ∩ range n a)`. -/
theorem distortionLowerConst_mul_volume_le_preimage {n : ℕ} {a : Fin n → GaussianInt}
    (h : (cylinder n a).Nonempty) {B : Set ℂ} (hB : MeasurableSet B) :
    ENNReal.ofReal (distortionLowerConst / ‖(prefixDen n a : ℂ)‖ ^ 4) *
        MeasureTheory.volume (B ∩ range n a) ≤
      MeasureTheory.volume (invBranch n a '' (B ∩ range n a)) :=
  distortionLowerConst_mul_volume_le_volume_image_invBranch
    (norm_prefixPrevDen_lt_norm_prefixDen_of_cylinder_nonempty h)
    (hB.inter (measurableSet_range n a)) (Set.inter_subset_right.trans (range_subset_square n a))

/-- `ENNReal` upper Borel distortion bound on `invBranch n a '' (B ∩ range n a)`. -/
theorem volume_preimage_le_distortionUpperConst_mul {n : ℕ} {a : Fin n → GaussianInt}
    (h : (cylinder n a).Nonempty) {B : Set ℂ} (hB : MeasurableSet B) :
    MeasureTheory.volume (invBranch n a '' (B ∩ range n a)) ≤
      ENNReal.ofReal (distortionUpperConst / ‖(prefixDen n a : ℂ)‖ ^ 4) *
        MeasureTheory.volume (B ∩ range n a) :=
  volume_image_invBranch_le_distortionUpperConst_mul_volume
    (norm_prefixPrevDen_lt_norm_prefixDen_of_cylinder_nonempty h)
    (hB.inter (measurableSet_range n a)) (Set.inter_subset_right.trans (range_subset_square n a))

/-! ### Cylinder area scaling (`m(Cₙ(a)) ≍ |qₙ|⁻⁴`) -/

/-- Uniform positive lower constant `(1 / 4) * distortionLowerConst` for regular cylinder areas. -/
noncomputable def cylinderLowerConst : ℝ := (1 / 4 : ℝ) * distortionLowerConst

theorem cylinderLowerConst_def :
    cylinderLowerConst = (1 / 4 : ℝ) * distortionLowerConst := rfl

/-- Positivity of `cylinderLowerConst`. -/
theorem cylinderLowerConst_pos : 0 < cylinderLowerConst := by
  rw [cylinderLowerConst_def]
  exact mul_pos (by norm_num) distortionLowerConst_pos

/-- Finiteness guard: every cylinder has finite planar Lebesgue measure (`≤ 1`). -/
theorem volume_cylinder_lt_top (n : ℕ) (a : Fin n → GaussianInt) :
    MeasureTheory.volume (cylinder n a) < ⊤ :=
  (measure_mono (cylinder_subset_square n a)).trans_lt (by
    rw [volume_square]; exact ENNReal.one_lt_top)

/-- Every regular cylinder has Lebesgue measure bounded below in `ℝ≥0∞`. -/
theorem cylinderLowerConst_div_le_volume_cylinder {n : ℕ} {a : Fin n → GaussianInt}
    (ha : IsRegularPrefix n a) :
    ENNReal.ofReal (cylinderLowerConst / ‖(prefixDen n a : ℂ)‖ ^ 4) ≤
      MeasureTheory.volume (cylinder n a) := by
  have hne := exists_mem_of_isRegularPrefix ha
  have hlow := distortionLowerConst_mul_volume_le_volume_image_invBranch
    (norm_prefixPrevDen_lt_norm_prefixDen_of_cylinder_nonempty hne)
    (measurableSet_range n a) (range_subset_square n a)
  rw [image_invBranch_range_eq_cylinder] at hlow
  have hq : (1 / 4 : ENNReal) ≤ MeasureTheory.volume (range n a) :=
    exists_quarter_le_volume_range ha
  have hmul : ENNReal.ofReal (cylinderLowerConst / ‖(prefixDen n a : ℂ)‖ ^ 4) ≤
      ENNReal.ofReal (distortionLowerConst / ‖(prefixDen n a : ℂ)‖ ^ 4) *
        MeasureTheory.volume (range n a) := by
    calc ENNReal.ofReal (cylinderLowerConst / ‖(prefixDen n a : ℂ)‖ ^ 4)
        = ENNReal.ofReal (distortionLowerConst / ‖(prefixDen n a : ℂ)‖ ^ 4) *
            ENNReal.ofReal (1 / 4 : ℝ) := by
          rw [cylinderLowerConst_def,
            show (1 / 4 : ℝ) * distortionLowerConst / ‖(prefixDen n a : ℂ)‖ ^ 4 =
              (distortionLowerConst / ‖(prefixDen n a : ℂ)‖ ^ 4) * (1 / 4 : ℝ) by ring,
            ENNReal.ofReal_mul (div_nonneg distortionLowerConst_pos.le (by positivity))]
      _ = ENNReal.ofReal (distortionLowerConst / ‖(prefixDen n a : ℂ)‖ ^ 4) *
            (1 / 4 : ENNReal) := by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
            show ENNReal.ofReal 4 = 4 by norm_num, one_div]
      _ ≤ ENNReal.ofReal (distortionLowerConst / ‖(prefixDen n a : ℂ)‖ ^ 4) *
            MeasureTheory.volume (range n a) := mul_le_mul_right hq _
  exact hmul.trans hlow

/-- Every nonempty cylinder has Lebesgue measure bounded above in `ℝ≥0∞`. -/
theorem volume_cylinder_le_distortionUpperConst_div {n : ℕ} {a : Fin n → GaussianInt}
    (h : (cylinder n a).Nonempty) :
    MeasureTheory.volume (cylinder n a) ≤
      ENNReal.ofReal (distortionUpperConst / ‖(prefixDen n a : ℂ)‖ ^ 4) := by
  have hup := volume_image_invBranch_le_distortionUpperConst_mul_volume
    (norm_prefixPrevDen_lt_norm_prefixDen_of_cylinder_nonempty h)
    (measurableSet_range n a) (range_subset_square n a)
  rw [image_invBranch_range_eq_cylinder] at hup
  have hvr : MeasureTheory.volume (range n a) ≤ 1 :=
    (measure_mono (range_subset_square n a)).trans_eq volume_square
  exact hup.trans (by simpa using mul_le_mul_right hvr _)

/-- Lower real-valued cylinder area scaling `cylinderLowerConst / ‖qₙ(a)‖⁴ ≤ m(Cₙ(a))`. -/
theorem cylinderLowerConst_div_le_volume_real_cylinder {n : ℕ} {a : Fin n → GaussianInt}
    (ha : IsRegularPrefix n a) :
    cylinderLowerConst / ‖(prefixDen n a : ℂ)‖ ^ 4 ≤
      MeasureTheory.volume.real (cylinder n a) := by
  have hle := ENNReal.toReal_mono (volume_cylinder_lt_top n a).ne
    (cylinderLowerConst_div_le_volume_cylinder ha)
  rwa [ENNReal.toReal_ofReal (div_nonneg cylinderLowerConst_pos.le (by positivity))] at hle

/-- Upper real-valued cylinder area scaling `m(Cₙ(a)) ≤ distortionUpperConst / ‖qₙ(a)‖⁴`. -/
theorem volume_real_cylinder_le_distortionUpperConst_div {n : ℕ} {a : Fin n → GaussianInt}
    (h : (cylinder n a).Nonempty) :
    MeasureTheory.volume.real (cylinder n a) ≤
      distortionUpperConst / ‖(prefixDen n a : ℂ)‖ ^ 4 := by
  have hle := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne
    (volume_cylinder_le_distortionUpperConst_div h)
  rwa [ENNReal.toReal_ofReal (div_nonneg distortionUpperConst_pos.le (by positivity))] at hle

/-- Two-sided real-valued cylinder area scaling for every regular prefix `a`. -/
theorem volume_cylinder_bounds {n : ℕ} {a : Fin n → GaussianInt} (ha : IsRegularPrefix n a) :
    cylinderLowerConst / ‖(prefixDen n a : ℂ)‖ ^ 4 ≤
        MeasureTheory.volume.real (cylinder n a) ∧
      MeasureTheory.volume.real (cylinder n a) ≤
        distortionUpperConst / ‖(prefixDen n a : ℂ)‖ ^ 4 :=
  ⟨cylinderLowerConst_div_le_volume_real_cylinder ha,
    volume_real_cylinder_le_distortionUpperConst_div (exists_mem_of_isRegularPrefix ha)⟩

/-- Strict positivity of `volume.real (cylinder n a)` for every regular prefix `a`. -/
theorem volume_real_cylinder_pos {n : ℕ} {a : Fin n → GaussianInt} (ha : IsRegularPrefix n a) :
    0 < MeasureTheory.volume.real (cylinder n a) := by
  have hq : 0 < ‖(prefixDen n a : ℂ)‖ :=
    norm_prefixDen_pos_of_norm_lt (norm_prefixPrevDen_lt_norm_prefixDen_of_isRegularPrefix ha)
  exact lt_of_lt_of_le (div_pos cylinderLowerConst_pos (pow_pos hq 4))
    (cylinderLowerConst_div_le_volume_real_cylinder ha)

/-- Nonvanishing of `volume (cylinder n a)` in `ℝ≥0∞` for every regular prefix `a`. -/
theorem volume_cylinder_ne_zero {n : ℕ} {a : Fin n → GaussianInt} (ha : IsRegularPrefix n a) :
    MeasureTheory.volume (cylinder n a) ≠ 0 := by
  intro h0
  have hp := volume_real_cylinder_pos ha
  simp [Measure.real, h0] at hp

/-! ### Lemma 2.4 (`\label{cor:hcf-cylinder-ratio}`): one-step cylinder ratio -/

/-- Lower constant for the one-step cylinder measure ratio:
`cylinderLowerConst / (distortionUpperConst * 16)`. -/
noncomputable def cylinderRatioLowerConst : ℝ :=
  cylinderLowerConst / (distortionUpperConst * 16)

/-- Upper constant for the one-step cylinder measure ratio:
`distortionUpperConst / (cylinderLowerConst * (1 - 1 / √2) ^ 4)`. -/
noncomputable def cylinderRatioUpperConst : ℝ :=
  distortionUpperConst / (cylinderLowerConst * (1 - 1 / Real.sqrt 2) ^ 4)

theorem cylinderRatioLowerConst_def :
    cylinderRatioLowerConst = cylinderLowerConst / (distortionUpperConst * 16) := rfl

theorem cylinderRatioUpperConst_def :
    cylinderRatioUpperConst =
      distortionUpperConst / (cylinderLowerConst * (1 - 1 / Real.sqrt 2) ^ 4) := rfl

/-- Positivity of `cylinderRatioLowerConst`. -/
theorem cylinderRatioLowerConst_pos : 0 < cylinderRatioLowerConst := by
  rw [cylinderRatioLowerConst_def]
  exact div_pos cylinderLowerConst_pos (mul_pos distortionUpperConst_pos (by norm_num))

/-- Positivity of `cylinderRatioUpperConst`. -/
theorem cylinderRatioUpperConst_pos : 0 < cylinderRatioUpperConst := by
  rw [cylinderRatioUpperConst_def]
  exact div_pos distortionUpperConst_pos
    (mul_pos cylinderLowerConst_pos (pow_pos one_sub_inv_sqrt_two_pos 4))

/-- Two-sided denominator growth ratio for a nonempty child cylinder `Fin.snoc a b`:
`√2 ≤ ‖b‖`, `(1 - 1/√2) * ‖b‖ ≤ ‖qₙ₊₁‖ / ‖qₙ‖ ≤ 2 * ‖b‖`. -/
theorem norm_add_denRatio_bounds {n : ℕ} {a : Fin n → GaussianInt} {b : GaussianInt}
    (h : (cylinder (n + 1) (Fin.snoc a b)).Nonempty) :
    Real.sqrt 2 ≤ ‖(b : ℂ)‖ ∧
      (1 - 1 / Real.sqrt 2) * ‖(b : ℂ)‖ ≤
        ‖(prefixDen (n + 1) (Fin.snoc a b) : ℂ)‖ / ‖(prefixDen n a : ℂ)‖ ∧
      ‖(prefixDen (n + 1) (Fin.snoc a b) : ℂ)‖ / ‖(prefixDen n a : ℂ)‖ ≤
        2 * ‖(b : ℂ)‖ := by
  obtain ⟨z, hz⟩ := h
  have hzc : z ∈ cylinder n a := cylinder_snoc_subset a b hz
  have hqprev : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖ :=
    norm_prefixPrevDen_lt_norm_prefixDen_of_cylinder_nonempty ⟨z, hzc⟩
  have hqpos : 0 < ‖(prefixDen n a : ℂ)‖ := norm_prefixDen_pos_of_norm_lt hqprev
  have hqne : (prefixDen n a : ℂ) ≠ 0 := norm_pos_iff.mp hqpos
  have hremn : rem z n ≠ 0 := (cylinder_snoc a b ▸ hz).2.1
  have hdig : digit z (n + 1) = b := (cylinder_snoc a b ▸ hz).2.2
  have hb_sqrt : Real.sqrt 2 ≤ ‖(b : ℂ)‖ := by
    rw [← hdig]; exact sqrt_two_le_norm_digit_succ hremn
  have hρ : ‖(prefixPrevDen n a : ℂ) / (prefixDen n a : ℂ)‖ < 1 := by
    rwa [norm_div, div_lt_one hqpos]
  have heq : (prefixDen (n + 1) (Fin.snoc a b) : ℂ) / (prefixDen n a : ℂ) =
      (b : ℂ) + (prefixPrevDen n a : ℂ) / (prefixDen n a : ℂ) := by
    rw [prefixDen_snoc, GaussianInt.toComplex_add, GaussianInt.toComplex_mul]
    field_simp [hqne]
  have hnorm_div : ‖(prefixDen (n + 1) (Fin.snoc a b) : ℂ)‖ / ‖(prefixDen n a : ℂ)‖ =
      ‖(b : ℂ) + (prefixPrevDen n a : ℂ) / (prefixDen n a : ℂ)‖ := by
    rw [← norm_div, heq]
  have hlo : (1 - 1 / Real.sqrt 2) * ‖(b : ℂ)‖ ≤
      ‖(b : ℂ) + (prefixPrevDen n a : ℂ) / (prefixDen n a : ℂ)‖ := by
    have htri := norm_sub_le ((b : ℂ) + (prefixPrevDen n a : ℂ) / (prefixDen n a : ℂ))
      ((prefixPrevDen n a : ℂ) / (prefixDen n a : ℂ))
    rw [add_sub_cancel_right] at htri
    have h1 : 1 ≤ ‖(b : ℂ)‖ / Real.sqrt 2 := (one_le_div sqrt_two_pos).mpr hb_sqrt
    have h1' : (1 : ℝ) ≤ (1 / Real.sqrt 2) * ‖(b : ℂ)‖ := by
      linarith [show ‖(b : ℂ)‖ / Real.sqrt 2 = (1 / Real.sqrt 2) * ‖(b : ℂ)‖ by ring]
    linarith
  have hhi : ‖(b : ℂ) + (prefixPrevDen n a : ℂ) / (prefixDen n a : ℂ)‖ ≤ 2 * ‖(b : ℂ)‖ := by
    have htri := norm_add_le (b : ℂ) ((prefixPrevDen n a : ℂ) / (prefixDen n a : ℂ))
    have hb1 : (1 : ℝ) ≤ ‖(b : ℂ)‖ := one_lt_sqrt_two.le.trans hb_sqrt
    linarith
  exact ⟨hb_sqrt, hnorm_div ▸ hlo, hnorm_div ▸ hhi⟩

/-- Multiplicative one-step cylinder measure lower bound:
`cylinderRatioLowerConst * volume.real (cylinder n a) ≤
  volume.real (cylinder (n + 1) (Fin.snoc a b)) * ‖b‖ ^ 4`. -/
theorem cylinderRatioLowerConst_mul_le_volume_real_cylinder_snoc {n : ℕ}
    {a : Fin n → GaussianInt} {b : GaussianInt}
    (ha : IsRegularPrefix n a) (hab : IsRegularPrefix (n + 1) (Fin.snoc a b)) :
    cylinderRatioLowerConst * MeasureTheory.volume.real (cylinder n a) ≤
      MeasureTheory.volume.real (cylinder (n + 1) (Fin.snoc a b)) * ‖(b : ℂ)‖ ^ 4 := by
  have hne_a := exists_mem_of_isRegularPrefix ha
  have hne_ab := exists_mem_of_isRegularPrefix hab
  obtain ⟨_, _, hup_den⟩ := norm_add_denRatio_bounds hne_ab
  have hqpos : 0 < ‖(prefixDen n a : ℂ)‖ :=
    norm_prefixDen_pos_of_norm_lt (norm_prefixPrevDen_lt_norm_prefixDen_of_cylinder_nonempty hne_a)
  have hq1_le : ‖(prefixDen (n + 1) (Fin.snoc a b) : ℂ)‖ ≤ 2 * ‖(b : ℂ)‖ * ‖(prefixDen n a : ℂ)‖ :=
    (div_le_iff₀ hqpos).mp hup_den
  have hq1_pow : ‖(prefixDen (n + 1) (Fin.snoc a b) : ℂ)‖ ^ 4 ≤
      16 * ‖(b : ℂ)‖ ^ 4 * ‖(prefixDen n a : ℂ)‖ ^ 4 := by
    calc ‖(prefixDen (n + 1) (Fin.snoc a b) : ℂ)‖ ^ 4
        ≤ (2 * ‖(b : ℂ)‖ * ‖(prefixDen n a : ℂ)‖) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) hq1_le 4
      _ = 16 * ‖(b : ℂ)‖ ^ 4 * ‖(prefixDen n a : ℂ)‖ ^ 4 := by ring
  have hq1_pos : 0 < ‖(prefixDen (n + 1) (Fin.snoc a b) : ℂ)‖ :=
    norm_prefixDen_pos_of_norm_lt (norm_prefixPrevDen_lt_norm_prefixDen_of_cylinder_nonempty hne_ab)
  have ha_up := volume_real_cylinder_le_distortionUpperConst_div hne_a
  have hab_lo := cylinderLowerConst_div_le_volume_real_cylinder hab
  have ha_mul : MeasureTheory.volume.real (cylinder n a) * ‖(prefixDen n a : ℂ)‖ ^ 4 ≤
      distortionUpperConst := (le_div_iff₀ (pow_pos hqpos 4)).mp ha_up
  have hab_mul : cylinderLowerConst ≤
      MeasureTheory.volume.real (cylinder (n + 1) (Fin.snoc a b)) *
        ‖(prefixDen (n + 1) (Fin.snoc a b) : ℂ)‖ ^ 4 :=
    (div_le_iff₀ (pow_pos hq1_pos 4)).mp hab_lo
  have hstep : cylinderLowerConst ≤
      MeasureTheory.volume.real (cylinder (n + 1) (Fin.snoc a b)) *
        (16 * ‖(b : ℂ)‖ ^ 4 * ‖(prefixDen n a : ℂ)‖ ^ 4) :=
    hab_mul.trans (mul_le_mul_of_nonneg_left hq1_pow measureReal_nonneg)
  have hprod : cylinderLowerConst * MeasureTheory.volume.real (cylinder n a) *
        ‖(prefixDen n a : ℂ)‖ ^ 4 ≤
      MeasureTheory.volume.real (cylinder (n + 1) (Fin.snoc a b)) * ‖(b : ℂ)‖ ^ 4 *
        (distortionUpperConst * 16) * ‖(prefixDen n a : ℂ)‖ ^ 4 := by
    calc cylinderLowerConst * MeasureTheory.volume.real (cylinder n a) *
          ‖(prefixDen n a : ℂ)‖ ^ 4
        = cylinderLowerConst * (MeasureTheory.volume.real (cylinder n a) *
            ‖(prefixDen n a : ℂ)‖ ^ 4) := by ring
      _ ≤ cylinderLowerConst * distortionUpperConst :=
          mul_le_mul_of_nonneg_left ha_mul cylinderLowerConst_pos.le
      _ ≤ (MeasureTheory.volume.real (cylinder (n + 1) (Fin.snoc a b)) *
            (16 * ‖(b : ℂ)‖ ^ 4 * ‖(prefixDen n a : ℂ)‖ ^ 4)) * distortionUpperConst :=
          mul_le_mul_of_nonneg_right hstep distortionUpperConst_pos.le
      _ = MeasureTheory.volume.real (cylinder (n + 1) (Fin.snoc a b)) * ‖(b : ℂ)‖ ^ 4 *
            (distortionUpperConst * 16) * ‖(prefixDen n a : ℂ)‖ ^ 4 := by ring
  have hcancel : cylinderLowerConst * MeasureTheory.volume.real (cylinder n a) ≤
      MeasureTheory.volume.real (cylinder (n + 1) (Fin.snoc a b)) * ‖(b : ℂ)‖ ^ 4 *
        (distortionUpperConst * 16) :=
    le_of_mul_le_mul_right hprod (pow_pos hqpos 4)
  rw [cylinderRatioLowerConst_def, div_mul_eq_mul_div]
  exact (div_le_iff₀ (mul_pos distortionUpperConst_pos (by norm_num))).mpr hcancel

/-- One-step cylinder measure lower ratio bound: for every regular prefix `a` and regular child
`b`, `cylinderRatioLowerConst / ‖b‖⁴ ≤ m(Cₙ₊₁(a b)) / m(Cₙ(a))`. -/
theorem cylinderRatioLowerConst_div_le_volume_real_cylinder_snoc_div {n : ℕ}
    {a : Fin n → GaussianInt} {b : GaussianInt}
    (ha : IsRegularPrefix n a) (hab : IsRegularPrefix (n + 1) (Fin.snoc a b)) :
    cylinderRatioLowerConst / ‖(b : ℂ)‖ ^ 4 ≤
      MeasureTheory.volume.real (cylinder (n + 1) (Fin.snoc a b)) /
        MeasureTheory.volume.real (cylinder n a) := by
  have hva : 0 < MeasureTheory.volume.real (cylinder n a) := volume_real_cylinder_pos ha
  obtain ⟨hb_sqrt, _, _⟩ := norm_add_denRatio_bounds (exists_mem_of_isRegularPrefix hab)
  have hb_pos : 0 < ‖(b : ℂ)‖ := sqrt_two_pos.trans_le hb_sqrt
  rw [div_le_div_iff₀ (pow_pos hb_pos 4) hva]
  exact cylinderRatioLowerConst_mul_le_volume_real_cylinder_snoc ha hab

/-- Multiplicative one-step cylinder measure upper bound (holds for any nonempty child cylinder):
`volume.real (cylinder (n + 1) (Fin.snoc a b)) * ‖b‖ ^ 4 ≤
  cylinderRatioUpperConst * volume.real (cylinder n a)`. -/
theorem volume_real_cylinder_snoc_le_cylinderRatioUpperConst_mul {n : ℕ}
    {a : Fin n → GaussianInt} {b : GaussianInt}
    (ha : IsRegularPrefix n a) (hab : (cylinder (n + 1) (Fin.snoc a b)).Nonempty) :
    MeasureTheory.volume.real (cylinder (n + 1) (Fin.snoc a b)) * ‖(b : ℂ)‖ ^ 4 ≤
      cylinderRatioUpperConst * MeasureTheory.volume.real (cylinder n a) := by
  have hne_a := exists_mem_of_isRegularPrefix ha
  obtain ⟨hb_sqrt, hlo_den, _⟩ := norm_add_denRatio_bounds hab
  have hqpos : 0 < ‖(prefixDen n a : ℂ)‖ :=
    norm_prefixDen_pos_of_norm_lt (norm_prefixPrevDen_lt_norm_prefixDen_of_cylinder_nonempty hne_a)
  have hq1_pos : 0 < ‖(prefixDen (n + 1) (Fin.snoc a b) : ℂ)‖ :=
    norm_prefixDen_pos_of_norm_lt (norm_prefixPrevDen_lt_norm_prefixDen_of_cylinder_nonempty hab)
  have hq1_ge : (1 - 1 / Real.sqrt 2) * ‖(b : ℂ)‖ * ‖(prefixDen n a : ℂ)‖ ≤
      ‖(prefixDen (n + 1) (Fin.snoc a b) : ℂ)‖ :=
    (le_div_iff₀ hqpos).mp hlo_den
  have hcpos := one_sub_inv_sqrt_two_pos
  have hq1_pow : (1 - 1 / Real.sqrt 2) ^ 4 * ‖(b : ℂ)‖ ^ 4 * ‖(prefixDen n a : ℂ)‖ ^ 4 ≤
      ‖(prefixDen (n + 1) (Fin.snoc a b) : ℂ)‖ ^ 4 := by
    calc (1 - 1 / Real.sqrt 2) ^ 4 * ‖(b : ℂ)‖ ^ 4 * ‖(prefixDen n a : ℂ)‖ ^ 4
        = ((1 - 1 / Real.sqrt 2) * ‖(b : ℂ)‖ * ‖(prefixDen n a : ℂ)‖) ^ 4 := by ring
      _ ≤ ‖(prefixDen (n + 1) (Fin.snoc a b) : ℂ)‖ ^ 4 :=
          pow_le_pow_left₀ (by positivity) hq1_ge 4
  have ha_lo := cylinderLowerConst_div_le_volume_real_cylinder ha
  have hab_up := volume_real_cylinder_le_distortionUpperConst_div hab
  have ha_mul : cylinderLowerConst ≤
      MeasureTheory.volume.real (cylinder n a) * ‖(prefixDen n a : ℂ)‖ ^ 4 :=
    (div_le_iff₀ (pow_pos hqpos 4)).mp ha_lo
  have hab_mul : MeasureTheory.volume.real (cylinder (n + 1) (Fin.snoc a b)) *
        ‖(prefixDen (n + 1) (Fin.snoc a b) : ℂ)‖ ^ 4 ≤ distortionUpperConst :=
    (le_div_iff₀ (pow_pos hq1_pos 4)).mp hab_up
  have hstep : MeasureTheory.volume.real (cylinder (n + 1) (Fin.snoc a b)) *
        ((1 - 1 / Real.sqrt 2) ^ 4 * ‖(b : ℂ)‖ ^ 4 * ‖(prefixDen n a : ℂ)‖ ^ 4) ≤
      distortionUpperConst :=
    (mul_le_mul_of_nonneg_left hq1_pow measureReal_nonneg).trans hab_mul
  have hprod : MeasureTheory.volume.real (cylinder (n + 1) (Fin.snoc a b)) * ‖(b : ℂ)‖ ^ 4 *
        (cylinderLowerConst * (1 - 1 / Real.sqrt 2) ^ 4) * ‖(prefixDen n a : ℂ)‖ ^ 4 ≤
      distortionUpperConst * MeasureTheory.volume.real (cylinder n a) *
        ‖(prefixDen n a : ℂ)‖ ^ 4 := by
    calc MeasureTheory.volume.real (cylinder (n + 1) (Fin.snoc a b)) * ‖(b : ℂ)‖ ^ 4 *
          (cylinderLowerConst * (1 - 1 / Real.sqrt 2) ^ 4) * ‖(prefixDen n a : ℂ)‖ ^ 4
        = (MeasureTheory.volume.real (cylinder (n + 1) (Fin.snoc a b)) *
            ((1 - 1 / Real.sqrt 2) ^ 4 * ‖(b : ℂ)‖ ^ 4 * ‖(prefixDen n a : ℂ)‖ ^ 4)) *
            cylinderLowerConst := by ring
      _ ≤ distortionUpperConst * cylinderLowerConst :=
          mul_le_mul_of_nonneg_right hstep cylinderLowerConst_pos.le
      _ ≤ distortionUpperConst *
            (MeasureTheory.volume.real (cylinder n a) * ‖(prefixDen n a : ℂ)‖ ^ 4) :=
          mul_le_mul_of_nonneg_left ha_mul distortionUpperConst_pos.le
      _ = distortionUpperConst * MeasureTheory.volume.real (cylinder n a) *
            ‖(prefixDen n a : ℂ)‖ ^ 4 := by ring
  have hcancel : MeasureTheory.volume.real (cylinder (n + 1) (Fin.snoc a b)) * ‖(b : ℂ)‖ ^ 4 *
        (cylinderLowerConst * (1 - 1 / Real.sqrt 2) ^ 4) ≤
      distortionUpperConst * MeasureTheory.volume.real (cylinder n a) :=
    le_of_mul_le_mul_right hprod (pow_pos hqpos 4)
  rw [cylinderRatioUpperConst_def, div_mul_eq_mul_div]
  exact (le_div_iff₀ (mul_pos cylinderLowerConst_pos (pow_pos hcpos 4))).mpr hcancel

/-- One-step cylinder measure upper ratio bound: for every regular prefix `a` and nonempty child
cylinder `Fin.snoc a b`, `m(Cₙ₊₁(a b)) / m(Cₙ(a)) ≤ cylinderRatioUpperConst / ‖b‖⁴`. -/
theorem volume_real_cylinder_snoc_div_le_cylinderRatioUpperConst_div {n : ℕ}
    {a : Fin n → GaussianInt} {b : GaussianInt}
    (ha : IsRegularPrefix n a) (hab : (cylinder (n + 1) (Fin.snoc a b)).Nonempty) :
    MeasureTheory.volume.real (cylinder (n + 1) (Fin.snoc a b)) /
        MeasureTheory.volume.real (cylinder n a) ≤
      cylinderRatioUpperConst / ‖(b : ℂ)‖ ^ 4 := by
  have hva : 0 < MeasureTheory.volume.real (cylinder n a) := volume_real_cylinder_pos ha
  obtain ⟨hb_sqrt, _, _⟩ := norm_add_denRatio_bounds hab
  have hb_pos : 0 < ‖(b : ℂ)‖ := sqrt_two_pos.trans_le hb_sqrt
  rw [div_le_div_iff₀ hva (pow_pos hb_pos 4)]
  exact volume_real_cylinder_snoc_le_cylinderRatioUpperConst_mul ha hab

/-! ### Measure partitions into regular cylinders and full-range child -/

private lemma aeEq_iUnion_cylinder_snoc (n : ℕ) (a : Fin n → GaussianInt) :
    (⋃ b : GaussianInt, cylinder (n + 1) (Fin.snoc a b)) =ᵐ[MeasureTheory.volume] cylinder n a := by
  have hsub : ⋃ b : GaussianInt, cylinder (n + 1) (Fin.snoc a b) ⊆ cylinder n a :=
    Set.iUnion_subset fun b ↦ cylinder_snoc_subset a b
  have hdiff : cylinder n a \ ⋃ b : GaussianInt, cylinder (n + 1) (Fin.snoc a b) ⊆
      {z : ℂ | GaussianInt.IsGaussianRational z} := by
    intro z ⟨hz, hzU⟩
    by_contra hnot
    have hrem : rem z n ≠ 0 := rem_ne_zero_of_not_isGaussianRational hnot n
    refine hzU (Set.mem_iUnion.mpr ⟨digit z (n + 1), ?_⟩)
    rw [cylinder_snoc]
    exact ⟨hz, hrem, rfl⟩
  have hnull : MeasureTheory.volume
      (cylinder n a \ ⋃ b : GaussianInt, cylinder (n + 1) (Fin.snoc a b)) = 0 :=
    measure_mono_null hdiff volume_isGaussianRational
  exact ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], hnull⟩

private lemma aeEq_iUnion_cylinder (n : ℕ) :
    (⋃ a : Fin n → GaussianInt, cylinder n a) =ᵐ[MeasureTheory.volume] square := by
  have hsub : ⋃ a : Fin n → GaussianInt, cylinder n a ⊆ square :=
    Set.iUnion_subset fun a ↦ cylinder_subset_square n a
  have hdiff : square \ ⋃ a : Fin n → GaussianInt, cylinder n a ⊆
      {z : ℂ | GaussianInt.IsGaussianRational z} := by
    intro z ⟨hz, hzU⟩
    by_contra hnot
    refine hzU (Set.mem_iUnion.mpr ⟨fun i : Fin n ↦ digit z (i.1 + 1), ?_⟩)
    exact mem_cylinder_digit hz fun k _ ↦ rem_ne_zero_of_not_isGaussianRational hnot k
  have hnull : MeasureTheory.volume (square \ ⋃ a : Fin n → GaussianInt, cylinder n a) = 0 :=
    measure_mono_null hdiff volume_isGaussianRational
  exact ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], hnull⟩

/-- Measure partition of `cylinder n a` over all one-step extensions `Fin.snoc a b`. -/
theorem volume_cylinder_eq_tsum_snoc (n : ℕ) (a : Fin n → GaussianInt) :
    MeasureTheory.volume (cylinder n a) =
      ∑' b : GaussianInt, MeasureTheory.volume (cylinder (n + 1) (Fin.snoc a b)) := by
  have hdisj : Pairwise fun b₁ b₂ : GaussianInt ↦
      Disjoint (cylinder (n + 1) (Fin.snoc a b₁)) (cylinder (n + 1) (Fin.snoc a b₂)) :=
    fun _ _ hne ↦ disjoint_cylinder fun heq ↦ hne (Fin.snoc_inj.mp heq).2
  rw [← measure_congr (aeEq_iUnion_cylinder_snoc n a),
    measure_iUnion hdisj fun b ↦ measurableSet_cylinder (n + 1) (Fin.snoc a b)]

/-- Measure partition of `cylinder n a` into its regular children `Fin.snoc a b`. -/
theorem volume_cylinder_eq_tsum_regular_snoc (n : ℕ) (a : Fin n → GaussianInt) :
    MeasureTheory.volume (cylinder n a) =
      ∑' b : {b : GaussianInt // IsRegularPrefix (n + 1) (Fin.snoc a b)},
        MeasureTheory.volume (cylinder (n + 1) (Fin.snoc a b.1)) := by
  rw [volume_cylinder_eq_tsum_snoc n a]
  symm
  exact tsum_subtype_eq_of_support_subset
    (s := {b : GaussianInt | IsRegularPrefix (n + 1) (Fin.snoc a b)})
    fun b hb ↦ by
      by_contra hnot
      exact hb (volume_cylinder_eq_zero_of_not_isRegularPrefix hnot)

/-- Real-valued `HasSum` partition of `cylinder n a` over all one-step children `Fin.snoc a b`. -/
theorem hasSum_volume_real_cylinder_snoc (n : ℕ) (a : Fin n → GaussianInt) :
    HasSum (fun b : GaussianInt ↦ MeasureTheory.volume.real (cylinder (n + 1) (Fin.snoc a b)))
      (MeasureTheory.volume.real (cylinder n a)) := by
  have hne : ∑' b : GaussianInt, MeasureTheory.volume (cylinder (n + 1) (Fin.snoc a b)) ≠ ⊤ := by
    rw [← volume_cylinder_eq_tsum_snoc n a]
    exact (volume_cylinder_lt_top n a).ne
  have hf : ∀ b : GaussianInt, MeasureTheory.volume (cylinder (n + 1) (Fin.snoc a b)) ≠ ⊤ :=
    fun b ↦ (volume_cylinder_lt_top (n + 1) (Fin.snoc a b)).ne
  have hsum := ENNReal.hasSum_toReal hne
  rwa [← ENNReal.tsum_toReal_eq hf, ← volume_cylinder_eq_tsum_snoc n a] at hsum

/-- Real-valued `HasSum` partition of `cylinder n a` over its regular children. -/
theorem hasSum_volume_real_cylinder_regular_snoc (n : ℕ) (a : Fin n → GaussianInt) :
    HasSum
      (fun b : {b : GaussianInt // IsRegularPrefix (n + 1) (Fin.snoc a b)} ↦
        MeasureTheory.volume.real (cylinder (n + 1) (Fin.snoc a b.1)))
      (MeasureTheory.volume.real (cylinder n a)) := by
  exact (hasSum_subtype_iff_of_support_subset
    (s := {b : GaussianInt | IsRegularPrefix (n + 1) (Fin.snoc a b)})
    fun b hb ↦ by
      by_contra hnot
      exact hb (by simp [Measure.real, volume_cylinder_eq_zero_of_not_isRegularPrefix hnot])).mpr
    (hasSum_volume_real_cylinder_snoc n a)

/-- Full-square measure partition over all rank-`n` cylinders. -/
theorem tsum_volume_cylinder_eq_one (n : ℕ) :
    ∑' a : Fin n → GaussianInt, MeasureTheory.volume (cylinder n a) = 1 := by
  have hdisj : Pairwise fun a₁ a₂ : Fin n → GaussianInt ↦
      Disjoint (cylinder n a₁) (cylinder n a₂) :=
    fun _ _ hne ↦ disjoint_cylinder hne
  rw [← volume_square, ← measure_congr (aeEq_iUnion_cylinder n),
    measure_iUnion hdisj fun a ↦ measurableSet_cylinder n a]

/-- Full-square measure partition over all regular rank-`n` cylinders. -/
theorem tsum_volume_regular_cylinder_eq_one (n : ℕ) :
    ∑' a : regularPrefixes n, MeasureTheory.volume (cylinder n a.1) = 1 := by
  rw [← tsum_volume_cylinder_eq_one n]
  exact tsum_subtype_eq_of_support_subset (s := regularPrefixes n) fun a ha ↦ by
    by_contra hnot
    exact ha (volume_cylinder_eq_zero_of_not_isRegularPrefix hnot)

/-- Exact Lebesgue integral decomposition over regular rank-`n` cylinders. -/
theorem lintegral_square_eq_tsum_regular_cylinder (n : ℕ) (g : ℂ → ℝ≥0∞) :
    ∫⁻ x in square, g x =
      ∑' a : regularPrefixes n, ∫⁻ x in cylinder n a.1, g x := by
  have hdisj : Pairwise fun a₁ a₂ : Fin n → GaussianInt ↦
      Disjoint (cylinder n a₁) (cylinder n a₂) :=
    fun _ _ hne ↦ disjoint_cylinder hne
  rw [← setLIntegral_congr (aeEq_iUnion_cylinder n),
    lintegral_iUnion (fun a ↦ measurableSet_cylinder n a) hdisj]
  symm
  exact tsum_subtype_eq_of_support_subset (f := fun a ↦ ∫⁻ x in cylinder n a, g x)
    (s := regularPrefixes n) fun a ha ↦ by
      by_contra hnot
      exact ha (setLIntegral_measure_zero _ _ (volume_cylinder_eq_zero_of_not_isRegularPrefix hnot))

/-- For every regular prefix `a`, there exists an explicit norm-8 child `b` with `b.norm = 8`
and full range `range (n + 1) (Fin.snoc a b) = square`. -/
theorem exists_full_range_child {n : ℕ} {a : Fin n → GaussianInt} (ha : IsRegularPrefix n a) :
    ∃ b : GaussianInt,
      range (n + 1) (Fin.snoc a b) = square ∧
      IsRegularPrefix (n + 1) (Fin.snoc a b) ∧
      b.norm = 8 := by
  obtain ⟨k, hk⟩ := exists_quadrant_range_snoc_eq_square ha
  refine ⟨(⟨0, -1⟩ : GaussianInt) ^ (k : ℕ) * ⟨-2, 2⟩, ?_⟩
  have hI : (((⟨0, -1⟩ : GaussianInt) : ℂ)) = Complex.I⁻¹ := by
    simp [GaussianInt.toComplex_def]
  have hprod : Complex.I ^ (k : ℕ) *
      (((⟨0, -1⟩ : GaussianInt) ^ (k : ℕ) * ⟨-2, 2⟩ : GaussianInt) : ℂ) =
        (-2 : ℂ) + 2 * Complex.I := by
    rw [GaussianInt.toComplex_mul, map_pow, hI, inv_pow, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ I_ne_zero), one_mul]
    norm_num [GaussianInt.toComplex_def]
  have hre : (Complex.I ^ (k : ℕ) *
      (((⟨0, -1⟩ : GaussianInt) ^ (k : ℕ) * ⟨-2, 2⟩ : GaussianInt) : ℂ)).re ≤ -2 := by
    rw [hprod]; norm_num
  have him : 2 ≤ (Complex.I ^ (k : ℕ) *
      (((⟨0, -1⟩ : GaussianInt) ^ (k : ℕ) * ⟨-2, 2⟩ : GaussianInt) : ℂ)).im := by
    rw [hprod]; norm_num
  obtain ⟨hr, hreg⟩ := hk _ hre him
  have hnorm : ((⟨0, -1⟩ : GaussianInt) ^ (k : ℕ) * ⟨-2, 2⟩).norm = 8 := by
    fin_cases k <;> decide
  exact ⟨hr, hreg, hnorm⟩

/-! ### Non-vacuity witnesses -/

/-- Positive measure witness for `cylinder 1 ![⟨3, 0⟩]`: `volume.real` lies strictly between
`cylinderLowerConst / 81` and `distortionUpperConst / 81`. -/
theorem cylinder_one_three_volume_witness :
    cylinderLowerConst / 81 ≤ MeasureTheory.volume.real (cylinder 1 ![⟨3, 0⟩]) ∧
      MeasureTheory.volume.real (cylinder 1 ![⟨3, 0⟩]) ≤ distortionUpperConst / 81 := by
  have hfull : range 1 ![⟨3, 0⟩] = square := range_one_eq_square_of_eight_le_norm (by decide)
  have hreg : IsRegularPrefix 1 ![⟨3, 0⟩] :=
    isRegularPrefix_iff_interior_range_nonempty.mpr (by
      rw [hfull, interior_square]
      exact ⟨0, by simp only [Complex.mem_reProdIm, Complex.zero_re, Complex.zero_im]; norm_num⟩)
  have h81 : ‖(prefixDen 1 ![⟨3, 0⟩] : ℂ)‖ ^ 4 = 81 := by
    rw [prefixDen_one]
    have h3 : ((⟨3, 0⟩ : GaussianInt) : ℂ) = (3 : ℂ) := by norm_num [GaussianInt.toComplex_def]
    change ‖((⟨3, 0⟩ : GaussianInt) : ℂ)‖ ^ 4 = 81; rw [h3]; norm_num
  have hb := volume_cylinder_bounds hreg
  rwa [h81] at hb

end HurwitzContFract
