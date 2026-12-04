module

public import PaperLib.Dynamics.Circle.Rotation.Defs
public import PaperLib.Dynamics.Ergodic.UniqueErgodicity
public import PaperLib.SetTheory.Descriptive.CantorEngelking

import PaperLib.Dynamics.Circle.Rotation.BoundMaps
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Poincaré–Denjoy Semiconjugacy, Minimal Cantor Sets, and Unique Ergodicity

Poincaré–Denjoy classification and unique ergodicity for monotone continuous degree-one circle maps
with irrational rotation number on `UnitAddCircle` ($\mathbb{S} = \mathbb{R}/\mathbb{Z}$), together
with unique/strict ergodicity criteria and concrete witnesses.

## Main definitions

- `PaperLib.Dynamics.circleMeasureLift`: lifted cumulative distribution function
  $H_\mu(x) = \lfloor x \rfloor + \mu(e([0, \{x\})))$ of a Borel probability measure $\mu$ on
  `UnitAddCircle`, packaged as a `CircleDeg1Lift`.

## Main results

- `PaperLib.MeasureTheory.nullSingletonClass_of_measurePreserving_periodicPts_eq_empty`,
  `PaperLib.MeasureTheory.mapsTo_support_of_measurePreserving`,
  `PaperLib.AddCircle.nullSingletonClass_haarAddCircle`: atomlessness of periodic-point-free finite
  invariant measures and forward invariance of measure support.
- `PaperLib.Dynamics.circleMeasureLift_sub_eq`,
  `PaperLib.Dynamics.continuous_circleMeasureLift`,
  `PaperLib.Dynamics.surjective_circleMeasureLift`,
  `PaperLib.Dynamics.mem_support_iff_notMem_constancyLocus_circleMeasureLift`: increment identity,
  continuity, surjectivity, and constancy-locus characterization of `circleMeasureLift`.
- `PaperLib.Dynamics.CircleDeg1Map.periodicPts_toCircle_eq_empty_of_irrational`,
  `PaperLib.Dynamics.CircleDeg1Map.exists_measurePreserving_nullSingletonClass_toCircle`,
  `PaperLib.Dynamics.CircleDeg1Map.circleMeasureLift_comp_eq_add_translationNumber`,
  `PaperLib.Dynamics.CircleDeg1Map.semiconj_toCircle_circleMeasureLift`,
  `PaperLib.Dynamics.countable_nonSingleton_fibers_toCircle`,
  `PaperLib.Dynamics.CircleDeg1Map.poincareDenjoy_semiconj`: Poincaré–Denjoy semiconjugacy onto
  `Dynamics.circleRotation`.
- `PaperLib.Dynamics.isTotallyDisconnected_of_interior_eq_empty_unitAddCircle`,
  `PaperLib.Dynamics.CircleDeg1Map.support_subset_of_isClosed_mapsTo_of_irrational`,
  `PaperLib.Dynamics.CircleDeg1Map.isMinimalSubset_support_of_irrational`,
  `PaperLib.Dynamics.CircleDeg1Map.eq_support_of_isMinimalSubset_of_irrational`,
  `PaperLib.Dynamics.CircleDeg1Map.preperfect_support_of_irrational`,
  `PaperLib.Dynamics.CircleDeg1Map.perfect_support_of_irrational`,
  `PaperLib.Dynamics.CircleDeg1Map.disjoint_support_image_constancyLocus_of_irrational`,
  `PaperLib.Dynamics.CircleDeg1Map.interior_support_eq_empty_of_ne_univ`,
  `PaperLib.Dynamics.CircleDeg1Map.isCantorSet_support_of_ne_univ`,
  `PaperLib.Dynamics.CircleDeg1Map.isCantorSet_support_of_constancyLocus_nonempty`: unique minimal
  invariant support and Cantor set dichotomy.
- `PaperLib.MeasureTheory.surjective_of_semiconj_irrational_circleRotation`,
  `PaperLib.MeasureTheory.isUniquelyErgodic_of_semiconj_irrational_circleRotation`,
  `PaperLib.MeasureTheory.isStrictlyErgodic_of_semiconj_irrational_circleRotation`,
  `PaperLib.Dynamics.CircleDeg1Map.isUniquelyErgodic_toCircle_of_irrational`,
  `PaperLib.Dynamics.CircleDeg1Map.isStrictlyErgodic_toCircle_iff_support_eq_univ`,
  `PaperLib.Dynamics.CircleDeg1Map.strictMono_of_isStrictlyErgodic_toCircle`,
  `PaperLib.MeasureTheory.isStrictlyErgodic_of_finite_minimal`: unique and strict ergodicity
  criteria.
- Concrete witnesses: `PaperLib.Dynamics.circleMeasureLift_haarAddCircle`,
  `PaperLib.Dynamics.CircleDeg1Map.isStrictlyErgodic_circleRotation_sqrt_two`,
  `PaperLib.Dynamics.CircleDeg1Map.exists_monotone_irrational_constancyLocus_nonempty`,
  `PaperLib.MeasureTheory.isStrictlyErgodic_zmod_three_add_one`,
  `PaperLib.MeasureTheory.not_isUniquelyErgodic_circleRotation_half`.

## References

- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Encyclopedia of Mathematics and its Applications 54, Cambridge University Press, 1995,
  doi:10.1017/cbo9780511809187, ISBN 978-0-521-34187-5.
- M. R. Herman, *Sur la conjugaison différentiable des difféomorphismes du cercle à des rotations*,
  Publ. Math. IHÉS 49 (1979), 5–233, doi:10.1007/bf02684798.
- H. Furstenberg, *Strict Ergodicity and Transformation of the Torus*, Amer. J. Math. 83 (1961),
  573–601, doi:10.2307/2372899.
- P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics 79,
  Springer-Verlag, New York, 1982, doi:10.1007/978-1-4612-5775-2, ISBN 978-0-387-95152-2.

## Tags

circle map, Poincaré–Denjoy, semiconjugacy, minimal set, Cantor set, unique ergodicity, strict
ergodicity
-/

public section

open _root_.Dynamics Filter Function Set MeasureTheory
open scoped Topology ENNReal

section MeasureAndAtomlessness

namespace PaperLib.MeasureTheory

/-- If a finite measure-preserving transformation `T : X → X` on a space with measurable singletons
has no periodic points (`periodicPts T = ∅`), then `μ` assigns measure zero to every singleton
(`NullSingletonClass μ`). -/
theorem nullSingletonClass_of_measurePreserving_periodicPts_eq_empty
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {T : X → X}
    {μ : Measure X} [IsFiniteMeasure μ] (hmp : MeasurePreserving T μ μ)
    (hper : periodicPts T = ∅) : NullSingletonClass μ where
  measure_singleton x := by
    by_contra hne
    have hpos : 0 < (μ {x}).toReal := ENNReal.toReal_pos hne (measure_ne_top μ {x})
    let A : ℕ → Set X := fun n ↦ T^[n] ⁻¹' {x}
    have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦
      (measurableSet_singleton x).preimage (hmp.measurable.iterate n)
    have hA_eq : ∀ n : ℕ, μ (A n) = μ {x} := fun n ↦
      (hmp.iterate n).measure_preimage (measurableSet_singleton x).nullMeasurableSet
    have hdisj : Pairwise (Disjoint on A) := by
      intro m n hmn
      refine disjoint_left.mpr fun y hym hyn ↦ ?_
      have hm : T^[m] y = x := hym
      have hn : T^[n] y = x := hyn
      have hper_x : x ∈ periodicPts T := by
        rcases lt_trichotomy m n with hlt | rfl | hgt
        · refine ⟨n - m, Nat.sub_pos_of_lt hlt, ?_⟩
          change T^[n - m] x = x
          conv_lhs => rw [← hm]
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hn]
        · exact absurd rfl hmn
        · refine ⟨m - n, Nat.sub_pos_of_lt hgt, ?_⟩
          change T^[m - n] x = x
          conv_lhs => rw [← hn]
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le, hm]
      rw [hper] at hper_x
      exact hper_x
    obtain ⟨N, hN⟩ := exists_nat_gt ((μ Set.univ).toReal / (μ {x}).toReal)
    have hsum : (N : ℝ≥0∞) * μ {x} ≤ μ Set.univ := by
      calc (N : ℝ≥0∞) * μ {x}
          = ∑ n ∈ Finset.range N, μ (A n) := by simp [hA_eq]
        _ = μ (⋃ n ∈ Finset.range N, A n) :=
            (measure_biUnion_finset (fun _ _ _ _ hij ↦ hdisj hij) fun n _ ↦ hA_meas n).symm
        _ ≤ μ Set.univ := measure_mono (subset_univ _)
    have hreal := ENNReal.toReal_mono (measure_ne_top μ Set.univ) hsum
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
    linarith [(div_lt_iff₀ hpos).mp hN]

/-- For any continuous map `T : X → X` preserving a Borel measure `μ`, the topological support
`μ.support` is forward invariant under `T`. -/
theorem mapsTo_support_of_measurePreserving {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {T : X → X} {μ : Measure X} (hT : Continuous T)
    (hmp : MeasurePreserving T μ μ) : Set.MapsTo T μ.support μ.support := by
  intro x hx
  rw [Measure.support_eq_forall_isOpen, Set.mem_ofPred_eq] at hx ⊢
  intro V hxV hVo
  rw [← hmp.measure_preimage hVo.measurableSet.nullMeasurableSet]
  exact hx (T ⁻¹' V) hxV (hVo.preimage hT)

end PaperLib.MeasureTheory

namespace PaperLib.AddCircle

/-- The normalized Haar probability measure `AddCircle.haarAddCircle` on `UnitAddCircle` has no
atoms (`NullSingletonClass`). -/
theorem nullSingletonClass_haarAddCircle :
    NullSingletonClass (@_root_.AddCircle.haarAddCircle 1 ⟨one_pos⟩) := by
  let a : UnitAddCircle := ((Real.sqrt 2 : ℝ) : UnitAddCircle)
  have ha : addOrderOf a = 0 := by
    rw [← _root_.AddCircle.denseRange_zsmul_iff, UnitAddCircle.denseRange_zsmul_coe_iff]
    exact irrational_sqrt_two
  have hmp : MeasurePreserving (a + ·) (@_root_.AddCircle.haarAddCircle 1 ⟨one_pos⟩)
      (@_root_.AddCircle.haarAddCircle 1 ⟨one_pos⟩) :=
    measurePreserving_add_left (@_root_.AddCircle.haarAddCircle 1 ⟨one_pos⟩) a
  have hper : periodicPts (a + ·) = ∅ := by
    ext z
    simp only [mem_periodicPts, mem_empty_iff_false, iff_false]
    rintro ⟨n, hn, hfix⟩
    change (a + ·)^[n] z = z at hfix
    have hit : ∀ m : ℕ, (a + ·)^[m] z = (m • a) + z := fun m ↦ by
      induction m with
      | zero => simp
      | succ k ih => rw [iterate_succ_apply', ih, succ_nsmul]; abel
    rw [hit n, add_eq_right] at hfix
    have hdvd : addOrderOf a ∣ n := addOrderOf_dvd_of_nsmul_eq_zero hfix
    rw [ha, zero_dvd_iff] at hdvd
    exact hn.ne' hdvd
  exact PaperLib.MeasureTheory.nullSingletonClass_of_measurePreserving_periodicPts_eq_empty hmp hper

end PaperLib.AddCircle

end MeasureAndAtomlessness

namespace PaperLib.Dynamics

open PaperLib.MeasureTheory

section CircleHelpers

private lemma isOpen_image_coe_Ioo (a b : ℝ) :
    IsOpen (((↑) : ℝ → UnitAddCircle) '' Ioo a b) :=
  QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

private lemma image_coe_Ico_add_int (a b : ℝ) (k : ℤ) :
    ((↑) : ℝ → UnitAddCircle) '' Ico (a + k) (b + k) =
      ((↑) : ℝ → UnitAddCircle) '' Ico a b := by
  ext z
  simp only [mem_image, mem_Ico]
  constructor
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    refine ⟨t - k, ⟨by linarith, by linarith⟩, ?_⟩
    exact (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (t - k) t).mpr ⟨-k, by push_cast; ring⟩
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    refine ⟨t + k, ⟨by linarith, by linarith⟩, ?_⟩
    exact (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (t + k) t).mpr ⟨k, by ring⟩

private lemma measurableSet_image_coe_Ico (a b : ℝ) :
    MeasurableSet (((↑) : ℝ → UnitAddCircle) '' Ico a b) := by
  rcases le_or_gt b a with hba | hab
  · rw [Ico_eq_empty_of_le hba, image_empty]
    exact MeasurableSet.empty
  · have hIco : Ico a b = insert a (Ioo a b) := by
      ext t
      simp only [mem_Ico, mem_insert_iff, mem_Ioo]
      constructor
      · rintro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h1 with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hlt, h2⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨le_rfl, hab⟩
        · exact ⟨h1.le, h2⟩
    rw [hIco, image_insert_eq]
    exact (measurableSet_singleton _).union (isOpen_image_coe_Ioo a b).measurableSet

private lemma image_coe_Ico_unit (a : ℝ) :
    ((↑) : ℝ → UnitAddCircle) '' Ico a (a + 1) = Set.univ := by
  simp

private lemma disjoint_image_coe_Ico {a u₁ v₁ u₂ v₂ : ℝ} (h1 : Ico u₁ v₁ ⊆ Ico a (a + 1))
    (h2 : Ico u₂ v₂ ⊆ Ico a (a + 1)) (hdisj : Disjoint (Ico u₁ v₁) (Ico u₂ v₂)) :
    Disjoint (((↑) : ℝ → UnitAddCircle) '' Ico u₁ v₁)
      (((↑) : ℝ → UnitAddCircle) '' Ico u₂ v₂) :=
  disjoint_left.mpr fun _ ⟨x, hx, hxe⟩ ⟨y, hy, hye⟩ ↦ by
    have hxy := UnitAddCircle.injOn_coe_Ico a (h1 hx) (h2 hy) (hxe.trans hye.symm)
    exact disjoint_left.mp hdisj hx (hxy ▸ hy)

private lemma circleRotation_eq_add_left (α : ℝ) :
    circleRotation α = ((α : UnitAddCircle) + ·) := by
  ext z
  induction z using QuotientAddGroup.induction_on with | H x =>
  rw [circleRotation_coe, AddCircle.coe_add]

private lemma continuous_circleRotation (α : ℝ) : Continuous (circleRotation α) := by
  rw [circleRotation_eq_add_left]
  exact continuous_const_add _

private lemma isMinimalSubset_circleRotation {α : ℝ} (hα : Irrational α) :
    IsMinimalSubset (circleRotation α) Set.univ := by
  rw [circleRotation_eq_add_left]
  exact ((AddCircle.isStrictlyErgodic_add_left_iff (p := (1 : ℝ))
    (a := (α : UnitAddCircle))).mpr
      ((AddCircle.denseRange_zsmul_iff).mp (by
        rw [UnitAddCircle.denseRange_zsmul_coe_iff]; exact hα))).isMinimalSubset_univ

private lemma exists_coe_Icc_subset_of_mem_nhds {U : Set UnitAddCircle} {x : ℝ}
    (hU : U ∈ 𝓝 (x : UnitAddCircle)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 3 ∧ ((↑) : ℝ → UnitAddCircle) '' Icc (x - δ) (x + δ) ⊆ U := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨min (r / 2) (1 / 3), lt_min (half_pos hr_pos) (by norm_num), min_le_right _ _, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  apply hr_sub
  rw [Metric.mem_ball]
  have hdist := UnitAddCircle.dist_coe_le_abs_add_int_sub t x 0
  rw [Int.cast_zero, add_zero] at hdist
  have hδ_lt : min (r / 2) (1 / 3) < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  exact hdist.trans_lt ((abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans_lt hδ_lt)

end CircleHelpers

section CircleMeasureLift

/-- Lifted cumulative distribution function $H_\mu : \mathbb{R} \to \mathbb{R}$ associated to a
Borel probability measure $\mu$ on `UnitAddCircle`, defined by
$H_\mu(x) = \lfloor x \rfloor + \mu(e([0, \{x\})))$, as a `CircleDeg1Lift`. -/
noncomputable def circleMeasureLift (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ] :
    CircleDeg1Lift where
  toFun x := (⌊x⌋ : ℝ) + (μ (((↑) : ℝ → UnitAddCircle) '' Ico 0 (Int.fract x))).toReal
  monotone' x y hxy := by
    dsimp only
    rcases eq_or_lt_of_le (Int.floor_mono hxy) with hfl_eq | hfl_lt
    · rw [hfl_eq]
      have hfr : Int.fract x ≤ Int.fract y := by
        rw [Int.fract, Int.fract, hfl_eq]; linarith
      have hle : (μ (((↑) : ℝ → UnitAddCircle) '' Ico 0 (Int.fract x))).toReal ≤
          (μ (((↑) : ℝ → UnitAddCircle) '' Ico 0 (Int.fract y))).toReal :=
        ENNReal.toReal_mono (measure_ne_top μ _)
          (measure_mono (image_mono (Ico_subset_Ico_right hfr)))
      linarith
    · have hle1 : (⌊x⌋ : ℝ) + 1 ≤ (⌊y⌋ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hfl_lt
      have hle_one : (μ (((↑) : ℝ → UnitAddCircle) '' Ico 0 (Int.fract x))).toReal ≤ 1 := by
        have h : (μ (((↑) : ℝ → UnitAddCircle) '' Ico 0 (Int.fract x))).toReal ≤
            (μ Set.univ).toReal :=
          ENNReal.toReal_mono (measure_ne_top μ Set.univ) (measure_mono (subset_univ _))
        simpa using h
      have hnn : 0 ≤ (μ (((↑) : ℝ → UnitAddCircle) '' Ico 0 (Int.fract y))).toReal :=
        ENNReal.toReal_nonneg
      linarith
  map_add_one' x := by
    rw [Int.floor_add_one, Int.fract_add_one, Int.cast_add, Int.cast_one]
    ring

/-- Definitional unfolding of `PaperLib.Dynamics.circleMeasureLift`. -/
lemma circleMeasureLift_def (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ] :
    ⇑(circleMeasureLift μ) = fun x : ℝ ↦
      (⌊x⌋ : ℝ) + (μ (((↑) : ℝ → UnitAddCircle) '' Ico 0 (Int.fract x))).toReal := by
  rfl

/-- Evaluation of `PaperLib.Dynamics.circleMeasureLift` at `x : ℝ`. -/
@[simp, grind =]
lemma circleMeasureLift_apply (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ] (x : ℝ) :
    circleMeasureLift μ x =
      (⌊x⌋ : ℝ) + (μ (((↑) : ℝ → UnitAddCircle) '' Ico 0 (Int.fract x))).toReal := by
  rfl

/-- Increment of `PaperLib.Dynamics.circleMeasureLift μ` over any half-open interval `[a, b)` of
length at most `1` equals the `μ`-measure of its image arc in `UnitAddCircle`. -/
theorem circleMeasureLift_sub_eq (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a ≤ b) (hba : b ≤ a + 1) :
    circleMeasureLift μ b - circleMeasureLift μ a =
      (μ (((↑) : ℝ → UnitAddCircle) '' Ico a b)).toReal := by
  rcases eq_or_lt_of_le hba with rfl | hlt
  · rw [(circleMeasureLift μ).map_add_one, add_sub_cancel_left, image_coe_Ico_unit]
    simp
  · let ka : ℤ := ⌊a⌋
    let kb : ℤ := ⌊b⌋
    have hka_le : ka ≤ kb := Int.floor_mono hab
    have hkb_le : kb ≤ ka + 1 := by
      have h1 : kb ≤ ⌊a + 1⌋ := Int.floor_mono hlt.le
      rwa [Int.floor_add_one] at h1
    have hadd_Ico : ∀ u v w : ℝ, u ≤ v → v ≤ w → 0 ≤ u → w ≤ 1 →
        (μ (((↑) : ℝ → UnitAddCircle) '' Ico u w)).toReal =
          (μ (((↑) : ℝ → UnitAddCircle) '' Ico u v)).toReal +
            (μ (((↑) : ℝ → UnitAddCircle) '' Ico v w)).toReal := fun u v w huv hvw hu hw ↦ by
      have hdisj : Disjoint (((↑) : ℝ → UnitAddCircle) '' Ico u v)
          (((↑) : ℝ → UnitAddCircle) '' Ico v w) :=
        disjoint_image_coe_Ico (Ico_subset_Ico hu (by linarith))
          (Ico_subset_Ico (by linarith) (by linarith)) Ico_disjoint_Ico_same
      rw [← Ico_union_Ico_eq_Ico huv hvw, image_union,
        measure_union hdisj (measurableSet_image_coe_Ico v w),
        ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
    rcases (by omega : kb = ka ∨ kb = ka + 1) with hkb | hkb
    · have hrarb : Int.fract a ≤ Int.fract b := by
        simp only [Int.fract]; rw [show ⌊b⌋ = ⌊a⌋ from hkb]; linarith
      have himg : ((↑) : ℝ → UnitAddCircle) '' Ico a b =
          ((↑) : ℝ → UnitAddCircle) '' Ico (Int.fract a) (Int.fract b) := by
        have ha_eq : a = Int.fract a + (ka : ℤ) := by rw [Int.fract]; ring
        have hb_eq : b = Int.fract b + (ka : ℤ) := by
          rw [Int.fract, show ⌊b⌋ = ka from hkb]; ring
        conv_lhs => rw [ha_eq, hb_eq]
        rw [image_coe_Ico_add_int]
      have hsum := hadd_Ico 0 (Int.fract a) (Int.fract b) (Int.fract_nonneg a) hrarb le_rfl
        (Int.fract_lt_one b).le
      rw [circleMeasureLift_apply, circleMeasureLift_apply, show ⌊b⌋ = ⌊a⌋ from hkb, himg]
      linarith
    · have hkb_real : (kb : ℝ) = (ka : ℝ) + 1 := by exact_mod_cast hkb
      have hrbra : Int.fract b < Int.fract a := by
        have ha_eq := Int.floor_add_fract a
        have hb_eq := Int.floor_add_fract b
        linarith
      have hIco_ab : Ico a b = Ico a ((ka : ℝ) + 1) ∪ Ico ((ka : ℝ) + 1) b :=
        (Ico_union_Ico_eq_Ico (Int.lt_floor_add_one a).le
          (by linarith [Int.floor_le b])).symm
      have himg1 : ((↑) : ℝ → UnitAddCircle) '' Ico a ((ka : ℝ) + 1) =
          ((↑) : ℝ → UnitAddCircle) '' Ico (Int.fract a) 1 := by
        have ha_eq : a = Int.fract a + (ka : ℤ) := by rw [Int.fract]; ring
        conv_lhs => rw [ha_eq, show (ka : ℝ) + 1 = 1 + (ka : ℤ) by ring]
        rw [image_coe_Ico_add_int]
      have himg2 : ((↑) : ℝ → UnitAddCircle) '' Ico ((ka : ℝ) + 1) b =
          ((↑) : ℝ → UnitAddCircle) '' Ico 0 (Int.fract b) := by
        have hb_eq : b = Int.fract b + (kb : ℤ) := by rw [Int.fract]; ring
        conv_lhs => rw [show (ka : ℝ) + 1 = 0 + (kb : ℤ) by linarith, hb_eq]
        rw [image_coe_Ico_add_int]
      have hdisj := @disjoint_image_coe_Ico 0 (Int.fract a) 1 0 (Int.fract b)
        (Ico_subset_Ico (Int.fract_nonneg a) (by norm_num))
        (Ico_subset_Ico le_rfl (by linarith [(Int.fract_lt_one b).le]))
        (disjoint_left.mpr fun t ht1 ht2 ↦ by linarith [ht1.1, ht2.2])
      have hmeasure_ab : (μ (((↑) : ℝ → UnitAddCircle) '' Ico a b)).toReal =
          (μ (((↑) : ℝ → UnitAddCircle) '' Ico (Int.fract a) 1)).toReal +
            (μ (((↑) : ℝ → UnitAddCircle) '' Ico 0 (Int.fract b))).toReal := by
        rw [hIco_ab, image_union, himg1, himg2,
          measure_union hdisj (measurableSet_image_coe_Ico 0 (Int.fract b)),
          ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
      have hsum1 := hadd_Ico 0 (Int.fract a) 1 (Int.fract_nonneg a)
        (Int.fract_lt_one a).le le_rfl le_rfl
      have hunit : (μ (((↑) : ℝ → UnitAddCircle) '' Ico 0 1)).toReal = 1 := by
        have h := image_coe_Ico_unit 0
        rw [zero_add] at h
        rw [h]; simp
      rw [hunit] at hsum1
      rw [circleMeasureLift_apply, circleMeasureLift_apply, hmeasure_ab]
      linarith

private lemma tendsto_measure_coe_Ico_right (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (x₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ (μ (((↑) : ℝ → UnitAddCircle) '' Ico x₀ (x₀ + 1 / (n + 2)))).toReal)
      atTop (𝓝 0) := by
  let S : ℕ → Set UnitAddCircle := fun n ↦ ((↑) : ℝ → UnitAddCircle) '' Ico x₀ (x₀ + 1 / (n + 2))
  have hS_anti : Antitone S := fun m n hmn ↦ image_mono <| Ico_subset_Ico_right <| add_le_add
    le_rfl (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2))
  have hS_inter : (⋂ n : ℕ, S n) = {(x₀ : UnitAddCircle)} := by
    ext z
    simp only [mem_iInter, mem_singleton_iff, S]
    refine ⟨fun hz ↦ ?_, fun heq n ↦ heq ▸ ⟨x₀, ⟨le_rfl, ?_⟩, rfl⟩⟩
    · obtain ⟨t₀, ht₀, htz⟩ := hz 0
      have ht₀_sub : t₀ ∈ Ico x₀ (x₀ + 1) := ⟨ht₀.1, by linarith [ht₀.2]⟩
      have ht₀_eq : t₀ = x₀ := by
        by_contra hne
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr (lt_of_le_of_ne ht₀.1 (Ne.symm hne)))
        obtain ⟨tN, htN, htN_eq⟩ := hz N
        have hle1 : (1 : ℝ) / ((N : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        have hteq := UnitAddCircle.injOn_coe_Ico x₀ ⟨htN.1, by linarith [htN.2]⟩ ht₀_sub
          (htN_eq.trans htz.symm)
        have h1 : (1 : ℝ) / ((N : ℝ) + 2) < 1 / ((N : ℝ) + 1) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        linarith [hteq ▸ htN.2]
      rw [← htz, ht₀_eq]
    · linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  have ht := tendsto_measure_iInter_atTop
    (fun n ↦ (measurableSet_image_coe_Ico _ _).nullMeasurableSet)
    hS_anti ⟨0, measure_ne_top μ (S 0)⟩
  rw [hS_inter, measure_singleton] at ht
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht

private lemma tendsto_measure_coe_Ico_left (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ]
    (x₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ (μ (((↑) : ℝ → UnitAddCircle) '' Ico (x₀ - 1 / (n + 2)) x₀)).toReal)
      atTop (𝓝 0) := by
  let T : ℕ → Set UnitAddCircle := fun n ↦ ((↑) : ℝ → UnitAddCircle) '' Ico (x₀ - 1 / (n + 2)) x₀
  have hT_anti : Antitone T := fun m n hmn ↦ image_mono <| Ico_subset_Ico_left <| sub_le_sub_left
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)) x₀
  have hT_inter : (⋂ n : ℕ, T n) = ∅ := by
    ext z
    simp only [mem_iInter, mem_empty_iff_false, iff_false, T]
    intro hz
    obtain ⟨t₀, ht₀, htz⟩ := hz 0
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr ht₀.2)
    obtain ⟨tN, htN, htN_eq⟩ := hz N
    have hle1 : ∀ k : ℕ, (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 := fun k ↦ by
      rw [div_le_one (by positivity)]; linarith
    have hteq := UnitAddCircle.injOn_coe_Ico (x₀ - 1)
      ⟨by linarith [htN.1, hle1 N], by linarith [htN.2]⟩
      ⟨by linarith [ht₀.1, hle1 0], by linarith [ht₀.2]⟩ (htN_eq.trans htz.symm)
    have h1 : (1 : ℝ) / ((N : ℝ) + 2) < 1 / ((N : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith [hteq ▸ htN.1]
  have ht := tendsto_measure_iInter_atTop
    (fun n ↦ (measurableSet_image_coe_Ico _ _).nullMeasurableSet)
    hT_anti ⟨0, measure_ne_top μ (T 0)⟩
  rw [hT_inter, measure_empty] at ht
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht

/-- If `μ` is an atomless (`NullSingletonClass`) Borel probability measure on `UnitAddCircle`, then
its lifted CDF `circleMeasureLift μ` is continuous on `ℝ`. -/
theorem continuous_circleMeasureLift (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : Continuous (circleMeasureLift μ) := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (tendsto_measure_coe_Ico_right μ x₀)) ε hε
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (tendsto_measure_coe_Ico_left μ x₀)) ε hε
  let δ₁ : ℝ := 1 / ((N₁ : ℝ) + 2)
  let δ₂ : ℝ := 1 / ((N₂ : ℝ) + 2)
  have hδ₁_lt : δ₁ < 1 := by dsimp only [δ₁]; rw [div_lt_one (by positivity)]; linarith
  have hδ₂_lt : δ₂ < 1 := by dsimp only [δ₂]; rw [div_lt_one (by positivity)]; linarith
  refine ⟨min δ₁ δ₂, lt_min (by positivity) (by positivity), fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  rcases le_total x₀ y with hxy | hyx
  · have hy_lt : y < x₀ + δ₁ := by linarith [(abs_lt.mp hy).2, min_le_left δ₁ δ₂]
    have hdiff := circleMeasureLift_sub_eq μ hxy (by linarith)
    have hle : (μ (((↑) : ℝ → UnitAddCircle) '' Ico x₀ y)).toReal ≤
        (μ (((↑) : ℝ → UnitAddCircle) '' Ico x₀ (x₀ + δ₁))).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ _)
        (measure_mono (image_mono (Ico_subset_Ico_right hy_lt.le)))
    have hN1 := hN₁ N₁ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hN1
    rw [abs_of_nonneg (sub_nonneg.mpr ((circleMeasureLift μ).mono hxy)), hdiff]
    exact hle.trans_lt hN1
  · have hy_gt : x₀ - δ₂ < y := by linarith [(abs_lt.mp hy).1, min_le_right δ₁ δ₂]
    have hdiff := circleMeasureLift_sub_eq μ hyx (by linarith)
    have hle : (μ (((↑) : ℝ → UnitAddCircle) '' Ico y x₀)).toReal ≤
        (μ (((↑) : ℝ → UnitAddCircle) '' Ico (x₀ - δ₂) x₀)).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ _)
        (measure_mono (image_mono (Ico_subset_Ico_left hy_gt.le)))
    have hN2 := hN₂ N₂ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hN2
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((circleMeasureLift μ).mono hyx)), hdiff]
    exact hle.trans_lt hN2

/-- If `μ` is an atomless Borel probability measure on `UnitAddCircle`, then `circleMeasureLift μ`
is surjective on `ℝ`. -/
theorem surjective_circleMeasureLift (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : Surjective (circleMeasureLift μ) :=
  (circleMeasureLift μ).continuous_iff_surjective.mp (continuous_circleMeasureLift μ)

/-- A point `(x : UnitAddCircle)` belongs to `μ.support` if and only if `x` lies outside the
constancy locus of `circleMeasureLift μ`. -/
theorem mem_support_iff_notMem_constancyLocus_circleMeasureLift
    (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ] [NullSingletonClass μ] (x : ℝ) :
    (x : UnitAddCircle) ∈ μ.support ↔ x ∉ constancyLocus (circleMeasureLift μ) := by
  constructor
  · intro hx hcon
    obtain ⟨a, b, hxab, hc⟩ := (mem_constancyLocus_iff (circleMeasureLift μ) x).mp hcon
    let a' : ℝ := max a (x - 1 / 3)
    let b' : ℝ := min b (x + 1 / 3)
    have hxa' : a' < x := max_lt hxab.1 (by linarith)
    have hxb' : x < b' := lt_min hxab.2 (by linarith)
    have ha'b'_sub : Ioo a' b' ⊆ Ioo a b := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
    let u : ℕ → ℝ := fun n ↦ a' + (x - a') / ((n : ℝ) + 2)
    let v : ℕ → ℝ := fun n ↦ b' - (b' - x) / ((n : ℝ) + 2)
    have hu_mem : ∀ n : ℕ, u n ∈ Ioo a' b' := fun n ↦ by
      have h1 : (x - a') / ((n : ℝ) + 2) < x - a' :=
        div_lt_self (sub_pos.mpr hxa') (by linarith)
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      exact ⟨by dsimp only [u]; linarith [div_pos (sub_pos.mpr hxa') hpos],
        by dsimp only [u]; linarith⟩
    have hv_mem : ∀ n : ℕ, v n ∈ Ioo a' b' := fun n ↦ by
      have h1 : (b' - x) / ((n : ℝ) + 2) < b' - x :=
        div_lt_self (sub_pos.mpr hxb') (by linarith)
      exact ⟨by dsimp only [v]; linarith,
        by dsimp only [v]; linarith [div_pos (sub_pos.mpr hxb') (by positivity : (0 : ℝ) < n + 2)]⟩
    have hunion : Ioo a' b' = ⋃ n : ℕ, Ico (u n) (v n) := by
      ext t
      simp only [mem_Ioo, mem_iUnion, mem_Ico]
      refine ⟨fun ⟨hat, htb⟩ ↦ ?_, fun ⟨n, hut, htv⟩ ↦
        ⟨(hu_mem n).1.trans_le hut, htv.le.trans_lt (hv_mem n).2⟩⟩
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min (div_pos (sub_pos.mpr hat) (sub_pos.mpr hxa'))
        (div_pos (sub_pos.mpr htb) (sub_pos.mpr hxb')))
      have hN' : (1 : ℝ) / ((N : ℝ) + 2) < min ((t - a') / (x - a')) ((b' - t) / (b' - x)) :=
        (one_div_lt_one_div_of_lt (by positivity) (by linarith)).trans hN
      have h1 : (x - a') / ((N : ℝ) + 2) < t - a' := by
        have hmul := mul_lt_mul_of_pos_right (hN'.trans_le (min_le_left _ _)) (sub_pos.mpr hxa')
        rwa [div_mul_cancel₀ _ (sub_pos.mpr hxa').ne', one_div, inv_mul_eq_div] at hmul
      have h2 : (b' - x) / ((N : ℝ) + 2) < b' - t := by
        have hmul := mul_lt_mul_of_pos_right (hN'.trans_le (min_le_right _ _)) (sub_pos.mpr hxb')
        rwa [div_mul_cancel₀ _ (sub_pos.mpr hxb').ne', one_div, inv_mul_eq_div] at hmul
      exact ⟨N, by dsimp only [u]; linarith, by dsimp only [v]; linarith⟩
    have hzero : ∀ n : ℕ, μ (((↑) : ℝ → UnitAddCircle) '' Ico (u n) (v n)) = 0 := fun n ↦ by
      have huv : u n ≤ v n := by
        have h3 : (x - a') / ((n : ℝ) + 2) < x - a' := div_lt_self (sub_pos.mpr hxa') (by linarith)
        have h4 : (b' - x) / ((n : ℝ) + 2) < b' - x := div_lt_self (sub_pos.mpr hxb') (by linarith)
        dsimp only [u, v]; linarith
      have hlen : v n ≤ u n + 1 := by
        linarith [le_max_right a (x - 1 / 3), min_le_right b (x + 1 / 3),
          (hu_mem n).1, (hv_mem n).2]
      have hdiff := circleMeasureLift_sub_eq μ huv hlen
      rw [hc (v n) (ha'b'_sub (hv_mem n)) (u n) (ha'b'_sub (hu_mem n)), sub_self] at hdiff
      exact (ENNReal.toReal_eq_zero_iff _ |>.mp hdiff.symm).resolve_right (measure_ne_top μ _)
    have hU_zero : μ (((↑) : ℝ → UnitAddCircle) '' Ioo a' b') = 0 := by
      rw [hunion, image_iUnion]; exact measure_iUnion_null hzero
    rw [Measure.support_eq_forall_isOpen, Set.mem_ofPred_eq] at hx
    exact (hx (((↑) : ℝ → UnitAddCircle) '' Ioo a' b') ⟨x, ⟨hxa', hxb'⟩, rfl⟩
      (isOpen_image_coe_Ioo a' b')).ne' hU_zero
  · intro hncon
    by_contra hx
    obtain ⟨U, hU_nhds, hU0⟩ := Measure.notMem_support_iff_exists.mp hx
    obtain ⟨δ, hδ_pos, hδ_le, hsub⟩ := exists_coe_Icc_subset_of_mem_nhds hU_nhds
    have hzero : μ (((↑) : ℝ → UnitAddCircle) '' Ioo (x - δ) (x + δ)) = 0 :=
      measure_mono_null ((image_mono Ioo_subset_Icc_self).trans hsub) hU0
    apply hncon
    refine (mem_constancyLocus_iff (circleMeasureLift μ) x).mpr
      ⟨x - δ, x + δ, ⟨by linarith, by linarith⟩, fun y hy z hz ↦ ?_⟩
    wlog hyz : y ≤ z generalizing y z
    · exact (this z hz y hy (le_of_not_ge hyz)).symm
    have hdiff := circleMeasureLift_sub_eq μ hyz (by linarith [hy.1, hz.2, hδ_le])
    have hIco_sub : ((↑) : ℝ → UnitAddCircle) '' Ico y z ⊆
        {(y : UnitAddCircle)} ∪ ((↑) : ℝ → UnitAddCircle) '' Ioo (x - δ) (x + δ) := by
      rintro _ ⟨t, ht, rfl⟩
      rcases eq_or_lt_of_le ht.1 with rfl | hyt
      · exact Or.inl rfl
      · exact Or.inr ⟨t, ⟨hy.1.trans hyt, ht.2.trans hz.2⟩, rfl⟩
    have hIco_zero : μ (((↑) : ℝ → UnitAddCircle) '' Ico y z) = 0 :=
      measure_mono_null hIco_sub
        (by rw [measure_union_null_iff]; exact ⟨measure_singleton _, hzero⟩)
    rw [hIco_zero, ENNReal.toReal_zero] at hdiff
    linarith

end CircleMeasureLift

section PoincareDenjoySemiconj

namespace CircleDeg1Map

private lemma toCircleDeg1Lift_toCircle (F : CircleDeg1Map) (hmono : Monotone F) :
    (F.toCircleDeg1Lift hmono).toCircle = F.toCircle := by
  ext z
  induction z using QuotientAddGroup.induction_on with | H x =>
  rw [_root_.CircleDeg1Lift.toCircle_coe, F.toCircle_coe, F.coe_toCircleDeg1Lift]

/-- A monotone continuous degree-one circle map lift `F` with irrational translation number induces
a circle map `F.toCircle` with no periodic points. -/
theorem periodicPts_toCircle_eq_empty_of_irrational (F : CircleDeg1Map) (hmono : Monotone F)
    (hirr : Irrational (F.toCircleDeg1Lift hmono).translationNumber) :
    periodicPts F.toCircle = ∅ := by
  rw [← F.toCircleDeg1Lift_toCircle hmono]
  by_contra hne
  obtain ⟨m, n, _, hrat⟩ :=
    ((F.toCircleDeg1Lift hmono).periodicPts_toCircle_nonempty_iff_exists_rat_translationNumber
      ((F.coe_toCircleDeg1Lift hmono).symm ▸ F.continuous)).mp
      (Set.nonempty_iff_ne_empty.mpr hne)
  exact hirr ⟨(m : ℚ) / n, by push_cast; exact hrat.symm⟩

/-- Every monotone `CircleDeg1Map` with irrational translation number admits an atomless
(`NullSingletonClass`) `F.toCircle`-invariant Borel probability measure on `UnitAddCircle`. -/
theorem exists_measurePreserving_nullSingletonClass_toCircle (F : CircleDeg1Map)
    (hmono : Monotone F) (hirr : Irrational (F.toCircleDeg1Lift hmono).translationNumber) :
    ∃ μ : Measure UnitAddCircle,
      MeasurePreserving F.toCircle μ μ ∧ IsProbabilityMeasure μ ∧ NullSingletonClass μ := by
  obtain ⟨μ, hmp, _, hprob⟩ := exists_measurePreserving_probabilityMeasure F.continuous_toCircle
  exact ⟨μ, hmp, hprob, nullSingletonClass_of_measurePreserving_periodicPts_eq_empty hmp
    (F.periodicPts_toCircle_eq_empty_of_irrational hmono hirr)⟩

/-- For any atomless `F.toCircle`-invariant probability measure `μ` of a monotone
`F : CircleDeg1Map`, `circleMeasureLift μ` satisfies `H (F x) = H x + τ(F)` for all `x : ℝ`. -/
theorem circleMeasureLift_comp_eq_add_translationNumber (F : CircleDeg1Map) (hmono : Monotone F)
    {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hmp : MeasurePreserving F.toCircle μ μ) (x : ℝ) :
    circleMeasureLift μ (F x) =
      circleMeasureLift μ x + (F.toCircleDeg1Lift hmono).translationNumber := by
  let H : CircleDeg1Lift := circleMeasureLift μ
  have h_unit : ∀ t ∈ Ico (0 : ℝ) 1, H (F t) = H t + H (F 0) := by
    intro t ht
    let A : Set UnitAddCircle := F.toCircle ⁻¹' (((↑) : ℝ → UnitAddCircle) '' Ico (F 0) (F t))
    let B : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Ico 0 t
    have hA_meas : MeasurableSet A :=
      (measurableSet_image_coe_Ico (F 0) (F t)).preimage F.continuous_toCircle.measurable
    have hB_meas : MeasurableSet B := measurableSet_image_coe_Ico 0 t
    have hAB_sub : A \ B ⊆ F.toCircle ⁻¹' {(F 0 : UnitAddCircle)} := by
      intro z hz
      have hmem : z ∈ Set.univ := trivial
      rw [← image_coe_Ico_unit 0, zero_add] at hmem
      obtain ⟨s, hs, rfl⟩ := hmem
      have hts : t ≤ s := not_lt.mp fun hlt ↦ hz.2 ⟨s, ⟨hs.1, hlt⟩, rfl⟩
      have hF1 : F 1 = F 0 + 1 := by simpa using F.map_add_one 0
      have hFs1 : F s ≤ F 0 + 1 := (hmono hs.2.le).trans_eq hF1
      obtain ⟨y, hy, hy_eq⟩ :
          ((F s : ℝ) : UnitAddCircle) ∈ ((↑) : ℝ → UnitAddCircle) '' Ico (F 0) (F t) := by
        simpa [A, F.toCircle_coe] using hz.1
      obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub y (F s)).mp hy_eq
      have hFts : F t ≤ F s := hmono hts
      have hk_int : k = -1 := by
        have h1 : (-1 : ℤ) ≤ k := by exact_mod_cast (by linarith [hy.1] : (-1 : ℝ) ≤ (k : ℝ))
        have h2 : k < (0 : ℤ) := by exact_mod_cast (by linarith [hy.2] : (k : ℝ) < 0)
        omega
      have hFs_eq : F s = F 0 + 1 := by
        have hk_real : (k : ℝ) = -1 := by exact_mod_cast hk_int
        linarith [hy.1]
      change F.toCircle (s : UnitAddCircle) = (F 0 : UnitAddCircle)
      rw [F.toCircle_coe, hFs_eq, AddCircle.coe_add_period]
    have hBA_sub : B \ A ⊆ F.toCircle ⁻¹' {(F t : UnitAddCircle)} := by
      rintro z ⟨⟨s, hs, rfl⟩, hzA⟩
      have hFs_eq : F s = F t := by
        by_contra hne
        exact hzA ⟨F s, ⟨hmono hs.1, lt_of_le_of_ne (hmono hs.2.le) hne⟩, (F.toCircle_coe s).symm⟩
      change F.toCircle (s : UnitAddCircle) = (F t : UnitAddCircle)
      rw [F.toCircle_coe, hFs_eq]
    have hpre_zero : ∀ w : UnitAddCircle, μ (F.toCircle ⁻¹' {w}) = 0 := fun w ↦ by
      rw [hmp.measure_preimage (measurableSet_singleton w).nullMeasurableSet, measure_singleton]
    have hAB_null : μ (A \ B) = 0 := measure_mono_null hAB_sub (hpre_zero _)
    have hBA_null : μ (B \ A) = 0 := measure_mono_null hBA_sub (hpre_zero _)
    have hmeas_eq : μ A = μ B := by
      have hA_eq : μ (A ∩ B) + μ (A \ B) = μ A := measure_inter_add_sdiff A hB_meas
      have hB_eq : μ (B ∩ A) + μ (B \ A) = μ B := measure_inter_add_sdiff B hA_meas
      rw [hAB_null, add_zero] at hA_eq
      rw [hBA_null, add_zero, inter_comm] at hB_eq
      exact hA_eq.symm.trans hB_eq
    have hA_val : μ A = μ (((↑) : ℝ → UnitAddCircle) '' Ico (F 0) (F t)) :=
      hmp.measure_preimage (measurableSet_image_coe_Ico (F 0) (F t)).nullMeasurableSet
    have hF1 : F 1 = F 0 + 1 := by simpa using F.map_add_one 0
    have hFt_le : F t ≤ F 0 + 1 := (hmono ht.2.le).trans_eq hF1
    have hdiffF := circleMeasureLift_sub_eq μ (hmono ht.1) hFt_le
    have hdifft := circleMeasureLift_sub_eq μ ht.1 (by linarith [ht.2])
    have hH0 : H 0 = 0 := by
      dsimp only [H]
      rw [circleMeasureLift_apply, Int.floor_zero, Int.fract_zero, Ico_self, image_empty,
        measure_empty, ENNReal.toReal_zero, Int.cast_zero, add_zero]
    rw [hA_val] at hmeas_eq
    change H (F t) - H (F 0) = (μ (((↑) : ℝ → UnitAddCircle) '' Ico (F 0) (F t))).toReal at hdiffF
    change H t - H 0 = (μ B).toReal at hdifft
    rw [← hmeas_eq, ← hdiffF, hH0, sub_zero] at hdifft
    linarith
  have h_all : ∀ y : ℝ, H (F y) = H y + H (F 0) := fun y ↦ by
    have hy_eq : y = Int.fract y + (⌊y⌋ : ℤ) := by rw [Int.fract]; ring
    have hFy_eq : F y = F (Int.fract y) + (⌊y⌋ : ℤ) := by conv_lhs => rw [hy_eq, F.map_add_int]
    rw [hFy_eq, H.map_add_int, h_unit (Int.fract y) ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩]
    conv_rhs => rw [hy_eq, H.map_add_int]
    ring
  have hsem : Semiconj H (F.toCircleDeg1Lift hmono)
      (_root_.CircleDeg1Lift.translate (Multiplicative.ofAdd (H (F 0)))) := fun y ↦ by
    rw [_root_.CircleDeg1Lift.translate_apply, F.coe_toCircleDeg1Lift, h_all y, add_comm]
  have htau : (F.toCircleDeg1Lift hmono).translationNumber = H (F 0) := by
    rw [_root_.CircleDeg1Lift.translationNumber_eq_of_semiconj hsem,
      _root_.CircleDeg1Lift.translationNumber_translate]
  rw [htau]
  exact h_all x

/-- For any atomless `F.toCircle`-invariant probability measure `μ` of a monotone
`F : CircleDeg1Map`, `(circleMeasureLift μ).toCircle` semiconjugates `F.toCircle` to
`circleRotation (τ F)`. -/
theorem semiconj_toCircle_circleMeasureLift (F : CircleDeg1Map) (hmono : Monotone F)
    {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hmp : MeasurePreserving F.toCircle μ μ) :
    Semiconj (circleMeasureLift μ).toCircle F.toCircle
      (circleRotation (F.toCircleDeg1Lift hmono).translationNumber) := by
  intro z
  induction z using QuotientAddGroup.induction_on with | H x =>
  rw [F.toCircle_coe, _root_.CircleDeg1Lift.toCircle_coe, _root_.CircleDeg1Lift.toCircle_coe,
    circleRotation_coe, F.circleMeasureLift_comp_eq_add_translationNumber hmono hmp x, add_comm]

end CircleDeg1Map

/-- Every `CircleDeg1Lift` induces a circle map `H.toCircle` having at most countably many
non-singleton fibers in `UnitAddCircle`. -/
theorem countable_nonSingleton_fibers_toCircle (H : CircleDeg1Lift) :
    {w : UnitAddCircle | ¬ (H.toCircle ⁻¹' {w}).Subsingleton}.Countable := by
  refine ((Set.countable_range (fun q : ℚ ↦ H q)).image ((↑) : ℝ → UnitAddCircle)).mono ?_
  intro w hw
  simp only [Set.mem_ofPred_eq, Set.not_subsingleton_iff] at hw
  rcases hw with ⟨z₁, hz₁, z₂, hz₂, hne⟩
  let x₁ : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z₁ : ℝ)
  let x₂ : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z₂ : ℝ)
  have hx₁_mem : x₁ ∈ Ico (0 : ℝ) 1 := by
    simpa [x₁, zero_add] using (AddCircle.equivIco (1 : ℝ) 0 z₁).2
  have hx₂_mem : x₂ ∈ Ico (0 : ℝ) 1 := by
    simpa [x₂, zero_add] using (AddCircle.equivIco (1 : ℝ) 0 z₂).2
  have hx₁_coe : (x₁ : UnitAddCircle) = z₁ := AddCircle.coe_equivIco
  have hx₂_coe : (x₂ : UnitAddCircle) = z₂ := AddCircle.coe_equivIco
  have hx_ne : x₁ ≠ x₂ := fun heq ↦ hne (by rw [← hx₁_coe, ← hx₂_coe, heq])
  wlog hlt : x₁ < x₂ generalizing z₁ z₂ x₁ x₂
  · exact this z₂ hz₂ z₁ hz₁ hne.symm hx₂_mem hx₁_mem hx₂_coe hx₁_coe hx_ne.symm
      (lt_of_le_of_ne (not_lt.mp hlt) hx_ne.symm)
  have hw₁ : ((H x₁ : ℝ) : UnitAddCircle) = w := by rw [← H.toCircle_coe, hx₁_coe]; exact hz₁
  have hw₂ : ((H x₂ : ℝ) : UnitAddCircle) = w := by rw [← H.toCircle_coe, hx₂_coe]; exact hz₂
  obtain ⟨k, hk⟩ :=
    (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (H x₂) (H x₁)).mp (hw₂.trans hw₁.symm)
  have h0_le : H x₁ ≤ H x₂ := H.mono hlt.le
  have hle_1 : H x₂ ≤ H x₁ + 1 := by
    simpa [H.map_add_one] using H.mono (by linarith [hx₁_mem.1, hx₂_mem.2] : x₂ ≤ x₁ + 1)
  have hk_nn : (0 : ℤ) ≤ k := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (k : ℝ))
  have hk_le : k ≤ (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) ≤ 1)
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have h1 := H.mono hq1.le
    have h2 := H.mono hq2.le
    simp only [Int.cast_zero] at hk
    exact ⟨H q, ⟨q, rfl⟩, by rw [show H q = H x₁ by linarith, hw₁]⟩
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith [hx₁_mem.1, hx₂_mem.2] : x₂ < x₁ + 1)
    have h1 := H.mono hq1.le
    have h2 := H.mono hq2.le
    rw [H.map_add_one] at h2
    simp only [Int.cast_one] at hk
    exact ⟨H q, ⟨q, rfl⟩, by rw [show H q = H x₂ by linarith, hw₂]⟩

namespace CircleDeg1Map

/-- **Poincaré–Denjoy semiconjugacy theorem**: every monotone continuous degree-one lift
`F : CircleDeg1Map` with irrational translation number $\alpha$ admits a continuous surjective
monotone degree-one lift `H : CircleDeg1Lift` satisfying `H (F x) = H x + α` for all `x : ℝ`,
whose induced circle map `H.toCircle` is a continuous surjective countable-fiber semiconjugacy from
`F.toCircle` to `circleRotation α`. -/
theorem poincareDenjoy_semiconj (F : CircleDeg1Map) (hmono : Monotone F)
    (hirr : Irrational (F.toCircleDeg1Lift hmono).translationNumber) :
    ∃ H : CircleDeg1Lift,
      Continuous H ∧ Surjective H ∧
        (∀ x : ℝ, H (F x) = H x + (F.toCircleDeg1Lift hmono).translationNumber) ∧
        Continuous H.toCircle ∧ Surjective H.toCircle ∧
        Semiconj H.toCircle F.toCircle
          (circleRotation (F.toCircleDeg1Lift hmono).translationNumber) ∧
        ∃ C : Set UnitAddCircle, C.Countable ∧ ∀ w ∉ C, (H.toCircle ⁻¹' {w}).Subsingleton := by
  obtain ⟨μ, hmp, hprob, hnull⟩ := F.exists_measurePreserving_nullSingletonClass_toCircle hmono hirr
  let H : CircleDeg1Lift := circleMeasureLift μ
  have hH_cont : Continuous H := continuous_circleMeasureLift μ
  refine ⟨H, hH_cont, surjective_circleMeasureLift μ,
    fun x ↦ F.circleMeasureLift_comp_eq_add_translationNumber hmono hmp x,
    H.continuous_toCircle hH_cont, H.surjective_toCircle_of_continuous hH_cont,
    F.semiconj_toCircle_circleMeasureLift hmono hmp,
    {w : UnitAddCircle | ¬ (H.toCircle ⁻¹' {w}).Subsingleton},
    countable_nonSingleton_fibers_toCircle H, fun w hw ↦ by simpa [Set.mem_ofPred_eq] using hw⟩

end CircleDeg1Map

end PoincareDenjoySemiconj

section MinimalSetAndCantorDichotomy

/-- Every subset `Q ⊆ UnitAddCircle` with empty interior is totally disconnected. -/
theorem isTotallyDisconnected_of_interior_eq_empty_unitAddCircle {Q : Set UnitAddCircle}
    (hInt : interior Q = ∅) : IsTotallyDisconnected Q := by
  intro S hSQ hS x hx y hy
  by_contra hxy
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective x
  let y₀ : ℝ := (AddCircle.equivIco (1 : ℝ) x₀ y : ℝ)
  have hy₀_mem : y₀ ∈ Ico x₀ (x₀ + 1) := (AddCircle.equivIco (1 : ℝ) x₀ y).2
  have hy₀_coe : (y₀ : UnitAddCircle) = y := AddCircle.coe_equivIco
  have hx₀_lt : x₀ < y₀ := lt_of_le_of_ne hy₀_mem.1 fun heq ↦ hxy (by rw [← hy₀_coe, heq])
  have hy₀_lt : y₀ < x₀ + 1 := hy₀_mem.2
  have hnot_sub : ∀ {a b : ℝ}, a < b → ¬ ((↑) : ℝ → UnitAddCircle) '' Ioo a b ⊆ S := by
    intro a b hab hsub
    have hsub_int := interior_maximal (hsub.trans hSQ) (isOpen_image_coe_Ioo a b)
    rw [hInt] at hsub_int
    exact hsub_int ⟨((a + b) / 2 : ℝ), ⟨by linarith, by linarith⟩, rfl⟩
  obtain ⟨_, ⟨u₁, hu₁, rfl⟩, hp₁S⟩ := not_subset.mp (hnot_sub hx₀_lt)
  obtain ⟨_, ⟨u₂, hu₂, rfl⟩, hp₂S⟩ := not_subset.mp (hnot_sub hy₀_lt)
  let U : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Ioo u₁ u₂
  let V : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Ioo u₂ (u₁ + 1)
  have hyU : y ∈ U := hy₀_coe ▸ ⟨y₀, ⟨hu₁.2, hu₂.1⟩, rfl⟩
  have hxV : (x₀ : UnitAddCircle) ∈ V := by
    rw [← AddCircle.coe_add_period (1 : ℝ) x₀]
    exact ⟨x₀ + 1, ⟨hu₂.2, by linarith [hu₁.1]⟩, rfl⟩
  have hSUV : S ⊆ U ∪ V := by
    intro z hzS
    let t : ℝ := (AddCircle.equivIco (1 : ℝ) u₁ z : ℝ)
    have ht_mem : t ∈ Ico u₁ (u₁ + 1) := (AddCircle.equivIco (1 : ℝ) u₁ z).2
    have ht_coe : (t : UnitAddCircle) = z := AddCircle.coe_equivIco
    have htu₁ : t ≠ u₁ := fun heq ↦ hp₁S (by rw [← heq, ht_coe]; exact hzS)
    have htu₂ : t ≠ u₂ := fun heq ↦ hp₂S (by rw [← heq, ht_coe]; exact hzS)
    rcases lt_or_gt_of_ne htu₂ with hlt2 | hgt2
    · exact Or.inl ⟨t, ⟨lt_of_le_of_ne ht_mem.1 htu₁.symm, hlt2⟩, ht_coe⟩
    · exact Or.inr ⟨t, ⟨hgt2, ht_mem.2⟩, ht_coe⟩
  have hUV_disj : U ∩ V = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ ⟨⟨t₁, ht₁, h1⟩, ⟨t₂, ht₂, h2⟩⟩ ↦ by
    have hteq := UnitAddCircle.injOn_coe_Ico u₁ ⟨ht₁.1.le, by linarith [ht₁.2, hu₂.2, hu₁.1]⟩
      ⟨by linarith [ht₂.1, hu₁.2, hu₂.1], ht₂.2⟩ (h1.trans h2.symm)
    linarith [ht₁.2, ht₂.1]
  obtain ⟨_, _, hzUV⟩ := hS U V (isOpen_image_coe_Ioo _ _) (isOpen_image_coe_Ioo _ _) hSUV
    ⟨y, hy, hyU⟩ ⟨(x₀ : UnitAddCircle), hx, hxV⟩
  rw [hUV_disj] at hzUV
  exact hzUV

namespace CircleDeg1Map

private lemma circleMeasureLift_lt_of_coe_mem_support {μ : Measure UnitAddCircle}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {x δ : ℝ} (hδ : 0 < δ)
    (hx : (x : UnitAddCircle) ∈ μ.support) :
    circleMeasureLift μ (x - δ) < circleMeasureLift μ (x + δ) := by
  let H := circleMeasureLift μ
  refine lt_of_le_of_ne (H.mono (by linarith)) fun heq ↦ ?_
  apply (mem_support_iff_notMem_constancyLocus_circleMeasureLift μ x).mp hx
  refine (mem_constancyLocus_iff H x).mpr
    ⟨x - δ, x + δ, ⟨by linarith, by linarith⟩, fun u hu v hv ↦ ?_⟩
  linarith [H.mono hu.1.le, H.mono hu.2.le, H.mono hv.1.le, H.mono hv.2.le]

/-- Every nonempty closed `F.toCircle`-forward-invariant subset `K` of `UnitAddCircle` contains
`μ.support` for every `F.toCircle`-invariant Borel probability measure `μ`. -/
theorem support_subset_of_isClosed_mapsTo_of_irrational (F : CircleDeg1Map) (hmono : Monotone F)
    (hirr : Irrational (F.toCircleDeg1Lift hmono).translationNumber)
    {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving F.toCircle μ μ) {K : Set UnitAddCircle}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKinv : Set.MapsTo F.toCircle K K) :
    μ.support ⊆ K := by
  have hnull : NullSingletonClass μ :=
    nullSingletonClass_of_measurePreserving_periodicPts_eq_empty hmp
      (F.periodicPts_toCircle_eq_empty_of_irrational hmono hirr)
  let H : CircleDeg1Lift := circleMeasureLift μ
  have hh_cont : Continuous H.toCircle := H.continuous_toCircle (continuous_circleMeasureLift μ)
  have hh_semi := F.semiconj_toCircle_circleMeasureLift hmono hmp
  have hhK_eq : H.toCircle '' K = Set.univ :=
    (isMinimalSubset_circleRotation hirr).eq_of_subset (subset_univ _) (hKne.image H.toCircle)
      (hKcl.isCompact.image hh_cont).isClosed fun _ ⟨z, hzK, hzeq⟩ ↦
      ⟨F.toCircle z, hKinv hzK, hzeq ▸ hh_semi z⟩
  intro z₀ hz₀
  by_contra hz₀_not
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective z₀
  obtain ⟨δ, hδ_pos, _hδ_le, hsub_compl⟩ :=
    exists_coe_Icc_subset_of_mem_nhds (hKcl.isOpen_compl.mem_nhds hz₀_not)
  have hH_lt := circleMeasureLift_lt_of_coe_mem_support hδ_pos hz₀
  let y : ℝ := (H (x₀ - δ) + H (x₀ + δ)) / 2
  have hy_mem : (y : UnitAddCircle) ∈ H.toCircle '' K := hhK_eq.symm ▸ mem_univ _
  obtain ⟨z, hzK, hzy⟩ := hy_mem
  let t : ℝ := (AddCircle.equivIco (1 : ℝ) (x₀ - δ) z : ℝ)
  have ht_mem : t ∈ Ico (x₀ - δ) ((x₀ - δ) + 1) := (AddCircle.equivIco (1 : ℝ) (x₀ - δ) z).2
  have ht_coe : (t : UnitAddCircle) = z := AddCircle.coe_equivIco
  have ht_not_Icc : t ∉ Icc (x₀ - δ) (x₀ + δ) := fun hm ↦ hsub_compl ⟨t, hm, ht_coe⟩ hzK
  obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (H t) y).mp
    (by rw [← H.toCircle_coe, ht_coe, hzy])
  have htx_gt : x₀ + δ < t := lt_of_not_ge fun hle ↦ ht_not_Icc ⟨ht_mem.1, hle⟩
  have hHt_ge : H (x₀ + δ) ≤ H t := H.mono htx_gt.le
  have hHt_le : H t ≤ H (x₀ - δ) + 1 := by simpa [H.map_add_one] using H.mono ht_mem.2.le
  have hy1 : H (x₀ - δ) < y := by dsimp only [y]; linarith
  have hy2 : y < H (x₀ + δ) := by dsimp only [y]; linarith
  have hk_pos : (0 : ℤ) < k := by exact_mod_cast (by linarith : (0 : ℝ) < (k : ℝ))
  have hk_lt1 : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 1)
  omega

/-- For any `F.toCircle`-invariant Borel probability measure `μ` of a monotone `F : CircleDeg1Map`
with irrational translation number, `μ.support` is a minimal closed forward-invariant subset of
`UnitAddCircle`. -/
theorem isMinimalSubset_support_of_irrational (F : CircleDeg1Map) (hmono : Monotone F)
    (hirr : Irrational (F.toCircleDeg1Lift hmono).translationNumber)
    {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving F.toCircle μ μ) :
    IsMinimalSubset F.toCircle μ.support :=
  ⟨Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ), Measure.isClosed_support,
    mapsTo_support_of_measurePreserving F.continuous_toCircle hmp,
    fun _ hKM hKne hKcl hKinv ↦ Subset.antisymm hKM
      (F.support_subset_of_isClosed_mapsTo_of_irrational hmono hirr hmp hKne hKcl hKinv)⟩

/-- Uniqueness of the minimal set: every minimal closed `F.toCircle`-invariant subset `M` coincides
with `μ.support`. -/
theorem eq_support_of_isMinimalSubset_of_irrational (F : CircleDeg1Map) (hmono : Monotone F)
    (hirr : Irrational (F.toCircleDeg1Lift hmono).translationNumber)
    {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving F.toCircle μ μ) {M : Set UnitAddCircle}
    (hM : IsMinimalSubset F.toCircle M) : M = μ.support :=
  (hM.eq_of_subset
    (F.support_subset_of_isClosed_mapsTo_of_irrational hmono hirr hmp hM.nonempty hM.isClosed
      hM.mapsTo)
    (Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)) Measure.isClosed_support
    (mapsTo_support_of_measurePreserving F.continuous_toCircle hmp)).symm

/-- `μ.support` has no isolated points (`Preperfect μ.support`) for any `F.toCircle`-invariant
probability measure `μ` when `F` is monotone with irrational translation number. -/
theorem preperfect_support_of_irrational (F : CircleDeg1Map) (hmono : Monotone F)
    (hirr : Irrational (F.toCircleDeg1Lift hmono).translationNumber)
    {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving F.toCircle μ μ) : Preperfect μ.support := by
  have hnull : NullSingletonClass μ :=
    nullSingletonClass_of_measurePreserving_periodicPts_eq_empty hmp
      (F.periodicPts_toCircle_eq_empty_of_irrational hmono hirr)
  rw [preperfect_iff_nhds]
  intro x hx U hU
  have hx_int : x ∈ interior U := mem_interior_iff_mem_nhds.mpr hU
  have hInt_pos : 0 < μ (interior U) := by
    rw [Measure.support_eq_forall_isOpen, Set.mem_ofPred_eq] at hx
    exact hx (interior U) hx_int isOpen_interior
  have hW_pos : 0 < μ (interior U \ {x}) := by
    by_contra hle
    have hInt0 : μ (interior U) = 0 := measure_mono_null
      (s := interior U) (t := (interior U \ {x}) ∪ {x})
      (fun y hy ↦ by by_cases hyx : y = x <;> [exact Or.inr hyx; exact Or.inl ⟨hy, hyx⟩])
      (by rw [measure_union_null_iff]
          exact ⟨nonpos_iff_eq_zero.mp (not_lt.mp hle), measure_singleton x⟩)
    exact hInt_pos.ne' hInt0
  obtain ⟨y, ⟨hyU, hyx⟩, hyQ⟩ := Measure.nonempty_inter_support_of_pos hW_pos
  exact ⟨y, ⟨interior_subset hyU, hyQ⟩, hyx⟩

/-- `μ.support` is a perfect set (`Perfect μ.support`) for any `F.toCircle`-invariant probability
measure `μ` when `F` is monotone with irrational translation number. -/
theorem perfect_support_of_irrational (F : CircleDeg1Map) (hmono : Monotone F)
    (hirr : Irrational (F.toCircleDeg1Lift hmono).translationNumber)
    {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving F.toCircle μ μ) : Perfect μ.support :=
  ⟨Measure.isClosed_support, F.preperfect_support_of_irrational hmono hirr hmp⟩

/-- For any monotone `F : CircleDeg1Map` with irrational translation number, `μ.support` is disjoint
from the projected constancy locus `((↑) : ℝ → UnitAddCircle) '' constancyLocus F`. -/
theorem disjoint_support_image_constancyLocus_of_irrational (F : CircleDeg1Map) (hmono : Monotone F)
    (hirr : Irrational (F.toCircleDeg1Lift hmono).translationNumber)
    {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving F.toCircle μ μ) :
    Disjoint μ.support (((↑) : ℝ → UnitAddCircle) '' constancyLocus (F : ℝ → ℝ)) := by
  have hmin := F.isMinimalSubset_support_of_irrational hmono hirr hmp
  have hper := F.periodicPts_toCircle_eq_empty_of_irrational hmono hirr
  rw [Set.disjoint_left]
  rintro z hzQ ⟨x, hxcon, rfl⟩
  obtain ⟨a, b, hxab, hc⟩ := (mem_constancyLocus_iff (F : ℝ → ℝ) x).mp hxcon
  let U : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Ioo a b
  let w₀ : UnitAddCircle := (F x : UnitAddCircle)
  have hconst_U : ∀ y ∈ U, F.toCircle y = w₀ := by
    rintro _ ⟨t, htab, rfl⟩
    rw [F.toCircle_coe, hc t htab x hxab]
  have hw₀Q : w₀ ∈ μ.support := by simpa [w₀, F.toCircle_coe] using hmin.mapsTo hzQ
  have hx_cl : (x : UnitAddCircle) ∈ closure (Set.range fun n : ℕ ↦ F.toCircle^[n] w₀) :=
    (hmin.closure_orbit_eq F.continuous_toCircle hw₀Q).symm ▸ hzQ
  obtain ⟨_, hkU, ⟨k, rfl⟩⟩ :=
    mem_closure_iff.mp hx_cl U (isOpen_image_coe_Ioo a b) ⟨x, hxab, rfl⟩
  have hper_pt : F.toCircle^[k] w₀ ∈ periodicPts F.toCircle :=
    ⟨k + 1, Nat.succ_pos k, by
      change F.toCircle^[k + 1] (F.toCircle^[k] w₀) = F.toCircle^[k] w₀
      rw [iterate_succ_apply, hconst_U _ hkU]⟩
  rw [hper] at hper_pt
  exact hper_pt

/-- Whenever `μ.support ≠ Set.univ`, `μ.support` has empty interior in `UnitAddCircle`. -/
theorem interior_support_eq_empty_of_ne_univ (F : CircleDeg1Map) (hmono : Monotone F)
    (hirr : Irrational (F.toCircleDeg1Lift hmono).translationNumber)
    {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving F.toCircle μ μ) (hne : μ.support ≠ Set.univ) :
    interior μ.support = ∅ := by
  have hnull : NullSingletonClass μ :=
    nullSingletonClass_of_measurePreserving_periodicPts_eq_empty hmp
      (F.periodicPts_toCircle_eq_empty_of_irrational hmono hirr)
  let H : CircleDeg1Lift := circleMeasureLift μ
  have hH_semi : ∀ n : ℕ, ∀ y : ℝ,
      H (F^[n] y) = H y + (n : ℝ) * (F.toCircleDeg1Lift hmono).translationNumber := fun n y ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply', F.circleMeasureLift_comp_eq_add_translationNumber hmono hmp, ih]
      push_cast; ring
  have hQ_inv := mapsTo_support_of_measurePreserving F.continuous_toCircle hmp
  rw [eq_empty_iff_forall_notMem]
  intro z₀ hz₀
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective z₀
  obtain ⟨δ, hδ_pos, _, hcd_sub⟩ :=
    exists_coe_Icc_subset_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz₀)
  have hHc_lt_Hd := circleMeasureLift_lt_of_coe_mem_support hδ_pos (interior_subset hz₀)
  obtain ⟨z₁, hz₁⟩ := (ne_univ_iff_exists_notMem μ.support).mp hne
  obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective z₁
  let α : ℝ := (F.toCircleDeg1Lift hmono).translationNumber
  have hdense : Dense (Set.range fun n : ℕ ↦ (circleRotation (-α))^[n] (H x₁ : UnitAddCircle)) := by
    rw [dense_iff_closure_eq]
    exact (isMinimalSubset_circleRotation hirr.neg).closure_orbit_eq
      (continuous_circleRotation (-α)) (mem_univ _)
  let W : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Ioo (H (x₀ - δ)) (H (x₀ + δ))
  have hW_ne : W.Nonempty := ⟨(((H (x₀ - δ) + H (x₀ + δ)) / 2 : ℝ) : UnitAddCircle),
    ⟨(H (x₀ - δ) + H (x₀ + δ)) / 2, ⟨by linarith, by linarith⟩, rfl⟩⟩
  obtain ⟨_, hmemW, ⟨n, hn⟩⟩ := hdense.inter_open_nonempty W (isOpen_image_coe_Ioo _ _) hW_ne
  dsimp only at hn
  rw [← hn, circleRotation_iterate_coe] at hmemW
  obtain ⟨s, hs, hs_eq⟩ := hmemW
  obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (n * (-α) + H x₁) s).mp hs_eq.symm
  have hHx_eq : H (x₁ + (-k : ℤ)) = s + (n : ℝ) * α := by
    rw [H.map_add_int]; push_cast; linarith
  have hlt1 : H (F^[n] (x₀ - δ)) < H (x₁ + (-k : ℤ)) := by
    rw [hH_semi n (x₀ - δ), hHx_eq]; linarith [hs.1]
  have hlt2 : H (x₁ + (-k : ℤ)) < H (F^[n] (x₀ + δ)) := by
    rw [hH_semi n (x₀ + δ), hHx_eq]; linarith [hs.2]
  have hFlt1 : F^[n] (x₀ - δ) < x₁ + (-k : ℤ) :=
    by_contra fun hle ↦ not_lt_of_ge (H.mono (not_lt.mp hle)) hlt1
  have hFlt2 : x₁ + (-k : ℤ) < F^[n] (x₀ + δ) :=
    by_contra fun hle ↦ not_lt_of_ge (H.mono (not_lt.mp hle)) hlt2
  obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc (by linarith : x₀ - δ ≤ x₀ + δ)
    (F.continuous.iterate n).continuousOn ⟨hFlt1.le, hFlt2.le⟩
  have hFtz : F.toCircle^[n] (t : UnitAddCircle) ∈ μ.support :=
    hQ_inv.iterate n (hcd_sub ⟨t, ht, rfl⟩)
  have hFz₁ : F.toCircle^[n] (t : UnitAddCircle) = (x₁ : UnitAddCircle) := by
    rw [F.toCircle_iterate_coe, hFt]
    exact (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (x₁ + (-k : ℤ)) x₁).mpr ⟨-k, by ring⟩
  exact hz₁ (hFz₁ ▸ hFtz)

/-- **Cantor set theorem for proper minimal supports**: if `F : CircleDeg1Map` is monotone with
irrational translation number and `μ.support ≠ Set.univ`, then `μ.support` is a Cantor set
(`Descriptive.IsCantorSet μ.support`). -/
theorem isCantorSet_support_of_ne_univ (F : CircleDeg1Map) (hmono : Monotone F)
    (hirr : Irrational (F.toCircleDeg1Lift hmono).translationNumber)
    {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving F.toCircle μ μ) (hne : μ.support ≠ Set.univ) :
    Descriptive.IsCantorSet μ.support :=
  ⟨Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ),
    Measure.isClosed_support.isCompact,
    F.perfect_support_of_irrational hmono hirr hmp,
    isTotallyDisconnected_of_interior_eq_empty_unitAddCircle
      (F.interior_support_eq_empty_of_ne_univ hmono hirr hmp hne)⟩

/-- If `F : CircleDeg1Map` is monotone with irrational translation number and has nonempty constancy
locus, then `μ.support ≠ Set.univ` and `Descriptive.IsCantorSet μ.support`. -/
theorem isCantorSet_support_of_constancyLocus_nonempty (F : CircleDeg1Map) (hmono : Monotone F)
    (hirr : Irrational (F.toCircleDeg1Lift hmono).translationNumber)
    {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving F.toCircle μ μ) (hcon : (constancyLocus (F : ℝ → ℝ)).Nonempty) :
    μ.support ≠ Set.univ ∧ Descriptive.IsCantorSet μ.support := by
  have hne : μ.support ≠ Set.univ := fun heq ↦ by
    obtain ⟨x, hx⟩ := hcon
    have hdisj := F.disjoint_support_image_constancyLocus_of_irrational hmono hirr hmp
    rw [heq, Set.disjoint_left] at hdisj
    exact hdisj (mem_univ (x : UnitAddCircle)) ⟨x, hx, rfl⟩
  exact ⟨hne, F.isCantorSet_support_of_ne_univ hmono hirr hmp hne⟩

end CircleDeg1Map

end MinimalSetAndCantorDichotomy

end PaperLib.Dynamics

section UniqueAndStrictErgodicity

namespace PaperLib.MeasureTheory

/-- Any continuous map `φ : X → UnitAddCircle` from a nonempty compact space `X` semiconjugating
`T : X → X` to an irrational circle rotation `circleRotation α` is automatically surjective. -/
theorem surjective_of_semiconj_irrational_circleRotation {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] {T : X → X} {α : ℝ} (hirr : Irrational α)
    {φ : X → UnitAddCircle} (hφ : Continuous φ)
    (hconj : Semiconj φ T (Dynamics.circleRotation α)) : Surjective φ := by
  rw [← Set.range_eq_univ, ← Set.image_univ]
  exact (PaperLib.Dynamics.isMinimalSubset_circleRotation hirr).eq_of_subset (subset_univ _)
    (Set.univ_nonempty.image φ) (isCompact_univ.image hφ).isClosed
    fun _ ⟨x, _, hx⟩ ↦ ⟨T x, mem_univ _, hx ▸ hconj x⟩

/-- **Unique ergodicity from countable-fiber semiconjugacy onto irrational circle rotation**:
if `X` is a nonempty compact Hausdorff Borel space, `T : X → X` is continuous, `α : ℝ` is
irrational, and `φ : X → UnitAddCircle` is a continuous map semiconjugating `T` to
`circleRotation α` with at most countably many non-singleton fibers, then `T` is uniquely ergodic.
-/
theorem isUniquelyErgodic_of_semiconj_irrational_circleRotation {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {T : X → X} (hT : Continuous T) {α : ℝ} (hirr : Irrational α)
    {φ : X → UnitAddCircle} (hφ : Continuous φ)
    (hconj : Semiconj φ T (Dynamics.circleRotation α))
    (hfib : ∃ C : Set UnitAddCircle, C.Countable ∧ ∀ w ∉ C, (φ ⁻¹' {w}).Subsingleton) :
    IsUniquelyErgodic T := by
  obtain ⟨C, hC_cnt, hC_sub⟩ := hfib
  have hnull_haar : NullSingletonClass (@AddCircle.haarAddCircle 1 ⟨one_pos⟩) :=
    PaperLib.AddCircle.nullSingletonClass_haarAddCircle
  have hC_meas : MeasurableSet C := hC_cnt.measurableSet
  have hC_zero : (@AddCircle.haarAddCircle 1 ⟨one_pos⟩) C = 0 := hC_cnt.measure_zero _
  have hrot_ue : IsUniquelyErgodic (Dynamics.circleRotation α) := by
    rw [PaperLib.Dynamics.circleRotation_eq_add_left, AddCircle.isUniquelyErgodic_add_left_iff,
      ← AddCircle.denseRange_zsmul_iff, UnitAddCircle.denseRange_zsmul_coe_iff]
    exact hirr
  have hrot_haar : hrot_ue.uniqueErgodicMeasure = @AddCircle.haarAddCircle 1 ⟨one_pos⟩ := by
    have heq := AddCircle.uniqueErgodicMeasure_add_left (p := (1 : ℝ))
      (a := (α : UnitAddCircle)) (by rwa [← PaperLib.Dynamics.circleRotation_eq_add_left])
    simpa [PaperLib.Dynamics.circleRotation_eq_add_left] using heq
  have hmap_eq_haar : ∀ μ : Measure X, MeasurePreserving T μ μ → IsProbabilityMeasure μ →
      μ.map φ = @AddCircle.haarAddCircle 1 ⟨one_pos⟩ := by
    intro μ hμ_mp hμ_prob
    have : IsProbabilityMeasure μ := hμ_prob
    have hφ_mp : MeasurePreserving φ μ (μ.map φ) := ⟨hφ.measurable, rfl⟩
    have hrot_mp := hφ_mp.of_semiconj hμ_mp hconj
      (PaperLib.Dynamics.continuous_circleRotation α).measurable
    have hmap_prob : IsProbabilityMeasure (μ.map φ) :=
      (Measure.isProbabilityMeasure_map_iff (μ := μ) hφ.measurable.aemeasurable).mpr hμ_prob
    exact (hrot_ue.eq_uniqueErgodicMeasure hrot_mp hmap_prob).trans hrot_haar
  have hclosed_eq : ∀ (μ : Measure X), MeasurePreserving T μ μ → IsProbabilityMeasure μ →
      ∀ K : Set X, IsClosed K → μ K = (@AddCircle.haarAddCircle 1 ⟨one_pos⟩) (φ '' K) := by
    intro μ hμ_mp hμ_prob K hKcl
    have hmap := hmap_eq_haar μ hμ_mp hμ_prob
    have hpre_C_zero : μ (φ ⁻¹' C) = 0 := by
      rw [← Measure.map_apply hφ.measurable hC_meas, hmap, hC_zero]
    have hdiff_set : K \ φ ⁻¹' C = φ ⁻¹' (φ '' K \ C) := by
      ext x
      simp only [Set.mem_sdiff, mem_preimage]
      refine ⟨fun ⟨hxK, hxC⟩ ↦ ⟨⟨x, hxK, rfl⟩, hxC⟩, fun ⟨⟨y, hyK, hyx⟩, hxC⟩ ↦ ?_⟩
      exact ⟨(hC_sub (φ x) hxC rfl hyx) ▸ hyK, hxC⟩
    have hφKC_meas : MeasurableSet (φ '' K \ C) :=
      (hKcl.isCompact.image hφ).isClosed.measurableSet.diff hC_meas
    have h1 := measure_sdiff_null (s := K) hpre_C_zero
    have h2 := measure_sdiff_null (s := φ '' K) hC_zero
    rw [← h1, hdiff_set, ← Measure.map_apply hφ.measurable hφKC_meas, hmap, h2]
  obtain ⟨μ₀, hμ₀_mp, _, hμ₀_prob⟩ := exists_measurePreserving_probabilityMeasure hT
  have : IsProbabilityMeasure μ₀ := hμ₀_prob
  refine ⟨μ₀, ⟨hμ₀_mp, hμ₀_prob⟩, fun μ ⟨hμ_mp, hμ_prob⟩ ↦ ?_⟩
  have : IsProbabilityMeasure μ := hμ_prob
  refine ext_of_generate_finite {K : Set X | IsClosed K}
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed)
    isPiSystem_isClosed (fun K hK ↦ ?_) (by simp)
  exact (hclosed_eq μ hμ_mp hμ_prob K hK).trans (hclosed_eq μ₀ hμ₀_mp hμ₀_prob K hK).symm

/-- **Strict ergodicity from countable-fiber semiconjugacy onto irrational circle rotation**:
under the hypotheses of `isUniquelyErgodic_of_semiconj_irrational_circleRotation`, if additionally
`T` is minimal (`Dynamics.IsMinimalSubset T Set.univ`), then `T` is strictly ergodic. -/
theorem isStrictlyErgodic_of_semiconj_irrational_circleRotation {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {T : X → X} (hT : Continuous T) {α : ℝ} (hirr : Irrational α)
    {φ : X → UnitAddCircle} (hφ : Continuous φ)
    (hconj : Semiconj φ T (Dynamics.circleRotation α))
    (hfib : ∃ C : Set UnitAddCircle, C.Countable ∧ ∀ w ∉ C, (φ ⁻¹' {w}).Subsingleton)
    (hmin : Dynamics.IsMinimalSubset T Set.univ) : IsStrictlyErgodic T :=
  ⟨hT, hmin, isUniquelyErgodic_of_semiconj_irrational_circleRotation hT hirr hφ hconj hfib⟩

end PaperLib.MeasureTheory

namespace PaperLib.Dynamics.CircleDeg1Map

/-- Every monotone continuous degree-one lift `F : CircleDeg1Map` with irrational translation
number induces a uniquely ergodic circle map `F.toCircle`. -/
theorem isUniquelyErgodic_toCircle_of_irrational (F : CircleDeg1Map) (hmono : Monotone F)
    (hirr : Irrational (F.toCircleDeg1Lift hmono).translationNumber) :
    IsUniquelyErgodic F.toCircle := by
  obtain ⟨_, _, _, _, hHc, _, hsemi, hfib⟩ := F.poincareDenjoy_semiconj hmono hirr
  exact PaperLib.MeasureTheory.isUniquelyErgodic_of_semiconj_irrational_circleRotation
    F.continuous_toCircle hirr hHc hsemi hfib

/-- For a monotone `F : CircleDeg1Map` with irrational translation number, `F.toCircle` is strictly
ergodic if and only if its unique invariant probability measure has full support `Set.univ`. -/
theorem isStrictlyErgodic_toCircle_iff_support_eq_univ (F : CircleDeg1Map) (hmono : Monotone F)
    (hirr : Irrational (F.toCircleDeg1Lift hmono).translationNumber) :
    IsStrictlyErgodic F.toCircle ↔
      (F.isUniquelyErgodic_toCircle_of_irrational hmono hirr).uniqueErgodicMeasure.support =
        Set.univ := by
  let hue := F.isUniquelyErgodic_toCircle_of_irrational hmono hirr
  rw [isStrictlyErgodic_iff_isUniquelyErgodic_and_support_eq_univ F.continuous_toCircle]
  refine ⟨fun ⟨h, hsupp⟩ ↦ ?_, fun hsupp ↦ ⟨hue, hsupp⟩⟩
  have heq : h.uniqueErgodicMeasure = hue.uniqueErgodicMeasure :=
    hue.eq_uniqueErgodicMeasure h.measurePreserving_uniqueErgodicMeasure
      h.isProbabilityMeasure_uniqueErgodicMeasure
  rwa [← heq]

/-- If `F : CircleDeg1Map` is monotone with irrational translation number and `F.toCircle` is
strictly ergodic, then `constancyLocus (F : ℝ → ℝ) = ∅` and `F` is strictly monotone on `ℝ`. -/
theorem strictMono_of_isStrictlyErgodic_toCircle (F : CircleDeg1Map) (hmono : Monotone F)
    (hirr : Irrational (F.toCircleDeg1Lift hmono).translationNumber)
    (hse : IsStrictlyErgodic F.toCircle) :
    constancyLocus (F : ℝ → ℝ) = ∅ ∧ StrictMono F := by
  have hue := F.isUniquelyErgodic_toCircle_of_irrational hmono hirr
  have : IsProbabilityMeasure hue.uniqueErgodicMeasure :=
    hue.isProbabilityMeasure_uniqueErgodicMeasure
  have hsupp : hue.uniqueErgodicMeasure.support = Set.univ :=
    (F.isStrictlyErgodic_toCircle_iff_support_eq_univ hmono hirr).mp hse
  have hcon : constancyLocus (F : ℝ → ℝ) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    have hdisj := F.disjoint_support_image_constancyLocus_of_irrational hmono hirr
      hue.measurePreserving_uniqueErgodicMeasure
    rw [hsupp, Set.disjoint_left] at hdisj
    exact hdisj (mem_univ (x : UnitAddCircle)) ⟨x, hx, rfl⟩
  refine ⟨hcon, fun a b hab ↦ lt_of_le_of_ne (hmono hab.le) fun heq ↦ ?_⟩
  have hmid : (a + b) / 2 ∈ constancyLocus (F : ℝ → ℝ) :=
    (mem_constancyLocus_iff (F : ℝ → ℝ) ((a + b) / 2)).mpr
      ⟨a, b, ⟨by linarith, by linarith⟩, fun y hy z hz ↦ by
        linarith [hmono hy.1.le, hmono hy.2.le, hmono hz.1.le, hmono hz.2.le]⟩
  rw [hcon] at hmid
  exact hmid

end PaperLib.Dynamics.CircleDeg1Map

namespace PaperLib.MeasureTheory

/-- **Strict ergodicity of minimal transformations on finite spaces**: every transformation
`T : X → X` on a nonempty finite Hausdorff Borel space that satisfies
`Dynamics.IsMinimalSubset T Set.univ` is strictly ergodic. -/
theorem isStrictlyErgodic_of_finite_minimal {X : Type*} [Finite X] [Nonempty X]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] {T : X → X}
    (hmin : Dynamics.IsMinimalSubset T Set.univ) : IsStrictlyErgodic T := by
  have hT : Continuous T := continuous_of_discreteTopology
  have hsurj : Surjective T := fun y ↦ by
    have himg := hmin.image_eq_of_isCompact hT isCompact_univ
    obtain ⟨x, _, hxy⟩ := himg.symm ▸ mem_univ y
    exact ⟨x, hxy⟩
  have hinj : Injective T := Finite.injective_iff_surjective.mpr hsurj
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have horb_univ : ∀ y : X, ∃ k : ℕ, T^[k] x₀ = y := fun y ↦ by
    have hcl := hmin.closure_orbit_eq hT (mem_univ x₀)
    rw [(Set.toFinite _).isClosed.closure_eq] at hcl
    change y ∈ Set.range fun n : ℕ ↦ T^[n] x₀
    rw [hcl]
    exact mem_univ y
  have hconst_meas : ∀ μ : Measure X, MeasurePreserving T μ μ → ∀ y : X, μ {y} = μ {x₀} := by
    intro μ hmp y
    obtain ⟨k, rfl⟩ := horb_univ y
    induction k with
    | zero => rfl
    | succ m ih =>
      have hpre : T ⁻¹' {T (T^[m] x₀)} = {T^[m] x₀} := by
        ext z; simp only [mem_preimage, mem_singleton_iff]; exact hinj.eq_iff
      rw [iterate_succ_apply', ← ih, ← hpre]
      exact (hmp.measure_preimage (measurableSet_singleton _).nullMeasurableSet).symm
  have huniq : ∀ μ ν : Measure X, MeasurePreserving T μ μ → IsProbabilityMeasure μ →
      MeasurePreserving T ν ν → IsProbabilityMeasure ν → μ = ν := by
    intro μ ν hμ_mp hμ_prob hν_mp hν_prob
    have : Fintype X := Fintype.ofFinite X
    have hcard_pos : (0 : ℝ≥0∞) < (Fintype.card X : ℝ≥0∞) := by
      exact_mod_cast Fintype.card_pos (α := X)
    have hsum_eq : ∀ ρ : Measure X, MeasurePreserving T ρ ρ → IsProbabilityMeasure ρ →
        (Fintype.card X : ℝ≥0∞) * ρ {x₀} = 1 := fun ρ hρ_mp hρ_prob ↦ by
      have : IsProbabilityMeasure ρ := hρ_prob
      calc (Fintype.card X : ℝ≥0∞) * ρ {x₀}
          = ∑ y : X, ρ {y} := by simp [hconst_meas ρ hρ_mp]
        _ = ρ (⋃ y ∈ (Finset.univ : Finset X), {y}) := by
            rw [measure_biUnion_finset (fun _ _ _ _ hab ↦ by simp [hab])
              fun a _ ↦ measurableSet_singleton a]
        _ = ρ Set.univ := by congr 1; ext z; simp
        _ = 1 := measure_univ
    have h0_eq : μ {x₀} = ν {x₀} := by
      have hinv : (Fintype.card X : ℝ≥0∞)⁻¹ * (Fintype.card X : ℝ≥0∞) = 1 :=
        ENNReal.inv_mul_cancel hcard_pos.ne' (ENNReal.natCast_ne_top _)
      calc μ {x₀} = (Fintype.card X : ℝ≥0∞)⁻¹ * ((Fintype.card X : ℝ≥0∞) * μ {x₀}) := by
            rw [← mul_assoc, hinv, one_mul]
        _ = (Fintype.card X : ℝ≥0∞)⁻¹ * ((Fintype.card X : ℝ≥0∞) * ν {x₀}) := by
            rw [hsum_eq μ hμ_mp hμ_prob, hsum_eq ν hν_mp hν_prob]
        _ = ν {x₀} := by rw [← mul_assoc, hinv, one_mul]
    rw [Measure.ext_iff_singleton]
    intro y
    rw [hconst_meas μ hμ_mp y, hconst_meas ν hν_mp y, h0_eq]
  obtain ⟨μ₀, hμ₀_mp, _, hμ₀_prob⟩ := exists_measurePreserving_probabilityMeasure hT
  exact ⟨hT, hmin, ⟨μ₀, ⟨hμ₀_mp, hμ₀_prob⟩, fun μ ⟨hμ_mp, hμ_prob⟩ ↦
    huniq μ μ₀ hμ_mp hμ_prob hμ₀_mp hμ₀_prob⟩⟩

end PaperLib.MeasureTheory

end UniqueAndStrictErgodicity

section Witnesses

namespace PaperLib.Dynamics

/-- Exact lift witness: the lifted CDF `circleMeasureLift` of `AddCircle.haarAddCircle` on
`UnitAddCircle` is the identity `1 : CircleDeg1Lift`. -/
theorem circleMeasureLift_haarAddCircle :
    circleMeasureLift (@AddCircle.haarAddCircle 1 ⟨one_pos⟩) = 1 := by
  ext x
  rw [circleMeasureLift_apply, _root_.CircleDeg1Lift.coe_one, id_eq]
  have hvol : (@AddCircle.haarAddCircle 1 ⟨one_pos⟩)
      (((↑) : ℝ → UnitAddCircle) '' Ico 0 (Int.fract x)) = ENNReal.ofReal (Int.fract x) := by
    have hcoe_eq : (@AddCircle.haarAddCircle 1 ⟨one_pos⟩) =
        (volume : Measure (AddCircle (1 : ℝ))) := by
      simp [AddCircle.volume_eq_smul_haarAddCircle]
    rw [hcoe_eq]
    rcases eq_or_lt_of_le (Int.fract_nonneg x) with h0 | hpos
    · rw [← h0, Ico_self, image_empty, measure_empty, ENNReal.ofReal_zero]
    · rw [AddCircle.add_projection_respects_measure (T := (1 : ℝ)) 0
        (measurableSet_image_coe_Ico 0 (Int.fract x))]
      have hset : QuotientAddGroup.mk ⁻¹' (((↑) : ℝ → UnitAddCircle) '' Ico 0 (Int.fract x)) ∩
          Ioc (0 : ℝ) (0 + 1) = {(1 : ℝ)} ∪ Ioo 0 (Int.fract x) := by
        ext t
        simp only [mem_inter_iff, mem_preimage, mem_image, mem_Ico, mem_Ioc, zero_add,
          mem_union, mem_singleton_iff, mem_Ioo]
        constructor
        · rintro ⟨⟨s, hs, hst⟩, ht0, ht1⟩
          rcases eq_or_lt_of_le ht1 with rfl | ht_lt
          · exact Or.inl rfl
          · have hst' := UnitAddCircle.injOn_coe_Ico 0
              ⟨hs.1, by linarith [hs.2, Int.fract_lt_one x]⟩ ⟨ht0.le, by linarith⟩ hst
            exact Or.inr ⟨hst'.symm ▸ ht0, hst'.symm ▸ hs.2⟩
        · rintro (rfl | ⟨ht0, htr⟩)
          · refine ⟨⟨0, ⟨le_rfl, hpos⟩, ?_⟩, zero_lt_one, le_rfl⟩
            exact (UnitAddCircle.coe_eq_coe_iff_exists_int_sub 0 1).mpr ⟨-1, by norm_num⟩
          · exact ⟨⟨t, ⟨ht0.le, htr⟩, rfl⟩, ht0, htr.le.trans (Int.fract_lt_one x).le⟩
      have hdisj : Disjoint {(1 : ℝ)} (Ioo 0 (Int.fract x)) :=
        disjoint_singleton_left.mpr fun h ↦ by linarith [h.2, Int.fract_lt_one x]
      rw [hset, measure_union hdisj measurableSet_Ioo, measure_singleton, zero_add,
        Real.volume_Ioo, sub_zero]
  rw [hvol, ENNReal.toReal_ofReal (Int.fract_nonneg x), Int.floor_add_fract]

namespace CircleDeg1Map

/-- Positive witness: `circleRotation (Real.sqrt 2)` is strictly ergodic on `UnitAddCircle`, with
full support `Set.univ` and empty constancy locus. -/
theorem isStrictlyErgodic_circleRotation_sqrt_two :
    IsStrictlyErgodic (circleRotation (Real.sqrt 2)) ∧
      (∀ F : CircleDeg1Map, F = translate (Real.sqrt 2) →
        constancyLocus (F : ℝ → ℝ) = ∅) := by
  refine ⟨?_, ?_⟩
  · rw [circleRotation_eq_add_left, AddCircle.isStrictlyErgodic_add_left_iff,
      ← AddCircle.denseRange_zsmul_iff, UnitAddCircle.denseRange_zsmul_coe_iff]
    exact irrational_sqrt_two
  · rintro F rfl
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨a, b, hxab, hc⟩ := (mem_constancyLocus_iff (translate (Real.sqrt 2) : ℝ → ℝ) x).mp hx
    have heq := hc ((a + x) / 2) ⟨by linarith [hxab.1], by linarith [hxab.1, hxab.2]⟩ x hxab
    simp only [translate_apply] at heq
    linarith [hxab.1]

/-- **Flat-collapse irrational Cantor witness**: shifting `CircleDeg1Map.flatCollapseLift` by a
suitable constant `t ∈ [0, 1]` yields a monotone continuous degree-one lift `F` with irrational
translation number `Real.sqrt 2 - 1` and nonempty constancy locus `(0, 1 / 2) ⊆ constancyLocus F`,
giving a circle map `F.toCircle` that is uniquely ergodic (`IsUniquelyErgodic`) yet not strictly
ergodic (`¬ IsStrictlyErgodic`), whose unique invariant measure `μ` is supported on a minimal
Cantor set `Descriptive.IsCantorSet μ.support` (`μ.support ≠ Set.univ`). -/
theorem exists_monotone_irrational_constancyLocus_nonempty :
    ∃ (F : CircleDeg1Map) (hmono : Monotone F),
      (F.toCircleDeg1Lift hmono).translationNumber = Real.sqrt 2 - 1 ∧
      Irrational (F.toCircleDeg1Lift hmono).translationNumber ∧
      Set.Ioo (0 : ℝ) (1 / 2) ⊆ constancyLocus (F : ℝ → ℝ) ∧
      ∃ hue : IsUniquelyErgodic F.toCircle,
        ¬ IsStrictlyErgodic F.toCircle ∧
        IsMinimalSubset F.toCircle hue.uniqueErgodicMeasure.support ∧
        hue.uniqueErgodicMeasure.support ≠ Set.univ ∧
        Descriptive.IsCantorSet hue.uniqueErgodicMeasure.support := by
  let g : ℝ → CircleDeg1Map := fun t ↦ flatCollapseLift.addConst t
  have hg_mono : ∀ t : ℝ, Monotone (g t) := fun t x y hxy ↦ by
    simp only [g, addConst_apply]
    linarith [monotone_flatCollapseLift hxy]
  have hg_cont : Continuous g := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun t₁ t₂ ↦ ?_).continuous
    rw [NNReal.coe_one, one_mul, dist_le_iff]
    intro x
    simp only [g, addConst_apply, add_sub_add_left_eq_sub, Real.dist_eq, le_rfl]
  let τ : ℝ → ℝ := fun t ↦ ((g t).toCircleDeg1Lift (hg_mono t)).translationNumber
  have hτ_cont : Continuous τ := by
    have heq : τ = (fun G : CircleDeg1Map ↦ rotNum G 0) ∘ g := by
      ext t
      simpa [CircleDeg1Map.coe_toCircleDeg1Lift] using
        (CircleDeg1Lift.rotNum_eq_translationNumber
          ((g t).toCircleDeg1Lift (hg_mono t)) 0).symm
    rw [heq]
    exact continuousOn_rotNum_monotone.comp_continuous hg_cont hg_mono
  have hτ0 : τ 0 = 0 := by
    have h0 : (g 0).toCircleDeg1Lift (hg_mono 0) 0 = 0 + (0 : ℤ) := by
      simp [g, flatCollapseLift_apply]
    change ((g 0).toCircleDeg1Lift (hg_mono 0)).translationNumber = 0
    simpa using ((g 0).toCircleDeg1Lift (hg_mono 0)).translationNumber_of_eq_add_int h0
  have hτ1 : τ 1 = 1 := by
    have h1 : (g 1).toCircleDeg1Lift (hg_mono 1) 0 = 0 + (1 : ℤ) := by
      simp [g, flatCollapseLift_apply]
    change ((g 1).toCircleDeg1Lift (hg_mono 1)).translationNumber = 1
    simpa using ((g 1).toCircleDeg1Lift (hg_mono 1)).translationNumber_of_eq_add_int h1
  have hsqrt_mem : Real.sqrt 2 - 1 ∈ Icc (τ 0) (τ 1) := by
    rw [hτ0, hτ1]
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have h2 : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one' ℝ) hτ_cont.continuousOn hsqrt_mem
  let F : CircleDeg1Map := g t
  have hmono : Monotone F := hg_mono t
  have htau_eq : (F.toCircleDeg1Lift hmono).translationNumber = Real.sqrt 2 - 1 := ht
  have hirr : Irrational (F.toCircleDeg1Lift hmono).translationNumber := by
    rw [htau_eq]; simpa using irrational_sqrt_two.sub_intCast 1
  have hIoo : Set.Ioo (0 : ℝ) (1 / 2) ⊆ constancyLocus (F : ℝ → ℝ) := by
    intro x hx
    obtain ⟨a, b, hxab, hc⟩ := (mem_constancyLocus_iff (flatCollapseLift : ℝ → ℝ) x).mp
      (Ioo_subset_constancyLocus_flatCollapseLift hx)
    refine (mem_constancyLocus_iff (F : ℝ → ℝ) x).mpr ⟨a, b, hxab, fun y hy z hz ↦ ?_⟩
    simp only [F, g, addConst_apply]; rw [hc y hy z hz]
  let hue := F.isUniquelyErgodic_toCircle_of_irrational hmono hirr
  have : IsProbabilityMeasure hue.uniqueErgodicMeasure :=
    hue.isProbabilityMeasure_uniqueErgodicMeasure
  have hmin := F.isMinimalSubset_support_of_irrational hmono hirr
    hue.measurePreserving_uniqueErgodicMeasure
  have ⟨hne_univ, hcantor⟩ := F.isCantorSet_support_of_constancyLocus_nonempty hmono hirr
    hue.measurePreserving_uniqueErgodicMeasure ⟨1 / 4, hIoo ⟨by norm_num, by norm_num⟩⟩
  exact ⟨F, hmono, htau_eq, hirr, hIoo, hue,
    fun hse ↦ hne_univ ((F.isStrictlyErgodic_toCircle_iff_support_eq_univ hmono hirr).mp hse),
    hmin, hne_univ, hcantor⟩

end CircleDeg1Map

end PaperLib.Dynamics

namespace PaperLib.MeasureTheory

/-- Positive finite minimal witness: cyclic translation `fun x : ZMod 3 ↦ x + 1` on `ZMod 3` is
strictly ergodic. -/
theorem isStrictlyErgodic_zmod_three_add_one :
    IsStrictlyErgodic (fun x : ZMod 3 ↦ x + 1) := by
  refine isStrictlyErgodic_of_finite_minimal ?_
  refine ⟨univ_nonempty, isClosed_univ, mapsTo_univ _ _, fun K _ hKne _ hKinv ↦ ?_⟩
  ext y
  simp only [mem_univ, iff_true]
  rcases hKne with ⟨x, hxK⟩
  have hcases : ∀ a b : ZMod 3, b = a ∨ b = a + 1 ∨ b = (a + 1) + 1 := by decide
  rcases hcases x y with rfl | rfl | rfl
  · exact hxK
  · exact hKinv hxK
  · exact hKinv (hKinv hxK)

/-- Negative irrationality-sharpness witness: the rational rigid rotation
`Dynamics.circleRotation (1 / 2)` is not uniquely ergodic on `UnitAddCircle`. -/
theorem not_isUniquelyErgodic_circleRotation_half :
    ¬ IsUniquelyErgodic (Dynamics.circleRotation (1 / 2)) := by
  rw [PaperLib.Dynamics.circleRotation_eq_add_left, AddCircle.isUniquelyErgodic_add_left_iff]
  intro hord
  have hmul : (2 : ℕ) • ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    norm_num
  have hdvd : addOrderOf ((1 / 2 : ℝ) : UnitAddCircle) ∣ 2 :=
    addOrderOf_dvd_of_nsmul_eq_zero hmul
  rw [hord, zero_dvd_iff] at hdvd
  norm_num at hdvd

end PaperLib.MeasureTheory

end Witnesses
