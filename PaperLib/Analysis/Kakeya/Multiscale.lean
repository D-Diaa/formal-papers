module

public import PaperLib.Analysis.Kakeya.PlanarL2
public import PaperLib.Analysis.Kakeya.Subsampling

/-!
# Critical Convex-Wolff Exponent, Multiscale Factorizations, and Slab Rescaling

This module develops multiscale tools for the convex-Wolff Kakeya problem on top of
`PaperLib.Analysis.Kakeya.Subsampling` and `PaperLib.Analysis.Kakeya.PlanarL2`:

1. **Critical convex-Wolff exponent (`MeasureTheory.kakeyaCriticalBeta`)**: defines
   `MeasureTheory.IsConvexWolffExponentAt` and `MeasureTheory.kakeyaCriticalBeta`, proves
   `0 ≤ kakeyaCriticalBeta n ≤ 1` for `1 ≤ n`, characterizes `kakeyaCriticalBeta n = 0` via
   `MeasureTheory.HasConvexWolffKakeyaAt n` (using Poisson–Chernoff subsampling on
   `Metric.closedBall 0 2`), and establishes `kakeyaCriticalBeta n = 0` for `n ≤ 2`.
2. **Two-scale and multiscale multiplicity factorizations & Frostman inheritance**: proves
   two-scale and `m`-step telescoping multiplicity factorizations, the sub-tube counting bound
   `MeasureTheory.card_tube_subset_tube_le`, Frostman inheritance for thickened/coarse convex sets,
   and the partition power bound `MeasureTheory.typicalMultiplicity_le_partition_rpow`.
3. **Double counting, ball-cover density reduction, and horizontal-plank slab correspondence**:
   proves union-volume double-counting equivalences, ball-cover volume upper bounds, affine
   slab rescaling `MeasureTheory.slabAffineRescale`, horizontal plank correspondence
   `MeasureTheory.IsHorizontalPlank3` / `MeasureTheory.plankTubeMap`, and a concrete `n = 3`
   witness.

## Main declarations

- **Critical exponent**: `MeasureTheory.IsConvexWolffExponentAt`,
  `MeasureTheory.kakeyaCriticalBeta`, `MeasureTheory.isConvexWolffExponentAt_zero_iff`,
  `MeasureTheory.isConvexWolffExponentAt_one`, `MeasureTheory.IsConvexWolffExponentAt.mono`,
  `MeasureTheory.zero_le_of_isConvexWolffExponentAt`, `MeasureTheory.kakeyaCriticalBeta_nonneg`,
  `MeasureTheory.kakeyaCriticalBeta_le_one`, `MeasureTheory.kakeyaCriticalBeta_eq_zero_iff`,
  `MeasureTheory.kakeyaCriticalBeta_eq_zero_of_le_two`,
  `MeasureTheory.hasConvexWolffKakeyaAt_of_kakeyaCriticalBeta_eq_zero`,
  `MeasureTheory.kakeyaVolumeConjectureAt_of_kakeyaCriticalBeta_eq_zero`.
- **Multiscale factorizations & Frostman**: `MeasureTheory.typicalMultiplicity_le_twoScale`,
  `MeasureTheory.typicalMultiplicity_le_twoScale_of_union_le`,
  `MeasureTheory.typicalMultiplicity_le_multiscale_prod`,
  `MeasureTheory.card_tube_subset_tube_le`, `MeasureTheory.isConvexFrostman_coarse_of_uniform`,
  `MeasureTheory.typicalMultiplicity_le_partition_rpow`.
- **Double counting & slab planks**:
  `MeasureTheory.volume_real_union_eq_card_mul_div_typicalMultiplicity`,
  `MeasureTheory.typicalMultiplicity_le_iff_le_volume_real_union`,
  `MeasureTheory.volume_real_union_le_of_ball_cover`,
  `MeasureTheory.slabAffineRescale`, `MeasureTheory.IsHorizontalPlank3`,
  `MeasureTheory.plankTubeMap`, `MeasureTheory.plankTubeMap_subset_slab`,
  `MeasureTheory.typicalMultiplicity_plankTubeMap`, `MeasureTheory.maxConvexDensity_plankTubeMap`,
  `MeasureTheory.isConvexFrostman_plankTubeMap_iff`,
  `MeasureTheory.dirSine_le_of_subset_horizontalPlank`,
  `MeasureTheory.stdBasisSlab3_multiscale_witness`.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace Pointwise

namespace MeasureTheory

/-! ### 1. Critical convex-Wolff exponent `kakeyaCriticalBeta` -/

section CriticalBeta

/-- `IsConvexWolffExponentAt n b` holds if for every `ε > 0` there exists `C > 0` such that
every finite family `𝕋` of unit-length `δ`-tubes (`0 < δ ≤ 1`) in `ℝ^n` satisfies
`typicalMultiplicity 𝕋 EuclideanTube.toSet ≤`
`C * δ ^ (-ε) * (𝕋.card : ℝ) ^ b * maxConvexDensity 𝕋 EuclideanTube.toSet`. -/
def IsConvexWolffExponentAt (n : ℕ) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ 𝕋 : Finset (EuclideanTube n),
        (∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1) →
        typicalMultiplicity 𝕋 EuclideanTube.toSet ≤
          C * δ ^ (-ε) * (𝕋.card : ℝ) ^ b * maxConvexDensity 𝕋 EuclideanTube.toSet

/-- Definitional unfolding of `MeasureTheory.IsConvexWolffExponentAt`. -/
lemma isConvexWolffExponentAt_def (n : ℕ) (b : ℝ) :
    IsConvexWolffExponentAt n b =
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          ∀ 𝕋 : Finset (EuclideanTube n),
            (∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1) →
            typicalMultiplicity 𝕋 EuclideanTube.toSet ≤
              C * δ ^ (-ε) * (𝕋.card : ℝ) ^ b *
                maxConvexDensity 𝕋 EuclideanTube.toSet) := rfl

/-- Characterization of `MeasureTheory.IsConvexWolffExponentAt`. -/
@[simp, grind =]
lemma isConvexWolffExponentAt_iff {n : ℕ} {b : ℝ} :
    IsConvexWolffExponentAt n b ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          ∀ 𝕋 : Finset (EuclideanTube n),
            (∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1) →
            typicalMultiplicity 𝕋 EuclideanTube.toSet ≤
              C * δ ^ (-ε) * (𝕋.card : ℝ) ^ b *
                maxConvexDensity 𝕋 EuclideanTube.toSet := Iff.rfl

/-- Critical convex-Wolff exponent `kakeyaCriticalBeta n` in dimension `n`, defined as the infimum
of all admissible exponents `b : ℝ` satisfying `MeasureTheory.IsConvexWolffExponentAt n b`. -/
noncomputable def kakeyaCriticalBeta (n : ℕ) : ℝ :=
  sInf {b : ℝ | IsConvexWolffExponentAt n b}

/-- Definitional unfolding of `MeasureTheory.kakeyaCriticalBeta`. -/
lemma kakeyaCriticalBeta_def (n : ℕ) :
    kakeyaCriticalBeta n = sInf {b : ℝ | IsConvexWolffExponentAt n b} := rfl

/-- Exponent `0` is admissible iff `MeasureTheory.HasConvexWolffKakeyaAt n` holds. -/
theorem isConvexWolffExponentAt_zero_iff (n : ℕ) :
    IsConvexWolffExponentAt n 0 ↔ HasConvexWolffKakeyaAt n := by
  simp only [isConvexWolffExponentAt_iff, hasConvexWolffKakeyaAt_iff, Real.rpow_zero, mul_one]

/-- Exponent `1` is always admissible in every dimension `n`. -/
theorem isConvexWolffExponentAt_one (n : ℕ) : IsConvexWolffExponentAt n 1 := by
  rw [isConvexWolffExponentAt_iff]
  intro ε hε
  refine ⟨1, one_pos, fun δ hδ hδ1 𝕋 h𝕋 ↦ ?_⟩
  rcases 𝕋.eq_empty_or_nonempty with rfl | ⟨T₀, hT₀⟩
  · simp only [typicalMultiplicity_empty]
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg hδ.le _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (maxConvexDensity_nonneg _ _)
  · have h1_dens : 1 ≤ maxConvexDensity 𝕋 EuclideanTube.toSet :=
      one_le_maxConvexDensity hT₀ T₀.convex_toSet T₀.volume_real_toSet_pos
    have h1_rpow : (1 : ℝ) ≤ δ ^ (-ε) := by
      rw [Real.rpow_neg hδ.le, one_le_inv₀ (Real.rpow_pos_of_pos hδ _)]
      exact Real.rpow_le_one hδ.le hδ1 hε.le
    calc typicalMultiplicity 𝕋 EuclideanTube.toSet
        ≤ (𝕋.card : ℝ) := typicalMultiplicity_le_card 𝕋 _
      _ = 1 * 1 * (𝕋.card : ℝ) ^ (1 : ℝ) * 1 := by rw [Real.rpow_one]; ring
      _ ≤ 1 * δ ^ (-ε) * (𝕋.card : ℝ) ^ (1 : ℝ) * maxConvexDensity 𝕋 EuclideanTube.toSet := by
          gcongr

/-- Monotonicity of `MeasureTheory.IsConvexWolffExponentAt` in the exponent `b`. -/
theorem IsConvexWolffExponentAt.mono {n : ℕ} {b₁ b₂ : ℝ} (hb : IsConvexWolffExponentAt n b₁)
    (hle : b₁ ≤ b₂) : IsConvexWolffExponentAt n b₂ := by
  rw [isConvexWolffExponentAt_iff] at hb ⊢
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := hb ε hε
  refine ⟨C, hC, fun δ hδ hδ1 𝕋 h𝕋 ↦ ?_⟩
  rcases 𝕋.eq_empty_or_nonempty with rfl | h𝕋ne
  · simp only [typicalMultiplicity_empty]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hδ.le _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (maxConvexDensity_nonneg _ _)
  · have hcard : (1 : ℝ) ≤ (𝕋.card : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.Nonempty.card_pos h𝕋ne)
    have hrpow : (𝕋.card : ℝ) ^ b₁ ≤ (𝕋.card : ℝ) ^ b₂ :=
      Real.rpow_le_rpow_of_exponent_le hcard hle
    exact (hbound δ hδ hδ1 𝕋 h𝕋).trans (by
      gcongr; exact maxConvexDensity_nonneg _ _)

private noncomputable def disjointShiftTube {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : EuclideanTube n :=
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  { center := (2 * (k : ℝ)) • e₀
    dir := e₀
    radius := 1
    length := 1
    norm_dir := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 ⟨0, hn⟩
    radius_pos := one_pos
    length_pos := one_pos }

private lemma disjointShiftTube_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (disjointShiftTube hn) := by
  intro k₁ k₂ h
  have hc := congrArg (fun T : EuclideanTube n ↦ T.center ⟨0, hn⟩) h
  simp only [disjointShiftTube, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
    PiLp.single_apply, ↓reduceIte, mul_one] at hc
  exact_mod_cast (by linarith : (k₁ : ℝ) = (k₂ : ℝ))

private lemma disjointShiftTube_pairwiseDisjoint {n : ℕ} (hn : 1 ≤ n) :
    Pairwise fun k₁ k₂ ↦
      Disjoint (disjointShiftTube hn k₁).toSet (disjointShiftTube hn k₂).toSet := by
  intro k₁ k₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have h1 : |⟪x - (2 * (k₁ : ℝ)) • e₀, e₀⟫_ℝ| ≤ 1 / 2 :=
    (EuclideanTube.mem_toSet_iff.mp hx₁).2
  have h2 : |⟪x - (2 * (k₂ : ℝ)) • e₀, e₀⟫_ℝ| ≤ 1 / 2 :=
    (EuclideanTube.mem_toSet_iff.mp hx₂).2
  have he₀ : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq,
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 ⟨0, hn⟩, one_pow]
  have hdiff : (2 * ((k₁ : ℝ) - (k₂ : ℝ))) =
      ⟪x - (2 * (k₂ : ℝ)) • e₀, e₀⟫_ℝ - ⟪x - (2 * (k₁ : ℝ)) • e₀, e₀⟫_ℝ := by
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, he₀]
    ring
  have habs : |2 * ((k₁ : ℝ) - (k₂ : ℝ))| ≤ 1 := by
    rw [hdiff]
    exact (abs_sub _ _).trans (by linarith)
  have hge : (2 : ℝ) ≤ |2 * ((k₁ : ℝ) - (k₂ : ℝ))| := by
    rw [abs_mul, abs_of_pos zero_lt_two]
    have hk : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hne))
    linarith
  linarith

private lemma pairwiseDisjoint_maxConvexDensity_le_one {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    (𝕋 : Finset ι) (toSet : ι → Set E)
    (hmeas : ∀ T ∈ 𝕋, MeasurableSet (toSet T))
    (hdisj : (𝕋 : Set ι).PairwiseDisjoint toSet) :
    maxConvexDensity 𝕋 toSet ≤ 1 := by
  classical
  refine csSup_le (nonempty_convexPackDensity 𝕋 toSet) ?_
  rintro _ ⟨K, _, hK_vol, rfl⟩
  have hK_fin : volume K ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hK_vol).2.ne
  rw [convexPackDensity_def, div_le_one hK_vol]
  let S := 𝕋.filter fun T ↦ toSet T ⊆ K
  have hsum_eq : ∑ T ∈ 𝕋, Set.indicator {T | toSet T ⊆ K} (fun T ↦ volume.real (toSet T)) T =
      ∑ T ∈ S, volume.real (toSet T) := by
    simp_rw [Set.indicator_apply, Set.mem_ofPred_eq]; exact (Finset.sum_filter _ _).symm
  rw [hsum_eq, ← measureReal_biUnion_finset (hdisj.subset (Finset.filter_subset _ _))
    (fun T hT ↦ hmeas T (Finset.mem_filter.mp hT).1)
    (fun T hT ↦ ne_top_of_le_ne_top hK_fin (measure_mono (Finset.mem_filter.mp hT).2))]
  exact measureReal_mono (Set.iUnion₂_subset fun T hT ↦ (Finset.mem_filter.mp hT).2) hK_fin

/-- In dimension `1 ≤ n`, every admissible convex-Wolff exponent `b` is nonnegative. -/
theorem zero_le_of_isConvexWolffExponentAt {n : ℕ} (hn : 1 ≤ n) {b : ℝ}
    (hb : IsConvexWolffExponentAt n b) : 0 ≤ b := by
  by_contra hneg
  have hb_lt : b < 0 := not_le.mp hneg
  obtain ⟨C, hC, hbound⟩ := (isConvexWolffExponentAt_iff.mp hb) 1 one_pos
  let r : ℝ := -b
  have hr_pos : 0 < r := neg_pos.mpr hb_lt
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max (1 : ℝ) ((C + 1) ^ (1 / r)))
  have hN1 : 1 ≤ N := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hN_gt).le
  have hN_pow : C < (N : ℝ) ^ r := by
    have hrpow := Real.rpow_lt_rpow (by positivity)
      (lt_of_le_of_lt (le_max_right _ _) hN_gt) hr_pos
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr_pos.ne', Real.rpow_one] at hrpow
    linarith
  let 𝕋 : Finset (EuclideanTube n) :=
    (Finset.range N).map ⟨disjointShiftTube hn, disjointShiftTube_injective hn⟩
  have h𝕋_rad : ∀ T ∈ 𝕋, T.radius = 1 ∧ T.length = 1 := fun T hT ↦ by
    rcases Finset.mem_map.mp hT with ⟨k, _, rfl⟩
    exact ⟨rfl, rfl⟩
  have h𝕋_disj : (𝕋 : Set (EuclideanTube n)).PairwiseDisjoint EuclideanTube.toSet := by
    intro T₁ hT₁ T₂ hT₂ hne
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hT₁) with ⟨k₁, _, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hT₂) with ⟨k₂, _, rfl⟩
    exact disjointShiftTube_pairwiseDisjoint hn fun h ↦ hne (congrArg _ h)
  have hmult : typicalMultiplicity 𝕋 EuclideanTube.toSet = 1 := by
    rw [typicalMultiplicity_def, unionTubeSet_def,
      measureReal_biUnion_finset h𝕋_disj (fun T _ ↦ T.measurableSet_toSet)
        (fun T _ ↦ T.volume_toSet_lt_top.ne)]
    have hpos : 0 < ∑ T ∈ 𝕋, volume.real T.toSet := Finset.sum_pos
      (fun T _ ↦ T.volume_real_toSet_pos) ⟨disjointShiftTube hn 0,
        Finset.mem_map.mpr ⟨0, Finset.mem_range.mpr hN1, rfl⟩⟩
    exact div_self hpos.ne'
  have hdens : maxConvexDensity 𝕋 EuclideanTube.toSet ≤ 1 :=
    pairwiseDisjoint_maxConvexDensity_le_one 𝕋 EuclideanTube.toSet
      (fun T _ ↦ T.measurableSet_toSet) h𝕋_disj
  have hcard : 𝕋.card = N := by simp [𝕋]
  have hle := hbound 1 zero_lt_one le_rfl 𝕋 h𝕋_rad
  rw [hmult, Real.one_rpow, mul_one, hcard] at hle
  have hle1 : (1 : ℝ) ≤ C * (N : ℝ) ^ b :=
    hle.trans ((mul_le_mul_of_nonneg_left hdens
      (mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg N) b))).trans_eq (mul_one _))
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hprod : C * (N : ℝ) ^ b < 1 := by
    rw [show b = -r from (neg_neg b).symm, Real.rpow_neg hN_pos.le, mul_inv_lt_iff₀
      (Real.rpow_pos_of_pos hN_pos r), one_mul]
    exact hN_pow
  linarith

/-- For `1 ≤ n`, `0 ≤ kakeyaCriticalBeta n`. -/
theorem kakeyaCriticalBeta_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ kakeyaCriticalBeta n := by
  rw [kakeyaCriticalBeta_def]
  exact le_csInf ⟨1, isConvexWolffExponentAt_one n⟩ fun b hb ↦
    zero_le_of_isConvexWolffExponentAt hn hb

/-- In every dimension `n`, `kakeyaCriticalBeta n ≤ 1`. -/
theorem kakeyaCriticalBeta_le_one (n : ℕ) : kakeyaCriticalBeta n ≤ 1 := by
  rw [kakeyaCriticalBeta_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have huniv : {b : ℝ | IsConvexWolffExponentAt 0 b} = Set.univ := by
      ext b; simp only [Set.mem_ofPred_eq, isConvexWolffExponentAt_iff, Set.mem_univ, iff_true]
      intro ε _
      refine ⟨1, one_pos, fun δ hδ _ 𝕋 _ ↦ ?_⟩
      have h𝕋 : 𝕋 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun T _ ↦ by
        have := T.one_le_dim; omega
      subst h𝕋; simp only [typicalMultiplicity_empty]
      exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg hδ.le _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (maxConvexDensity_nonneg _ _)
    rw [huniv, Real.sInf_univ]; norm_num
  · exact csInf_le ⟨0, fun _ hb ↦ zero_le_of_isConvexWolffExponentAt hn hb⟩
      (isConvexWolffExponentAt_one n)

section

open PaperLib.Analysis.Kakeya

/-- For `1 ≤ n`, `kakeyaCriticalBeta n = 0` iff `MeasureTheory.HasConvexWolffKakeyaAt n` holds. -/
theorem kakeyaCriticalBeta_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) :
    kakeyaCriticalBeta n = 0 ↔ HasConvexWolffKakeyaAt n := by
  constructor
  · intro hbeta
    refine hasConvexWolffKakeyaAt_of_bounded_closedBall n fun ε hε ↦ ?_
    let b_max : ℝ := ε / (3 * (n : ℝ))
    have hb_max_pos : 0 < b_max := div_pos hε (by positivity)
    have hlt : kakeyaCriticalBeta n < b_max := by rw [hbeta]; exact hb_max_pos
    obtain ⟨b, hb_exp, hb_lt⟩ :=
      exists_lt_of_csInf_lt ⟨1, isConvexWolffExponentAt_one n⟩ hlt
    have hb_nn : 0 ≤ b := zero_le_of_isConvexWolffExponentAt hn hb_exp
    have hnb_le : (n : ℝ) * b ≤ ε / 3 := by
      have h1 : (n : ℝ) * b ≤ (n : ℝ) * (ε / (3 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hb_lt.le (Nat.cast_nonneg _)
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact h1.trans_eq (by field_simp)
    obtain ⟨C₁, hC₁_pos, hbound⟩ := (isConvexWolffExponentAt_iff.mp hb_exp) (ε / 3) (by linarith)
    let ω := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)
    have hω_pos : 0 < ω := ENNReal.toReal_pos
      (measure_closedBall_pos volume 0 zero_lt_one).ne'
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1).measure_lt_top.ne
    let A₀ : ℝ := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 2) / ω
    have hA₀_pos : 0 < A₀ := div_pos (ENNReal.toReal_pos
      (measure_closedBall_pos volume 0 two_pos).ne'
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 2).measure_lt_top.ne) hω_pos
    let D₀ : ℝ := subsamplingDensityConst n * ((2 : ℝ) ^ (ε / 3) / (ε / 3))
    have hD₀_pos : 0 < D₀ := mul_pos (subsamplingDensityConst_pos n)
      (div_pos (Real.rpow_pos_of_pos two_pos _) (by linarith))
    let K₀ : ℝ := A₀ * subsamplingDensityConst n * (2 : ℝ)
    have hK₀_pos : 0 < K₀ := mul_pos (mul_pos hA₀_pos (subsamplingDensityConst_pos n)) two_pos
    refine ⟨C₁ * K₀ ^ b * D₀, by positivity, fun δ hδ hδ1 𝕋 h𝕋 hdens ↦ ?_⟩
    rcases 𝕋.eq_empty_or_nonempty with rfl | h𝕋ne
    · simp only [typicalMultiplicity_empty]; positivity
    · have hδ_le1 : δ ≤ 1 := hδ1.trans (by norm_num)
      have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
      have hlog_le_div : Real.log (2 / δ) ≤ 2 / δ :=
        (Real.log_le_sub_one_of_pos (div_pos two_pos hδ)).trans (by linarith)
      have hcard_le_vol :
          (𝕋.card : ℝ) ≤ (A₀ / δ ^ (n - 1)) * maxConvexDensity 𝕋 EuclideanTube.toSet := by
        have hvol_ball2 : 0 < volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 2) :=
          ENNReal.toReal_pos (measure_closedBall_pos volume 0 two_pos).ne'
            (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 2).measure_lt_top.ne
        have hsum_le : (𝕋.card : ℝ) * (δ ^ (n - 1) * ω) ≤
            maxConvexDensity 𝕋 EuclideanTube.toSet *
              volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 2) := by
          have h1 : (𝕋.card : ℝ) * (δ ^ (n - 1) * ω) =
              ∑ T ∈ 𝕋, Set.indicator {T | T.toSet ⊆ closedBall 0 2}
                (fun T ↦ volume.real T.toSet) T := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_congr rfl fun T hT ↦ ?_
            rw [Set.indicator_of_mem (h𝕋 T hT).2.2, T.volume_real_toSet, (h𝕋 T hT).1,
              (h𝕋 T hT).2.1, one_mul]
          have h2 := convexPackDensity_le_maxConvexDensity (𝕋 := 𝕋) (toSet := EuclideanTube.toSet)
            (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 2) hvol_ball2
          rw [convexPackDensity_def, div_le_iff₀ hvol_ball2] at h2
          exact h1 ▸ h2
        rw [← mul_le_mul_iff_left₀ (mul_pos (pow_pos hδ (n - 1)) hω_pos)]
        calc (𝕋.card : ℝ) * (δ ^ (n - 1) * ω)
            ≤ maxConvexDensity 𝕋 EuclideanTube.toSet *
                volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 2) := hsum_le
          _ = (A₀ / δ ^ (n - 1) * maxConvexDensity 𝕋 EuclideanTube.toSet) *
                (δ ^ (n - 1) * ω) := by
              dsimp [A₀]; field_simp [hω_pos.ne', (pow_pos hδ (n - 1)).ne']
      have hcard_le : (𝕋.card : ℝ) ≤ K₀ * δ ^ (-(n : ℝ)) := by
        have hδn_eq : δ ^ (n - 1) * δ = δ ^ n := by
          rw [← pow_succ, Nat.sub_add_cancel hn]
        calc (𝕋.card : ℝ)
            ≤ (A₀ / δ ^ (n - 1)) * (subsamplingDensityConst n * Real.log (2 / δ)) :=
                hcard_le_vol.trans (mul_le_mul_of_nonneg_left hdens (by positivity))
          _ ≤ (A₀ / δ ^ (n - 1)) * (subsamplingDensityConst n * (2 / δ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le_div
                  (subsamplingDensityConst_pos n).le) (by positivity)
          _ = K₀ / δ ^ n := by dsimp [K₀]; rw [← hδn_eq]; ring
          _ = K₀ * δ ^ (-(n : ℝ)) := by
              rw [Real.rpow_neg hδ.le, Real.rpow_natCast, div_eq_mul_inv]
      have hcard_rpow : (𝕋.card : ℝ) ^ b ≤ K₀ ^ b * δ ^ (-(ε / 3)) := by
        have h1 : (𝕋.card : ℝ) ^ b ≤ (K₀ * δ ^ (-(n : ℝ))) ^ b :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le hb_nn
        rw [Real.mul_rpow hK₀_pos.le (Real.rpow_nonneg hδ.le _), ← Real.rpow_mul hδ.le] at h1
        have hδ_pow : δ ^ (-(n : ℝ) * b) ≤ δ ^ (-(ε / 3)) := by
          rw [Real.rpow_le_rpow_left_iff_of_base_lt_one hδ (by linarith)]
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left hδ_pow (Real.rpow_nonneg hK₀_pos.le _))
      have hlog_rpow : Real.log (2 / δ) ≤ ((2 : ℝ) ^ (ε / 3) / (ε / 3)) * δ ^ (-(ε / 3)) := by
        have h2d : 0 < 2 / δ := div_pos two_pos hδ
        have hlog_le : Real.log ((2 / δ) ^ (ε / 3)) ≤ (2 / δ) ^ (ε / 3) :=
          (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2d _)).trans (by linarith)
        rw [Real.log_rpow h2d] at hlog_le
        refine ((le_div_iff₀' (by linarith : 0 < ε / 3)).mpr hlog_le).trans_eq ?_
        rw [Real.div_rpow zero_le_two hδ.le, Real.rpow_neg hδ.le]; ring
      have hdens_rpow : maxConvexDensity 𝕋 EuclideanTube.toSet ≤ D₀ * δ ^ (-(ε / 3)) :=
        hdens.trans ((mul_le_mul_of_nonneg_left hlog_rpow
          (subsamplingDensityConst_pos n).le).trans_eq (by dsimp [D₀]; ring))
      have hδ_split : δ ^ (-(ε / 3)) * δ ^ (-(ε / 3)) * δ ^ (-(ε / 3)) = δ ^ (-ε) := by
        rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]; congr 1; ring
      have hM_nn : 0 ≤ maxConvexDensity 𝕋 EuclideanTube.toSet :=
        maxConvexDensity_nonneg 𝕋 EuclideanTube.toSet
      calc typicalMultiplicity 𝕋 EuclideanTube.toSet
          ≤ C₁ * δ ^ (-(ε / 3)) * (𝕋.card : ℝ) ^ b *
              maxConvexDensity 𝕋 EuclideanTube.toSet :=
            hbound δ hδ hδ_le1 𝕋 fun T hT ↦ ⟨(h𝕋 T hT).1, (h𝕋 T hT).2.1⟩
        _ ≤ C₁ * δ ^ (-(ε / 3)) * (K₀ ^ b * δ ^ (-(ε / 3))) * (D₀ * δ ^ (-(ε / 3))) := by
            gcongr
        _ = C₁ * K₀ ^ b * D₀ * (δ ^ (-(ε / 3)) * δ ^ (-(ε / 3)) * δ ^ (-(ε / 3))) := by ring
        _ = (C₁ * K₀ ^ b * D₀) * δ ^ (-ε) := by rw [hδ_split]
  · intro h
    have h0 : IsConvexWolffExponentAt n 0 := (isConvexWolffExponentAt_zero_iff n).mpr h
    exact le_antisymm (csInf_le ⟨0, fun _ hb ↦ zero_le_of_isConvexWolffExponentAt hn hb⟩ h0)
      (kakeyaCriticalBeta_nonneg hn)

end

/-- In dimension `n ≤ 2`, `kakeyaCriticalBeta n = 0` unconditionally. -/
theorem kakeyaCriticalBeta_eq_zero_of_le_two {n : ℕ} (hn : n ≤ 2) :
    kakeyaCriticalBeta n = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · have huniv : {b : ℝ | IsConvexWolffExponentAt 0 b} = Set.univ := by
      ext b; simp only [Set.mem_ofPred_eq, isConvexWolffExponentAt_iff, Set.mem_univ, iff_true]
      intro ε _
      refine ⟨1, one_pos, fun δ hδ _ 𝕋 _ ↦ ?_⟩
      have h𝕋 : 𝕋 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun T _ ↦ by
        have := T.one_le_dim; omega
      subst h𝕋; simp only [typicalMultiplicity_empty]
      exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg hδ.le _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (maxConvexDensity_nonneg _ _)
    rw [kakeyaCriticalBeta_def, huniv, Real.sInf_univ]
  · rw [kakeyaCriticalBeta_eq_zero_iff hn1]
    have hcases : n = 1 ∨ n = 2 := by omega
    rcases hcases with rfl | rfl
    · exact hasConvexWolffKakeyaAt_one
    · exact hasConvexWolffKakeyaAt_two

/-- If `kakeyaCriticalBeta n = 0`, then `MeasureTheory.HasConvexWolffKakeyaAt n` holds. -/
theorem hasConvexWolffKakeyaAt_of_kakeyaCriticalBeta_eq_zero {n : ℕ}
    (h : kakeyaCriticalBeta n = 0) : HasConvexWolffKakeyaAt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hasConvexWolffKakeyaAt_zero
  · exact (kakeyaCriticalBeta_eq_zero_iff hn).mp h

/-- If `kakeyaCriticalBeta n = 0`, then `MeasureTheory.KakeyaVolumeConjectureAt n` holds. -/
theorem kakeyaVolumeConjectureAt_of_kakeyaCriticalBeta_eq_zero {n : ℕ}
    (h : kakeyaCriticalBeta n = 0) : KakeyaVolumeConjectureAt n :=
  kakeyaVolumeConjectureAt_of_hasConvexWolffKakeyaAt
    (hasConvexWolffKakeyaAt_of_kakeyaCriticalBeta_eq_zero h)

end CriticalBeta

/-! ### 2. Two-scale and multiscale multiplicity factorizations & Frostman inheritance -/

section MultiscaleFactorization

/-- Two-scale multiplicity factorization: if a fine family `𝕋` is covered by `𝔗.biUnion g` where
every `T ∈ g W` is contained in the coarse set `toCoarse W`, and every fine family `g W` has
typical multiplicity at most `M_fine`, then
`typicalMultiplicity 𝕋 toSet ≤ M_fine * typicalMultiplicity 𝔗 toCoarse * (vol(U(𝔗)) / vol(U(𝕋)))`.
When `volume.real (unionTubeSet 𝔗 toCoarse) ≤ 0` (e.g. null or infinite coarse union) or
`volume.real (unionTubeSet 𝕋 toSet) = 0`, it handles the degenerate denominator cleanly via an
explicit volume-sum upper bound `typicalMultiplicity_le_twoScale_of_union_le` below. -/
theorem typicalMultiplicity_le_twoScale {ι κ E : Type*} [MeasureSpace E] [DecidableEq ι]
    (𝕋 : Finset ι) (toSet : ι → Set E) (𝔗 : Finset κ) (toCoarse : κ → Set E)
    (g : κ → Finset ι) (hcov : 𝕋 ⊆ 𝔗.biUnion g)
    (hsub : ∀ W ∈ 𝔗, ∀ T ∈ g W, toSet T ⊆ toCoarse W)
    (hfin_fine : ∀ T ∈ 𝕋, volume (toSet T) < ⊤)
    (hfin_coarse : ∀ W ∈ 𝔗, volume (toCoarse W) < ⊤)
    {M_fine : ℝ} (hM_fine : 0 ≤ M_fine)
    (hfine_mult : ∀ W ∈ 𝔗, typicalMultiplicity (g W) toSet ≤ M_fine) :
    typicalMultiplicity 𝕋 toSet * volume.real (unionTubeSet 𝕋 toSet) ≤
      M_fine * typicalMultiplicity 𝔗 toCoarse * volume.real (unionTubeSet 𝔗 toCoarse) := by
  have hsum_T : ∑ T ∈ 𝕋, volume.real (toSet T) ≤
      ∑ T ∈ 𝔗.biUnion g, volume.real (toSet T) :=
    Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ measureReal_nonneg
  have hsum_bi : ∑ T ∈ 𝔗.biUnion g, volume.real (toSet T) ≤
      ∑ W ∈ 𝔗, ∑ T ∈ g W, volume.real (toSet T) := by
    classical
    clear hcov hsub hfin_fine hfin_coarse hfine_mult hsum_T
    induction 𝔗 using Finset.induction_on with
    | empty => simp
    | @insert W 𝔗' hW ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hW, ← Finset.sdiff_union_self_eq_union,
        Finset.sum_union disjoint_sdiff_self_left]
      exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        fun _ _ _ ↦ measureReal_nonneg) ih
  have hW_bound (W : κ) (hW : W ∈ 𝔗) :
      ∑ T ∈ g W, volume.real (toSet T) ≤ M_fine * volume.real (toCoarse W) := by
    have hfin_gW : ∀ T ∈ g W, volume (toSet T) < ⊤ := fun T hT ↦
      lt_of_le_of_lt (measure_mono (hsub W hW T hT)) (hfin_coarse W hW)
    rw [sum_volume_real_eq_typicalMultiplicity_mul_volume_real_union hfin_gW]
    have hunion_sub : unionTubeSet (g W) toSet ⊆ toCoarse W := by
      rw [unionTubeSet_def]
      exact Set.iUnion₂_subset fun T hT ↦ hsub W hW T hT
    exact mul_le_mul (hfine_mult W hW)
      (measureReal_mono hunion_sub (hfin_coarse W hW).ne)
      measureReal_nonneg hM_fine
  calc typicalMultiplicity 𝕋 toSet * volume.real (unionTubeSet 𝕋 toSet)
      = ∑ T ∈ 𝕋, volume.real (toSet T) :=
        (sum_volume_real_eq_typicalMultiplicity_mul_volume_real_union hfin_fine).symm
    _ ≤ ∑ W ∈ 𝔗, ∑ T ∈ g W, volume.real (toSet T) := hsum_T.trans hsum_bi
    _ ≤ ∑ W ∈ 𝔗, M_fine * volume.real (toCoarse W) := Finset.sum_le_sum hW_bound
    _ = M_fine * ∑ W ∈ 𝔗, volume.real (toCoarse W) := (Finset.mul_sum _ _ _).symm
    _ = M_fine * (typicalMultiplicity 𝔗 toCoarse * volume.real (unionTubeSet 𝔗 toCoarse)) := by
        rw [sum_volume_real_eq_typicalMultiplicity_mul_volume_real_union hfin_coarse]
    _ = M_fine * typicalMultiplicity 𝔗 toCoarse * volume.real (unionTubeSet 𝔗 toCoarse) := by
        ring

/-- Two-scale multiplicity inequality under a union-volume comparison
`volume.real (unionTubeSet 𝔗 toCoarse) ≤ D * volume.real (unionTubeSet 𝕋 toSet)`:
`typicalMultiplicity 𝕋 toSet ≤ D * M_fine * typicalMultiplicity 𝔗 toCoarse`. -/
theorem typicalMultiplicity_le_twoScale_of_union_le {ι κ E : Type*} [MeasureSpace E] [DecidableEq ι]
    (𝕋 : Finset ι) (toSet : ι → Set E) (𝔗 : Finset κ) (toCoarse : κ → Set E)
    (g : κ → Finset ι) (hcov : 𝕋 ⊆ 𝔗.biUnion g)
    (hsub : ∀ W ∈ 𝔗, ∀ T ∈ g W, toSet T ⊆ toCoarse W)
    (hfin_fine : ∀ T ∈ 𝕋, volume (toSet T) < ⊤)
    (hfin_coarse : ∀ W ∈ 𝔗, volume (toCoarse W) < ⊤)
    {M_fine D : ℝ} (hM_fine : 0 ≤ M_fine) (hD : 0 ≤ D)
    (hfine_mult : ∀ W ∈ 𝔗, typicalMultiplicity (g W) toSet ≤ M_fine)
    (hunion_le : volume.real (unionTubeSet 𝔗 toCoarse) ≤
      D * volume.real (unionTubeSet 𝕋 toSet)) :
    typicalMultiplicity 𝕋 toSet ≤ D * M_fine * typicalMultiplicity 𝔗 toCoarse := by
  rcases le_or_gt (volume.real (unionTubeSet 𝕋 toSet)) 0 with h0 | hpos
  · rw [typicalMultiplicity_def, le_antisymm h0 measureReal_nonneg, div_zero]
    exact mul_nonneg (mul_nonneg hD hM_fine) (typicalMultiplicity_nonneg _ _)
  · have htwo := typicalMultiplicity_le_twoScale 𝕋 toSet 𝔗 toCoarse g hcov hsub hfin_fine
      hfin_coarse hM_fine hfine_mult
    have hmul : typicalMultiplicity 𝕋 toSet * volume.real (unionTubeSet 𝕋 toSet) ≤
        (D * M_fine * typicalMultiplicity 𝔗 toCoarse) * volume.real (unionTubeSet 𝕋 toSet) :=
      htwo.trans ((mul_le_mul_of_nonneg_left hunion_le
        (mul_nonneg hM_fine (typicalMultiplicity_nonneg _ _))).trans_eq (by ring))
    exact le_of_mul_le_mul_right hmul hpos

/-- Telescoping `m`-step multiscale multiplicity factorization over a chain of families
`Fam 0, Fam 1, ..., Fam m`: if each step `k < m` covers `Fam k` by `Fam (k + 1)` via `g k` with
local multiplicity at most `M_step k` and coarse union volume at most `D k` times the fine union
volume, then
`typicalMultiplicity (Fam 0) (toSet 0) ≤`
`(∏ k ∈ Finset.range m, (D k * M_step k)) * typicalMultiplicity (Fam m) (toSet m)`. -/
theorem typicalMultiplicity_le_multiscale_prod {ι : ℕ → Type*} {E : Type*} [MeasureSpace E]
    (m : ℕ) (Fam : ∀ k, Finset (ι k)) (toSet : ∀ k, ι k → Set E)
    (g : ∀ k, ι (k + 1) → Finset (ι k))
    (hdec : ∀ k, DecidableEq (ι k))
    (hcov : ∀ k < m, Fam k ⊆ (Fam (k + 1)).biUnion (g k))
    (hsub : ∀ k < m, ∀ W ∈ Fam (k + 1), ∀ T ∈ g k W, toSet k T ⊆ toSet (k + 1) W)
    (hfin : ∀ k ≤ m, ∀ T ∈ Fam k, volume (toSet k T) < ⊤)
    (M_step D : ℕ → ℝ) (hM_nn : ∀ k < m, 0 ≤ M_step k) (hD_nn : ∀ k < m, 0 ≤ D k)
    (hstep_mult : ∀ k < m, ∀ W ∈ Fam (k + 1), typicalMultiplicity (g k W) (toSet k) ≤ M_step k)
    (hunion_le : ∀ k < m, volume.real (unionTubeSet (Fam (k + 1)) (toSet (k + 1))) ≤
      D k * volume.real (unionTubeSet (Fam k) (toSet k))) :
    typicalMultiplicity (Fam 0) (toSet 0) ≤
      (∏ k ∈ Finset.range m, D k * M_step k) * typicalMultiplicity (Fam m) (toSet m) := by
  suffices hgen : ∀ j ≤ m, typicalMultiplicity (Fam (m - j)) (toSet (m - j)) ≤
      (∏ k ∈ Finset.Ico (m - j) m, D k * M_step k) *
        typicalMultiplicity (Fam m) (toSet m) by
    have h0 := hgen m le_rfl
    rwa [Nat.sub_self, Nat.Ico_zero_eq_range] at h0
  intro j hj
  induction j with
  | zero =>
    simp only [Nat.sub_zero, Finset.Ico_self, Finset.prod_empty, one_mul, le_refl]
  | succ j ih =>
    have hj_le : j ≤ m := Nat.le_of_succ_le hj
    have hkm : m - (j + 1) < m := by omega
    have hsucc : m - (j + 1) + 1 = m - j := by omega
    let _ := hdec (m - (j + 1))
    have hstep : typicalMultiplicity (Fam (m - (j + 1))) (toSet (m - (j + 1))) ≤
        D (m - (j + 1)) * M_step (m - (j + 1)) *
          typicalMultiplicity (Fam (m - (j + 1) + 1)) (toSet (m - (j + 1) + 1)) :=
      typicalMultiplicity_le_twoScale_of_union_le
        (Fam (m - (j + 1))) (toSet (m - (j + 1)))
        (Fam (m - (j + 1) + 1)) (toSet (m - (j + 1) + 1))
        (g (m - (j + 1))) (hcov _ hkm) (hsub _ hkm) (hfin _ (by omega)) (hfin _ (by omega))
        (hM_nn _ hkm) (hD_nn _ hkm) (hstep_mult _ hkm) (hunion_le _ hkm)
    rw [hsucc] at hstep
    have hih := ih hj_le
    have hprod_split :
        (D (m - (j + 1)) * M_step (m - (j + 1))) *
            ∏ k ∈ Finset.Ico (m - j) m, (D k * M_step k) =
          ∏ k ∈ Finset.Ico (m - (j + 1)) m, (D k * M_step k) := by
      have hinsert : insert (m - (j + 1)) (Finset.Ico (m - j) m) =
          Finset.Ico (m - (j + 1)) m := by
        rw [← hsucc]; ext k; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      rw [← hinsert, Finset.prod_insert (by simp only [Finset.mem_Ico]; omega)]
    calc typicalMultiplicity (Fam (m - (j + 1))) (toSet (m - (j + 1)))
        ≤ D (m - (j + 1)) * M_step (m - (j + 1)) *
            typicalMultiplicity (Fam (m - j)) (toSet (m - j)) := hstep
      _ ≤ D (m - (j + 1)) * M_step (m - (j + 1)) *
            ((∏ k ∈ Finset.Ico (m - j) m, (D k * M_step k)) *
              typicalMultiplicity (Fam m) (toSet m)) :=
          mul_le_mul_of_nonneg_left hih (mul_nonneg (hD_nn _ hkm) (hM_nn _ hkm))
      _ = (∏ k ∈ Finset.Ico (m - (j + 1)) m, (D k * M_step k)) *
            typicalMultiplicity (Fam m) (toSet m) := by
          rw [← hprod_split]; ring

/-- Sub-tube cardinality bound: for `1 ≤ n`, `0 < δ`, `0 < ρ`, any finite family `𝕋` of
unit-length `δ`-tubes inside a unit-length `ρ`-tube `T_ρ` has at most
`maxConvexDensity 𝕋 EuclideanTube.toSet * (ρ / δ) ^ (n - 1)` tubes of `𝕋` contained in
`T_ρ.toSet`. -/
theorem card_tube_subset_tube_le {n : ℕ} {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (𝕋 : Finset (EuclideanTube n)) (h𝕋 : ∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1)
    {T_ρ : EuclideanTube n} (hT_ρ : T_ρ.radius = ρ ∧ T_ρ.length = 1)
    [DecidablePred fun T : EuclideanTube n ↦ T.toSet ⊆ T_ρ.toSet] :
    ((𝕋.filter fun T ↦ T.toSet ⊆ T_ρ.toSet).card : ℝ) ≤
      maxConvexDensity 𝕋 EuclideanTube.toSet * (ρ / δ) ^ (n - 1) := by
  let ω := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)
  have hω_pos : 0 < ω := ENNReal.toReal_pos
    (measure_closedBall_pos volume 0 zero_lt_one).ne'
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1).measure_lt_top.ne
  let S := 𝕋.filter fun T ↦ T.toSet ⊆ T_ρ.toSet
  have hdens := convexPackDensity_le_maxConvexDensity (𝕋 := 𝕋) (toSet := EuclideanTube.toSet)
    T_ρ.convex_toSet T_ρ.volume_real_toSet_pos
  rw [convexPackDensity_def, div_le_iff₀ T_ρ.volume_real_toSet_pos] at hdens
  have hsum_eq :
      ∑ T ∈ 𝕋, Set.indicator {T | T.toSet ⊆ T_ρ.toSet} (fun T ↦ volume.real T.toSet) T =
        (S.card : ℝ) * (δ ^ (n - 1) * ω) := by
    have hfilt :
        ∑ T ∈ 𝕋, Set.indicator {T | T.toSet ⊆ T_ρ.toSet} (fun T ↦ volume.real T.toSet) T =
          ∑ T ∈ S, volume.real T.toSet := by
      simp_rw [Set.indicator_apply, Set.mem_ofPred_eq]
      exact (Finset.sum_filter _ _).symm
    rw [hfilt, Finset.sum_congr rfl fun T hT ↦ by
      have hT𝕋 := (Finset.mem_filter.mp hT).1
      rw [T.volume_real_toSet, (h𝕋 T hT𝕋).1, (h𝕋 T hT𝕋).2, one_mul],
      Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq, T_ρ.volume_real_toSet, hT_ρ.1, hT_ρ.2, one_mul] at hdens
  have hv_pos : 0 < δ ^ (n - 1) * ω := mul_pos (pow_pos hδ _) hω_pos
  refine ((le_div_iff₀ hv_pos).mpr hdens).trans_eq ?_
  rw [div_pow]
  change maxConvexDensity 𝕋 EuclideanTube.toSet * (ρ ^ (n - 1) * ω) / (δ ^ (n - 1) * ω) =
    maxConvexDensity 𝕋 EuclideanTube.toSet * (ρ ^ (n - 1) / δ ^ (n - 1))
  field_simp [hω_pos.ne', (pow_pos hδ (n - 1)).ne']

/-- Frostman inheritance for thickened/coarse convex sets: if `(𝕋, toSet)` satisfies
`IsConvexFrostman 𝕋 toSet C M`, `𝔗` covers `𝕋` via `g` with `∀ W ∈ 𝔗, toCoarse W ⊆ C`, and each
coarse set `W ∈ 𝔗` packs at least `c * volume.real (toCoarse W)` total fine volume inside
`toCoarse W` (for `c > 0`), then `IsConvexFrostman 𝔗 toCoarse C (M / c)`. -/
theorem isConvexFrostman_coarse_of_uniform {ι κ E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    (𝕋 : Finset ι) (toSet : ι → Set E) (𝔗 : Finset κ) (toCoarse : κ → Set E)
    (g : κ → Finset ι) (C : Set E) {M c : ℝ} (hc : 0 < c)
    (hFrost : IsConvexFrostman 𝕋 toSet C M)
    (hC_sub : ∀ W ∈ 𝔗, toCoarse W ⊆ C)
    (hg_sub : ∀ W ∈ 𝔗, g W ⊆ 𝕋)
    (hg_disj : (𝔗 : Set κ).PairwiseDisjoint g)
    (hg_in : ∀ W ∈ 𝔗, ∀ T ∈ g W, toSet T ⊆ toCoarse W)
    (hg_vol : ∀ W ∈ 𝔗, c * volume.real (toCoarse W) ≤ ∑ T ∈ g W, volume.real (toSet T)) :
    IsConvexFrostman 𝔗 toCoarse C (M / c) := by
  classical
  obtain ⟨hC_conv, _, hM_nn, hbound⟩ := hFrost
  refine ⟨hC_conv, ?_, div_nonneg hM_nn hc.le, fun K hKC hK_conv hK_vol ↦ ?_⟩
  · rw [unionTubeSet_def]; exact Set.iUnion₂_subset hC_sub
  · let 𝔗_K := 𝔗.filter fun W ↦ toCoarse W ⊆ K
    rw [convexPackDensity_def, div_le_iff₀ hK_vol]
    have hsum_coarse :
        ∑ W ∈ 𝔗, Set.indicator {W | toCoarse W ⊆ K} (fun W ↦ volume.real (toCoarse W)) W =
          ∑ W ∈ 𝔗_K, volume.real (toCoarse W) := by
      simp_rw [Set.indicator_apply, Set.mem_ofPred_eq]
      exact (Finset.sum_filter _ _).symm
    have hfine_sum : c * ∑ W ∈ 𝔗_K, volume.real (toCoarse W) ≤
        ∑ T ∈ 𝔗_K.biUnion g, volume.real (toSet T) := by
      rw [Finset.mul_sum, Finset.sum_biUnion (hg_disj.subset (Finset.filter_subset _ _))]
      exact Finset.sum_le_sum fun W hW ↦ hg_vol W (Finset.mem_filter.mp hW).1
    have hbi_sub : 𝔗_K.biUnion g ⊆ 𝕋 :=
      Finset.biUnion_subset.mpr fun W hW ↦ hg_sub W (Finset.mem_filter.mp hW).1
    have hbi_inK : ∀ T ∈ 𝔗_K.biUnion g, toSet T ⊆ K := fun T hT ↦ by
      rcases Finset.mem_biUnion.mp hT with ⟨W, hW, hTW⟩
      exact (hg_in W (Finset.mem_filter.mp hW).1 T hTW).trans (Finset.mem_filter.mp hW).2
    have hsum_ind : ∑ T ∈ 𝔗_K.biUnion g, volume.real (toSet T) ≤
        ∑ T ∈ 𝕋, Set.indicator {T | toSet T ⊆ K} (fun T ↦ volume.real (toSet T)) T := by
      calc ∑ T ∈ 𝔗_K.biUnion g, volume.real (toSet T)
          = ∑ T ∈ 𝔗_K.biUnion g,
              Set.indicator {T | toSet T ⊆ K} (fun T ↦ volume.real (toSet T)) T :=
            Finset.sum_congr rfl fun T hT ↦
              (Set.indicator_of_mem (hbi_inK T hT) (fun T ↦ volume.real (toSet T))).symm
        _ ≤ ∑ T ∈ 𝕋, Set.indicator {T | toSet T ⊆ K} (fun T ↦ volume.real (toSet T)) T :=
            Finset.sum_le_sum_of_subset_of_nonneg hbi_sub
              fun _ _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ measureReal_nonneg) _
    have hK_dens := hbound K hKC hK_conv hK_vol
    rw [convexPackDensity_def, div_le_iff₀ hK_vol] at hK_dens
    have hle_c : c * ∑ W ∈ 𝔗_K, volume.real (toCoarse W) ≤ M * volume.real K :=
      hfine_sum.trans (hsum_ind.trans hK_dens)
    rw [hsum_coarse]
    calc ∑ W ∈ 𝔗_K, volume.real (toCoarse W)
        = (c * ∑ W ∈ 𝔗_K, volume.real (toCoarse W)) / c := by field_simp [hc.ne']
      _ ≤ (M * volume.real K) / c := div_le_div_of_nonneg_right hle_c hc.le
      _ = (M / c) * volume.real K := by ring

/-- Partition power bound (trivial block bound `trivbound`): if `𝕋 = 𝔓.biUnion g` where each piece
`g j` has `(g j).card ≤ N₀` and `IsConvexWolffExponentAt n b` holds at `(δ, ε)` with constant `C`
and `maxConvexDensity (g j) EuclideanTube.toSet ≤ M₀` (`0 ≤ M₀`, `0 ≤ b`), then
`typicalMultiplicity 𝕋 EuclideanTube.toSet ≤ C * δ ^ (-ε) * N₀ ^ b * M₀ * 𝔓.card`. -/
theorem typicalMultiplicity_le_partition_rpow {n : ℕ} {b ε C δ N₀ M₀ : ℝ}
    (hb : 0 ≤ b) (hC : 0 < C) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hN₀ : 0 ≤ N₀)
    (hexp : ∀ δ' : ℝ, 0 < δ' → δ' ≤ 1 → ∀ 𝕋' : Finset (EuclideanTube n),
      (∀ T ∈ 𝕋', T.radius = δ' ∧ T.length = 1) →
      typicalMultiplicity 𝕋' EuclideanTube.toSet ≤
        C * δ' ^ (-ε) * (𝕋'.card : ℝ) ^ b * maxConvexDensity 𝕋' EuclideanTube.toSet)
    {κ : Type*} (𝔓 : Finset κ) (g : κ → Finset (EuclideanTube n))
    (𝕋 : Finset (EuclideanTube n)) [DecidableEq (EuclideanTube n)]
    (hcov : 𝕋 = 𝔓.biUnion g)
    (h𝕋 : ∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1)
    (hg_card : ∀ j ∈ 𝔓, ((g j).card : ℝ) ≤ N₀)
    (hg_dens : ∀ j ∈ 𝔓, maxConvexDensity (g j) EuclideanTube.toSet ≤ M₀) :
    typicalMultiplicity 𝕋 EuclideanTube.toSet ≤
      C * δ ^ (-ε) * N₀ ^ b * M₀ * (𝔓.card : ℝ) := by
  have hj_bound (j : κ) (hj : j ∈ 𝔓) :
      typicalMultiplicity (g j) EuclideanTube.toSet ≤ C * δ ^ (-ε) * N₀ ^ b * M₀ := by
    have hg_rad : ∀ T ∈ g j, T.radius = δ ∧ T.length = 1 := fun T hT ↦
      h𝕋 T (hcov ▸ Finset.mem_biUnion.mpr ⟨j, hj, hT⟩)
    have h1 := hexp δ hδ hδ1 (g j) hg_rad
    have hcard_rpow : ((g j).card : ℝ) ^ b ≤ N₀ ^ b :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (hg_card j hj) hb
    have hM_nn : 0 ≤ maxConvexDensity (g j) EuclideanTube.toSet :=
      maxConvexDensity_nonneg (g j) EuclideanTube.toSet
    exact h1.trans (by gcongr; exact hg_dens j hj)
  calc typicalMultiplicity 𝕋 EuclideanTube.toSet
      = typicalMultiplicity (𝔓.biUnion g) EuclideanTube.toSet := by rw [hcov]
    _ ≤ ∑ j ∈ 𝔓, typicalMultiplicity (g j) EuclideanTube.toSet :=
        typicalMultiplicity_le_sum_biUnion 𝔓 g EuclideanTube.toSet
    _ ≤ ∑ _j ∈ 𝔓, (C * δ ^ (-ε) * N₀ ^ b * M₀) := Finset.sum_le_sum hj_bound
    _ = C * δ ^ (-ε) * N₀ ^ b * M₀ * (𝔓.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end MultiscaleFactorization

/-! ### 3. Double counting, ball-cover density reduction, and horizontal-plank correspondence -/

section DoubleCountingAndBallCover

/-- Double counting union volume identity for uniform-volume families:
if every `T ∈ 𝕋` has `volume.real (toSet T) = v₀` (`0 < v₀`) and `𝕋` is nonempty, then
`volume.real (unionTubeSet 𝕋 toSet) = (𝕋.card : ℝ) * v₀ / typicalMultiplicity 𝕋 toSet`. -/
theorem volume_real_union_eq_card_mul_div_typicalMultiplicity {ι E : Type*} [MeasureSpace E]
    (𝕋 : Finset ι) (toSet : ι → Set E) (h𝕋 : 𝕋.Nonempty) {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hvol : ∀ T ∈ 𝕋, volume.real (toSet T) = v₀) :
    volume.real (unionTubeSet 𝕋 toSet) =
      (𝕋.card : ℝ) * v₀ / typicalMultiplicity 𝕋 toSet := by
  have hfin : ∀ T ∈ 𝕋, volume (toSet T) < ⊤ := fun T hT ↦
    (ENNReal.toReal_pos_iff.mp (by rw [← Measure.real, hvol T hT]; exact hv₀)).2
  have hpos : ∀ T ∈ 𝕋, 0 < volume.real (toSet T) := fun T hT ↦ by rw [hvol T hT]; exact hv₀
  have hmult_pos : 0 < typicalMultiplicity 𝕋 toSet :=
    zero_lt_one.trans_le (one_le_typicalMultiplicity h𝕋 hpos)
  have hsum_eq : ∑ T ∈ 𝕋, volume.real (toSet T) = (𝕋.card : ℝ) * v₀ := by
    rw [Finset.sum_congr rfl hvol, Finset.sum_const, nsmul_eq_mul]
  have hid := sum_volume_real_eq_typicalMultiplicity_mul_volume_real_union hfin
  rw [hsum_eq] at hid
  exact (eq_div_iff hmult_pos.ne').mpr (by linarith)

/-- Equivalence between upper-bounding typical multiplicity by `M` and lower-bounding the union
volume by `(𝕋.card : ℝ) * v₀ / M` for nonempty uniform-volume families. -/
theorem typicalMultiplicity_le_iff_le_volume_real_union {ι E : Type*} [MeasureSpace E]
    (𝕋 : Finset ι) (toSet : ι → Set E) (h𝕋 : 𝕋.Nonempty) {v₀ M : ℝ} (hv₀ : 0 < v₀)
    (hM : 0 < M) (hvol : ∀ T ∈ 𝕋, volume.real (toSet T) = v₀) :
    typicalMultiplicity 𝕋 toSet ≤ M ↔
      (𝕋.card : ℝ) * v₀ / M ≤ volume.real (unionTubeSet 𝕋 toSet) := by
  have hpos : ∀ T ∈ 𝕋, 0 < volume.real (toSet T) := fun T hT ↦ hvol T hT ▸ hv₀
  have hmult_pos : 0 < typicalMultiplicity 𝕋 toSet :=
    zero_lt_one.trans_le (one_le_typicalMultiplicity h𝕋 hpos)
  rw [volume_real_union_eq_card_mul_div_typicalMultiplicity 𝕋 toSet h𝕋 hv₀ hvol]
  have hcard_pos : (0 : ℝ) < (𝕋.card : ℝ) * v₀ :=
    mul_pos (Nat.cast_pos.mpr (Finset.Nonempty.card_pos h𝕋)) hv₀
  constructor
  · intro hle; exact div_le_div_of_nonneg_left hcard_pos.le hmult_pos hle
  · intro hle; exact le_of_mul_le_mul_left ((div_le_div_iff₀ hM hmult_pos).mp hle) hcard_pos

/-- Small-ball density reduction (`densitylb`): if `unionTubeSet 𝕋 toSet` is covered by a finite
family of closed balls `𝔟` (`center, radius`), and inside every ball `B ∈ 𝔟` the density
`volume.real (unionTubeSet 𝕋 toSet ∩ closedBall B.1 B.2) / volume.real (closedBall B.1 B.2)` is
at most `η`, then
`volume.real (unionTubeSet 𝕋 toSet) ≤ η * ∑ B ∈ 𝔟, volume.real (closedBall B.1 B.2)`. -/
theorem volume_real_union_le_of_ball_cover {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    (𝕋 : Finset ι) (toSet : ι → Set E)
    (𝔟 : Finset (E × ℝ)) (hcov : unionTubeSet 𝕋 toSet ⊆ ⋃ B ∈ 𝔟, closedBall B.1 B.2)
    {η : ℝ} (hη : ∀ B ∈ 𝔟,
      volume.real (unionTubeSet 𝕋 toSet ∩ closedBall B.1 B.2) ≤
        η * volume.real (closedBall B.1 B.2)) :
    volume.real (unionTubeSet 𝕋 toSet) ≤
      η * ∑ B ∈ 𝔟, volume.real (closedBall B.1 B.2) := by
  have hfin_ball : ∀ B ∈ 𝔟, volume (closedBall B.1 B.2) ≠ ⊤ := fun B _ ↦
    (isCompact_closedBall B.1 B.2).measure_lt_top.ne
  have hU_sub : unionTubeSet 𝕋 toSet ⊆ ⋃ B ∈ 𝔟, unionTubeSet 𝕋 toSet ∩ closedBall B.1 B.2 := by
    intro x hx
    rcases Set.mem_iUnion₂.mp (hcov hx) with ⟨B, hB, hxB⟩
    exact Set.mem_iUnion₂.mpr ⟨B, hB, hx, hxB⟩
  have hsum_fin : (∑ B ∈ 𝔟, volume (unionTubeSet 𝕋 toSet ∩ closedBall B.1 B.2)) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun B hB ↦
      (measure_mono Set.inter_subset_right).trans_lt (hfin_ball B hB).lt_top).ne
  have hbi_fin : volume (⋃ B ∈ 𝔟, unionTubeSet 𝕋 toSet ∩ closedBall B.1 B.2) ≠ ⊤ :=
    ((measure_biUnion_finset_le 𝔟 fun B ↦ unionTubeSet 𝕋 toSet ∩ closedBall B.1 B.2).trans_lt
      hsum_fin.lt_top).ne
  have hmono := measureReal_mono hU_sub hbi_fin
  have hbi : volume.real (⋃ B ∈ 𝔟, unionTubeSet 𝕋 toSet ∩ closedBall B.1 B.2) ≤
      ∑ B ∈ 𝔟, volume.real (unionTubeSet 𝕋 toSet ∩ closedBall B.1 B.2) := by
    have hle := ENNReal.toReal_mono hsum_fin
      (measure_biUnion_finset_le 𝔟 fun B ↦ unionTubeSet 𝕋 toSet ∩ closedBall B.1 B.2)
    rwa [ENNReal.toReal_sum fun B hB ↦
      ((measure_mono Set.inter_subset_right).trans_lt (hfin_ball B hB).lt_top).ne] at hle
  calc volume.real (unionTubeSet 𝕋 toSet)
      ≤ ∑ B ∈ 𝔟, volume.real (unionTubeSet 𝕋 toSet ∩ closedBall B.1 B.2) := hmono.trans hbi
    _ ≤ ∑ B ∈ 𝔟, η * volume.real (closedBall B.1 B.2) := Finset.sum_le_sum hη
    _ = η * ∑ B ∈ 𝔟, volume.real (closedBall B.1 B.2) := (Finset.mul_sum _ _ _).symm

end DoubleCountingAndBallCover

section SlabRescalingAndPlanks

/-- Affine rescaling `slabAffineRescale K` mapping the unit cube `[-(1/2), 1/2]^3` centered at `0`
onto `K.toSet` for any `K : EuclideanBox 3`, given by
`x ↦ K.center + ∑ i : Fin 3, (2 * K.halfWidth i * x i) • K.frame i`. -/
noncomputable def slabAffineRescale (K : EuclideanBox 3) :
    EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x ↦ ∑ i : Fin 3, (2 * K.halfWidth i * x i) • K.frame i
      map_add' := fun x y ↦ by
        simp only [PiLp.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1; ring }
  let Linv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun y ↦ WithLp.toLp 2 fun i ↦ ⟪y, K.frame i⟫_ℝ / (2 * K.halfWidth i)
      map_add' := fun x y ↦ by
        ext i; simp only [PiLp.add_apply, inner_add_left, add_div]
      map_smul' := fun c x ↦ by
        ext i; simp only [PiLp.smul_apply, smul_eq_mul, real_inner_smul_left, RingHom.id_apply,
          mul_div_assoc] }
  let eLin : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toLinearMap := L
      invFun := Linv
      left_inv := fun x ↦ by
        ext i
        have hpos : 2 * K.halfWidth i ≠ 0 := (mul_pos two_pos (K.halfWidth_pos i)).ne'
        simp only [Linv, LinearMap.coe_mk, AddHom.coe_mk, L, sum_inner, real_inner_smul_left]
        have hsum : ∑ j : Fin 3, 2 * K.halfWidth j * x j * ⟪K.frame j, K.frame i⟫_ℝ =
            2 * K.halfWidth i * x i := by
          rw [Finset.sum_eq_single i (fun j _ hj ↦ by
            simp [orthonormal_iff_ite.mp K.frame.orthonormal j i, hj]) (by simp)]
          simp [K.frame.orthonormal.1 i]
        rw [hsum, mul_div_cancel_left₀ _ hpos]
      right_inv := fun y ↦ by
        dsimp only [L, Linv, LinearMap.coe_mk, AddHom.coe_mk]
        have hterm (i : Fin 3) :
            (2 * K.halfWidth i * (⟪y, K.frame i⟫_ℝ / (2 * K.halfWidth i))) • K.frame i =
              ⟪K.frame i, y⟫_ℝ • K.frame i := by
          have hpos : 2 * K.halfWidth i ≠ 0 := (mul_pos two_pos (K.halfWidth_pos i)).ne'
          rw [mul_div_cancel₀ _ hpos, real_inner_comm]
        simp_rw [hterm]
        exact K.frame.sum_repr' y }
  { toEquiv := eLin.toEquiv.trans (Equiv.addLeft K.center)
    linear := eLin
    map_vadd' := fun p v ↦ by
      simp only [Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addLeft, vadd_eq_add,
        map_add]
      abel }

/-- Definitional evaluation formula for `MeasureTheory.slabAffineRescale`. -/
@[simp, grind =]
lemma slabAffineRescale_apply (K : EuclideanBox 3) (x : EuclideanSpace ℝ (Fin 3)) :
    slabAffineRescale K x = K.center + ∑ i : Fin 3, (2 * K.halfWidth i * x i) • K.frame i :=
  rfl

/-- Inverse evaluation formula for `MeasureTheory.slabAffineRescale`. -/
@[simp, grind =]
lemma slabAffineRescale_symm_apply (K : EuclideanBox 3) (y : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) :
    ((slabAffineRescale K).symm y) i = ⟪y - K.center, K.frame i⟫_ℝ / (2 * K.halfWidth i) := by
  have h : (slabAffineRescale K).symm y = (slabAffineRescale K).linear.symm (y - K.center) := by
    apply (slabAffineRescale K).injective
    have h0 : slabAffineRescale K 0 = K.center := by
      change K.center + ∑ i : Fin 3, (2 * K.halfWidth i * (0 : ℝ)) • K.frame i = K.center
      simp
    have hpt (z : EuclideanSpace ℝ (Fin 3)) :
        slabAffineRescale K z = K.center + (slabAffineRescale K).linear z := by
      simpa [vadd_eq_add, h0, add_comm] using
        (slabAffineRescale K).map_vadd (0 : EuclideanSpace ℝ (Fin 3)) z
    rw [(slabAffineRescale K).apply_symm_apply, hpt, LinearEquiv.apply_symm_apply]
    abel
  rw [h]
  rfl

/-- `MeasureTheory.slabAffineRescale K` maps the unit axis-aligned cube `[-(1/2), 1/2]^3` onto
`K.toSet`. -/
@[simp]
theorem slabAffineRescale_image_unitCube (K : EuclideanBox 3) :
    slabAffineRescale K '' (EuclideanBox.axisBox 0 (fun _ ↦ 2⁻¹) (fun _ ↦ by norm_num)).toSet =
      K.toSet := by
  ext y
  have hmem : y ∈ slabAffineRescale K ''
      (EuclideanBox.axisBox 0 (fun _ ↦ 2⁻¹) (fun _ ↦ by norm_num)).toSet ↔
      (slabAffineRescale K).symm y ∈
        (EuclideanBox.axisBox 0 (fun _ ↦ 2⁻¹) (fun _ ↦ by norm_num)).toSet :=
    ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, (slabAffineRescale K).symm_apply_apply]; exact hx,
      fun hy ↦ ⟨(slabAffineRescale K).symm y, hy, (slabAffineRescale K).apply_symm_apply y⟩⟩
  rw [hmem, EuclideanBox.mem_toSet_axisBox_iff, EuclideanBox.mem_toSet_iff]
  simp only [PiLp.zero_apply, sub_zero, slabAffineRescale_symm_apply]
  refine forall_congr' fun i ↦ ?_
  have h2w : 0 < 2 * K.halfWidth i := mul_pos two_pos (K.halfWidth_pos i)
  rw [abs_div, abs_of_pos h2w, div_le_iff₀ h2w]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- `MeasureTheory.slabAffineRescale K` preserves `convexPackDensity`. -/
@[simp]
theorem convexPackDensity_image_slabAffineRescale {ι : Type*} (K : EuclideanBox 3)
    (𝕋 : Finset ι) (toSet : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (S : Set (EuclideanSpace ℝ (Fin 3))) :
    convexPackDensity 𝕋 (fun T ↦ slabAffineRescale K '' toSet T)
        (slabAffineRescale K '' S) =
      convexPackDensity 𝕋 toSet S :=
  convexPackDensity_image_affineEquiv 𝕋 toSet S (slabAffineRescale K)

/-- `MeasureTheory.slabAffineRescale K` preserves `maxConvexDensity`. -/
@[simp]
theorem maxConvexDensity_image_slabAffineRescale {ι : Type*} (K : EuclideanBox 3)
    (𝕋 : Finset ι) (toSet : ι → Set (EuclideanSpace ℝ (Fin 3))) :
    maxConvexDensity 𝕋 (fun T ↦ slabAffineRescale K '' toSet T) =
      maxConvexDensity 𝕋 toSet :=
  maxConvexDensity_image_affineEquiv 𝕋 toSet (slabAffineRescale K)

/-- `MeasureTheory.slabAffineRescale K` preserves `typicalMultiplicity`. -/
@[simp]
theorem typicalMultiplicity_image_slabAffineRescale {ι : Type*} (K : EuclideanBox 3)
    (𝕋 : Finset ι) (toSet : ι → Set (EuclideanSpace ℝ (Fin 3))) :
    typicalMultiplicity 𝕋 (fun T ↦ slabAffineRescale K '' toSet T) =
      typicalMultiplicity 𝕋 toSet :=
  typicalMultiplicity_image_affineEquiv 𝕋 toSet (slabAffineRescale K)

private lemma volume_real_affine_image_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] (e : E ≃ᵃ[ℝ] E) {L : Set E}
    (hL : 0 < volume.real L) : 0 < volume.real (e '' L) := by
  have hpt (x : E) : e x = e.linear x + e 0 := by
    simpa [vadd_eq_add, add_comm] using e.map_vadd (0 : E) x
  have himg : e '' L = (fun y ↦ -(e 0) + y) ⁻¹' ((e.linear : _ →ₗ[ℝ] _) '' L) := by
    ext y; simp only [Set.mem_image, Set.mem_preimage, LinearEquiv.coe_coe]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by rw [← hxy, hpt x]; abel⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by rw [hpt x, hxy]; abel⟩⟩
  rw [Measure.real, himg, measure_preimage_add, Measure.addHaar_image_linearMap,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ← Measure.real]
  exact mul_pos (abs_pos.mpr (LinearEquiv.isUnit_det' e.linear).ne_zero) hL

/-- `MeasureTheory.slabAffineRescale K` preserves `IsConvexFrostman` onto
`slabAffineRescale K '' C`. -/
theorem isConvexFrostman_image_slabAffineRescale {ι : Type*} (K : EuclideanBox 3)
    (𝕋 : Finset ι) (toSet : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (C : Set (EuclideanSpace ℝ (Fin 3))) (M : ℝ) :
    IsConvexFrostman 𝕋 (fun T ↦ slabAffineRescale K '' toSet T) (slabAffineRescale K '' C) M ↔
      IsConvexFrostman 𝕋 toSet C M := by
  let e := slabAffineRescale K
  constructor
  · rintro ⟨hC, hunion, hM, hbound⟩
    have hC_symm : Convex ℝ C := by
      have hC_eq : e.symm '' (e '' C) = C := by
        ext x; simp only [Set.mem_image]
        exact ⟨fun ⟨_, ⟨z, hz, hyz⟩, hyx⟩ ↦ (by rw [← hyx, ← hyz, e.symm_apply_apply] : z = x) ▸ hz,
          fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
      exact hC_eq ▸ hC.affine_image e.symm.toAffineMap
    refine ⟨hC_symm, ?_, hM, fun L hLC hL_conv hL_vol ↦ ?_⟩
    · intro x hx
      have hmem : e x ∈ e '' C := hunion (mem_unionTubeSet_iff.mpr
        (by obtain ⟨T, hT, hxT⟩ := mem_unionTubeSet_iff.mp hx; exact ⟨T, hT, x, hxT, rfl⟩))
      rcases hmem with ⟨y, hyC, hyx⟩
      exact e.injective hyx ▸ hyC
    · have h1 := hbound (e '' L) (Set.image_mono hLC) (hL_conv.affine_image e.toAffineMap)
        (volume_real_affine_image_pos e hL_vol)
      rwa [convexPackDensity_image_affineEquiv] at h1
  · rintro ⟨hC, hunion, hM, hbound⟩
    refine ⟨hC.affine_image e.toAffineMap, ?_, hM, fun L hLC hL_conv hL_vol ↦ ?_⟩
    · intro y hy
      rcases mem_unionTubeSet_iff.mp hy with ⟨T, hT, x, hxT, rfl⟩
      exact ⟨x, hunion (mem_unionTubeSet_iff.mpr ⟨T, hT, hxT⟩), rfl⟩
    · have hL_eq : L = e '' (e.symm '' L) := by
        ext y; simp only [Set.mem_image]
        exact ⟨fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩,
          fun ⟨x, ⟨z, hz, hzx⟩, hxy⟩ ↦ by subst hzx; simpa [← hxy] using hz⟩
      have hsubC : e.symm '' L ⊆ C := by
        rintro x ⟨y, hyL, rfl⟩
        rcases hLC hyL with ⟨z, hzC, hzy⟩
        rw [← hzy, e.symm_apply_apply]; exact hzC
      have h1 := hbound (e.symm '' L) hsubC (hL_conv.affine_image e.symm.toAffineMap)
        (volume_real_affine_image_pos e.symm hL_vol)
      rwa [← convexPackDensity_image_affineEquiv 𝕋 toSet (e.symm '' L) e, ← hL_eq] at h1

/-- Predicate characterizing a horizontal plank `P` of dimensions `δ × (r * δ / a) × r` inside
an `a × r × r` slab `K` (`K.halfWidth = ![a/2, r/2, r/2]`): `P` has half-widths
`![δ / 2, (r * δ / a) / 2, r / 2]`, is contained in `K.toSet`, and satisfies
`|⟪P.frame 2, K.frame 0⟫_ℝ| ≤ a / r`. -/
def IsHorizontalPlank3 (K : EuclideanBox 3) (a r δ : ℝ) (P : EuclideanBox 3) : Prop :=
  K.halfWidth 0 = a / 2 ∧ K.halfWidth 1 = r / 2 ∧ K.halfWidth 2 = r / 2 ∧
    P.halfWidth 0 = δ / 2 ∧ P.halfWidth 1 = r * δ / (2 * a) ∧ P.halfWidth 2 = r / 2 ∧
    P.toSet ⊆ K.toSet ∧ |⟪P.frame 2, K.frame 0⟫_ℝ| ≤ a / r

/-- Definitional unfolding of `MeasureTheory.IsHorizontalPlank3`. -/
lemma isHorizontalPlank3_def (K : EuclideanBox 3) (a r δ : ℝ) (P : EuclideanBox 3) :
    IsHorizontalPlank3 K a r δ P =
      (K.halfWidth 0 = a / 2 ∧ K.halfWidth 1 = r / 2 ∧ K.halfWidth 2 = r / 2 ∧
        P.halfWidth 0 = δ / 2 ∧ P.halfWidth 1 = r * δ / (2 * a) ∧ P.halfWidth 2 = r / 2 ∧
        P.toSet ⊆ K.toSet ∧ |⟪P.frame 2, K.frame 0⟫_ℝ| ≤ a / r) := rfl

/-- Characterization of `MeasureTheory.IsHorizontalPlank3`. -/
@[simp, grind =]
lemma isHorizontalPlank3_iff {K : EuclideanBox 3} {a r δ : ℝ} {P : EuclideanBox 3} :
    IsHorizontalPlank3 K a r δ P ↔
      K.halfWidth 0 = a / 2 ∧ K.halfWidth 1 = r / 2 ∧ K.halfWidth 2 = r / 2 ∧
        P.halfWidth 0 = δ / 2 ∧ P.halfWidth 1 = r * δ / (2 * a) ∧ P.halfWidth 2 = r / 2 ∧
        P.toSet ⊆ K.toSet ∧ |⟪P.frame 2, K.frame 0⟫_ℝ| ≤ a / r := Iff.rfl

/-- Explicit affine correspondence `plankTubeMap K T` sending a `(δ / a)`-tube `T` inside the unit
cube `[-(1/2), 1/2]^3` to the rescaled convex set `slabAffineRescale K '' T.toSet` inside `K`. -/
noncomputable def plankTubeMap (K : EuclideanBox 3) (T : EuclideanTube 3) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  slabAffineRescale K '' T.toSet

/-- Definitional unfolding of `MeasureTheory.plankTubeMap`. -/
lemma plankTubeMap_def (K : EuclideanBox 3) (T : EuclideanTube 3) :
    plankTubeMap K T = slabAffineRescale K '' T.toSet := rfl

/-- Evaluation of `MeasureTheory.plankTubeMap` under `MeasureTheory.slabAffineRescale`. -/
@[simp, grind =]
lemma mem_plankTubeMap_iff {K : EuclideanBox 3} {T : EuclideanTube 3}
    {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ plankTubeMap K T ↔ (slabAffineRescale K).symm y ∈ T.toSet :=
  ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, (slabAffineRescale K).symm_apply_apply]; exact hx,
    fun hy ↦ ⟨(slabAffineRescale K).symm y, hy, (slabAffineRescale K).apply_symm_apply y⟩⟩

/-- Every `plankTubeMap K T` is convex. -/
lemma plankTubeMap_convex {K : EuclideanBox 3} {T : EuclideanTube 3} :
    Convex ℝ (plankTubeMap K T) :=
  T.convex_toSet.affine_image (slabAffineRescale K).toAffineMap

/-- By `slabAffineRescale_image_unitCube`, if `T.toSet` lies inside the centered unit cube
`EuclideanBox.axisBox 0 (fun _ ↦ 1 / 2) _`, then `plankTubeMap K T ⊆ K.toSet`. -/
theorem plankTubeMap_subset_slab {K : EuclideanBox 3} {T : EuclideanTube 3}
    (hT : T.toSet ⊆ (EuclideanBox.axisBox 0 (fun _ ↦ 2⁻¹) (fun _ ↦ by norm_num)).toSet) :
    plankTubeMap K T ⊆ K.toSet := by
  rw [plankTubeMap_def, ← slabAffineRescale_image_unitCube K]
  exact Set.image_mono hT

/-- Transfer of `IsConvexFrostman` and `typicalMultiplicity` between the plank family
`(𝕋, plankTubeMap K)` inside `K.toSet` and the rescaled tube family `(𝕋, EuclideanTube.toSet)`
inside `[-(1/2), 1/2]^3`. -/
theorem typicalMultiplicity_plankTubeMap (K : EuclideanBox 3) (𝕋 : Finset (EuclideanTube 3)) :
    typicalMultiplicity 𝕋 (plankTubeMap K) = typicalMultiplicity 𝕋 EuclideanTube.toSet :=
  typicalMultiplicity_image_slabAffineRescale K 𝕋 EuclideanTube.toSet

/-- Transfer of `maxConvexDensity` between `(𝕋, plankTubeMap K)` and
`(𝕋, EuclideanTube.toSet)`. -/
theorem maxConvexDensity_plankTubeMap (K : EuclideanBox 3) (𝕋 : Finset (EuclideanTube 3)) :
    maxConvexDensity 𝕋 (plankTubeMap K) = maxConvexDensity 𝕋 EuclideanTube.toSet :=
  maxConvexDensity_image_slabAffineRescale K 𝕋 EuclideanTube.toSet

/-- Transfer of `IsConvexFrostman` between `(𝕋, plankTubeMap K)` on `K.toSet` and
`(𝕋, EuclideanTube.toSet)` on the unit cube `[-(1/2), 1/2]^3`. -/
theorem isConvexFrostman_plankTubeMap_iff (K : EuclideanBox 3) (𝕋 : Finset (EuclideanTube 3))
    (M : ℝ) :
    IsConvexFrostman 𝕋 (plankTubeMap K) K.toSet M ↔
      IsConvexFrostman 𝕋 EuclideanTube.toSet
        (EuclideanBox.axisBox 0 (fun _ ↦ 2⁻¹) (fun _ ↦ by norm_num)).toSet M := by
  rw [← slabAffineRescale_image_unitCube K]
  exact isConvexFrostman_image_slabAffineRescale K 𝕋 EuclideanTube.toSet
    (EuclideanBox.axisBox 0 (fun _ ↦ 2⁻¹) (fun _ ↦ by norm_num)).toSet M

/-- Horizontal-plank direction-angle bound: for `0 < δ ≤ a ≤ r` and `0 < r`, any two `δ`-tubes
`T₁, T₂` of length `r` contained in a horizontal plank `P` satisfying `IsHorizontalPlank3 K a r δ P`
obey `dirSine T₁.dir T₂.dir ≤ 16 * (δ / a)`. -/
theorem dirSine_le_of_subset_horizontalPlank {K P : EuclideanBox 3} {a r δ : ℝ}
    (hδ : 0 < δ) (hδa : δ ≤ a) (har : a ≤ r) (hP : IsHorizontalPlank3 K a r δ P)
    {T₁ T₂ : EuclideanTube 3}
    (hT₁ : T₁.radius = δ ∧ T₁.length = r ∧ T₁.toSet ⊆ P.toSet)
    (hT₂ : T₂.radius = δ ∧ T₂.length = r ∧ T₂.toSet ⊆ P.toSet) :
    dirSine T₁.dir T₂.dir ≤ 16 * (δ / a) := by
  obtain ⟨_, _, _, hP0, hP1, _, _, _⟩ := hP
  have ha : 0 < a := lt_of_lt_of_le hδ hδa
  have hr : 0 < r := lt_of_lt_of_le ha har
  have hchord (T : EuclideanTube 3) (hT : T.radius = δ ∧ T.length = r ∧ T.toSet ⊆ P.toSet) :
      dirSine T.dir (P.frame 2) ≤ 4 * (δ / a) := by
    have hpm (s : ℝ) (hs : |s| = r / 2) : T.center + s • T.dir ∈ P.toSet := by
      refine hT.2.2 ?_
      rw [EuclideanTube.mem_toSet_iff, add_sub_cancel_left, orthReject_smul,
        orthReject_self_of_norm_eq_one T.norm_dir, smul_zero, norm_zero,
        real_inner_smul_left, real_inner_self_eq_norm_sq, T.norm_dir, one_pow, mul_one,
        hT.2.1, hs]
      exact ⟨T.radius_pos.le, le_rfl⟩
    have hp := EuclideanBox.mem_toSet_iff.mp (hpm (r / 2) (abs_of_pos (half_pos hr)))
    have hm := EuclideanBox.mem_toSet_iff.mp (hpm (-(r / 2)) (by
      rw [abs_neg, abs_of_pos (half_pos hr)]))
    have hdiff_in (i : Fin 3) : |⟪T.dir, P.frame i⟫_ℝ| ≤ 2 * P.halfWidth i / r := by
      have heq : r • T.dir =
          (T.center + (r / 2) • T.dir - P.center) -
            (T.center + (-(r / 2)) • T.dir - P.center) := by
        module
      have hsub := congrArg (fun z ↦ ⟪z, P.frame i⟫_ℝ) heq
      rw [real_inner_smul_left, inner_sub_left] at hsub
      have hab : |r * ⟪T.dir, P.frame i⟫_ℝ| ≤ 2 * P.halfWidth i := by
        rw [hsub]
        exact (abs_sub _ _).trans (by linarith [hp i, hm i])
      rw [abs_mul, abs_of_pos hr] at hab
      exact (le_div_iff₀' hr).mpr hab
    have hc0 : |⟪T.dir, P.frame 0⟫_ℝ| ≤ δ / r := by
      refine (hdiff_in 0).trans_eq ?_; rw [hP0]; ring
    have hc1 : |⟪T.dir, P.frame 1⟫_ℝ| ≤ δ / a := by
      refine (hdiff_in 1).trans_eq ?_; rw [hP1]; field_simp [ha.ne', hr.ne']
    have hsum_sq := P.frame.sum_sq_inner_left T.dir
    rw [Fin.sum_univ_three, T.norm_dir, one_pow] at hsum_sq
    have hsq_sin : dirSine T.dir (P.frame 2) ^ 2 =
        ⟪T.dir, P.frame 0⟫_ℝ ^ 2 + ⟪T.dir, P.frame 1⟫_ℝ ^ 2 := by
      have hp2 : ‖P.frame 2‖ = 1 := P.frame.orthonormal.1 2
      have hcs : |⟪T.dir, P.frame 2⟫_ℝ| ≤ 1 := by
        simpa [T.norm_dir, hp2] using abs_real_inner_le_norm T.dir (P.frame 2)
      have hnn : 0 ≤ 1 - ⟪T.dir, P.frame 2⟫_ℝ ^ 2 := by
        nlinarith [sq_abs ⟪T.dir, P.frame 2⟫_ℝ, abs_nonneg ⟪T.dir, P.frame 2⟫_ℝ]
      rw [dirSine_of_norm_eq_one T.norm_dir hp2, Real.sq_sqrt hnn]
      linarith
    have hc0_le : |⟪T.dir, P.frame 0⟫_ℝ| ≤ δ / a :=
      hc0.trans (div_le_div_of_nonneg_left hδ.le ha har)
    have hsq0 : ⟪T.dir, P.frame 0⟫_ℝ ^ 2 ≤ (δ / a) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc0_le 2
    have hsq1 : ⟪T.dir, P.frame 1⟫_ℝ ^ 2 ≤ (δ / a) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc1 2
    have hsq_le : dirSine T.dir (P.frame 2) ^ 2 ≤ (4 * (δ / a)) ^ 2 := by
      rw [hsq_sin]; nlinarith [sq_nonneg (δ / a)]
    nlinarith [dirSine_nonneg T.dir (P.frame 2), div_nonneg hδ.le ha.le]
  calc dirSine T₁.dir T₂.dir
      ≤ dirSine T₁.dir (P.frame 2) + dirSine (P.frame 2) T₂.dir :=
        dirSine_triangle T₁.norm_dir (P.frame.orthonormal.1 2) T₂.norm_dir
    _ = dirSine T₁.dir (P.frame 2) + dirSine T₂.dir (P.frame 2) := by
        rw [dirSine_comm (P.frame 2) T₂.dir]
    _ ≤ 4 * (δ / a) + 4 * (δ / a) := add_le_add (hchord T₁ hT₁) (hchord T₂ hT₂)
    _ ≤ 16 * (δ / a) := by
        have hda : 0 ≤ δ / a := div_nonneg hδ.le ha.le
        linarith

/-- Concrete non-degenerate horizontal plank of dimensions `(1 / 8) × (1 / 2) × 1` inside
`stdBasisSlab3 0`. -/
noncomputable def stdBasisHorizontalPlank3 : EuclideanBox 3 :=
  EuclideanBox.axisBox 0 ![1 / 16, 1 / 4, 1 / 2] (fun i ↦ by fin_cases i <;> norm_num)

/-- `stdBasisHorizontalPlank3` satisfies
`IsHorizontalPlank3 (stdBasisSlab3 0) (1 / 4) 1 (1 / 8)`. -/
theorem isHorizontalPlank3_stdBasisHorizontalPlank3 :
    IsHorizontalPlank3 (stdBasisSlab3 0) (1 / 4) 1 (1 / 8) stdBasisHorizontalPlank3 := by
  have hslab := isEuclideanSlab3_stdBasisSlab3 0
  rw [isEuclideanSlab3_iff] at hslab
  have hframe (i : Fin 3) : (stdBasisSlab3 0).frame i =
      EuclideanSpace.basisFun (Fin 3) ℝ i := by
    have hre : (stdBasisSlab3 0).frame i =
        ((EuclideanSpace.basisFun (Fin 3) ℝ).reindex (Equiv.swap 0 0)) i := rfl
    rw [hre, OrthonormalBasis.reindex_apply, Equiv.symm_swap, Equiv.swap_self]
    rfl
  refine ⟨hslab.1, hslab.2.1, hslab.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · change (1 / 16 : ℝ) = (1 / 8) / 2; norm_num
  · change (1 / 4 : ℝ) = 1 * (1 / 8) / (2 * (1 / 4)); norm_num
  · change (1 / 2 : ℝ) = 1 / 2; norm_num
  · intro x hx
    rw [stdBasisHorizontalPlank3, EuclideanBox.mem_toSet_axisBox_iff] at hx
    rw [EuclideanBox.mem_toSet_iff]
    have hcenter : (stdBasisSlab3 0).center = 0 := rfl
    intro i
    have hxi := hx i
    have hinner : ⟪x - (stdBasisSlab3 0).center, (stdBasisSlab3 0).frame i⟫_ℝ = x i := by
      rw [hcenter, sub_zero, hframe i, real_inner_comm, ← OrthonormalBasis.repr_apply_apply,
        EuclideanSpace.basisFun_repr]
    rw [hinner]
    fin_cases i
    · change |x 0| ≤ (stdBasisSlab3 0).halfWidth 0
      rw [hslab.1]; linarith [show |x 0| ≤ 1 / 16 from by simpa using hxi]
    · change |x 1| ≤ (stdBasisSlab3 0).halfWidth 1
      rw [hslab.2.1]; linarith [show |x 1| ≤ 1 / 4 from by simpa using hxi]
    · change |x 2| ≤ (stdBasisSlab3 0).halfWidth 2
      rw [hslab.2.2]; simpa using hxi
  · have hplank2 : stdBasisHorizontalPlank3.frame 2 =
        EuclideanSpace.basisFun (Fin 3) ℝ 2 := rfl
    rw [hframe 0, hplank2, (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.2 (by decide), abs_zero]
    norm_num

/-- Concrete `n = 3` witness verifying `isConvexWolffExponentAt_one 3`, slab rescaling on
`stdBasisSlab3 0`, and non-vacuity of `IsHorizontalPlank3`. -/
theorem stdBasisSlab3_multiscale_witness :
    IsConvexWolffExponentAt 3 1 ∧
      IsHorizontalPlank3 (stdBasisSlab3 0) (1 / 4) 1 (1 / 8) stdBasisHorizontalPlank3 ∧
      slabAffineRescale (stdBasisSlab3 0) ''
          (EuclideanBox.axisBox 0 (fun _ ↦ 2⁻¹) (fun _ ↦ by norm_num)).toSet =
        (stdBasisSlab3 0).toSet ∧
      let 𝕋 := Finset.univ.map ⟨stdBasisTube3, stdBasisTube3_injective⟩
      typicalMultiplicity 𝕋 (plankTubeMap (stdBasisSlab3 0)) =
          typicalMultiplicity 𝕋 EuclideanTube.toSet ∧
        maxConvexDensity 𝕋 (plankTubeMap (stdBasisSlab3 0)) =
          maxConvexDensity 𝕋 EuclideanTube.toSet :=
  ⟨isConvexWolffExponentAt_one 3, isHorizontalPlank3_stdBasisHorizontalPlank3,
    slabAffineRescale_image_unitCube (stdBasisSlab3 0),
    typicalMultiplicity_plankTubeMap (stdBasisSlab3 0) _,
    maxConvexDensity_plankTubeMap (stdBasisSlab3 0) _⟩

end SlabRescalingAndPlanks

end MeasureTheory
