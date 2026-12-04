module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_4.DPrimeSequence
public import TauCeti.MeasureTheory.Group.TypeTags

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Concrete $D'$-Sequence Witnesses and Sharpness Counterexamples

This module constructs concrete Edwards–Hewitt $D'$-sequences on non-trivial locally compact groups
together with sharpness counterexamples for Haar averaging operators (`MeasureTheory.haarAverage`):

- The canonical Lebesgue Haar measure `MeasureTheory.mulRealHaar` and dyadic symmetric intervals
  `MeasureTheory.dyadicMulRealU` on `Multiplicative ℝ`, with doubling constant `2` and an explicit
  bridge formula rewriting `haarAverage` as a one-dimensional Lebesgue average.
- Dyadic balls `MeasureTheory.dyadicMulBall` on `Multiplicative V` for any finite-dimensional real
  normed space `V`, with doubling constant `2 ^ Module.finrank ℝ V`.
- Constant singleton neighborhoods on any discrete topological group, with doubling constant `1`.
- A negative witness showing the constant sequence `Set.univ` fails `MeasureTheory.IsDPrimeSequence`
  on `(Multiplicative ℝ, mulRealHaar)`.
- A sharpness counterexample demonstrating that a locally integrable function
  (`x ↦ (Multiplicative.toAdd x) ^ 2`) need not have a globally uniformly continuous Haar average.
- A sharpness counterexample demonstrating that pointwise multiplication by a compactly supported
  continuous function can destroy convergence of Haar averages at a point when the $L^1$-averages
  are unbounded.

## Main declarations

- `MeasureTheory.mulRealHaar`, `MeasureTheory.mulRealHaar_apply_image`,
  `MeasureTheory.isHaarMeasure_mulRealHaar`, `MeasureTheory.dyadicMulRealU`,
  `MeasureTheory.mem_dyadicMulRealU_iff`, `MeasureTheory.mulRealHaar_dyadicMulRealU`,
  `MeasureTheory.isDPrimeSequence_dyadicMulReal`, `MeasureTheory.haarAverage_dyadicMulReal_eq`:
  Haar measure, dyadic $D'$-sequence, and averaging bridge formula on `Multiplicative ℝ`.
- `MeasureTheory.dyadicMulBall`, `MeasureTheory.mem_dyadicMulBall_iff`,
  `MeasureTheory.isDPrimeSequence_dyadicMulBall`: dyadic ball $D'$-sequence on `Multiplicative V`
  for finite-dimensional real normed spaces.
- `MeasureTheory.isDPrimeSequence_discrete_singleton`: singleton $D'$-sequence on discrete groups.
- `MeasureTheory.not_isDPrimeSequence_const_univ_mulReal`: negative witness on `Multiplicative ℝ`.
- `MeasureTheory.locallyIntegrable_sq_mulReal`, `MeasureTheory.haarAverage_sq_mulReal_zero`,
  `MeasureTheory.not_uniformContinuous_haarAverage_sq_mulReal`: non-uniform continuity of
  `haarAverage` on $L^1_{\mathrm{loc}}$.
- `MeasureTheory.exists_integrable_continuous_hasCompactSupport_tendsto_zero_not_tendsto_mul`:
  unbounded $L^1$-average counterexample for multiplication by a compactly supported continuous
  function.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace MeasureTheory

/-! ### Multiplicative Reals and Dyadic Interval $D'$-Sequence -/

section MulReal

private def ofAddMeasurableEquiv (α : Type*) [MeasurableSpace α] :
    α ≃ᵐ Multiplicative α where
  toEquiv := Multiplicative.ofAdd
  measurable_toFun := measurable_id
  measurable_invFun := measurable_id

private lemma map_ofAdd_apply_image {α : Type*} [MeasurableSpace α] (μ : Measure α) (s : Set α) :
    Measure.map Multiplicative.ofAdd μ (Multiplicative.ofAdd '' s) = μ s := by
  change Measure.map (ofAddMeasurableEquiv α) μ (Multiplicative.ofAdd '' s) = μ s
  rw [(ofAddMeasurableEquiv α).map_apply]
  congr 1
  ext x
  exact ⟨by rintro ⟨y, hy, hEq⟩; exact (Multiplicative.ofAdd.injective hEq) ▸ hy,
    fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- The canonical Haar measure on `Multiplicative ℝ`, obtained by pushing Lebesgue measure forward
along `Multiplicative.ofAdd`. -/
noncomputable def mulRealHaar : Measure (Multiplicative ℝ) :=
  Measure.map Multiplicative.ofAdd volume

/-- Evaluating `mulRealHaar` on the image of a set under `Multiplicative.ofAdd` recovers its
Lebesgue measure. -/
@[simp]
theorem mulRealHaar_apply_image (s : Set ℝ) :
    mulRealHaar (Multiplicative.ofAdd '' s) = volume s :=
  map_ofAdd_apply_image volume s

/-- The canonical measure `mulRealHaar` is a Haar measure on `Multiplicative ℝ`. -/
instance isHaarMeasure_mulRealHaar : mulRealHaar.IsHaarMeasure := by
  have hEq : mulRealHaar = (volume : Measure ℝ) := by
    change Measure.map (id : ℝ → ℝ) volume = volume
    exact Measure.map_id
  change (mulRealHaar : Measure (Multiplicative ℝ)).IsHaarMeasure
  rw [hEq]
  exact TauCeti.instIsHaarMeasureMultiplicative (volume : Measure ℝ)

/-- Dyadic symmetric open intervals `(-2⁻ᵏ, 2⁻ᵏ)` transported to `Multiplicative ℝ`. -/
noncomputable def dyadicMulRealU (k : ℕ) : Set (Multiplicative ℝ) :=
  Multiplicative.ofAdd '' Set.Ioo (-(2⁻¹ : ℝ) ^ k) ((2⁻¹ : ℝ) ^ k)

/-- Membership criterion for the dyadic interval `dyadicMulRealU k`. -/
@[simp]
theorem mem_dyadicMulRealU_iff {k : ℕ} {x : Multiplicative ℝ} :
    x ∈ dyadicMulRealU k ↔ -(2⁻¹ : ℝ) ^ k < x.toAdd ∧ x.toAdd < (2⁻¹ : ℝ) ^ k := by
  simp only [dyadicMulRealU, Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨t, ht, rfl⟩
    simpa using ht
  · intro h
    exact ⟨x.toAdd, h, ofAdd_toAdd x⟩

/-- The `mulRealHaar` measure of `dyadicMulRealU k` is `2 * 2⁻ᵏ`. -/
@[simp]
theorem mulRealHaar_dyadicMulRealU (k : ℕ) :
    mulRealHaar (dyadicMulRealU k) = ENNReal.ofReal (2 * (2⁻¹ : ℝ) ^ k) := by
  rw [dyadicMulRealU, mulRealHaar_apply_image, Real.volume_Ioo]
  congr 1
  ring

private lemma dyadicMulRealU_mul_inv (k : ℕ) :
    dyadicMulRealU k * (dyadicMulRealU k)⁻¹ =
      Multiplicative.ofAdd '' Set.Ioo (-2 * (2⁻¹ : ℝ) ^ k) (2 * (2⁻¹ : ℝ) ^ k) := by
  ext z
  simp only [dyadicMulRealU, Set.mem_mul, Set.mem_inv, Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨a, ⟨x, ⟨hx1, hx2⟩, rfl⟩, b, ⟨y, ⟨hy1, hy2⟩, hyb⟩, rfl⟩
    have hby : b = Multiplicative.ofAdd (-y) := by
      have := congrArg Inv.inv hyb
      simpa using this.symm
    refine ⟨x - y, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hby, ← ofAdd_add, sub_eq_add_neg]
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    refine ⟨Multiplicative.ofAdd (t / 2), ⟨t / 2, ⟨by linarith, by linarith⟩, rfl⟩,
      Multiplicative.ofAdd (t / 2), ?_, ?_⟩
    · refine ⟨-(t / 2), ⟨by linarith, by linarith⟩, ?_⟩
      simp
    · rw [← ofAdd_add, add_halves]

/-- The dyadic interval family `dyadicMulRealU` is a $D'$-sequence for
`(Multiplicative ℝ, mulRealHaar)` with doubling constant `2`. -/
theorem isDPrimeSequence_dyadicMulReal : IsDPrimeSequence mulRealHaar dyadicMulRealU := by
  refine IsDPrimeSequence.of_isOpen ?_ ?_ ?_ ?_ ?_ ?_
  · intro k
    exact isOpenMap_ofAdd _ isOpen_Ioo
  · intro k
    refine ⟨0, ?_, ofAdd_zero⟩
    have hpos : (0 : ℝ) < (2⁻¹ : ℝ) ^ k := by positivity
    exact ⟨by linarith, hpos⟩
  · intro k
    have hcl : closure (dyadicMulRealU k) ⊆
        Multiplicative.ofAdd '' Set.Icc (-(2⁻¹ : ℝ) ^ k) ((2⁻¹ : ℝ) ^ k) := by
      have hImg : dyadicMulRealU k =
          Homeomorph.ofAdd '' Set.Ioo (-(2⁻¹ : ℝ) ^ k) ((2⁻¹ : ℝ) ^ k) := rfl
      rw [hImg, ← Homeomorph.ofAdd.image_closure]
      exact Set.image_mono (closure_minimal Set.Ioo_subset_Icc_self isClosed_Icc)
    exact (isCompact_Icc.image continuous_ofAdd).of_isClosed_subset isClosed_closure hcl
  · intro i j hij
    refine Set.image_mono (Set.Ioo_subset_Ioo ?_ ?_)
    · exact neg_le_neg (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij)
    · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
  · intro V hV
    have hV' : Multiplicative.ofAdd ⁻¹' V ∈ 𝓝 (0 : ℝ) := by
      have hcont : ContinuousAt (Multiplicative.ofAdd : ℝ → Multiplicative ℝ) 0 :=
        continuous_ofAdd.continuousAt
      exact hcont.preimage_mem_nhds (by simpa [ofAdd_zero] using hV)
    obtain ⟨ε, hεpos, hε⟩ := Metric.mem_nhds_iff.mp hV'
    have htend : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hεpos))
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    have hmem : t ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      have hlt : (2⁻¹ : ℝ) ^ k < ε := hN k hk
      exact ⟨by linarith, by linarith⟩
    exact hε hmem
  · refine ⟨2, fun k ↦ ?_⟩
    rw [dyadicMulRealU_mul_inv, mulRealHaar, map_ofAdd_apply_image, dyadicMulRealU,
      map_ofAdd_apply_image]
    have h1 : (volume : Measure ℝ) (Set.Ioo (-2 * (2⁻¹ : ℝ) ^ k) (2 * (2⁻¹ : ℝ) ^ k)) =
        ENNReal.ofReal (4 * (2⁻¹ : ℝ) ^ k) := by
      rw [Real.volume_Ioo]
      congr 1
      ring
    have h2 : (volume : Measure ℝ) (Set.Ioo (-(2⁻¹ : ℝ) ^ k) ((2⁻¹ : ℝ) ^ k)) =
        ENNReal.ofReal (2 * (2⁻¹ : ℝ) ^ k) := by
      rw [Real.volume_Ioo]
      congr 1
      ring
    rw [h1, h2]
    calc
      ENNReal.ofReal (4 * (2⁻¹ : ℝ) ^ k)
          = ENNReal.ofReal (2 * (2 * (2⁻¹ : ℝ) ^ k)) := by congr 1; ring
      _ = ENNReal.ofReal 2 * ENNReal.ofReal (2 * (2⁻¹ : ℝ) ^ k) :=
          ENNReal.ofReal_mul (by norm_num)
      _ ≤ ((2 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (2 * (2⁻¹ : ℝ) ^ k) := by
          simp

/-- Bridge formula rewriting the Haar average along `dyadicMulRealU` as a one-dimensional
Lebesgue average over `(x - 2⁻ᵏ, x + 2⁻ᵏ)`. -/
theorem haarAverage_dyadicMulReal_eq (k : ℕ) (f : Multiplicative ℝ → ℝ) (x : ℝ) :
    haarAverage mulRealHaar dyadicMulRealU k f (Multiplicative.ofAdd x) =
      (2 * (2⁻¹ : ℝ) ^ k)⁻¹ •
        ∫ y in Set.Ioo (x - (2⁻¹ : ℝ) ^ k) (x + (2⁻¹ : ℝ) ^ k), f (Multiplicative.ofAdd y) := by
  rw [haarAverage_eq_smul_setIntegral]
  have hmeas : mulRealHaar.real (dyadicMulRealU k) = 2 * (2⁻¹ : ℝ) ^ k := by
    rw [measureReal_def, mulRealHaar, dyadicMulRealU, map_ofAdd_apply_image, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) k])]
    ring
  have hsmul : Multiplicative.ofAdd x • dyadicMulRealU k =
      Multiplicative.ofAdd '' Set.Ioo (x - (2⁻¹ : ℝ) ^ k) (x + (2⁻¹ : ℝ) ^ k) := by
    ext z
    simp only [dyadicMulRealU, Set.mem_smul_set, Set.mem_image, Set.mem_Ioo, smul_eq_mul]
    constructor
    · rintro ⟨_, ⟨t, ⟨ht1, ht2⟩, rfl⟩, rfl⟩
      exact ⟨x + t, ⟨by linarith, by linarith⟩, by rw [ofAdd_add]⟩
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      exact ⟨Multiplicative.ofAdd (y - x), ⟨y - x, ⟨by linarith, by linarith⟩, rfl⟩,
        by rw [← ofAdd_add, add_sub_cancel]⟩
  rw [hmeas, hsmul, mulRealHaar]
  congr 1
  change ∫ y in Multiplicative.ofAdd '' Set.Ioo (x - (2⁻¹ : ℝ) ^ k) (x + (2⁻¹ : ℝ) ^ k),
      f y ∂Measure.map (ofAddMeasurableEquiv ℝ) volume = _
  rw [setIntegral_map_equiv]
  have hpre : (ofAddMeasurableEquiv ℝ) ⁻¹'
      (Multiplicative.ofAdd '' Set.Ioo (x - (2⁻¹ : ℝ) ^ k) (x + (2⁻¹ : ℝ) ^ k)) =
      Set.Ioo (x - (2⁻¹ : ℝ) ^ k) (x + (2⁻¹ : ℝ) ^ k) := by
    ext y
    exact ⟨by rintro ⟨z, hz, hEq⟩; exact (Multiplicative.ofAdd.injective hEq) ▸ hz,
      fun hy ↦ ⟨y, hy, rfl⟩⟩
  rw [hpre]
  rfl

end MulReal

/-! ### Dyadic Ball $D'$-Sequence on Finite-Dimensional Real Normed Spaces -/

section MulBall

variable {V : Type*} [NormedAddCommGroup V]

/-- Dyadic open balls centered at `0` of radius `2⁻ᵏ`, transported to `Multiplicative V`. -/
noncomputable def dyadicMulBall (k : ℕ) : Set (Multiplicative V) :=
  Multiplicative.ofAdd '' Metric.ball (0 : V) ((2⁻¹ : ℝ) ^ k)

/-- Membership criterion for the dyadic ball `dyadicMulBall k`. -/
@[simp]
theorem mem_dyadicMulBall_iff {k : ℕ} {x : Multiplicative V} :
    x ∈ dyadicMulBall (V := V) k ↔ ‖x.toAdd‖ < (2⁻¹ : ℝ) ^ k := by
  simp only [dyadicMulBall, Set.mem_image, Metric.mem_ball, dist_zero_right]
  constructor
  · rintro ⟨v, hv, rfl⟩
    simpa using hv
  · intro h
    exact ⟨x.toAdd, h, ofAdd_toAdd x⟩

/-- The dyadic ball family `dyadicMulBall` is a $D'$-sequence on `Multiplicative V` for the
pushforward of any additive Haar measure `μ` on `V`, with doubling constant
`2 ^ Module.finrank ℝ V`. -/
theorem isDPrimeSequence_dyadicMulBall [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] :
    IsDPrimeSequence (Measure.map Multiplicative.ofAdd μ) (dyadicMulBall (V := V)) := by
  refine IsDPrimeSequence.of_isOpen ?_ ?_ ?_ ?_ ?_ ?_
  · intro k
    exact isOpenMap_ofAdd _ Metric.isOpen_ball
  · intro k
    exact ⟨0, Metric.mem_ball_self (by positivity), ofAdd_zero⟩
  · intro k
    have hcl : closure (dyadicMulBall (V := V) k) ⊆
        Multiplicative.ofAdd '' Metric.closedBall (0 : V) ((2⁻¹ : ℝ) ^ k) := by
      have hImg : dyadicMulBall (V := V) k =
          Homeomorph.ofAdd '' Metric.ball (0 : V) ((2⁻¹ : ℝ) ^ k) := rfl
      rw [hImg, ← Homeomorph.ofAdd.image_closure]
      exact Set.image_mono Metric.closure_ball_subset_closedBall
    exact ((isCompact_closedBall (0 : V) ((2⁻¹ : ℝ) ^ k)).image continuous_ofAdd).of_isClosed_subset
      isClosed_closure hcl
  · intro i j hij
    exact Set.image_mono (Metric.ball_subset_ball
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij))
  · intro W hW
    have hW' : Multiplicative.ofAdd ⁻¹' W ∈ 𝓝 (0 : V) := by
      have hcont : ContinuousAt (Multiplicative.ofAdd : V → Multiplicative V) 0 :=
        continuous_ofAdd.continuousAt
      exact hcont.preimage_mem_nhds (by simpa [ofAdd_zero] using hW)
    obtain ⟨ε, hεpos, hε⟩ := Metric.mem_nhds_iff.mp hW'
    have htend : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hεpos))
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact hε (Metric.ball_subset_ball (hN k hk).le hv)
  · refine ⟨(2 : ℝ≥0) ^ Module.finrank ℝ V, fun k ↦ ?_⟩
    have hsub : dyadicMulBall (V := V) k * (dyadicMulBall (V := V) k)⁻¹ ⊆
        Multiplicative.ofAdd '' Metric.ball (0 : V) (2 * (2⁻¹ : ℝ) ^ k) := by
      rintro _ ⟨a, ⟨u, hu, rfl⟩, b, hb, rfl⟩
      rcases Set.mem_inv.mp hb with ⟨v, hv, hvb⟩
      have hbv : b = Multiplicative.ofAdd (-v) := by
        have := congrArg Inv.inv hvb
        simpa using this.symm
      refine ⟨u - v, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right] at hu hv ⊢
        calc
          ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
          _ < (2⁻¹ : ℝ) ^ k + (2⁻¹ : ℝ) ^ k := add_lt_add hu hv
          _ = 2 * (2⁻¹ : ℝ) ^ k := by ring
      · dsimp only
        rw [hbv, ← ofAdd_add, sub_eq_add_neg]
    calc
      Measure.map Multiplicative.ofAdd μ (dyadicMulBall (V := V) k * (dyadicMulBall (V := V) k)⁻¹)
          ≤ Measure.map Multiplicative.ofAdd μ
              (Multiplicative.ofAdd '' Metric.ball (0 : V) (2 * (2⁻¹ : ℝ) ^ k)) :=
            measure_mono hsub
      _ = μ (Metric.ball (0 : V) (2 * (2⁻¹ : ℝ) ^ k)) := map_ofAdd_apply_image μ _
      _ = ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ V) *
            μ (Metric.ball (0 : V) ((2⁻¹ : ℝ) ^ k)) :=
            Measure.addHaar_ball_mul_of_pos μ 0 (by norm_num) ((2⁻¹ : ℝ) ^ k)
      _ = (((2 : ℝ≥0) ^ Module.finrank ℝ V : ℝ≥0) : ℝ≥0∞) *
            Measure.map Multiplicative.ofAdd μ (dyadicMulBall (V := V) k) := by
            rw [dyadicMulBall, map_ofAdd_apply_image, ENNReal.ofReal_pow (by norm_num)]
            simp

end MulBall

/-! ### Discrete Group Singleton $D'$-Sequence -/

section Discrete

/-- On any discrete topological group, the constant singleton family `k ↦ {1}` is a $D'$-sequence
for every measure `μ`, with doubling constant `1`. -/
theorem isDPrimeSequence_discrete_singleton {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G) :
    IsDPrimeSequence μ (fun _ : ℕ ↦ ({(1 : G)} : Set G)) := by
  refine IsDPrimeSequence.of_isOpen (fun _ ↦ isOpen_discrete _) (fun _ ↦ rfl)
    (fun _ ↦ by rw [(isClosed_discrete _).closure_eq]; exact isCompact_singleton)
    (fun _ _ _ ↦ subset_rfl) ?_ ?_
  · intro V hV
    exact Eventually.of_forall fun _ ↦ Set.singleton_subset_iff.mpr (mem_of_mem_nhds hV)
  · refine ⟨1, fun _ ↦ ?_⟩
    simp

end Discrete

/-! ### Negative Witness on `Multiplicative ℝ` -/

section NegativeWitness

/-- The constant sequence `k ↦ Set.univ` is not a $D'$-sequence for
`(Multiplicative ℝ, mulRealHaar)`, since `Set.univ` is not relatively compact. -/
theorem not_isDPrimeSequence_const_univ_mulReal :
    ¬ IsDPrimeSequence mulRealHaar (fun _ : ℕ ↦ (Set.univ : Set (Multiplicative ℝ))) := by
  intro h
  have hcomp : IsCompact (Set.univ : Set (Multiplicative ℝ)) := by
    simpa [closure_univ] using h.isCompact_closure 0
  have hcompR : IsCompact (Set.univ : Set ℝ) := by
    simpa [Set.image_univ_of_surjective Multiplicative.toAdd.surjective] using
      hcomp.image continuous_toAdd
  exact not_compactSpace_iff.mpr inferInstance (isCompact_univ_iff.mp hcompR)

end NegativeWitness

/-! ### Non-Uniform Continuity of `haarAverage` on $L^1_{\mathrm{loc}}$ -/

section NonUniformContinuous

/-- The quadratic function `x ↦ (Multiplicative.toAdd x) ^ 2` is locally integrable on
`(Multiplicative ℝ, mulRealHaar)`. -/
theorem locallyIntegrable_sq_mulReal :
    LocallyIntegrable (fun x : Multiplicative ℝ ↦ (Multiplicative.toAdd x) ^ 2) mulRealHaar := by
  have hcont : Continuous (fun x : Multiplicative ℝ ↦ (Multiplicative.toAdd x) ^ 2) :=
    (continuous_toAdd (X := ℝ)).pow 2
  exact hcont.locallyIntegrable

/-- Explicit evaluation of the scale-`0` Haar average of `z ↦ (Multiplicative.toAdd z) ^ 2` along
`dyadicMulRealU`. -/
theorem haarAverage_sq_mulReal_zero (x : ℝ) :
    haarAverage mulRealHaar dyadicMulRealU 0 (fun z ↦ (Multiplicative.toAdd z) ^ 2)
      (Multiplicative.ofAdd x) = x ^ 2 + 1 / 3 := by
  rw [haarAverage_dyadicMulReal_eq]
  simp only [pow_zero, mul_one, toAdd_ofAdd, smul_eq_mul]
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : x - 1 ≤ x + 1)]
  rw [integral_pow]
  ring

/-- The Haar average `haarAverage mulRealHaar dyadicMulRealU 0` of the locally integrable function
`z ↦ (Multiplicative.toAdd z) ^ 2` is not globally uniformly continuous on `Multiplicative ℝ`. -/
theorem not_uniformContinuous_haarAverage_sq_mulReal :
    ¬ ∀ ε > 0, ∃ V ∈ 𝓝 (1 : Multiplicative ℝ), ∀ x₁ x₂ : Multiplicative ℝ, x₂ * x₁⁻¹ ∈ V →
      |haarAverage mulRealHaar dyadicMulRealU 0 (fun z ↦ (Multiplicative.toAdd z) ^ 2) x₁ -
        haarAverage mulRealHaar dyadicMulRealU 0
          (fun z ↦ (Multiplicative.toAdd z) ^ 2) x₂| < ε := by
  intro hunif
  obtain ⟨V, hV, hbound⟩ := hunif 1 one_pos
  have hV' : Multiplicative.ofAdd ⁻¹' V ∈ 𝓝 (0 : ℝ) := by
    have hcont : ContinuousAt (Multiplicative.ofAdd : ℝ → Multiplicative ℝ) 0 :=
      continuous_ofAdd.continuousAt
    exact hcont.preimage_mem_nhds (by simpa [ofAdd_zero] using hV)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hV'
  let x₁ : ℝ := 2 / δ
  let x₂ : ℝ := x₁ + δ / 2
  have hmem : Multiplicative.ofAdd x₂ * (Multiplicative.ofAdd x₁)⁻¹ ∈ V := by
    have hdiff : Multiplicative.ofAdd x₂ * (Multiplicative.ofAdd x₁)⁻¹ =
        Multiplicative.ofAdd (δ / 2) := by
      change Multiplicative.ofAdd x₂ * Multiplicative.ofAdd (-x₁) = Multiplicative.ofAdd (δ / 2)
      rw [← ofAdd_add]
      congr 1
      dsimp [x₂]
      ring
    rw [hdiff]
    have hball : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδpos)]
      exact half_lt_self hδpos
    exact hδ hball
  have hlt := hbound (Multiplicative.ofAdd x₁) (Multiplicative.ofAdd x₂) hmem
  rw [haarAverage_sq_mulReal_zero, haarAverage_sq_mulReal_zero] at hlt
  have hval : (x₁ ^ 2 + 1 / 3) - (x₂ ^ 2 + 1 / 3) = -(2 + δ ^ 2 / 4) := by
    dsimp [x₂, x₁]
    field_simp [hδpos.ne']
    ring
  rw [hval, abs_neg, abs_of_pos (by positivity)] at hlt
  nlinarith

end NonUniformContinuous

/-! ### Counterexample for Pointwise Multiplication by $C_c(G)$ Without Bounded $L^1$-Averages -/

section UnboundedL1Counterexample

private noncomputable def counterexampleFAdd (t : ℝ) : ℝ :=
  if |t| ≤ 1 then (if 0 ≤ t then 1 else -1) * |t| ^ (-(3 / 4 : ℝ)) else 0

private noncomputable def counterexamplePhiAdd (t : ℝ) : ℝ :=
  (if 0 ≤ t then 1 else -1) * Real.sqrt |t| * max 0 (min 1 (2 - |t|))

private lemma counterexampleFAdd_neg {t : ℝ} (ht : t ≠ 0) :
    counterexampleFAdd (-t) = -counterexampleFAdd t := by
  unfold counterexampleFAdd
  rw [abs_neg]
  split_ifs with h1 h2 h3
  · exfalso; exact ht (le_antisymm (by linarith) h3)
  · ring
  · ring
  · exfalso; linarith
  · ring

private lemma measurable_counterexampleFAdd : Measurable counterexampleFAdd := by
  unfold counterexampleFAdd
  have habs : Measurable (fun t : ℝ ↦ |t|) := continuous_abs.measurable
  refine Measurable.ite (measurableSet_le habs measurable_const) ?_ measurable_const
  refine Measurable.mul ?_ (habs.pow_const _)
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    measurable_const measurable_const

private lemma integrable_counterexampleFAdd : Integrable counterexampleFAdd volume := by
  have hint_pos : IntegrableOn (fun t : ℝ ↦ t ^ (-(3 / 4 : ℝ))) (Set.Ioc 0 1) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hint_pos_abs : IntegrableOn (fun t : ℝ ↦ |t| ^ (-(3 / 4 : ℝ))) (Set.Ioc 0 1) volume := by
    refine hint_pos.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    rw [abs_of_pos ht.1]
  have hint_neg_abs : IntegrableOn (fun t : ℝ ↦ |t| ^ (-(3 / 4 : ℝ))) (Set.Ioo (-1) 0) volume := by
    have hcomp : IntegrableOn (fun t : ℝ ↦ |-t| ^ (-(3 / 4 : ℝ))) (Set.Ioo (-1) 0) volume := by
      have h1 : IntegrableOn (fun t : ℝ ↦ |t| ^ (-(3 / 4 : ℝ))) (Set.Ioo 0 1) volume :=
        hint_pos_abs.mono_set Set.Ioo_subset_Ioc_self
      have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (-1) 0 := by
        ext t; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;>
          constructor <;> linarith
      rw [← hpre]
      exact h1.comp_neg
    simpa [abs_neg] using hcomp
  have hint_union :
      IntegrableOn (fun t : ℝ ↦ |t| ^ (-(3 / 4 : ℝ))) (Set.Ioo (-1) 0 ∪ Set.Ioc 0 1) volume :=
    hint_neg_abs.union hint_pos_abs
  have hIcc : IntegrableOn (fun t : ℝ ↦ |t| ^ (-(3 / 4 : ℝ))) (Set.Icc (-1) 1) volume := by
    refine hint_union.congr_set_ae ?_
    have hsub : (Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioc 0 1) ⊆ Set.Icc (-1) 1 := by
      rintro t (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
    have hdiff : Set.Icc (-1 : ℝ) 1 \ (Set.Ioo (-1) 0 ∪ Set.Ioc 0 1) ⊆ {-1, 0} := by
      rintro t ⟨⟨h1, h2⟩, hnot⟩
      simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ioc, not_or, not_and, not_lt, not_le] at hnot
      by_cases h0 : t ≤ 0
      · by_cases hEq0 : t = 0
        · right; exact hEq0
        · have ht0 : t < 0 := lt_of_le_of_ne h0 hEq0
          by_cases hEq1 : t = -1
          · left; exact hEq1
          · exfalso; exact (hnot.1 (lt_of_le_of_ne h1 (Ne.symm hEq1))).not_gt ht0
      · exfalso
        push Not at h0
        exact (hnot.2 h0).not_ge h2
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · exact measure_mono_null hdiff ((Set.toFinite ({(-1 : ℝ), 0} : Set ℝ)).measure_zero volume)
    · rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
  have hind : Integrable ((Set.Icc (-1 : ℝ) 1).indicator (fun t : ℝ ↦ |t| ^ (-(3 / 4 : ℝ))))
      volume :=
    (integrable_indicator_iff isClosed_Icc.measurableSet).mpr hIcc
  refine hind.mono measurable_counterexampleFAdd.aestronglyMeasurable
    (Filter.Eventually.of_forall ?_)
  intro t
  by_cases ht : |t| ≤ 1
  · have hmem : t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp ht
    rw [Set.indicator_of_mem hmem]
    unfold counterexampleFAdd
    simp only [ht, ↓reduceIte, Real.norm_eq_abs, abs_mul]
    have hsign : |if (0 : ℝ) ≤ t then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
    rw [hsign, one_mul]
  · have hnot : t ∉ Set.Icc (-1 : ℝ) 1 := fun h ↦ ht (abs_le.mpr h)
    rw [Set.indicator_of_notMem hnot]
    unfold counterexampleFAdd
    simp only [ht, ↓reduceIte, norm_zero, le_refl]

private lemma setIntegral_counterexampleFAdd_symm (r : ℝ) (hr : 0 < r) :
    ∫ t in Set.Ioo (-r) r, counterexampleFAdd t = 0 := by
  have h1 : ∫ t in Set.Ioo (-r) r, counterexampleFAdd t =
      ∫ t in (-r)..r, counterexampleFAdd t := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
  rw [h1]
  have hneg : ∫ t in (-r)..r, counterexampleFAdd (-t) =
      ∫ t in (-r)..r, counterexampleFAdd t := by
    simp [intervalIntegral.integral_comp_neg]
  have hae : (fun t ↦ counterexampleFAdd (-t)) =ᵐ[volume.restrict (Set.Ioc (-r) r)]
      (fun t ↦ -counterexampleFAdd t) := by
    have hzero : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume.restrict (Set.Ioc (-r) r)) := by
      rw [mem_ae_iff, compl_compl, Measure.restrict_apply (measurableSet_singleton 0)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton (0 : ℝ))
    filter_upwards [hzero] with t ht
    exact counterexampleFAdd_neg ht
  have heq : ∫ t in (-r)..r, counterexampleFAdd (-t) =
      -∫ t in (-r)..r, counterexampleFAdd t := by
    rw [intervalIntegral.integral_of_le (by linarith : -r ≤ r),
      intervalIntegral.integral_of_le (by linarith : -r ≤ r),
      integral_congr_ae hae, integral_neg]
  linarith

private lemma continuous_counterexamplePhiAdd : Continuous counterexamplePhiAdd := by
  have h1 : Continuous (fun t : ℝ ↦ (if 0 ≤ t then (1 : ℝ) else -1) * Real.sqrt |t|) := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : t = 0
    · subst ht
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε ^ 2, by positivity, fun x hx ↦ ?_⟩
      simp only [Real.dist_eq, abs_zero, Real.sqrt_zero, mul_zero, sub_zero] at hx ⊢
      rw [abs_mul]
      have hsign : |if (0 : ℝ) ≤ x then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
      rw [hsign, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc
        Real.sqrt |x| < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (abs_nonneg x) hx
        _ = ε := Real.sqrt_sq hε.le
    · rcases lt_or_gt_of_ne ht with hneg | hpos
      · have hev : (fun x : ℝ ↦ (if 0 ≤ x then (1 : ℝ) else -1) * Real.sqrt |x|) =ᶠ[𝓝 t]
            (fun x : ℝ ↦ (-1 : ℝ) * Real.sqrt |x|) := by
          filter_upwards [gt_mem_nhds hneg] with x hx
          simp [not_le.mpr hx]
        exact (Continuous.continuousAt (continuous_const.mul (continuous_abs.sqrt))).congr hev.symm
      · have hev : (fun x : ℝ ↦ (if 0 ≤ x then (1 : ℝ) else -1) * Real.sqrt |x|) =ᶠ[𝓝 t]
            (fun x : ℝ ↦ (1 : ℝ) * Real.sqrt |x|) := by
          filter_upwards [lt_mem_nhds hpos] with x hx
          simp [hx.le]
        exact (Continuous.continuousAt (continuous_const.mul (continuous_abs.sqrt))).congr hev.symm
  have h2 : Continuous (fun t : ℝ ↦ max (0 : ℝ) (min 1 (2 - |t|))) :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))
  exact h1.mul h2

private lemma hasCompactSupport_counterexamplePhiAdd :
    HasCompactSupport counterexamplePhiAdd := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) ?_
  intro t ht
  rw [Function.mem_support] at ht
  by_contra hnot
  apply ht
  have habs : 2 ≤ |t| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  unfold counterexamplePhiAdd
  have hmax : max (0 : ℝ) (min 1 (2 - |t|)) = 0 := by
    apply max_eq_left
    exact (min_le_right 1 (2 - |t|)).trans (by linarith)
  rw [hmax, mul_zero]

private lemma counterexample_prod_eq {t : ℝ} (ht0 : t ≠ 0) (ht1 : |t| ≤ 1) :
    counterexamplePhiAdd t * counterexampleFAdd t = |t| ^ (-(1 / 4 : ℝ)) := by
  unfold counterexamplePhiAdd counterexampleFAdd
  simp only [ht1, ↓reduceIte]
  have hmax : max (0 : ℝ) (min 1 (2 - |t|)) = 1 := by
    have hmin : min (1 : ℝ) (2 - |t|) = 1 := min_eq_left (by linarith)
    rw [hmin]
    norm_num
  rw [hmax, mul_one]
  have hsign2 : ((if (0 : ℝ) ≤ t then (1 : ℝ) else -1) *
      (if (0 : ℝ) ≤ t then (1 : ℝ) else -1)) = 1 := by
    split_ifs <;> norm_num
  have hpos : 0 < |t| := abs_pos.mpr ht0
  calc
    (if (0 : ℝ) ≤ t then (1 : ℝ) else -1) * Real.sqrt |t| *
        ((if (0 : ℝ) ≤ t then (1 : ℝ) else -1) * |t| ^ (-(3 / 4 : ℝ)))
        = ((if (0 : ℝ) ≤ t then (1 : ℝ) else -1) * (if (0 : ℝ) ≤ t then (1 : ℝ) else -1)) *
            (Real.sqrt |t| * |t| ^ (-(3 / 4 : ℝ))) := by ring
    _ = |t| ^ (1 / 2 : ℝ) * |t| ^ (-(3 / 4 : ℝ)) := by
        rw [hsign2, one_mul, Real.sqrt_eq_rpow]
    _ = |t| ^ ((1 / 2 : ℝ) + -(3 / 4 : ℝ)) := (Real.rpow_add hpos _ _).symm
    _ = |t| ^ (-(1 / 4 : ℝ)) := by norm_num

private lemma setIntegral_counterexample_prod (k : ℕ) :
    ∫ t in Set.Ioo (-(2⁻¹ : ℝ) ^ k) ((2⁻¹ : ℝ) ^ k),
      counterexamplePhiAdd t * counterexampleFAdd t =
      (8 / 3 : ℝ) * ((2⁻¹ : ℝ) ^ k) ^ (3 / 4 : ℝ) := by
  set r : ℝ := (2⁻¹ : ℝ) ^ k
  have hrpos : 0 < r := by positivity
  have hrle : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hae : (fun t : ℝ ↦ counterexamplePhiAdd t * counterexampleFAdd t) =ᵐ[
      volume.restrict (Set.Ioo (-r) r)] (fun t : ℝ ↦ |t| ^ (-(1 / 4 : ℝ))) := by
    have hzero : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume.restrict (Set.Ioo (-r) r)) := by
      rw [mem_ae_iff, compl_compl, Measure.restrict_apply (measurableSet_singleton 0)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton (0 : ℝ))
    have hmem : Set.Ioo (-r) r ∈ ae (volume.restrict (Set.Ioo (-r) r)) :=
      ae_restrict_mem isOpen_Ioo.measurableSet
    filter_upwards [hzero, hmem] with t ht0 htIoo
    have habs : |t| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [htIoo.1], by linarith [htIoo.2]⟩
    exact counterexample_prod_eq ht0 habs
  rw [integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ |t| ^ (-(1 / 4 : ℝ))) volume 0 r := by
    have h0 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 4 : ℝ))) volume 0 r :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    refine h0.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hrpos.le] at ht
    rw [abs_of_nonneg ht.1.le]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ |t| ^ (-(1 / 4 : ℝ))) volume (-r) 0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -r ≤ 0)]
    have hpos_on : IntegrableOn (fun t : ℝ ↦ |t| ^ (-(1 / 4 : ℝ))) (Set.Ioo 0 r) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hrpos.le).mp hint2).mono_set
        Set.Ioo_subset_Ioc_self
    have hneg_set : -(Set.Ioo (0 : ℝ) r) = Set.Ioo (-r) 0 := by
      ext t
      simp only [Set.mem_neg, Set.mem_Ioo]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hIoo : IntegrableOn (fun t : ℝ ↦ |t| ^ (-(1 / 4 : ℝ))) (Set.Ioo (-r) 0) volume := by
      have hcomp := hpos_on.comp_neg
      rw [hneg_set] at hcomp
      simpa [abs_neg] using hcomp
    exact hIoo.congr_set_ae Ioo_ae_eq_Ioc.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hpos_int : ∫ t in (0 : ℝ)..r, |t| ^ (-(1 / 4 : ℝ)) = (4 / 3 : ℝ) * r ^ (3 / 4 : ℝ) := by
    have hcongr : ∫ t in (0 : ℝ)..r, |t| ^ (-(1 / 4 : ℝ)) =
        ∫ t in (0 : ℝ)..r, t ^ (-(1 / 4 : ℝ)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hrpos.le] at ht
      rw [abs_of_nonneg ht.1]
    rw [hcongr, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 4 : ℝ)))]
    norm_num
    ring
  have hneg_int : ∫ t in (-r)..(0 : ℝ), |t| ^ (-(1 / 4 : ℝ)) = (4 / 3 : ℝ) * r ^ (3 / 4 : ℝ) := by
    have hsub : ∫ t in (-r)..(0 : ℝ), |t| ^ (-(1 / 4 : ℝ)) =
        ∫ t in (0 : ℝ)..r, |t| ^ (-(1 / 4 : ℝ)) := by
      have h := intervalIntegral.integral_comp_neg (a := 0) (b := r)
        (fun t : ℝ ↦ |t| ^ (-(1 / 4 : ℝ)))
      simpa [abs_neg] using h.symm
    exact hsub.trans hpos_int
  rw [hneg_int, hpos_int]
  ring

/-- Sharpness counterexample for pointwise multiplication by compactly supported continuous
functions: there exist `f ∈ L¹(Multiplicative ℝ)` and `φ ∈ C_c(Multiplicative ℝ)` such that the
Haar averages of `f` at `1` converge to `0`, yet the Haar averages of `φ * f` at `1` diverge. -/
theorem exists_integrable_continuous_hasCompactSupport_tendsto_zero_not_tendsto_mul :
    ∃ (f φ : Multiplicative ℝ → ℝ),
      Integrable f mulRealHaar ∧
      Continuous φ ∧
      HasCompactSupport φ ∧
      Tendsto (fun k ↦ haarAverage mulRealHaar dyadicMulRealU k f 1) atTop (𝓝 0) ∧
      ¬ ∃ L : ℝ, Tendsto (fun k ↦ haarAverage mulRealHaar dyadicMulRealU k (fun y ↦ φ y * f y) 1)
          atTop (𝓝 L) := by
  let f : Multiplicative ℝ → ℝ := fun z ↦ counterexampleFAdd (Multiplicative.toAdd z)
  let φ : Multiplicative ℝ → ℝ := fun z ↦ counterexamplePhiAdd (Multiplicative.toAdd z)
  refine ⟨f, φ, ?_, ?_, ?_, ?_, ?_⟩
  · change Integrable f (Measure.map (ofAddMeasurableEquiv ℝ) volume)
    rw [integrable_map_equiv]
    exact integrable_counterexampleFAdd
  · exact continuous_counterexamplePhiAdd.comp continuous_toAdd
  · exact hasCompactSupport_counterexamplePhiAdd.comp_homeomorph Homeomorph.ofAdd.symm
  · have hzero : (fun k ↦ haarAverage mulRealHaar dyadicMulRealU k f 1) = fun _ ↦ (0 : ℝ) := by
      ext k
      rw [← ofAdd_zero, haarAverage_dyadicMulReal_eq]
      simp only [zero_sub, zero_add, f, toAdd_ofAdd, smul_eq_mul]
      rw [setIntegral_counterexampleFAdd_symm _ (by positivity), mul_zero]
    rw [hzero]
    exact tendsto_const_nhds
  · rintro ⟨L, hL⟩
    have hformula : ∀ k : ℕ,
        haarAverage mulRealHaar dyadicMulRealU k (fun y ↦ φ y * f y) 1 =
          (4 / 3 : ℝ) * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ k := by
      intro k
      rw [← ofAdd_zero, haarAverage_dyadicMulReal_eq]
      simp only [zero_sub, zero_add, φ, f, toAdd_ofAdd, smul_eq_mul]
      rw [setIntegral_counterexample_prod k]
      have hpow1 : ((2⁻¹ : ℝ) ^ k) ^ (3 / 4 : ℝ) = ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ k := by
        rw [← Real.rpow_natCast (2⁻¹ : ℝ) k, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-(3 / 4 : ℝ))) k, ← Real.rpow_mul (by norm_num),
          Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        congr 1
        ring
      have hpow2 : ((2⁻¹ : ℝ) ^ k)⁻¹ = (2 : ℝ) ^ k := by
        rw [inv_pow, inv_inv]
      have hpow3 : (2 : ℝ) ^ k * ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ k =
          ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ k := by
        rw [← mul_pow]
        congr 1
        calc
          (2 : ℝ) * (2 : ℝ) ^ (-(3 / 4 : ℝ))
              = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by simp
          _ = (2 : ℝ) ^ ((1 : ℝ) + -(3 / 4 : ℝ)) := (Real.rpow_add (by norm_num) _ _).symm
          _ = (2 : ℝ) ^ (1 / 4 : ℝ) := by norm_num
      calc
        (2 * (2⁻¹ : ℝ) ^ k)⁻¹ * ((8 / 3 : ℝ) * ((2⁻¹ : ℝ) ^ k) ^ (3 / 4 : ℝ))
            = (4 / 3 : ℝ) * (((2⁻¹ : ℝ) ^ k)⁻¹ * ((2⁻¹ : ℝ) ^ k) ^ (3 / 4 : ℝ)) := by ring
        _ = (4 / 3 : ℝ) * ((2 : ℝ) ^ k * ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ k) := by
            rw [hpow1, hpow2]
        _ = (4 / 3 : ℝ) * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ k := by rw [hpow3]
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (1 / 4 : ℝ) :=
      Real.one_lt_rpow (by norm_num) (by norm_num)
    have hdiv : Tendsto (fun k : ℕ ↦ (4 / 3 : ℝ) * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ k) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop_atTop_of_one_lt hgt)
    have hdiv' : Tendsto (fun k ↦ haarAverage mulRealHaar dyadicMulRealU k (fun y ↦ φ y * f y) 1)
        atTop atTop := by
      simpa only [hformula] using hdiv
    exact not_tendsto_nhds_of_tendsto_atTop hdiv' L hL

end UnboundedL1Counterexample

end MeasureTheory
