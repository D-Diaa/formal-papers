module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeTruncation
public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Stage 2 Block-Sparse Mixture Decomposition

This module builds on `EdgeTruncation` to complete the Stage 1 marginal moment bounds and the
Stage 2 block-sparse graph & Fubini mixture decomposition for complex Hermitian asymptotic Wigner
matrices with `4 + ε` moments:

1. **Stage 1 coordinate marginals** (`coordLawStage1`): exact product pushforward
   `P.map (centeredStage1 ε P H) = (Measure.pi (coordLawStage1 ε P H)).map hermOfCoord`, support
   bound `|x| ≤ 2 τ₁`, zero mean, `4 + min ε 1` moment bound `≤ 32 (M + 1) N^{-(4+ε₀)/2}`, and
   variance preservation.
2. **Stage 2 graph & block partition** (`stage2Cutoff`, `offAdj`, `twoStepAdj`, `comp`,
   `blockCoords`, `GoodGraph`): proves that whenever `GoodGraph N ε T` holds, `twoStepAdj T` is an
   equivalence relation whose blocks `comp T i` have size `≤ 3`, with `T ⊆ blockCoords T`,
   `(blockCoords T).card ≤ 6 |T_off| + |T_diag|`, and deterministic operator-norm control on the
   block-diagonal large matrix `B`.
3. **Exact Fubini mixture split** (`mixWeight`, `blockMeasure`, `smallComplMeasure`): splits
   `Measure.pi (coordLawStage1 ε P H)` into an exact finite mixture over `T` with independent
   `(blockMeasure, smallComplMeasure)` factorization and Stage 2 `smallCond` moment bounds.
-/

noncomputable section

open Complex Finset Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal BigOperators Matrix.Norms.L2Operator

namespace ProbabilityTheory

public section

/-! ### Elementary `L^1`–`L^r` Jensen bound via weighted AM–GM -/

/-- For any probability measure `P`, nonnegative integrable `f`, and `1 ≤ r`,
`(∫ f ∂P)^r ≤ ∫ f^r ∂P`. -/
theorem integral_rpow_le_integral_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {r : ℝ} (hr : 1 ≤ r)
    (hf : ∀ ω, 0 ≤ f ω) (hf1 : Integrable f P) (hfr : Integrable (fun ω ↦ f ω ^ r) P) :
    (∫ ω, f ω ∂P) ^ r ≤ ∫ ω, f ω ^ r ∂P := by
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  set μ := ∫ ω, f ω ∂P
  have hμ0 : 0 ≤ μ := integral_nonneg hf
  rcases eq_or_lt_of_le hμ0 with hμz | hμpos
  · rw [← hμz, Real.zero_rpow hrpos.ne']
    exact integral_nonneg fun ω ↦ Real.rpow_nonneg (hf ω) r
  · have hpw (ω : Ω) : f ω / μ ≤ (1 / r) * (f ω / μ) ^ r + (1 - 1 / r) := by
      have ht : 0 ≤ f ω / μ := div_nonneg (hf ω) hμpos.le
      have hw1 : 0 ≤ 1 / r := by positivity
      have hw2 : 0 ≤ 1 - 1 / r := by
        rw [sub_nonneg, div_le_one hrpos]; exact hr
      have hsum : 1 / r + (1 - 1 / r) = 1 := by ring
      have ham := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
        (Real.rpow_nonneg ht r) zero_le_one hsum
      have hlhs : ((f ω / μ) ^ r) ^ (1 / r) * (1 : ℝ) ^ (1 - 1 / r) = f ω / μ := by
        rw [Real.one_rpow, mul_one, ← Real.rpow_mul ht, mul_one_div_cancel hrpos.ne',
          Real.rpow_one]
      rw [hlhs, mul_one] at ham
      exact ham
    have hint_rhs : Integrable (fun ω ↦ (1 / r) * (f ω / μ) ^ r + (1 - 1 / r)) P := by
      have hdiv : (fun ω ↦ (1 / r) * (f ω / μ) ^ r + (1 - 1 / r)) =
          fun ω ↦ (1 / r) * (f ω ^ r / μ ^ r) + (1 - 1 / r) := by
        funext ω; rw [Real.div_rpow (hf ω) hμpos.le r]
      rw [hdiv]
      exact ((hfr.div_const (μ ^ r)).const_mul (1 / r)).add (integrable_const _)
    have hint_eq := integral_mono (hf1.div_const μ) hint_rhs hpw
    rw [integral_div] at hint_eq
    have hdiv_one : μ / μ = 1 := div_self hμpos.ne'
    rw [hdiv_one] at hint_eq
    have hdiv_r : ∫ ω, ((1 / r) * (f ω / μ) ^ r + (1 - 1 / r)) ∂P =
        (1 / r) * ((∫ ω, f ω ^ r ∂P) / μ ^ r) + (1 - 1 / r) := by
      have hfun : (fun ω ↦ (1 / r) * (f ω / μ) ^ r + (1 - 1 / r)) =
          fun ω ↦ (1 / r) * (f ω ^ r / μ ^ r) + (1 - 1 / r) := by
        funext ω; rw [Real.div_rpow (hf ω) hμpos.le r]
      rw [hfun, integral_add ((hfr.div_const _).const_mul _) (integrable_const _),
        integral_const_mul, integral_div, integral_const]
      simp
    rw [hdiv_r] at hint_eq
    have h1 : 1 ≤ (∫ ω, f ω ^ r ∂P) / μ ^ r := by
      have hpos : 0 < 1 / r := by positivity
      nlinarith
    exact (one_le_div (Real.rpow_pos_of_pos hμpos r)).mp h1

/-! ### Section 1: Stage 1 centered coordinate marginals -/

/-- Marginal probability law of the `p`-th real coordinate of `centeredStage1 ε P H`. -/
def coordLawStage1 {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (ε : ℝ) (P : Measure Ω)
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (p : Fin N × Fin N) : Measure ℝ :=
  P.map (fun ω ↦ gueHCoord (centeredStage1 ε P H ω) p)

/-- Definitional expansion of `coordLawStage1`. -/
theorem coordLawStage1_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (ε : ℝ) (P : Measure Ω)
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (p : Fin N × Fin N) :
    coordLawStage1 ε P H p = P.map (fun ω ↦ gueHCoord (centeredStage1 ε P H ω) p) := by rfl

/-- Explicit coordinate formula for `centeredStage1`: each real coordinate is the centered hard
truncation of the corresponding real coordinate of `H`. -/
@[simp] theorem hermCoord_centeredStage1 {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (ε : ℝ)
    (P : Measure Ω) (H : Ω → Matrix (Fin N) (Fin N) ℂ) (ω : Ω) (p : Fin N × Fin N) :
    gueHCoord (centeredStage1 ε P H ω) p =
      truncReal (stage1Cutoff N ε p) (gueHCoord (H ω) p) - stage1MeanCoord ε P H p := by
  rw [centeredStage1_def, truncStage1_def, stage1Mean_def, ← hermOfCoord_sub,
    hermCoord_hermOfCoord, Pi.sub_apply, gueTCoord_def]

/-- Each coordinate of `centeredStage1` is measurable. -/
theorem measurable_hermCoord_centeredStage1 {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (ε : ℝ)
    (P : Measure Ω) {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hm : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j) (p : Fin N × Fin N) :
    Measurable (fun ω ↦ gueHCoord (centeredStage1 ε P H ω) p) := by
  have heq : (fun ω ↦ gueHCoord (centeredStage1 ε P H ω) p) =
      fun ω ↦ truncReal (stage1Cutoff N ε p) (gueHCoord (H ω) p) - stage1MeanCoord ε P H p :=
    funext fun ω ↦ hermCoord_centeredStage1 ε P H ω p
  rw [heq]
  exact ((measurable_truncReal _).comp (measurable_gueHCoord hm p)).sub measurable_const

/-- Each Stage 1 marginal `coordLawStage1 ε P H p` is a probability measure. -/
theorem isProbabilityMeasure_coordLawStage1 {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (ε : ℝ)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (p : Fin N × Fin N) :
    IsProbabilityMeasure (coordLawStage1 ε P H p) := by
  have hm := ((isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW).2.2.2.2.1
  refine ⟨?_⟩
  rw [coordLawStage1,
    Measure.map_apply (measurable_hermCoord_centeredStage1 ε P hm p) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- The real coordinates of `centeredStage1` are mutually independent (`iIndepFun`). -/
theorem iIndepFun_hermCoord_centeredStage1 {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (ε : ℝ)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hsym : IsComplexHermitianEnsemble H P) :
    iIndepFun (fun p : Fin N × Fin N ↦ fun ω ↦ gueHCoord (centeredStage1 ε P H ω) p) P := by
  have hind := iIndepFun_hermCoord hW hsym
  let g : Fin N × Fin N → ℝ → ℝ :=
    fun p x ↦ truncReal (stage1Cutoff N ε p) x - stage1MeanCoord ε P H p
  have hgm (p : Fin N × Fin N) : Measurable (g p) :=
    (measurable_truncReal _).sub measurable_const
  have hcomp := hind.comp g hgm
  refine hcomp.congr fun p ↦ Filter.Eventually.of_forall fun ω ↦ ?_
  exact (hermCoord_centeredStage1 ε P H ω p).symm

/-- Exact law pushforward of `centeredStage1` as the product measure of `coordLawStage1`. -/
theorem map_centeredStage1_eq_map_pi {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (ε : ℝ)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hsym : IsComplexHermitianEnsemble H P) :
    P.map (centeredStage1 ε P H) = (Measure.pi (coordLawStage1 ε P H)).map hermOfCoord := by
  have hm := ((isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW).2.2.2.2.1
  have hind := iIndepFun_hermCoord_centeredStage1 ε hW hsym
  have hpi : P.map (fun ω p ↦ gueHCoord (centeredStage1 ε P H ω) p) =
      Measure.pi (coordLawStage1 ε P H) :=
    (iIndepFun_iff_map_fun_eq_pi_map
      (fun p ↦ (measurable_hermCoord_centeredStage1 ε P hm p).aemeasurable)).mp hind
  have hmg : Measurable (fun ω (p : Fin N × Fin N) ↦ gueHCoord (centeredStage1 ε P H ω) p) :=
    measurable_pi_iff.mpr fun p ↦ measurable_hermCoord_centeredStage1 ε P hm p
  have hcomp : (hermOfCoord ∘ fun ω p ↦ gueHCoord (centeredStage1 ε P H ω) p) =
      centeredStage1 ε P H := by
    funext ω
    exact hermOfCoord_hermCoord (isHermitian_centeredStage1 ε P H ω)
  rw [← hpi, Measure.map_map (measurable_hermOfCoord N) hmg, hcomp]

/-- Pointwise bound on every coordinate of `centeredStage1`: `|x| ≤ 2 * stage1Cutoff N ε p`. -/
theorem abs_hermCoord_centeredStage1_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    (ε : ℝ) {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    (ω : Ω) (p : Fin N × Fin N) :
    |gueHCoord (centeredStage1 ε P H ω) p| ≤ 2 * stage1Cutoff N ε p := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hτ : 0 ≤ stage1Cutoff N ε p := by
    rw [stage1Cutoff_def]; split_ifs <;> exact Real.rpow_nonneg hNpos.le _
  rw [hermCoord_centeredStage1]
  have h1 : |truncReal (stage1Cutoff N ε p) (gueHCoord (H ω) p)| ≤ stage1Cutoff N ε p :=
    abs_truncReal_le hτ _
  have h2 : |stage1MeanCoord ε P H p| ≤ stage1Cutoff N ε p := by
    rw [stage1MeanCoord_def]
    calc |∫ ω', truncReal (stage1Cutoff N ε p) (gueHCoord (H ω') p) ∂P|
        ≤ ∫ ω', |truncReal (stage1Cutoff N ε p) (gueHCoord (H ω') p)| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ω', stage1Cutoff N ε p ∂P := by
          by_cases hint : Integrable
              (fun ω' ↦ |truncReal (stage1Cutoff N ε p) (gueHCoord (H ω') p)|) P
          · exact integral_mono hint (integrable_const _) fun ω' ↦ abs_truncReal_le hτ _
          · rw [integral_undef hint, integral_const]; simp [hτ]
      _ = stage1Cutoff N ε p := by simp
  calc |truncReal (stage1Cutoff N ε p) (gueHCoord (H ω) p) - stage1MeanCoord ε P H p|
      ≤ |truncReal (stage1Cutoff N ε p) (gueHCoord (H ω) p)| + |stage1MeanCoord ε P H p| :=
        abs_sub _ _
    _ ≤ 2 * stage1Cutoff N ε p := by linarith

/-- Almost-everywhere support bound for `coordLawStage1`: `|x| ≤ 2 * stage1Cutoff N ε p`. -/
theorem ae_abs_le_coordLawStage1 {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    (ε : ℝ) {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (p : Fin N × Fin N) :
    ∀ᵐ x ∂(coordLawStage1 ε P H p), |x| ≤ 2 * stage1Cutoff N ε p := by
  have hm := ((isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW).2.2.2.2.1
  have hmeas := measurable_hermCoord_centeredStage1 ε P hm p
  rw [coordLawStage1, ae_map_iff hmeas.aemeasurable
    (measurableSet_le continuous_abs.measurable measurable_const)]
  exact Filter.Eventually.of_forall fun ω ↦ abs_hermCoord_centeredStage1_le hN ε ω p

/-- Every Stage 1 centered coordinate has integrable identity and mean `0`. -/
theorem integral_coordLawStage1_eq_zero {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    (ε : ℝ) {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (p : Fin N × Fin N) :
    Integrable (fun x : ℝ ↦ x) (coordLawStage1 ε P H p) ∧
    ∫ x : ℝ, x ∂(coordLawStage1 ε P H p) = 0 := by
  have hm := ((isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW).2.2.2.2.1
  have hmeas := measurable_hermCoord_centeredStage1 ε P hm p
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hτ : 0 ≤ stage1Cutoff N ε p := by
    rw [stage1Cutoff_def]; split_ifs <;> exact Real.rpow_nonneg hNpos.le _
  have hfin : IsFiniteMeasure (coordLawStage1 ε P H p) :=
    ⟨by rw [(isProbabilityMeasure_coordLawStage1 ε hW p).measure_univ]; exact ENNReal.one_lt_top⟩
  have hint_t : Integrable (fun ω ↦ truncReal (stage1Cutoff N ε p) (gueHCoord (H ω) p)) P :=
    Integrable.of_bound
      ((measurable_truncReal _).comp (measurable_gueHCoord hm p)).aestronglyMeasurable
      (stage1Cutoff N ε p) (Filter.Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_truncReal_le hτ (gueHCoord (H ω) p))
  have hid : AEStronglyMeasurable (fun x : ℝ ↦ x) (coordLawStage1 ε P H p) :=
    aestronglyMeasurable_id
  have hint_id : Integrable (fun x : ℝ ↦ x) (coordLawStage1 ε P H p) := by
    refine @Integrable.of_bound _ _ _ _ _ hfin _ hid (2 * stage1Cutoff N ε p) ?_
    filter_upwards [ae_abs_le_coordLawStage1 hN ε hW p] with x hx
    simpa [Real.norm_eq_abs] using hx
  refine ⟨hint_id, ?_⟩
  rw [coordLawStage1, integral_map hmeas.aemeasurable hid]
  simp_rw [hermCoord_centeredStage1]
  rw [integral_sub hint_t (integrable_const _), integral_const]
  simp [stage1MeanCoord_def]

/-- Stage 1 `(4 + min ε 1)`-th moment bound under `coordLawStage1`. -/
theorem integral_abs_rpow_coordLawStage1_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hmem : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M) (p : Fin N × Fin N) :
    Integrable (fun x : ℝ ↦ |x| ^ (4 + min ε 1)) (coordLawStage1 ε P H p) ∧
    ∫ x : ℝ, |x| ^ (4 + min ε 1) ∂(coordLawStage1 ε P H p) ≤
      32 * (M + 1) * (N : ℝ) ^ (-(4 + min ε 1) / 2) := by
  set ε₀ := min ε 1
  set r := 4 + ε₀
  have hε₀ : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le : ε₀ ≤ 1 := min_le_right ε 1
  have hr1 : 1 ≤ r := by linarith
  have hr5 : r ≤ 5 := by linarith
  have hm := ((isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW).2.2.2.2.1
  have hmeas := measurable_hermCoord_centeredStage1 ε P hm p
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hτ : 0 ≤ stage1Cutoff N ε p := by
    rw [stage1Cutoff_def]; split_ifs <;> exact Real.rpow_nonneg hNpos.le _
  have hfin : IsFiniteMeasure (coordLawStage1 ε P H p) :=
    ⟨by rw [(isProbabilityMeasure_coordLawStage1 ε hW p).measure_univ]; exact ENNReal.one_lt_top⟩
  have hint_r : Integrable (fun x : ℝ ↦ |x| ^ r) (coordLawStage1 ε P H p) := by
    refine @Integrable.of_bound _ _ _ _ _ hfin _
      ((continuous_abs.measurable.pow_const r).aestronglyMeasurable)
      ((2 * stage1Cutoff N ε p) ^ r) ?_
    filter_upwards [ae_abs_le_coordLawStage1 hN ε hW p] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
    exact Real.rpow_le_rpow (abs_nonneg _) hx (by linarith)
  refine ⟨hint_r, ?_⟩
  rw [coordLawStage1, integral_map hmeas.aemeasurable
    (continuous_abs.measurable.pow_const r).aestronglyMeasurable]
  simp_rw [hermCoord_centeredStage1]
  set X₁ : Ω → ℝ := fun ω ↦ truncReal (stage1Cutoff N ε p) (gueHCoord (H ω) p)
  set m : ℝ := stage1MeanCoord ε P H p
  have hX₁_meas : Measurable X₁ := (measurable_truncReal _).comp (measurable_gueHCoord hm p)
  have hX₁_abs_int : Integrable (fun ω ↦ |X₁ ω|) P :=
    Integrable.of_bound (continuous_abs.measurable.comp hX₁_meas).aestronglyMeasurable
      (stage1Cutoff N ε p) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact abs_truncReal_le hτ _)
  have hX₁_r_int : Integrable (fun ω ↦ |X₁ ω| ^ r) P :=
    Integrable.of_bound ((continuous_abs.measurable.comp hX₁_meas).pow_const r).aestronglyMeasurable
      (stage1Cutoff N ε p ^ r) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
        exact Real.rpow_le_rpow (abs_nonneg _) (abs_truncReal_le hτ _) (by linarith))
  have hX₁_sub_int : Integrable (fun ω ↦ |X₁ ω - m| ^ r) P :=
    Integrable.of_bound
      ((continuous_abs.measurable.comp
        (hX₁_meas.sub measurable_const)).pow_const r).aestronglyMeasurable
      ((2 * stage1Cutoff N ε p) ^ r) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
        have hb : |X₁ ω - m| ≤ 2 * stage1Cutoff N ε p := by
          simpa only [X₁, m, hermCoord_centeredStage1] using
            abs_hermCoord_centeredStage1_le hN ε ω p
        exact Real.rpow_le_rpow (abs_nonneg _) hb (by linarith))
  have hm_le : |m| ^ r ≤ ∫ ω, |X₁ ω| ^ r ∂P := by
    have h1 : |m| ≤ ∫ ω, |X₁ ω| ∂P := by
      rw [show m = ∫ ω, X₁ ω ∂P from stage1MeanCoord_def ε P H p]
      exact abs_integral_le_integral_abs
    calc |m| ^ r ≤ (∫ ω, |X₁ ω| ∂P) ^ r := Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
      _ ≤ ∫ ω, |X₁ ω| ^ r ∂P :=
          integral_rpow_le_integral_rpow hr1 (fun _ ↦ abs_nonneg _) hX₁_abs_int hX₁_r_int
  have ⟨hint_orig, hmom_orig⟩ := integral_abs_hermCoord_rpow_le hN hε hW hmem hmom p
  have hX₁_le_orig : ∫ ω, |X₁ ω| ^ r ∂P ≤ ∫ ω, |gueHCoord (H ω) p| ^ r ∂P :=
    integral_mono hX₁_r_int hint_orig fun ω ↦
      Real.rpow_le_rpow (abs_nonneg _) (abs_truncReal_le_abs _ _) (by linarith)
  have hpw_sharp (ω : Ω) : |X₁ ω - m| ^ r ≤ (2 : ℝ) ^ (r - 1) * (|X₁ ω| ^ r + |m| ^ r) := by
    have hhalf : ((|X₁ ω| + |m|) / 2) ^ r ≤ (|X₁ ω| ^ r + |m| ^ r) / 2 := by
      have hconv := convexOn_rpow hr1
      have h := hconv.2 (Set.mem_Ici.mpr (abs_nonneg (X₁ ω))) (Set.mem_Ici.mpr (abs_nonneg m))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa only [smul_eq_mul, div_eq_inv_mul, one_div] using by
        convert h using 1 <;> ring_nf
    have hscale : |X₁ ω - m| ^ r ≤ (2 * ((|X₁ ω| + |m|) / 2)) ^ r := by
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith)
      have := abs_sub (X₁ ω) m; linarith
    calc |X₁ ω - m| ^ r ≤ (2 * ((|X₁ ω| + |m|) / 2)) ^ r := hscale
      _ = (2 : ℝ) ^ r * ((|X₁ ω| + |m|) / 2) ^ r :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ (2 : ℝ) ^ r * ((|X₁ ω| ^ r + |m| ^ r) / 2) :=
          mul_le_mul_of_nonneg_left hhalf (Real.rpow_nonneg (by norm_num) r)
      _ = (2 : ℝ) ^ (r - 1) * (|X₁ ω| ^ r + |m| ^ r) := by
          rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring
  have h2rm1 : (2 : ℝ) ^ (r - 1) ≤ 16 := by
    have h1 : (2 : ℝ) ^ (r - 1) ≤ (2 : ℝ) ^ (4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
    linarith
  have hnn_int : 0 ≤ ∫ ω, |X₁ ω| ^ r ∂P :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r
  calc ∫ ω, |X₁ ω - m| ^ r ∂P
      ≤ ∫ ω, (2 : ℝ) ^ (r - 1) * (|X₁ ω| ^ r + |m| ^ r) ∂P :=
        integral_mono hX₁_sub_int ((hX₁_r_int.add (integrable_const _)).const_mul _) hpw_sharp
    _ = (2 : ℝ) ^ (r - 1) * ((∫ ω, |X₁ ω| ^ r ∂P) + |m| ^ r) := by
        rw [integral_const_mul, integral_add hX₁_r_int (integrable_const _), integral_const]; simp
    _ ≤ (2 : ℝ) ^ (r - 1) * (2 * ∫ ω, |X₁ ω| ^ r ∂P) := by
        gcongr; linarith
    _ ≤ 16 * (2 * ∫ ω, |X₁ ω| ^ r ∂P) := by nlinarith
    _ = 32 * ∫ ω, |X₁ ω| ^ r ∂P := by ring
    _ ≤ 32 * ∫ ω, |gueHCoord (H ω) p| ^ r ∂P := by linarith
    _ ≤ 32 * ((M + 1) * (N : ℝ) ^ (-r / 2)) := by linarith
    _ = 32 * (M + 1) * (N : ℝ) ^ (-r / 2) := by ring

/-- Stage 1 variance preservation: truncation and recentering change each coordinate's second moment
by at most `2 (M + 1)^2 N^{-3/2 - ε₀/8}` on the diagonal and `2 (M + 1)^2 N^{-2 - ε₀/4}` off the
diagonal. -/
theorem integral_sq_coordLawStage1_sub_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hmem : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M) (p : Fin N × Fin N) :
    Integrable (fun x : ℝ ↦ x ^ 2) (coordLawStage1 ε P H p) ∧
    0 ≤ (∫ ω, gueHCoord (H ω) p ^ 2 ∂P) - (∫ x : ℝ, x ^ 2 ∂(coordLawStage1 ε P H p)) ∧
    (∫ ω, gueHCoord (H ω) p ^ 2 ∂P) - (∫ x : ℝ, x ^ 2 ∂(coordLawStage1 ε P H p)) ≤
      if p.1 = p.2 then 2 * (M + 1) ^ 2 * (N : ℝ) ^ (-(3 : ℝ) / 2 - (min ε 1) / 8)
      else 2 * (M + 1) ^ 2 * (N : ℝ) ^ (-(2 : ℝ) - (min ε 1) / 4) := by
  set ε₀ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le : ε₀ ≤ 1 := min_le_right ε 1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hW' := (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have hm := hW'.2.2.2.2.1
  have hmeas := measurable_hermCoord_centeredStage1 ε P hm p
  have hτ_pos : 0 < stage1Cutoff N ε p := by
    rw [stage1Cutoff_def]; split_ifs <;> exact Real.rpow_pos_of_pos hNpos _
  have hfin : IsFiniteMeasure (coordLawStage1 ε P H p) :=
    ⟨by rw [(isProbabilityMeasure_coordLawStage1 ε hW p).measure_univ]; exact ENNReal.one_lt_top⟩
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) (coordLawStage1 ε P H p) := by
    refine @Integrable.of_bound _ _ _ _ _ hfin _ (continuous_pow 2).measurable.aestronglyMeasurable
      ((2 * stage1Cutoff N ε p) ^ 2) ?_
    filter_upwards [ae_abs_le_coordLawStage1 hN ε hW p] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg x), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  refine ⟨hint_sq, ?_⟩
  rw [coordLawStage1,
    integral_map hmeas.aemeasurable (continuous_pow 2).measurable.aestronglyMeasurable]
  simp_rw [hermCoord_centeredStage1]
  set X₁ : Ω → ℝ := fun ω ↦ truncReal (stage1Cutoff N ε p) (gueHCoord (H ω) p)
  set m : ℝ := stage1MeanCoord ε P H p
  have hX₁_meas : Measurable X₁ := (measurable_truncReal _).comp (measurable_gueHCoord hm p)
  have hX₁_int : Integrable X₁ P :=
    Integrable.of_bound hX₁_meas.aestronglyMeasurable (stage1Cutoff N ε p)
      (Filter.Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_truncReal_le hτ_pos.le _)
  have hX₁_sq_int : Integrable (fun ω ↦ X₁ ω ^ 2) P :=
    Integrable.of_bound (hX₁_meas.pow_const 2).aestronglyMeasurable (stage1Cutoff N ε p ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncReal_le hτ_pos.le _) 2)
  have hvar_eq : ∫ ω, (X₁ ω - m) ^ 2 ∂P = (∫ ω, X₁ ω ^ 2 ∂P) - m ^ 2 := by
    have hexp : (fun ω ↦ (X₁ ω - m) ^ 2) = fun ω ↦ (X₁ ω ^ 2 - (2 * m) * X₁ ω) + m ^ 2 := by
      funext ω; ring
    have hlin_int : Integrable (fun ω ↦ (2 * m) * X₁ ω) P := hX₁_int.const_mul (2 * m)
    have hdiff_int : Integrable (fun ω ↦ X₁ ω ^ 2 - (2 * m) * X₁ ω) P := hX₁_sq_int.sub hlin_int
    rw [hexp, integral_add hdiff_int (integrable_const (m ^ 2)),
      integral_sub hX₁_sq_int hlin_int, integral_const_mul, integral_const]
    have hm_def : ∫ ω, X₁ ω ∂P = m := (stage1MeanCoord_def ε P H p).symm
    rw [hm_def]; simp; ring
  rw [hvar_eq]
  have hX2 : Integrable (fun ω ↦ gueHCoord (H ω) p ^ 2) P := by
    have h2 : ∀ i j, MemLp (fun ω ↦ H ω i j) 2 P := hW'.2.2.2.2.2.2.1
    rw [show (fun ω ↦ gueHCoord (H ω) p ^ 2) = fun ω ↦
        (if p.1 ≤ p.2 then (H ω p.1 p.2).re else (H ω p.2 p.1).im) ^ 2 from
      funext fun ω ↦ by rw [gueHCoord_def]]
    split_ifs
    · exact (Complex.reCLM.comp_memLp' (h2 p.1 p.2)).integrable_sq
    · exact (Complex.imCLM.comp_memLp' (h2 p.2 p.1)).integrable_sq
  have ⟨hint_r, hmom_r⟩ := integral_abs_hermCoord_rpow_le hN hε hW hmem hmom p
  have hdrop := integral_truncReal_sq_sub_le hτ_pos (by linarith : (2 : ℝ) ≤ 4 + ε₀)
    (measurable_gueHCoord hm p) hX2 hint_r
  have hm_bd := abs_stage1MeanCoord_le hN hε hM hW hmem hmom p
  have hdiff_eq : (∫ ω, gueHCoord (H ω) p ^ 2 ∂P) - ((∫ ω, X₁ ω ^ 2 ∂P) - m ^ 2) =
      ((∫ ω, gueHCoord (H ω) p ^ 2 ∂P) - ∫ ω, X₁ ω ^ 2 ∂P) + m ^ 2 := by ring
  rw [hdiff_eq]
  refine ⟨add_nonneg hdrop.1 (sq_nonneg m), ?_⟩
  have hdrop_le : (∫ ω, gueHCoord (H ω) p ^ 2 ∂P) - ∫ ω, X₁ ω ^ 2 ∂P ≤
      ((M + 1) * (N : ℝ) ^ (-(4 + ε₀) / 2)) / (stage1Cutoff N ε p) ^ (4 + ε₀ - 2) :=
    hdrop.2.trans (div_le_div_of_nonneg_right hmom_r (Real.rpow_pos_of_pos hτ_pos _).le)
  have hM1 : 1 ≤ M + 1 := by linarith
  have hMsq : M + 1 ≤ (M + 1) ^ 2 := by nlinarith
  split_ifs with heq
  · have h1 : ((M + 1) * (N : ℝ) ^ (-(4 + ε₀) / 2)) / (stage1Cutoff N ε p) ^ (4 + ε₀ - 2) ≤
        (M + 1) * (N : ℝ) ^ (-(3 : ℝ) / 2 - ε₀ / 8) := by
      rw [stage1Cutoff_def, ite_eq_left heq, ← Real.rpow_mul hNpos.le, div_eq_mul_inv,
        ← Real.rpow_neg hNpos.le, mul_assoc, ← Real.rpow_add hNpos]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 ?_) (by positivity)
      rw [stage1DiagExp_def]
      change -(4 + ε₀) / 2 + -(-(1 / 4 + ε₀ / (8 * (4 + ε₀))) * (4 + ε₀ - 2)) ≤ -3 / 2 - ε₀ / 8
      have hfrac : ε₀ / (8 * (4 + ε₀)) * (4 + ε₀ - 2) ≤ ε₀ / 8 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have h2 : m ^ 2 ≤ (M + 1) ^ 2 * (N : ℝ) ^ (-(3 : ℝ) / 2 - ε₀ / 8) := by
      rw [ite_eq_left heq] at hm_bd
      calc m ^ 2 = |m| ^ 2 := (sq_abs m).symm
        _ ≤ ((M + 1) * (N : ℝ) ^ (-(5 : ℝ) / 4 - ε₀ / 8)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hm_bd 2
        _ = (M + 1) ^ 2 * (N : ℝ) ^ (-(5 : ℝ) / 2 - ε₀ / 4) := by
            rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
            congr 2; push_cast; ring
        _ ≤ (M + 1) ^ 2 * (N : ℝ) ^ (-(3 : ℝ) / 2 - ε₀ / 8) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
              (sq_nonneg _)
    have h1' : (M + 1) * (N : ℝ) ^ (-(3 : ℝ) / 2 - ε₀ / 8) ≤
        (M + 1) ^ 2 * (N : ℝ) ^ (-(3 : ℝ) / 2 - ε₀ / 8) :=
      mul_le_mul_of_nonneg_right hMsq (Real.rpow_nonneg hNpos.le _)
    linarith
  · have h1 : ((M + 1) * (N : ℝ) ^ (-(4 + ε₀) / 2)) / (stage1Cutoff N ε p) ^ (4 + ε₀ - 2) ≤
        (M + 1) * (N : ℝ) ^ (-(2 : ℝ) - ε₀ / 4) := by
      rw [stage1Cutoff_def, ite_eq_right heq, ← Real.rpow_mul hNpos.le, div_eq_mul_inv,
        ← Real.rpow_neg hNpos.le, mul_assoc, ← Real.rpow_add hNpos]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 ?_) (by positivity)
      rw [stage1OffExp_def]
      change -(4 + ε₀) / 2 + -(-(ε₀ / (4 * (4 + ε₀))) * (4 + ε₀ - 2)) ≤ -2 - ε₀ / 4
      have hfrac : ε₀ / (4 * (4 + ε₀)) * (4 + ε₀ - 2) ≤ ε₀ / 4 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have h2 : m ^ 2 ≤ (M + 1) ^ 2 * (N : ℝ) ^ (-(2 : ℝ) - ε₀ / 4) := by
      rw [ite_eq_right heq] at hm_bd
      calc m ^ 2 = |m| ^ 2 := (sq_abs m).symm
        _ ≤ ((M + 1) * (N : ℝ) ^ (-(2 : ℝ) - ε₀ / 4)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hm_bd 2
        _ = (M + 1) ^ 2 * (N : ℝ) ^ (-(4 : ℝ) - ε₀ / 2) := by
            rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
            congr 2; push_cast; ring
        _ ≤ (M + 1) ^ 2 * (N : ℝ) ^ (-(2 : ℝ) - ε₀ / 4) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
              (sq_nonneg _)
    have h1' : (M + 1) * (N : ℝ) ^ (-(2 : ℝ) - ε₀ / 4) ≤
        (M + 1) ^ 2 * (N : ℝ) ^ (-(2 : ℝ) - ε₀ / 4) :=
      mul_le_mul_of_nonneg_right hMsq (Real.rpow_nonneg hNpos.le _)
    linarith

/-! ### Section 2: Stage 2 thresholds, sparse graph, and disjoint size-`≤ 3` blocks -/

/-- Stage 2 exponent margin `δ = min ε 1 / 64`. -/
def stage2Delta (ε : ℝ) : ℝ := min ε 1 / 64

/-- Definitional expansion of `stage2Delta`. -/
theorem stage2Delta_def (ε : ℝ) : stage2Delta ε = min ε 1 / 64 := by rfl

/-- Stage 2 off-diagonal exponent `1/6 + δ`. -/
def stage2OffExp (ε : ℝ) : ℝ := 1 / 6 + stage2Delta ε

/-- Definitional expansion of `stage2OffExp`. -/
theorem stage2OffExp_def (ε : ℝ) : stage2OffExp ε = 1 / 6 + stage2Delta ε := by rfl

/-- Stage 2 diagonal exponent `1/3 + δ`. -/
def stage2DiagExp (ε : ℝ) : ℝ := 1 / 3 + stage2Delta ε

/-- Definitional expansion of `stage2DiagExp`. -/
theorem stage2DiagExp_def (ε : ℝ) : stage2DiagExp ε = 1 / 3 + stage2Delta ε := by rfl

/-- Stage 2 coordinate threshold `τ₂(p)`: `N^{-1/3 - δ}` on the diagonal and `N^{-1/6 - δ}` off
the diagonal. -/
def stage2Cutoff (N : ℕ) (ε : ℝ) (p : Fin N × Fin N) : ℝ :=
  if p.1 = p.2 then (N : ℝ) ^ (-stage2DiagExp ε) else (N : ℝ) ^ (-stage2OffExp ε)

/-- Definitional expansion of `stage2Cutoff`. -/
theorem stage2Cutoff_def (N : ℕ) (ε : ℝ) (p : Fin N × Fin N) :
    stage2Cutoff N ε p =
      if p.1 = p.2 then (N : ℝ) ^ (-stage2DiagExp ε) else (N : ℝ) ^ (-stage2OffExp ε) := by rfl

/-- Undirected off-diagonal adjacency graph induced by a set of large coordinates `T`. -/
def offAdj {N : ℕ} (T : Finset (Fin N × Fin N)) (i j : Fin N) : Prop :=
  i ≠ j ∧ ((i, j) ∈ T ∨ (j, i) ∈ T)

/-- Definitional expansion of `offAdj`. -/
theorem offAdj_def {N : ℕ} (T : Finset (Fin N × Fin N)) (i j : Fin N) :
    offAdj T i j ↔ i ≠ j ∧ ((i, j) ∈ T ∨ (j, i) ∈ T) := Iff.rfl

/-- Decidability instance for `offAdj`. -/
instance decidableRelOffAdj {N : ℕ} (T : Finset (Fin N × Fin N)) :
    DecidableRel (offAdj T) :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ ((i, j) ∈ T ∨ (j, i) ∈ T)))

/-- Off-diagonal degree of vertex `i` in `offAdj T`. -/
def offDeg {N : ℕ} (T : Finset (Fin N × Fin N)) (i : Fin N) : ℕ :=
  (Finset.univ.filter (offAdj T i)).card

/-- Definitional expansion of `offDeg`. -/
theorem offDeg_def {N : ℕ} (T : Finset (Fin N × Fin N)) (i : Fin N) :
    offDeg T i = (Finset.univ.filter (offAdj T i)).card := by rfl

/-- Predicate that diagonal coordinate `(i, i)` is large in `T`. -/
def isDiagLarge {N : ℕ} (T : Finset (Fin N × Fin N)) (i : Fin N) : Prop := (i, i) ∈ T

/-- Definitional expansion of `isDiagLarge`. -/
theorem isDiagLarge_def {N : ℕ} (T : Finset (Fin N × Fin N)) (i : Fin N) :
    isDiagLarge T i ↔ (i, i) ∈ T := Iff.rfl

/-- Decidability instance for `isDiagLarge`. -/
instance decidablePredIsDiagLarge {N : ℕ} (T : Finset (Fin N × Fin N)) :
    DecidablePred (isDiagLarge T) :=
  fun i ↦ inferInstanceAs (Decidable ((i, i) ∈ T))

/-- Two-step reachability in `offAdj T`: coincides with graph connectivity on `GoodGraph`. -/
def twoStepAdj {N : ℕ} (T : Finset (Fin N × Fin N)) (i j : Fin N) : Prop :=
  i = j ∨ offAdj T i j ∨ ∃ k : Fin N, offAdj T i k ∧ offAdj T k j

/-- Definitional expansion of `twoStepAdj`. -/
theorem twoStepAdj_def {N : ℕ} (T : Finset (Fin N × Fin N)) (i j : Fin N) :
    twoStepAdj T i j ↔ i = j ∨ offAdj T i j ∨ ∃ k : Fin N, offAdj T i k ∧ offAdj T k j := Iff.rfl

/-- Decidability instance for `twoStepAdj`. -/
instance decidableRelTwoStepAdj {N : ℕ} (T : Finset (Fin N × Fin N)) :
    DecidableRel (twoStepAdj T) :=
  fun i j ↦
    inferInstanceAs (Decidable (i = j ∨ offAdj T i j ∨ ∃ k : Fin N, offAdj T i k ∧ offAdj T k j))

/-- Block (connected component) of vertex `i` under `twoStepAdj T`. -/
def comp {N : ℕ} (T : Finset (Fin N × Fin N)) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (twoStepAdj T i)

/-- Definitional expansion of `comp`. -/
theorem comp_def {N : ℕ} (T : Finset (Fin N × Fin N)) (i : Fin N) :
    comp T i = Finset.univ.filter (twoStepAdj T i) := by rfl

/-- The set of all block coordinates absorbed into the deterministic matrix `B`: all pairs inside
non-singleton blocks (`offDeg T i ≥ 1`) plus all large diagonal coordinates. -/
def blockCoords {N : ℕ} (T : Finset (Fin N × Fin N)) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p : Fin N × Fin N ↦
    (p.1 = p.2 ∧ isDiagLarge T p.1) ∨
    (p.1 ≠ p.2 ∧ twoStepAdj T p.1 p.2) ∨
    (p.1 = p.2 ∧ 1 ≤ offDeg T p.1)

/-- Definitional characterization of membership in `blockCoords T`. -/
theorem mem_blockCoords_iff {N : ℕ} (T : Finset (Fin N × Fin N)) (p : Fin N × Fin N) :
    p ∈ blockCoords T ↔
      (p.1 = p.2 ∧ isDiagLarge T p.1) ∨
      (p.1 ≠ p.2 ∧ twoStepAdj T p.1 p.2) ∨
      (p.1 = p.2 ∧ 1 ≤ offDeg T p.1) := by
  simp [blockCoords]

/-- Good Stage 2 sparse-graph event on the large-coordinate set `T`:
max off-diagonal degree `≤ 2`, every edge has endpoint degree sum `≤ 3` (which rules out both
triangles and paths of length `3`), large diagonals have off-diagonal degree `0`, and off-diagonal
/ diagonal cardinalities satisfy their power-law bounds. -/
def GoodGraph (N : ℕ) (ε : ℝ) (T : Finset (Fin N × Fin N)) : Prop :=
  (∀ i : Fin N, offDeg T i ≤ 2) ∧
  (∀ i j : Fin N, offAdj T i j → offDeg T i + offDeg T j ≤ 3) ∧
  (∀ i : Fin N, isDiagLarge T i → offDeg T i = 0) ∧
  (((T.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).card : ℝ) ≤
    (N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8)) ∧
  (((T.filter fun p : Fin N × Fin N ↦ p.1 = p.2).card : ℝ) ≤
    (N : ℝ) ^ ((1 : ℝ) / 3 - min ε 1 / 24))

/-- Definitional expansion of `GoodGraph`. -/
theorem goodGraph_def (N : ℕ) (ε : ℝ) (T : Finset (Fin N × Fin N)) :
    GoodGraph N ε T ↔
      (∀ i : Fin N, offDeg T i ≤ 2) ∧
      (∀ i j : Fin N, offAdj T i j → offDeg T i + offDeg T j ≤ 3) ∧
      (∀ i : Fin N, isDiagLarge T i → offDeg T i = 0) ∧
      (((T.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).card : ℝ) ≤
        (N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8)) ∧
      (((T.filter fun p : Fin N × Fin N ↦ p.1 = p.2).card : ℝ) ≤
        (N : ℝ) ^ ((1 : ℝ) / 3 - min ε 1 / 24)) := by rfl

/-- `offAdj T` is symmetric. -/
theorem offAdj_symm {N : ℕ} {T : Finset (Fin N × Fin N)} {i j : Fin N} (h : offAdj T i j) :
    offAdj T j i :=
  ⟨h.1.symm, h.2.symm⟩

/-- `offAdj T` is irreflexive. -/
theorem not_offAdj_self {N : ℕ} (T : Finset (Fin N × Fin N)) (i : Fin N) : ¬ offAdj T i i :=
  fun h ↦ h.1 rfl

/-- If `i` has two distinct neighbors `a` and `b`, then `2 ≤ offDeg T i`. -/
theorem two_le_offDeg_of_ne {N : ℕ} {T : Finset (Fin N × Fin N)} {i a b : Fin N}
    (ha : offAdj T i a) (hb : offAdj T i b) (hab : a ≠ b) : 2 ≤ offDeg T i := by
  have hsub : ({a, b} : Finset (Fin N)) ⊆ Finset.univ.filter (offAdj T i) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl <;> assumption
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hab] at hcard
  exact hcard

/-- On a `GoodGraph`, `twoStepAdj T` is an equivalence relation on `Fin N`. -/
theorem equivalence_twoStepAdj_of_goodGraph {N : ℕ} {ε : ℝ} {T : Finset (Fin N × Fin N)}
    (hG : GoodGraph N ε T) : Equivalence (twoStepAdj T) := by
  refine ⟨fun i ↦ Or.inl rfl, ?_, ?_⟩
  · intro i j hij
    rcases hij with rfl | h1 | ⟨k, hik, hkj⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (offAdj_symm h1))
    · exact Or.inr (Or.inr ⟨k, offAdj_symm hkj, offAdj_symm hik⟩)
  · intro a b c hab hbc
    rcases hab with rfl | hab | ⟨k₁, hak₁, hk₁b⟩
    · exact hbc
    · rcases hbc with rfl | hbc | ⟨k₂, hbk₂, hk₂c⟩
      · exact Or.inr (Or.inl hab)
      · exact Or.inr (Or.inr ⟨b, hab, hbc⟩)
      · by_cases hbc_eq : b = c
        · subst hbc_eq; exact Or.inr (Or.inl hab)
        · have hk₂_deg : 2 ≤ offDeg T k₂ :=
            two_le_offDeg_of_ne (offAdj_symm hbk₂) hk₂c hbc_eq
          have hsum := hG.2.1 b k₂ hbk₂
          have hb_deg : offDeg T b ≤ 1 := by omega
          have ha_eq : a = k₂ := by
            by_contra hne
            have h2 := two_le_offDeg_of_ne (offAdj_symm hab) hbk₂ hne
            omega
          subst ha_eq
          exact Or.inr (Or.inl hk₂c)
    · rcases hbc with rfl | hbc | ⟨k₂, hbk₂, hk₂c⟩
      · exact Or.inr (Or.inr ⟨k₁, hak₁, hk₁b⟩)
      · by_cases hab_eq : a = b
        · subst hab_eq; exact Or.inr (Or.inl hbc)
        · have hk₁_deg : 2 ≤ offDeg T k₁ :=
            two_le_offDeg_of_ne (offAdj_symm hak₁) hk₁b hab_eq
          have hsum := hG.2.1 k₁ b hk₁b
          have hb_deg : offDeg T b ≤ 1 := by omega
          have hk₁_eq : k₁ = c := by
            by_contra hne
            have h2 := two_le_offDeg_of_ne (offAdj_symm hk₁b) hbc hne
            omega
          subst hk₁_eq
          exact Or.inr (Or.inl hak₁)
      · by_cases hab_eq : a = b
        · subst hab_eq; exact Or.inr (Or.inr ⟨k₂, hbk₂, hk₂c⟩)
        · have hk₁_deg : 2 ≤ offDeg T k₁ :=
            two_le_offDeg_of_ne (offAdj_symm hak₁) hk₁b hab_eq
          have hsum := hG.2.1 k₁ b hk₁b
          have hb_deg : offDeg T b ≤ 1 := by omega
          have hk_eq : k₁ = k₂ := by
            by_contra hne
            have h2 := two_le_offDeg_of_ne (offAdj_symm hk₁b) hbk₂ hne
            omega
          subst hk_eq
          exact Or.inr (Or.inr ⟨k₁, hak₁, hk₂c⟩)

/-- On a `GoodGraph`, every connected component `comp T i` has cardinality at most `3`. -/
theorem card_comp_le_three_of_goodGraph {N : ℕ} {ε : ℝ} {T : Finset (Fin N × Fin N)}
    (hG : GoodGraph N ε T) (i : Fin N) : (comp T i).card ≤ 3 := by
  by_cases hdeg0 : offDeg T i = 0
  · have hsub : comp T i ⊆ {i} := by
      intro j hj
      simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_singleton]
      rcases hj with rfl | hij | ⟨k, hik, _⟩
      · rfl
      · exfalso
        have hpos : 0 < offDeg T i :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
        omega
      · exfalso
        have hpos : 0 < offDeg T i :=
          Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩⟩
        omega
    exact (Finset.card_le_card hsub).trans (by simp)
  · by_cases hdeg2 : 2 ≤ offDeg T i
    · -- `i` is the center of a cherry (`deg i = 2`): every neighbor of `i` has degree `1`.
      have hsub : comp T i ⊆ insert i (Finset.univ.filter (offAdj T i)) := by
        intro j hj
        simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hj with rfl | hij | ⟨k, hik, hkj⟩
        · exact Or.inl rfl
        · exact Or.inr hij
        · have hsum := hG.2.1 i k hik
          have hk_deg : offDeg T k ≤ 1 := by omega
          left
          by_contra hne
          have h2 := two_le_offDeg_of_ne (offAdj_symm hik) hkj (Ne.symm hne)
          omega
      calc (comp T i).card ≤ (insert i (Finset.univ.filter (offAdj T i))).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ.filter (offAdj T i)).card + 1 := Finset.card_insert_le _ _
        _ = offDeg T i + 1 := rfl
        _ ≤ 3 := by have := hG.1 i; omega
    · -- `deg i = 1`: let `k` be the unique neighbor of `i`; `comp T i ⊆ insert k (neighbors k)`.
      have hpos : 0 < offDeg T i := by omega
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
      have hik : offAdj T i k := (Finset.mem_filter.mp hk).2
      have hsub : comp T i ⊆ insert k (Finset.univ.filter (offAdj T k)) := by
        intro j hj
        simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hj with rfl | hij | ⟨k', hik', hk'j⟩
        · exact Or.inr (offAdj_symm hik)
        · have hkeq : j = k := by
            by_contra hne
            have h2 := two_le_offDeg_of_ne hij hik hne
            omega
          exact Or.inl hkeq
        · have hkeq : k' = k := by
            by_contra hne
            have h2 := two_le_offDeg_of_ne hik' hik hne
            omega
          subst hkeq
          exact Or.inr hk'j
      calc (comp T i).card ≤ (insert k (Finset.univ.filter (offAdj T k))).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ.filter (offAdj T k)).card + 1 := Finset.card_insert_le _ _
        _ = offDeg T k + 1 := rfl
        _ ≤ 3 := by have := hG.1 k; omega

/-- Every coordinate in `T` belongs to `blockCoords T`. -/
theorem subset_blockCoords {N : ℕ} (T : Finset (Fin N × Fin N)) : T ⊆ blockCoords T := by
  intro ⟨i, j⟩ hij
  simp only [blockCoords, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases heq : i = j
  · subst heq; exact Or.inl ⟨rfl, hij⟩
  · exact Or.inr (Or.inl ⟨heq, Or.inr (Or.inl ⟨heq, Or.inl hij⟩)⟩)

/-- `blockCoords T` is symmetric under coordinate swap `(i, j) ↦ (j, i)`. -/
theorem blockCoords_symm {N : ℕ} {ε : ℝ} {T : Finset (Fin N × Fin N)} (hG : GoodGraph N ε T)
    {i j : Fin N} (h : (i, j) ∈ blockCoords T) : (j, i) ∈ blockCoords T := by
  simp only [blockCoords, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  rcases h with ⟨rfl, hd⟩ | ⟨hne, hadj⟩ | ⟨rfl, hdeg⟩
  · exact Or.inl ⟨rfl, hd⟩
  · exact Or.inr (Or.inl ⟨hne.symm, (equivalence_twoStepAdj_of_goodGraph hG).symm hadj⟩)
  · exact Or.inr (Or.inr ⟨rfl, hdeg⟩)

/-- Every `(i, j) ∈ blockCoords T` lies in one equivalence class of `twoStepAdj T`. -/
theorem twoStepAdj_of_mem_blockCoords {N : ℕ} {T : Finset (Fin N × Fin N)} {i j : Fin N}
    (h : (i, j) ∈ blockCoords T) : twoStepAdj T i j := by
  simp only [blockCoords, Finset.mem_filter, Finset.mem_univ, true_and] at h
  rcases h with ⟨rfl, _⟩ | ⟨_, hadj⟩ | ⟨rfl, _⟩
  · exact Or.inl rfl
  · exact hadj
  · exact Or.inl rfl

/-- Helper: the number of vertices with at least one incident off-diagonal edge in `T` is at most
`2 * |T_off|`. -/
private theorem card_offDeg_pos_le {N : ℕ} (T : Finset (Fin N × Fin N)) :
    (Finset.univ.filter fun i : Fin N ↦ 1 ≤ offDeg T i).card ≤
      2 * (T.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).card := by
  let Toff := T.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2
  have hsub : (Finset.univ.filter fun i : Fin N ↦ 1 ≤ offDeg T i) ⊆
      Toff.image Prod.fst ∪ Toff.image Prod.snd := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hi)
    have hij := (Finset.mem_filter.mp hj).2
    simp only [Finset.mem_union, Finset.mem_image, Toff, Finset.mem_filter]
    rcases hij.2 with h1 | h2
    · exact Or.inl ⟨(i, j), ⟨h1, hij.1⟩, rfl⟩
    · exact Or.inr ⟨(j, i), ⟨h2, hij.1.symm⟩, rfl⟩
  calc (Finset.univ.filter fun i : Fin N ↦ 1 ≤ offDeg T i).card
      ≤ (Toff.image Prod.fst ∪ Toff.image Prod.snd).card := Finset.card_le_card hsub
    _ ≤ (Toff.image Prod.fst).card + (Toff.image Prod.snd).card := Finset.card_union_le _ _
    _ ≤ Toff.card + Toff.card := add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * Toff.card := by ring

/-- Cardinality bound on `blockCoords T` for a `GoodGraph`:
`(blockCoords T).card ≤ 6 * |T_off| + |T_diag|`. -/
theorem card_blockCoords_le_of_goodGraph {N : ℕ} {ε : ℝ} {T : Finset (Fin N × Fin N)}
    (hG : GoodGraph N ε T) :
    (blockCoords T).card ≤
      6 * (T.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).card +
      (T.filter fun p : Fin N × Fin N ↦ p.1 = p.2).card := by
  let Tdiag := T.filter fun p : Fin N × Fin N ↦ p.1 = p.2
  let Voff : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ 1 ≤ offDeg T i
  have hsub : blockCoords T ⊆ Tdiag ∪ Voff.biUnion (fun i ↦ (comp T i).image fun j ↦ (i, j)) := by
    intro ⟨i, j⟩ hij
    simp only [blockCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hij
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Tdiag, Voff, comp,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hij with ⟨rfl, hd⟩ | ⟨hne, hadj⟩ | ⟨rfl, hdeg⟩
    · exact Or.inl ⟨hd, rfl⟩
    · right
      have hi_deg : 1 ≤ offDeg T i := by
        rcases hadj with rfl | h1 | ⟨k, hik, _⟩
        · exact absurd rfl hne
        · exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
        · exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩⟩
      exact ⟨i, hi_deg, j, hadj, rfl⟩
    · exact Or.inr ⟨i, hdeg, i, Or.inl rfl, rfl⟩
  have hbi : (Voff.biUnion (fun i ↦ (comp T i).image fun j ↦ (i, j))).card ≤ 3 * Voff.card := by
    calc (Voff.biUnion (fun i ↦ (comp T i).image fun j ↦ (i, j))).card
        ≤ ∑ i ∈ Voff, ((comp T i).image fun j ↦ (i, j)).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ Voff, (comp T i).card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ ≤ ∑ _i ∈ Voff, 3 := Finset.sum_le_sum fun i _ ↦ card_comp_le_three_of_goodGraph hG i
      _ = 3 * Voff.card := by simp [mul_comm]
  calc (blockCoords T).card
      ≤ (Tdiag ∪ Voff.biUnion (fun i ↦ (comp T i).image fun j ↦ (i, j))).card :=
        Finset.card_le_card hsub
    _ ≤ Tdiag.card + (Voff.biUnion (fun i ↦ (comp T i).image fun j ↦ (i, j))).card :=
        Finset.card_union_le _ _
    _ ≤ Tdiag.card + 3 * Voff.card := Nat.add_le_add_left hbi _
    _ ≤ Tdiag.card + 3 * (2 * (T.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).card) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 3 (card_offDeg_pos_le T)) _
    _ = 6 * (T.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).card + Tdiag.card := by ring

/-- Cardinality of the absorbed extra coordinates `blockCoords T \ T` is at most `6 * |T_off|`. -/
theorem card_blockCoords_sdiff_le {N : ℕ} {ε : ℝ} {T : Finset (Fin N × Fin N)}
    (hG : GoodGraph N ε T) :
    (blockCoords T \ T).card ≤ 6 * (T.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).card := by
  let Voff : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ 1 ≤ offDeg T i
  have hsub : blockCoords T \ T ⊆ Voff.biUnion (fun i ↦ (comp T i).image fun j ↦ (i, j)) := by
    intro ⟨i, j⟩ hij
    rcases Finset.mem_sdiff.mp hij with ⟨hbc, hnotT⟩
    simp only [blockCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hbc
    simp only [Finset.mem_biUnion, Finset.mem_image, Voff, comp, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rcases hbc with ⟨rfl, hd⟩ | ⟨hne, hadj⟩ | ⟨rfl, hdeg⟩
    · exact absurd hd hnotT
    · have hi_deg : 1 ≤ offDeg T i := by
        rcases hadj with rfl | h1 | ⟨k, hik, _⟩
        · exact absurd rfl hne
        · exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
        · exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩⟩
      exact ⟨i, hi_deg, j, hadj, rfl⟩
    · exact ⟨i, hdeg, i, Or.inl rfl, rfl⟩
  calc (blockCoords T \ T).card
      ≤ (Voff.biUnion (fun i ↦ (comp T i).image fun j ↦ (i, j))).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Voff, ((comp T i).image fun j ↦ (i, j)).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Voff, (comp T i).card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ ≤ ∑ _i ∈ Voff, 3 := Finset.sum_le_sum fun i _ ↦ card_comp_le_three_of_goodGraph hG i
    _ = 3 * Voff.card := by simp [mul_comm]
    _ ≤ 3 * (2 * (T.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).card) :=
        Nat.mul_le_mul_left 3 (card_offDeg_pos_le T)
    _ = 6 * (T.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).card := by ring

/-- Cardinality of absorbed diagonal coordinates in `blockCoords T \ T` is at most `2 * |T_off|`. -/
theorem card_blockCoords_diag_sdiff_le {N : ℕ} {T : Finset (Fin N × Fin N)} :
    ((blockCoords T \ T).filter fun p : Fin N × Fin N ↦ p.1 = p.2).card ≤
      2 * (T.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).card := by
  let Voff : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ 1 ≤ offDeg T i
  have hsub : ((blockCoords T \ T).filter fun p : Fin N × Fin N ↦ p.1 = p.2) ⊆
      Voff.image fun i ↦ (i, i) := by
    intro ⟨i, j⟩ hij
    rcases Finset.mem_filter.mp hij with ⟨hsd, heq⟩
    rcases Finset.mem_sdiff.mp hsd with ⟨hbc, hnotT⟩
    dsimp only at heq; subst heq
    simp only [blockCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hbc
    simp only [Finset.mem_image, Voff, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hbc with hd | ⟨hne, _⟩ | hdeg
    · exact absurd hd hnotT
    · exact absurd rfl hne
    · exact ⟨i, hdeg, rfl⟩
  calc ((blockCoords T \ T).filter fun p : Fin N × Fin N ↦ p.1 = p.2).card
      ≤ (Voff.image fun i ↦ (i, i)).card := Finset.card_le_card hsub
    _ ≤ Voff.card := Finset.card_image_le
    _ ≤ 2 * (T.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).card := card_offDeg_pos_le T

/-! ### Section 3: Deterministic block matrix `B` and `ℓ²` operator-norm bound -/

/-- Restriction of a coordinate vector `g` to `blockCoords T`. -/
def blockRestrict {N : ℕ} (T : Finset (Fin N × Fin N)) (g : Fin N × Fin N → ℝ)
    (p : Fin N × Fin N) : ℝ :=
  if p ∈ blockCoords T then g p else 0

/-- Definitional expansion of `blockRestrict`. -/
theorem blockRestrict_def {N : ℕ} (T : Finset (Fin N × Fin N)) (g : Fin N × Fin N → ℝ)
    (p : Fin N × Fin N) : blockRestrict T g p = if p ∈ blockCoords T then g p else 0 := by rfl

/-- Hermitian block-diagonal matrix `B` built from the coordinates in `blockCoords T`. -/
def blockMatrix {N : ℕ} (T : Finset (Fin N × Fin N)) (g : Fin N × Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  hermOfCoord (blockRestrict T g)

/-- Definitional expansion of `blockMatrix`. -/
theorem blockMatrix_def {N : ℕ} (T : Finset (Fin N × Fin N)) (g : Fin N × Fin N → ℝ) :
    blockMatrix T g = hermOfCoord (blockRestrict T g) := by rfl

/-- `blockMatrix T g` is Hermitian. -/
theorem isHermitian_blockMatrix {N : ℕ} (T : Finset (Fin N × Fin N)) (g : Fin N × Fin N → ℝ) :
    (blockMatrix T g).IsHermitian :=
  isHermitian_hermOfCoord _

/-- On a `GoodGraph`, `blockMatrix T g` vanishes outside the equivalence classes of
`twoStepAdj T`. -/
theorem blockMatrix_apply_eq_zero_of_not_twoStepAdj {N : ℕ} {ε : ℝ} {T : Finset (Fin N × Fin N)}
    (hG : GoodGraph N ε T) (g : Fin N × Fin N → ℝ) {i j : Fin N} (hnot : ¬ twoStepAdj T i j) :
    blockMatrix T g i j = 0 := by
  have hij_not : (i, j) ∉ blockCoords T := fun h ↦ hnot (twoStepAdj_of_mem_blockCoords h)
  have hji_not : (j, i) ∉ blockCoords T := fun h ↦ hij_not (blockCoords_symm hG h)
  have hne : i ≠ j := fun h ↦ hnot (Or.inl h)
  rw [blockMatrix_def, hermOfCoord_def]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp [hlt, blockRestrict_def, hij_not, hji_not]; rfl
  · exact absurd rfl hne
  · simp [not_lt.mpr hgt.le, hgt.ne', blockRestrict_def, hij_not, hji_not]; rfl

/-- Schur test for Hermitian matrices: if every row `ℓ¹` norm of a Hermitian matrix `B` is at most
`C`, then its `ℓ²` operator norm is at most `C`. -/
theorem l2_opNorm_le_of_isHermitian_rowSum {N : ℕ} {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : B.IsHermitian) {C : ℝ} (hC : 0 ≤ C) (hrow : ∀ i : Fin N, ∑ j : Fin N, ‖B i j‖ ≤ C) :
    ‖B‖ ≤ C := by
  set T := Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) B
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine T.opNorm_le_bound hC fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq (T x), EuclideanSpace.norm_sq_eq x]
  have hrow_i (i : Fin N) :
      ‖(T x).ofLp i‖ ^ 2 ≤ C * ∑ j : Fin N, ‖B i j‖ * ‖x.ofLp j‖ ^ 2 := by
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    have h1 : ‖∑ j : Fin N, B i j * x.ofLp j‖ ≤ ∑ j : Fin N, ‖B i j‖ * ‖x.ofLp j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_mul])
    have h2 : (∑ j : Fin N, ‖B i j‖ * ‖x.ofLp j‖) ^ 2 ≤
        (∑ j : Fin N, ‖B i j‖) * (∑ j : Fin N, ‖B i j‖ * ‖x.ofLp j‖ ^ 2) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j : Fin N ↦ Real.sqrt ‖B i j‖)
        (fun j : Fin N ↦ Real.sqrt ‖B i j‖ * ‖x.ofLp j‖)
      have hL : (∑ j : Fin N, Real.sqrt ‖B i j‖ * (Real.sqrt ‖B i j‖ * ‖x.ofLp j‖)) =
          ∑ j : Fin N, ‖B i j‖ * ‖x.ofLp j‖ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
      have hR1 : ∑ j : Fin N, Real.sqrt ‖B i j‖ ^ 2 = ∑ j : Fin N, ‖B i j‖ :=
        Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (norm_nonneg _)
      have hR2 : ∑ j : Fin N, (Real.sqrt ‖B i j‖ * ‖x.ofLp j‖) ^ 2 =
          ∑ j : Fin N, ‖B i j‖ * ‖x.ofLp j‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      rw [hL, hR1, hR2] at hcs
      exact hcs
    calc ‖∑ j : Fin N, B i j * x.ofLp j‖ ^ 2
        ≤ (∑ j : Fin N, ‖B i j‖ * ‖x.ofLp j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ j : Fin N, ‖B i j‖) * (∑ j : Fin N, ‖B i j‖ * ‖x.ofLp j‖ ^ 2) := h2
      _ ≤ C * (∑ j : Fin N, ‖B i j‖ * ‖x.ofLp j‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (hrow i) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  calc ∑ i : Fin N, ‖(T x).ofLp i‖ ^ 2
      ≤ ∑ i : Fin N, C * ∑ j : Fin N, ‖B i j‖ * ‖x.ofLp j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hrow_i i
    _ = C * ∑ j : Fin N, (∑ i : Fin N, ‖B i j‖) * ‖x.ofLp j‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
    _ ≤ C * ∑ j : Fin N, C * ‖x.ofLp j‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hC
        have hcol : ∑ i : Fin N, ‖B i j‖ ≤ C := by
          have heq : ∑ i : Fin N, ‖B i j‖ = ∑ i : Fin N, ‖B j i‖ :=
            Finset.sum_congr rfl fun i _ ↦ by
              have hji : B i j = star (B j i) := by
                have := congr_fun (congr_fun hB i) j
                simpa [Matrix.conjTranspose_apply] using this.symm
              rw [hji, norm_star]
          rw [heq]; exact hrow j
        exact mul_le_mul_of_nonneg_right hcol (sq_nonneg _)
    _ = C ^ 2 * ∑ j : Fin N, ‖x.ofLp j‖ ^ 2 := by rw [← Finset.mul_sum]; ring

/-- Deterministic `ℓ²` operator-norm bound for `blockMatrix T g`: on a `GoodGraph` with Stage 1
bounded coordinates `|g p| ≤ 2 * stage1Cutoff N ε p`, we have
`‖blockMatrix T g‖ ≤ 12 * N ^ (-stage1OffExp ε)`. -/
theorem l2_opNorm_blockMatrix_le {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε)
    {T : Finset (Fin N × Fin N)} (hG : GoodGraph N ε T) {g : Fin N × Fin N → ℝ}
    (hg : ∀ p : Fin N × Fin N, |g p| ≤ 2 * stage1Cutoff N ε p) :
    ‖blockMatrix T g‖ ≤ 12 * (N : ℝ) ^ (-stage1OffExp ε) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hε₀ : 0 < min ε 1 := lt_min hε zero_lt_one
  have hε₀_le : min ε 1 ≤ 1 := min_le_right ε 1
  have hexp_le : stage1OffExp ε ≤ stage1DiagExp ε := by
    rw [stage1OffExp_def, stage1DiagExp_def]
    have h4 : 0 < 4 + min ε 1 := by linarith
    have h1 : min ε 1 / (4 * (4 + min ε 1)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h2 : 0 ≤ min ε 1 / (8 * (4 + min ε 1)) := by positivity
    linarith
  have hcut_le (p : Fin N × Fin N) : stage1Cutoff N ε p ≤ (N : ℝ) ^ (-stage1OffExp ε) := by
    rw [stage1Cutoff_def]; split_ifs
    · exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    · exact le_rfl
  have hcoord_le (p : Fin N × Fin N) :
      |blockRestrict T g p| ≤ 2 * (N : ℝ) ^ (-stage1OffExp ε) := by
    rw [blockRestrict_def]; split_ifs
    · exact (hg p).trans (mul_le_mul_of_nonneg_left (hcut_le p) (by norm_num))
    · simp only [abs_zero]; positivity
  have hentry_le (i j : Fin N) : ‖blockMatrix T g i j‖ ≤ 4 * (N : ℝ) ^ (-stage1OffExp ε) := by
    rw [blockMatrix_def]
    calc ‖hermOfCoord (blockRestrict T g) i j‖
        ≤ |blockRestrict T g (i, j)| + |blockRestrict T g (j, i)| :=
          norm_hermOfCoord_apply_le _ _ _
      _ ≤ 2 * (N : ℝ) ^ (-stage1OffExp ε) + 2 * (N : ℝ) ^ (-stage1OffExp ε) :=
          add_le_add (hcoord_le _) (hcoord_le _)
      _ = 4 * (N : ℝ) ^ (-stage1OffExp ε) := by ring
  refine l2_opNorm_le_of_isHermitian_rowSum (isHermitian_blockMatrix T g) (by positivity) fun i ↦ ?_
  have hsum_eq : ∑ j : Fin N, ‖blockMatrix T g i j‖ = ∑ j ∈ comp T i, ‖blockMatrix T g i j‖ := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot ↦ ?_
    have hnot_adj : ¬ twoStepAdj T i j := by
      simpa [comp_def] using hnot
    rw [blockMatrix_apply_eq_zero_of_not_twoStepAdj hG g hnot_adj, norm_zero]
  rw [hsum_eq]
  calc ∑ j ∈ comp T i, ‖blockMatrix T g i j‖
      ≤ ∑ _j ∈ comp T i, (4 * (N : ℝ) ^ (-stage1OffExp ε)) :=
        Finset.sum_le_sum fun j _ ↦ hentry_le i j
    _ = ((comp T i).card : ℝ) * (4 * (N : ℝ) ^ (-stage1OffExp ε)) := by simp
    _ ≤ 3 * (4 * (N : ℝ) ^ (-stage1OffExp ε)) := by
        have hcard : ((comp T i).card : ℝ) ≤ 3 := by
          exact_mod_cast card_comp_le_three_of_goodGraph hG i
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 12 * (N : ℝ) ^ (-stage1OffExp ε) := by ring

/-! ### Section 4: Exact product-sum Fubini mixture split & Stage 2 conditional moments -/

/-- Mixture weight `w(T)` of large-coordinate pattern `T` under coordinate marginals `μ` and
thresholds `τ`. -/
def mixWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → Measure ℝ) (τ : ι → ℝ)
    (T : Finset ι) : ℝ≥0∞ :=
  (∏ c ∈ T, ENNReal.ofReal (tailProb (μ c) (τ c))) *
    (∏ c ∈ Tᶜ, ENNReal.ofReal (1 - tailProb (μ c) (τ c)))

/-- Definitional expansion of `mixWeight`. -/
theorem mixWeight_def {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → Measure ℝ) (τ : ι → ℝ)
    (T : Finset ι) :
    mixWeight μ τ T =
      (∏ c ∈ T, ENNReal.ofReal (tailProb (μ c) (τ c))) *
        (∏ c ∈ Tᶜ, ENNReal.ofReal (1 - tailProb (μ c) (τ c))) := by rfl

/-- Coordinatewise conditional measure for mixture component `T`. -/
def mixCoordMeasure {ι : Type*} [DecidableEq ι] (μ : ι → Measure ℝ) (τ : ι → ℝ)
    (T : Finset ι) (c : ι) : Measure ℝ :=
  if c ∈ T then largeCond (μ c) (τ c) else smallCond (μ c) (τ c)

/-- Definitional expansion of `mixCoordMeasure`. -/
theorem mixCoordMeasure_def {ι : Type*} [DecidableEq ι] (μ : ι → Measure ℝ) (τ : ι → ℝ)
    (T : Finset ι) (c : ι) :
    mixCoordMeasure μ τ T c =
      if c ∈ T then largeCond (μ c) (τ c) else smallCond (μ c) (τ c) := by rfl

/-- `mixWeight μ τ T` is always finite (`≤ 1`). -/
theorem mixWeight_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → Measure ℝ)
    [∀ c, IsProbabilityMeasure (μ c)] (τ : ι → ℝ) (T : Finset ι) :
    mixWeight μ τ T ≤ 1 := by
  rw [mixWeight_def]
  have h1 : ∏ c ∈ T, ENNReal.ofReal (tailProb (μ c) (τ c)) ≤ 1 :=
    Finset.prod_le_one fun c _ ↦
      ENNReal.ofReal_le_one.mpr (tailProb_mem_Icc (μ c) (τ c)).2
  have h2 : ∏ c ∈ Tᶜ, ENNReal.ofReal (1 - tailProb (μ c) (τ c)) ≤ 1 :=
    Finset.prod_le_one fun c _ ↦
      ENNReal.ofReal_le_one.mpr (by linarith [(tailProb_mem_Icc (μ c) (τ c)).1])
  calc _ ≤ 1 * 1 := mul_le_mul' h1 h2
    _ = 1 := one_mul 1

/-- Every coordinate measure `mixCoordMeasure μ τ T c` is a probability measure. -/
theorem isProbabilityMeasure_mixCoordMeasure {ι : Type*} [DecidableEq ι] (μ : ι → Measure ℝ)
    [∀ c, IsProbabilityMeasure (μ c)] (τ : ι → ℝ) (T : Finset ι) (c : ι) :
    IsProbabilityMeasure (mixCoordMeasure μ τ T c) := by
  rw [mixCoordMeasure_def]; split_ifs
  · exact isProbabilityMeasure_largeCond (μ c) (τ c)
  · exact isProbabilityMeasure_smallCond (μ c) (τ c)

/-- Product measure for the block coordinates `p ∈ blockCoords T`, supported at `0` outside
`blockCoords T`. -/
def blockMeasure {N : ℕ} (μ : Fin N × Fin N → Measure ℝ) (τ : Fin N × Fin N → ℝ)
    (T : Finset (Fin N × Fin N)) : Measure (Fin N × Fin N → ℝ) :=
  Measure.pi fun p ↦ if p ∈ blockCoords T then mixCoordMeasure μ τ T p else Measure.dirac 0

/-- Definitional expansion of `blockMeasure`. -/
theorem blockMeasure_def {N : ℕ} (μ : Fin N × Fin N → Measure ℝ) (τ : Fin N × Fin N → ℝ)
    (T : Finset (Fin N × Fin N)) :
    blockMeasure μ τ T =
      Measure.pi fun p ↦ if p ∈ blockCoords T then mixCoordMeasure μ τ T p else Measure.dirac 0 :=
  by rfl

/-- Product measure for the complementary small coordinates `p ∉ blockCoords T`, supported at `0`
inside `blockCoords T`. -/
def smallComplMeasure {N : ℕ} (μ : Fin N × Fin N → Measure ℝ) (τ : Fin N × Fin N → ℝ)
    (T : Finset (Fin N × Fin N)) : Measure (Fin N × Fin N → ℝ) :=
  Measure.pi fun p ↦ if p ∈ blockCoords T then Measure.dirac 0 else smallCond (μ p) (τ p)

/-- Definitional expansion of `smallComplMeasure`. -/
theorem smallComplMeasure_def {N : ℕ} (μ : Fin N × Fin N → Measure ℝ) (τ : Fin N × Fin N → ℝ)
    (T : Finset (Fin N × Fin N)) :
    smallComplMeasure μ τ T =
      Measure.pi fun p ↦ if p ∈ blockCoords T then Measure.dirac 0 else smallCond (μ p) (τ p) :=
  by rfl

private theorem sFinite_of_prob {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] : SFinite μ := inferInstance

private theorem integral_prod_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α × β → ℝ} (hf : Integrable f (μ.prod ν)) :
    ∫ z, f z ∂(μ.prod ν) = ∫ x, ∫ y, f (x, y) ∂ν ∂μ :=
  integral_prod f hf

/-- Helper: finite product of probability measures is a probability measure. -/
private theorem isProbabilityMeasure_pi_of_forall {ι : Type*} [Fintype ι] (ν : ι → Measure ℝ)
    (hν : ∀ c, IsProbabilityMeasure (ν c)) : IsProbabilityMeasure (Measure.pi ν) := by
  have hfin : ∀ c, IsFiniteMeasure (ν c) := fun c ↦
    ⟨by rw [(hν c).measure_univ]; exact ENNReal.one_lt_top⟩
  have hsf : ∀ c, SigmaFinite (ν c) := fun c ↦ @IsFiniteMeasure.toSigmaFinite _ _ _ (hfin c)
  constructor
  have huniv : (Set.univ : Set (ι → ℝ)) = Set.univ.pi (fun _ ↦ Set.univ) := by ext; simp
  rw [huniv, @Measure.pi_pi _ _ _ _ _ hsf]
  simp [fun c ↦ (hν c).measure_univ]

/-- `blockMeasure μ τ T` is a probability measure. -/
theorem isProbabilityMeasure_blockMeasure {N : ℕ} (μ : Fin N × Fin N → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ p)] (τ : Fin N × Fin N → ℝ) (T : Finset (Fin N × Fin N)) :
    IsProbabilityMeasure (blockMeasure μ τ T) :=
  isProbabilityMeasure_pi_of_forall _ fun p ↦ by
    split_ifs
    · exact isProbabilityMeasure_mixCoordMeasure μ τ T p
    · exact Measure.dirac.isProbabilityMeasure

/-- `smallComplMeasure μ τ T` is a probability measure. -/
theorem isProbabilityMeasure_smallComplMeasure {N : ℕ} (μ : Fin N × Fin N → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ p)] (τ : Fin N × Fin N → ℝ) (T : Finset (Fin N × Fin N)) :
    IsProbabilityMeasure (smallComplMeasure μ τ T) :=
  isProbabilityMeasure_pi_of_forall _ fun p ↦ by
    split_ifs
    · exact Measure.dirac.isProbabilityMeasure
    · exact isProbabilityMeasure_smallCond (μ p) (τ p)

/-- General coordinate-splitting lemma: splitting a finite product measure `Measure.pi ν` along
any finset `S` into two zero-padded independent product measures recovers `Measure.pi ν` under
pointwise addition. -/
theorem map_add_prod_pi_split {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : ι → Measure ℝ)
    (hν : ∀ c, IsProbabilityMeasure (ν c)) (S : Finset ι) :
    ((Measure.pi fun c ↦ if c ∈ S then ν c else Measure.dirac 0).prod
      (Measure.pi fun c ↦ if c ∈ S then Measure.dirac 0 else ν c)).map (fun p ↦ p.1 + p.2) =
      Measure.pi ν := by
  let μ₁ : ι → Measure ℝ := fun c ↦ if c ∈ S then ν c else Measure.dirac 0
  let μ₂ : ι → Measure ℝ := fun c ↦ if c ∈ S then Measure.dirac 0 else ν c
  have hprob₁ : ∀ c, IsProbabilityMeasure (μ₁ c) := fun c ↦ by
    dsimp only [μ₁]; split_ifs
    · exact hν c
    · exact Measure.dirac.isProbabilityMeasure
  have hprob₂ : ∀ c, IsProbabilityMeasure (μ₂ c) := fun c ↦ by
    dsimp only [μ₂]; split_ifs
    · exact Measure.dirac.isProbabilityMeasure
    · exact hν c
  have hsf₁ : ∀ c, SigmaFinite (μ₁ c) := fun c ↦
    @IsFiniteMeasure.toSigmaFinite _ _ _ ⟨by rw [(hprob₁ c).measure_univ]; exact ENNReal.one_lt_top⟩
  have hsf₂ : ∀ c, SigmaFinite (μ₂ c) := fun c ↦
    @IsFiniteMeasure.toSigmaFinite _ _ _ ⟨by rw [(hprob₂ c).measure_univ]; exact ENNReal.one_lt_top⟩
  have hpi₁ : IsProbabilityMeasure (Measure.pi μ₁) := isProbabilityMeasure_pi_of_forall μ₁ hprob₁
  have hpi₂ : IsProbabilityMeasure (Measure.pi μ₂) := isProbabilityMeasure_pi_of_forall μ₂ hprob₂
  have hsfin₂ : SFinite (Measure.pi μ₂) := @sFinite_of_prob _ _ _ hpi₂
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  have hmeas_add : Measurable (fun p : (ι → ℝ) × (ι → ℝ) ↦ p.1 + p.2) :=
    continuous_add.measurable
  have hmeas_pi : MeasurableSet (Set.univ.pi s) :=
    MeasurableSet.univ_pi hs
  rw [Measure.map_apply hmeas_add hmeas_pi]
  let Z₁ : Set (ι → ℝ) := Set.univ.pi fun c ↦ if c ∈ S then Set.univ else ({0} : Set ℝ)
  let Z₂ : Set (ι → ℝ) := Set.univ.pi fun c ↦ if c ∈ S then ({0} : Set ℝ) else Set.univ
  have hZ₁_meas : MeasurableSet Z₁ := MeasurableSet.univ_pi fun c ↦ by
    split_ifs
    · exact MeasurableSet.univ
    · exact measurableSet_singleton 0
  have hZ₂_meas : MeasurableSet Z₂ := MeasurableSet.univ_pi fun c ↦ by
    split_ifs
    · exact measurableSet_singleton 0
    · exact MeasurableSet.univ
  have hZ₁_one : Measure.pi μ₁ Z₁ = 1 := by
    rw [@Measure.pi_pi _ _ _ _ _ hsf₁]
    refine Finset.prod_eq_one fun c _ ↦ ?_
    dsimp only [μ₁]; split_ifs
    · exact (hν c).measure_univ
    · simp
  have hZ₂_one : Measure.pi μ₂ Z₂ = 1 := by
    rw [@Measure.pi_pi _ _ _ _ _ hsf₂]
    refine Finset.prod_eq_one fun c _ ↦ ?_
    dsimp only [μ₂]; split_ifs
    · simp
    · exact (hν c).measure_univ
  have hZ_compl : ((Measure.pi μ₁).prod (Measure.pi μ₂)) ((Z₁ ×ˢ Z₂)ᶜ) = 0 := by
    have huniv : ((Measure.pi μ₁).prod (Measure.pi μ₂)) Set.univ = 1 := by
      rw [← Set.univ_prod_univ, @Measure.prod_prod _ _ _ _ _ _ hsfin₂,
        hpi₁.measure_univ, hpi₂.measure_univ, one_mul]
    have hfull : ((Measure.pi μ₁).prod (Measure.pi μ₂)) (Z₁ ×ˢ Z₂) = 1 := by
      rw [@Measure.prod_prod _ _ _ _ _ _ hsfin₂, hZ₁_one, hZ₂_one, one_mul]
    have hadd := measure_add_measure_compl (μ := (Measure.pi μ₁).prod (Measure.pi μ₂))
      (hZ₁_meas.prod hZ₂_meas)
    rw [hfull, huniv] at hadd
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hadd)
  let R₁ : Set (ι → ℝ) := Set.univ.pi fun c ↦ if c ∈ S then s c else ({0} : Set ℝ)
  let R₂ : Set (ι → ℝ) := Set.univ.pi fun c ↦ if c ∈ S then ({0} : Set ℝ) else s c
  have hinter : ((fun p : (ι → ℝ) × (ι → ℝ) ↦ p.1 + p.2) ⁻¹' Set.univ.pi s) ∩ (Z₁ ×ˢ Z₂) =
      R₁ ×ˢ R₂ := by
    ext ⟨g₁, g₂⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, Pi.add_apply,
      Z₁, Z₂, R₁, R₂]
    constructor
    · rintro ⟨hsum, h1, h2⟩
      refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩
      · specialize hsum c; specialize h2 c
        split_ifs with hc
        · simp only [hc, ↓reduceIte, Set.mem_singleton_iff] at h2
          simpa [h2] using hsum
        · specialize h1 c; simpa [hc] using h1
      · specialize hsum c; specialize h1 c
        split_ifs with hc
        · specialize h2 c; simpa [hc] using h2
        · simp only [hc, ↓reduceIte, Set.mem_singleton_iff] at h1
          simpa [h1] using hsum
    · rintro ⟨h1, h2⟩
      refine ⟨fun c ↦ ?_, fun c ↦ ?_, fun c ↦ ?_⟩
      · specialize h1 c; specialize h2 c
        by_cases hc : c ∈ S
        · simp only [hc, ↓reduceIte, Set.mem_singleton_iff] at h1 h2
          simpa [h2] using h1
        · simp only [hc, ↓reduceIte, Set.mem_singleton_iff] at h1 h2
          simpa [h1] using h2
      · specialize h1 c; split_ifs with hc
        · trivial
        · simpa [hc] using h1
      · specialize h2 c; split_ifs with hc
        · simpa [hc] using h2
        · trivial
  have hmeq : ((Measure.pi μ₁).prod (Measure.pi μ₂))
      ((fun p : (ι → ℝ) × (ι → ℝ) ↦ p.1 + p.2) ⁻¹' Set.univ.pi s) =
      ((Measure.pi μ₁).prod (Measure.pi μ₂)) (R₁ ×ˢ R₂) := by
    rw [← hinter]
    have hsplit := measure_inter_add_sdiff
      ((fun p : (ι → ℝ) × (ι → ℝ) ↦ p.1 + p.2) ⁻¹' Set.univ.pi s) (hZ₁_meas.prod hZ₂_meas)
      (μ := (Measure.pi μ₁).prod (Measure.pi μ₂))
    have hdiff0 : ((Measure.pi μ₁).prod (Measure.pi μ₂))
        (((fun p : (ι → ℝ) × (ι → ℝ) ↦ p.1 + p.2) ⁻¹' Set.univ.pi s) \ (Z₁ ×ˢ Z₂)) = 0 :=
      le_antisymm ((measure_mono (Set.sdiff_subset_compl _ _)).trans hZ_compl.le) bot_le
    rw [hdiff0, add_zero] at hsplit
    exact hsplit.symm
  rw [hmeq, @Measure.prod_prod _ _ _ _ _ _ hsfin₂, @Measure.pi_pi _ _ _ _ _ hsf₁,
    @Measure.pi_pi _ _ _ _ _ hsf₂]
  have hp1 : (∏ c : ι, μ₁ c (if c ∈ S then s c else {0})) = ∏ c ∈ S, ν c (s c) := by
    rw [← Finset.prod_mul_prod_compl S]
    have hA : ∏ c ∈ S, μ₁ c (if c ∈ S then s c else {0}) = ∏ c ∈ S, ν c (s c) :=
      Finset.prod_congr rfl fun c hc ↦ by simp [μ₁, hc]
    have hB : ∏ c ∈ Sᶜ, μ₁ c (if c ∈ S then s c else {0}) = 1 :=
      Finset.prod_eq_one fun c hc ↦ by
        have hnot : c ∉ S := Finset.mem_compl.mp hc
        simp [μ₁, hnot]
    rw [hA, hB, mul_one]
  have hp2 : (∏ c : ι, μ₂ c (if c ∈ S then {0} else s c)) = ∏ c ∈ Sᶜ, ν c (s c) := by
    rw [← Finset.prod_mul_prod_compl S]
    have hA : ∏ c ∈ S, μ₂ c (if c ∈ S then {0} else s c) = 1 :=
      Finset.prod_eq_one fun c hc ↦ by simp [μ₂, hc]
    have hB : ∏ c ∈ Sᶜ, μ₂ c (if c ∈ S then {0} else s c) = ∏ c ∈ Sᶜ, ν c (s c) :=
      Finset.prod_congr rfl fun c hc ↦ by
        have hnot : c ∉ S := Finset.mem_compl.mp hc
        simp [μ₂, hnot]
    rw [hA, hB, one_mul]
  rw [hp1, hp2, Finset.prod_mul_prod_compl]

/-- Exact block/complement pushforward identity for every mixture component `T`. -/
theorem map_add_blockMeasure_prod_smallComplMeasure {N : ℕ} (μ : Fin N × Fin N → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ p)] (τ : Fin N × Fin N → ℝ) (T : Finset (Fin N × Fin N)) :
    ((blockMeasure μ τ T).prod (smallComplMeasure μ τ T)).map (fun p ↦ p.1 + p.2) =
      Measure.pi (mixCoordMeasure μ τ T) := by
  have heq : smallComplMeasure μ τ T =
      Measure.pi (fun p ↦
        if p ∈ blockCoords T then Measure.dirac 0 else mixCoordMeasure μ τ T p) := by
    rw [smallComplMeasure_def]
    congr 1; funext p; split_ifs with hp
    · rfl
    · have hnotT : p ∉ T := fun h ↦ hp (subset_blockCoords T h)
      simp [mixCoordMeasure_def, hnotT]
  rw [heq, blockMeasure_def]
  exact map_add_prod_pi_split (mixCoordMeasure μ τ T)
    (isProbabilityMeasure_mixCoordMeasure μ τ T) (blockCoords T)

/-- Helper: integral against a finite weighted sum of probability measures. -/
private theorem integral_finset_sum_smul {α : Type*} [MeasurableSpace α] {ι : Type*}
    (S : Finset ι) (w : ι → ℝ≥0∞) (hw : ∀ i ∈ S, w i ≠ ⊤) (ν : ι → Measure α)
    (hν : ∀ i ∈ S, IsProbabilityMeasure (ν i)) {f : α → ℝ} {C : ℝ}
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ C) :
    ∫ x, f x ∂(∑ i ∈ S, w i • ν i) = ∑ i ∈ S, (w i).toReal * ∫ x, f x ∂(ν i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hwa : w a ≠ ⊤ := hw a (Finset.mem_insert_self a s)
    have hws : ∀ i ∈ s, w i ≠ ⊤ := fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
    have hνa : IsProbabilityMeasure (ν a) := hν a (Finset.mem_insert_self a s)
    have hνs : ∀ i ∈ s, IsProbabilityMeasure (ν i) := fun i hi ↦ hν i (Finset.mem_insert_of_mem hi)
    have hfin_a : IsFiniteMeasure (ν a) := ⟨by rw [hνa.measure_univ]; exact ENNReal.one_lt_top⟩
    have hint_a : Integrable f (w a • ν a) :=
      (@Integrable.of_bound _ _ _ _ (ν a) hfin_a _ hf.aestronglyMeasurable C
        (Filter.Eventually.of_forall hb)).smul_measure hwa
    have hint_s : Integrable f (∑ i ∈ s, w i • ν i) := by
      have hfin_s : IsFiniteMeasure (∑ i ∈ s, w i • ν i) := by
        constructor
        have hsum_apply : (∑ i ∈ s, w i • ν i) Set.univ = ∑ i ∈ s, (w i • ν i) Set.univ := by
          clear ha hw hν hwa hws hνa hνs hfin_a hint_a ih
          induction s using Finset.cons_induction with
          | empty => simp
          | cons b t hb iht => rw [Finset.sum_cons, add_apply, iht, Finset.sum_cons]
        rw [hsum_apply]
        exact ENNReal.sum_lt_top.mpr fun i hi ↦ by
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, (hνs i hi).measure_univ, mul_one]
          exact lt_top_iff_ne_top.mpr (hws i hi)
      exact @Integrable.of_bound _ _ _ _ (∑ i ∈ s, w i • ν i) hfin_s _
        hf.aestronglyMeasurable C (Filter.Eventually.of_forall hb)
    rw [integral_add_measure hint_a hint_s, integral_smul_measure, smul_eq_mul, ih hws hνs]

/-- Exact Fubini finite-mixture formula for any bounded measurable observable `F` of
`centeredStage1 ε P H`: splits into a sum over large-coordinate sets `T`, outer integral over
`gB ~ blockMeasure` (`B = hermOfCoord gB`), and inner integral over `gA ~ smallComplMeasure`
(`A = hermOfCoord gA`). -/
theorem integral_centeredStage1_eq_sum_mixture {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (ε : ℝ) {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hsym : IsComplexHermitianEnsemble H P)
    {F : Matrix (Fin N) (Fin N) ℂ → ℝ} {C : ℝ} (hFm : Measurable F) (hFb : ∀ M, ‖F M‖ ≤ C) :
    ∫ ω, F (centeredStage1 ε P H ω) ∂P =
      ∑ T : Finset (Fin N × Fin N),
        (mixWeight (coordLawStage1 ε P H) (stage2Cutoff N ε) T).toReal *
        ∫ gB, (∫ gA, F (hermOfCoord gA + hermOfCoord gB)
          ∂(smallComplMeasure (coordLawStage1 ε P H) (stage2Cutoff N ε) T))
          ∂(blockMeasure (coordLawStage1 ε P H) (stage2Cutoff N ε) T) := by
  let μ := coordLawStage1 ε P H
  let τ := stage2Cutoff N ε
  have hprob : ∀ p, IsProbabilityMeasure (μ p) := isProbabilityMeasure_coordLawStage1 ε hW
  have hm := ((isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW).2.2.2.2.1
  have hmeas_c : Measurable (centeredStage1 ε P H) := by
    have heq : centeredStage1 ε P H =
        hermOfCoord ∘ fun ω p ↦ gueHCoord (centeredStage1 ε P H ω) p := by
      funext ω; exact (hermOfCoord_hermCoord (isHermitian_centeredStage1 ε P H ω)).symm
    rw [heq]
    exact (measurable_hermOfCoord N).comp
      (measurable_pi_iff.mpr fun p ↦ measurable_hermCoord_centeredStage1 ε P hm p)
  have h1 : ∫ ω, F (centeredStage1 ε P H ω) ∂P =
      ∫ g, F (hermOfCoord g) ∂(Measure.pi μ) := by
    rw [← integral_map hmeas_c.aemeasurable hFm.aestronglyMeasurable,
      map_centeredStage1_eq_map_pi ε hW hsym,
      integral_map (measurable_hermOfCoord N).aemeasurable hFm.aestronglyMeasurable]
  rw [h1, @pi_eq_sum_mixture _ _ _ μ hprob τ]
  have hsum := integral_finset_sum_smul (f := fun g ↦ F (hermOfCoord g)) Finset.univ
    (mixWeight μ τ)
    (fun T _ ↦ ne_top_of_le_ne_top ENNReal.one_ne_top (@mixWeight_le_one _ _ _ μ hprob τ T))
    (fun T ↦ Measure.pi (mixCoordMeasure μ τ T))
    (fun T _ ↦ isProbabilityMeasure_pi_of_forall _
      (@isProbabilityMeasure_mixCoordMeasure _ _ μ hprob τ T))
    (hFm.comp (measurable_hermOfCoord N)) (fun g ↦ hFb (hermOfCoord g))
  have hpi_eq : (∑ T : Finset (Fin N × Fin N),
      ((∏ c ∈ T, ENNReal.ofReal (tailProb (μ c) (τ c))) *
        (∏ c ∈ Tᶜ, ENNReal.ofReal (1 - tailProb (μ c) (τ c)))) •
      Measure.pi (fun c ↦ if c ∈ T then largeCond (μ c) (τ c) else smallCond (μ c) (τ c))) =
      ∑ T : Finset (Fin N × Fin N), mixWeight μ τ T • Measure.pi (mixCoordMeasure μ τ T) := rfl
  rw [hpi_eq, hsum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  congr 1
  rw [← @map_add_blockMeasure_prod_smallComplMeasure N μ hprob τ T]
  have hmeas_add : Measurable (fun p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦ p.1 + p.2) :=
    continuous_add.measurable
  have hmeas_F : AEStronglyMeasurable (fun g : Fin N × Fin N → ℝ ↦ F (hermOfCoord g))
      (((blockMeasure μ τ T).prod (smallComplMeasure μ τ T)).map (fun p ↦ p.1 + p.2)) :=
    (hFm.comp (measurable_hermOfCoord N)).aestronglyMeasurable
  rw [integral_map hmeas_add.aemeasurable hmeas_F]
  have hprobB : IsProbabilityMeasure (blockMeasure μ τ T) :=
    @isProbabilityMeasure_blockMeasure N μ hprob τ T
  have hprobA : IsProbabilityMeasure (smallComplMeasure μ τ T) :=
    @isProbabilityMeasure_smallComplMeasure N μ hprob τ T
  have hsfA : SFinite (smallComplMeasure μ τ T) := @sFinite_of_prob _ _ _ hprobA
  have hfinP : IsFiniteMeasure ((blockMeasure μ τ T).prod (smallComplMeasure μ τ T)) :=
    ⟨by rw [← Set.univ_prod_univ, @Measure.prod_prod _ _ _ _ _ _ hsfA,
          hprobB.measure_univ, hprobA.measure_univ, one_mul]; exact ENNReal.one_lt_top⟩
  have hint_prod : Integrable (fun p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
      F (hermOfCoord (p.1 + p.2)))
      ((blockMeasure μ τ T).prod (smallComplMeasure μ τ T)) :=
    @Integrable.of_bound _ _ _ _ _ hfinP _
      ((hFm.comp (measurable_hermOfCoord N)).comp hmeas_add).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p ↦ hFb _)
  rw [@integral_prod_prob _ _ _ _ _ _ hprobB hprobA _ hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun gB ↦ ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun gA ↦ ?_)
  dsimp only
  rw [hermOfCoord_add, add_comm]

/-- Almost-everywhere support properties of `blockMeasure μ τ T`: zero outside `blockCoords T`,
bounded by `|x| ≤ τ p` on `blockCoords T \ T`, and strictly `τ p < |x|` on `T` whenever
`mixWeight μ τ T ≠ 0`. -/
theorem ae_blockMeasure_props {N : ℕ} {μ : Fin N × Fin N → Measure ℝ}
    [∀ p, IsProbabilityMeasure (μ p)] {τ : Fin N × Fin N → ℝ} (hτ : ∀ p, 0 ≤ τ p)
    {T : Finset (Fin N × Fin N)} (hw : mixWeight μ τ T ≠ 0) :
    ∀ᵐ gB ∂(blockMeasure μ τ T),
      (∀ p ∉ blockCoords T, gB p = 0) ∧
      (∀ p ∈ T, τ p < |gB p|) ∧
      (∀ p ∈ blockCoords T \ T, |gB p| ≤ τ p) := by
  have hprobB : ∀ p, IsProbabilityMeasure
      (if p ∈ blockCoords T then mixCoordMeasure μ τ T p else Measure.dirac 0) := fun p ↦ by
    split_ifs
    · exact isProbabilityMeasure_mixCoordMeasure μ τ T p
    · exact Measure.dirac.isProbabilityMeasure
  have hcoord (p : Fin N × Fin N) :
      ∀ᵐ gB ∂(blockMeasure μ τ T),
        (p ∉ blockCoords T → gB p = 0) ∧
        (p ∈ T → τ p < |gB p|) ∧
        (p ∈ blockCoords T \ T → |gB p| ≤ τ p) := by
    have hmp : MeasurePreserving (Function.eval p) (blockMeasure μ τ T)
        (if p ∈ blockCoords T then mixCoordMeasure μ τ T p else Measure.dirac 0) := by
      rw [blockMeasure_def]
      exact @measurePreserving_eval _ _ _ _ _ hprobB p
    have h1d : ∀ᵐ x ∂(if p ∈ blockCoords T then mixCoordMeasure μ τ T p else Measure.dirac 0),
        (p ∉ blockCoords T → x = 0) ∧
        (p ∈ T → τ p < |x|) ∧
        (p ∈ blockCoords T \ T → |x| ≤ τ p) := by
      split_ifs with hp
      · by_cases hpT : p ∈ T
        · have htail_pos : 0 < tailProb (μ p) (τ p) := by
            by_contra hnot; push Not at hnot
            apply hw
            rw [mixWeight_def]
            have h0 : ENNReal.ofReal (tailProb (μ p) (τ p)) = 0 := ENNReal.ofReal_of_nonpos hnot
            rw [Finset.prod_eq_zero hpT h0, zero_mul]
          rw [mixCoordMeasure_def, ite_eq_left hpT]
          filter_upwards [ae_lt_abs_largeCond htail_pos] with x hx
          exact ⟨fun h ↦ absurd hp h, fun _ ↦ hx, fun h ↦ absurd hpT (Finset.mem_sdiff.mp h).2⟩
        · rw [mixCoordMeasure_def, ite_eq_right hpT]
          filter_upwards [ae_abs_le_smallCond (hτ p)] with x hx
          exact ⟨fun h ↦ absurd hp h, fun h ↦ absurd h hpT, fun _ ↦ hx⟩
      · rw [ae_dirac_eq]
        exact ⟨fun _ ↦ rfl, fun h ↦ absurd (subset_blockCoords T h) hp,
          fun h ↦ absurd (Finset.mem_sdiff.mp h).1 hp⟩
    exact hmp.quasiMeasurePreserving.ae h1d
  filter_upwards [ae_all_iff.mpr hcoord] with gB hgB
  exact ⟨fun p hp ↦ (hgB p).1 hp, fun p hp ↦ (hgB p).2.1 hp, fun p hp ↦ (hgB p).2.2 hp⟩

/-- Almost-everywhere support properties of `smallComplMeasure μ τ T`: zero on `blockCoords T`,
and bounded by `|x| ≤ τ p` outside `blockCoords T`. -/
theorem ae_smallComplMeasure_props {N : ℕ} {μ : Fin N × Fin N → Measure ℝ}
    [∀ p, IsProbabilityMeasure (μ p)] {τ : Fin N × Fin N → ℝ} (hτ : ∀ p, 0 ≤ τ p)
    (T : Finset (Fin N × Fin N)) :
    ∀ᵐ gA ∂(smallComplMeasure μ τ T),
      (∀ p ∈ blockCoords T, gA p = 0) ∧ (∀ p ∉ blockCoords T, |gA p| ≤ τ p) := by
  have hprobA : ∀ p, IsProbabilityMeasure
      (if p ∈ blockCoords T then Measure.dirac 0 else smallCond (μ p) (τ p)) := fun p ↦ by
    split_ifs
    · exact Measure.dirac.isProbabilityMeasure
    · exact isProbabilityMeasure_smallCond (μ p) (τ p)
  have hcoord (p : Fin N × Fin N) :
      ∀ᵐ gA ∂(smallComplMeasure μ τ T),
        (p ∈ blockCoords T → gA p = 0) ∧ (p ∉ blockCoords T → |gA p| ≤ τ p) := by
    have hmp : MeasurePreserving (Function.eval p) (smallComplMeasure μ τ T)
        (if p ∈ blockCoords T then Measure.dirac 0 else smallCond (μ p) (τ p)) := by
      rw [smallComplMeasure_def]
      exact @measurePreserving_eval _ _ _ _ _ hprobA p
    have h1d : ∀ᵐ x ∂(if p ∈ blockCoords T then Measure.dirac 0 else smallCond (μ p) (τ p)),
        (p ∈ blockCoords T → x = 0) ∧ (p ∉ blockCoords T → |x| ≤ τ p) := by
      split_ifs with hp
      · rw [ae_dirac_eq]
        exact ⟨fun _ ↦ rfl, fun h ↦ absurd hp h⟩
      · filter_upwards [ae_abs_le_smallCond (hτ p)] with x hx
        exact ⟨fun h ↦ absurd h hp, fun _ ↦ hx⟩
    exact hmp.quasiMeasurePreserving.ae h1d
  filter_upwards [ae_all_iff.mpr hcoord] with gA hgA
  exact ⟨fun p hp ↦ (hgA p).1 hp, fun p hp ↦ (hgA p).2 hp⟩

end

end ProbabilityTheory
