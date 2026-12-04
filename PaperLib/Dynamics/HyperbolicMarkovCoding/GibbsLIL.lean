module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.GibbsCLT
public import PaperLib.Dynamics.HyperbolicMarkovCoding.GibbsCylinderMixing
public import Mathlib.Data.EReal.Basic

import PaperLib.Probability.Concentration.BoundedLil
import PaperLib.Probability.Independence.BorelCantelli
import PaperLib.Probability.LargeDeviations.CramerLowerTail
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Law of the Iterated Logarithm for One-Sided Ruelle–Gibbs Equilibrium Measures

For a Ruelle–Gibbs equilibrium `(lam, h, m, ν, νHat)` of a one-sided $\rho$-Hölder potential `ψ` on
`OneSidedMarkovSpace T`, this module establishes the Law of the Iterated Logarithm (LIL) under
standard Lean axioms for centered Birkhoff sums of Hölder observables and centered log cylinders
(`\label{thm:hmc-gibbs-lil}`): exponential Doob maximal inequality, Kochen–Stone Borel–Cantelli,
Hölder-observable and Gibbs cylinder LIL in `EReal` and `ℝ`, plus `[Nontrivial]` non-uniform
`(1/3, 2/3)` and uniform `(1/2, 1/2)` binary Bernoulli witnesses.

## Main declarations
- `Dynamics.measureReal_sup_suffix_sum_ge_le_of_antitone_bounded`,
  `Dynamics.measure_limsup_eq_one_of_asymp_uncorr`
- `Dynamics.IsRuelleGibbsEquilibrium.{ae_limsup_birkhoffSum_div_lil_le_one,
  ae_one_le_limsup_birkhoffSum_div_lil,ae_limsup_birkhoffSum_div_lil_eq_one,
  ae_limsup_birkhoffSum_div_lil_eq_one_real,ae_limsup_log_cylinder_div_lil_eq_one,
  ae_limsup_log_cylinder_div_lil_eq_one_real}`
- `Dynamics.bernoulli_fin_two_nonuniform_lil_witness`,
  `Dynamics.bernoulli_fin_two_uniform_lil_sharpness_witness`.
-/

@[expose] public section
open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal
namespace Dynamics

/-! ### 1. General Probability Helpers -/
section GeneralProbabilityHelpers

/-- **Exponential Doob maximal inequality for bounded antitone martingale suffix sums**: for an
antitone filtration `𝒢` on `(Ω, μ)` and `𝒢`-adapted bounded martingale differences `|Y i| ≤ B` a.e.
(`0 < B`) with `μ[Y i | 𝒢 (i + 1)] =ᵐ[μ] 0`, for `lam ≥ 0` and `0 < L`, the maximal suffix sum obeys
`μ.real {ω | ∃ j ≤ L, lam ≤ ∑ r < j, Y (L - 1 - r) ω} ≤ exp (-lam^2 / (2 * L * B^2))`. -/
theorem measureReal_sup_suffix_sum_ge_le_of_antitone_bounded
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒢 : ℕ → MeasurableSpace Ω} (h_anti : Antitone 𝒢) (h_le : ∀ k, 𝒢 k ≤ mΩ)
    {Y : ℕ → Ω → ℝ} {B : ℝ} (hB : 0 < B) {L : ℕ} (hL : 0 < L)
    (h_adapted : ∀ i < L, StronglyMeasurable[𝒢 i] (Y i))
    (hbound : ∀ i < L, ∀ᵐ ω ∂μ, |Y i ω| ≤ B)
    (hmean : ∀ i < L, μ[Y i | 𝒢 (i + 1)] =ᵐ[μ] 0)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    μ.real {ω | ∃ j ≤ L, lam ≤ ∑ r ∈ Finset.range j, Y (L - 1 - r) ω} ≤
      Real.exp (-(lam ^ 2) / (2 * (L : ℝ) * B ^ 2)) := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · simp [measureReal_le_one]
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let t : ℝ := lam / ((L : ℝ) * B ^ 2); have ht_pos : 0 < t := by positivity
  let Z : ℕ → Ω → ℝ := fun j ω ↦ ∑ r ∈ Finset.range j, Y (L - 1 - r) ω
  let X : ℕ → Ω → ℝ := fun j ω ↦ Real.exp (t * Z j ω)
  let ℱ : ℕ → MeasurableSpace Ω := fun j ↦ 𝒢 (L - j)
  have hℱ_le (j : ℕ) : ℱ j ≤ mΩ := h_le (L - j)
  have hℱ_mono {i j : ℕ} (hij : i ≤ j) : ℱ i ≤ ℱ j := h_anti (Nat.sub_le_sub_left hij L)
  have hZ_sm (j : ℕ) (hj : j ≤ L) : StronglyMeasurable[ℱ j] (Z j) :=
    Finset.stronglyMeasurable_fun_sum (Finset.range j) fun r hr ↦ by
      have hrj := Finset.mem_range.mp hr
      exact (h_adapted (L - 1 - r) (by omega)).mono (h_anti (by omega))
  have hX_sm (j : ℕ) (hj : j ≤ L) : StronglyMeasurable[ℱ j] (X j) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_stronglyMeasurable
      (hZ_sm j hj)
  have hY_all : ∀ᵐ ω ∂μ, ∀ i < L, |Y i ω| ≤ B :=
    (ae_ball_iff (Set.to_countable {i : ℕ | i < L})).mpr hbound
  have hY_int (i : ℕ) (hi : i < L) : Integrable (Y i) μ :=
    .of_bound ((h_adapted i hi).mono (h_le i)).aestronglyMeasurable B
      ((hbound i hi).mono fun _ hω ↦ (Real.norm_eq_abs _).trans_le hω)
  have hX_bd (j : ℕ) (hj : j ≤ L) : ∀ᵐ ω ∂μ, ‖X j ω‖ ≤ Real.exp (t * (L : ℝ) * B) :=
    hY_all.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; refine Real.exp_le_exp.mpr ?_
      have hZ_le : Z j ω ≤ (L : ℝ) * B :=
        (Finset.sum_le_sum fun r hr ↦ (le_abs_self _).trans
          (hω (L - 1 - r) (by have := Finset.mem_range.mp hr; omega))).trans <| by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hB.le
      nlinarith
  have hX_int (j : ℕ) (hj : j ≤ L) : Integrable (X j) μ :=
    .of_bound ((hX_sm j hj).mono (hℱ_le j)).aestronglyMeasurable _ (hX_bd j hj)
  have hXY_int (j : ℕ) (hj : j < L) : Integrable (fun ω ↦ X j ω * Y (L - 1 - j) ω) μ :=
    .of_bound (((hX_sm j hj.le).mono (hℱ_le j)).mul
        ((h_adapted (L - 1 - j) (by omega)).mono (h_le _))).aestronglyMeasurable
      (Real.exp (t * (L : ℝ) * B) * B)
      ((hX_bd j hj.le).and (hbound (L - 1 - j) (by omega)) |>.mono fun ω ⟨h1, h2⟩ ↦ by
        rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (X j ω)]
        exact mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le)
  have hstep (j : ℕ) (hj : j < L) (A : Set Ω) (hA : MeasurableSet[ℱ j] A) :
      ∫ ω in A, X j ω ∂μ ≤ ∫ ω in A, X (j + 1) ω ∂μ := by
    have hA_m : MeasurableSet A := hℱ_le j A hA
    have hce_zero : ∫ ω in A, X j ω * Y (L - 1 - j) ω ∂μ = 0 := by
      rw [← setIntegral_condExp (hℱ_le j) (hXY_int j hj) hA]
      have hce_eq : μ[fun ω ↦ X j ω * Y (L - 1 - j) ω | ℱ j] =ᵐ[μ] 0 :=
        (condExp_mul_of_stronglyMeasurable_left (hX_sm j hj.le) (hXY_int j hj)
          (hY_int (L - 1 - j) (by omega))).trans (by
            rw [show ℱ j = 𝒢 (L - 1 - j + 1) by dsimp only [ℱ]; congr 1; omega]
            exact (hmean (L - 1 - j) (by omega)).mono fun ω hω ↦ by
              simp only [Pi.mul_apply, Pi.zero_apply] at hω ⊢; rw [hω, mul_zero])
      rw [setIntegral_congr_ae hA_m (hce_eq.mono fun _ hω _ ↦ hω)]; simp
    have hadd_eq : ∫ ω in A, (X j ω + t * (X j ω * Y (L - 1 - j) ω)) ∂μ = ∫ ω in A, X j ω ∂μ := by
      rw [integral_add (hX_int j hj.le).integrableOn ((hXY_int j hj).const_mul t).integrableOn,
        integral_const_mul, hce_zero, mul_zero, add_zero]
    rw [← hadd_eq]
    refine setIntegral_mono_on
      ((hX_int j hj.le).integrableOn.add ((hXY_int j hj).const_mul t).integrableOn)
      (hX_int (j + 1) hj).integrableOn hA_m fun ω _ ↦ ?_
    have hX_succ : X (j + 1) ω = X j ω * Real.exp (t * Y (L - 1 - j) ω) := by
      dsimp only [X]
      rw [show Z (j + 1) ω = Z j ω + Y (L - 1 - j) ω from Finset.sum_range_succ _ j,
        mul_add, Real.exp_add]
    rw [hX_succ]
    linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t * Y (L - 1 - j) ω))
      (Real.exp_pos (t * Z j ω)).le]
  have hsub : ∀ (k j : ℕ), j + k ≤ L → ∀ (A : Set Ω), MeasurableSet[ℱ j] A →
      ∫ ω in A, X j ω ∂μ ≤ ∫ ω in A, X (j + k) ω ∂μ := fun k ↦ by
    induction k with | zero => intro _ _ _ _; simp | succ r ih =>
      intro j hj A hA
      have h2 := ih (j + 1) (by omega) A (hℱ_mono (Nat.le_succ j) A hA)
      rw [show j + 1 + r = j + (r + 1) by omega] at h2; exact (hstep j (by omega) A hA).trans h2
  let c : ℝ := Real.exp (t * lam); have hc_pos : 0 < c := Real.exp_pos _
  let A : ℕ → Set Ω := fun j ↦ {ω | (∀ r < j, X r ω < c) ∧ c ≤ X j ω}
  have hA_measF (j : ℕ) (hj : j ≤ L) : MeasurableSet[ℱ j] (A j) := by
    rw [show A j = (⋂ r ∈ Finset.range j, {ω | X r ω < c}) ∩ {ω | c ≤ X j ω} by
      ext ω; simp [A, Finset.mem_range]]
    exact (MeasurableSet.biInter (Finset.range j).countable_toSet fun r hr ↦
      measurableSet_Iio.preimage ((hX_sm r (by have := Finset.mem_range.mp hr; omega)).mono
        (hℱ_mono (Finset.mem_range.mp hr).le)).measurable).inter
      (measurableSet_Ici.preimage (hX_sm j hj).measurable)
  have hA_meas (j : ℕ) (hj : j ≤ L) : MeasurableSet (A j) := hℱ_le j _ (hA_measF j hj)
  have hA_disj : (Finset.range (L + 1) : Set ℕ).PairwiseDisjoint A := fun i _ j _ hij ↦
    Set.disjoint_left.mpr fun ω hωi hωj ↦ (lt_or_gt_of_ne hij).elim
      (fun hlt ↦ not_le_of_gt (hωj.1 i hlt) hωi.2) (fun hgt ↦ not_le_of_gt (hωi.1 j hgt) hωj.2)
  have hunion : {ω | ∃ j ≤ L, lam ≤ Z j ω} = ⋃ j ∈ Finset.range (L + 1), A j := by
    classical
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, A]
    refine ⟨fun ⟨j, hj, hZj⟩ ↦ ?_, fun ⟨j, hj, _, hXj⟩ ↦
      ⟨j, hj, (mul_le_mul_iff_of_pos_left ht_pos).mp (Real.exp_le_exp.mp hXj)⟩⟩
    have hex : ∃ m : ℕ, c ≤ X m ω :=
      ⟨j, Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hZj ht_pos.le)⟩
    exact ⟨Nat.find hex, (Nat.find_min' hex (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hZj ht_pos.le))).trans hj,
      fun r hr ↦ lt_of_not_ge (Nat.find_min hex hr), Nat.find_spec hex⟩
  have hcgf := ProbabilityTheory.cgf_sum_range_le_of_antitone_bounded (μ := μ) h_anti h_le
    (Y := Y) (b := fun _ ↦ ⟨B, hB.le⟩) L h_adapted hbound hmean t
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hcgf
  have hXL_eq : X L = fun ω ↦ Real.exp (t * ∑ i ∈ Finset.range L, Y i ω) := funext fun ω ↦ by
    dsimp only [X, Z]; rw [Finset.sum_range_reflect (fun i ↦ Y i ω) L]
  have hXL_le : ∫ ω, X L ω ∂μ ≤ Real.exp ((L : ℝ) * B ^ 2 * t ^ 2 / 2) := by
    rw [hXL_eq]; change mgf (fun ω ↦ ∑ i ∈ Finset.range L, Y i ω) μ t ≤ _
    rw [← exp_cgf (hXL_eq ▸ hX_int L le_rfl)]; exact Real.exp_le_exp.mpr hcgf
  have hc_mul : c * μ.real (⋃ j ∈ Finset.range (L + 1), A j) ≤
      Real.exp ((L : ℝ) * B ^ 2 * t ^ 2 / 2) := calc
    c * μ.real (⋃ j ∈ Finset.range (L + 1), A j) =
        ∑ j ∈ Finset.range (L + 1), c * μ.real (A j) := by
          rw [measureReal_biUnion_finset hA_disj
            (fun j hj ↦ hA_meas j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))), Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.range (L + 1), ∫ ω in A j, X j ω ∂μ := Finset.sum_le_sum fun j hj ↦ by
            have hjL := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [show c * μ.real (A j) = ∫ _ in A j, c ∂μ by
              rw [setIntegral_const, smul_eq_mul, mul_comm]]
            exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
              (hX_int j hjL).integrableOn (hA_meas j hjL) fun _ hω ↦ hω.2
      _ ≤ ∑ j ∈ Finset.range (L + 1), ∫ ω in A j, X L ω ∂μ := Finset.sum_le_sum fun j hj ↦ by
            have hjL := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            simpa only [Nat.add_sub_of_le hjL] using
              hsub (L - j) j (by omega) (A j) (hA_measF j hjL)
      _ = ∫ ω in (⋃ j ∈ Finset.range (L + 1), A j), X L ω ∂μ :=
          (integral_biUnion_finset (Finset.range (L + 1))
            (fun j hj ↦ hA_meas j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) hA_disj
            (fun _ _ ↦ (hX_int L le_rfl).integrableOn)).symm
      _ ≤ ∫ ω, X L ω ∂μ :=
          setIntegral_le_integral (hX_int L le_rfl) (.of_forall fun _ ↦ (Real.exp_pos _).le)
      _ ≤ Real.exp ((L : ℝ) * B ^ 2 * t ^ 2 / 2) := hXL_le
  rw [hunion]; refine ((le_div_iff₀' hc_pos).mpr hc_mul).trans_eq ?_
  dsimp only [c, t]; rw [← Real.exp_sub]; congr 1; field_simp [hL_pos.ne', hB.ne']; ring

/-- **Kochen–Stone / Chung–Erdős second Borel–Cantelli lemma for asymptotically uncorrelated
events**: on a probability space `(Ω, μ)`, if measurable events `A : ℕ → Set Ω` have non-summable
probabilities and satisfy `μ.real (A j ∩ A k) ≤ (1 + c k) * μ.real (A j) * μ.real (A k)` for all
`j < k` with `c k → 0`, then `μ (Filter.limsup A atTop) = 1`. -/
theorem measure_limsup_eq_one_of_asymp_uncorr
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : ℕ → Set Ω} (hA : ∀ k, MeasurableSet (A k))
    (hdiv : ¬ Summable (fun k ↦ μ.real (A k)))
    {c : ℕ → ℝ} (hc_lim : Tendsto c atTop (𝓝 0))
    (hcorr : ∀ j k, j < k → μ.real (A j ∩ A k) ≤ (1 + c k) * μ.real (A j) * μ.real (A k)) :
    μ (Filter.limsup A atTop) = 1 := by
  have hge_inv : ∀ ε : ℝ, 0 < ε → (1 + ε)⁻¹ ≤ μ.real (Filter.limsup A atTop) := fun ε hε ↦ by
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hc_lim.eventually (gt_mem_nhds hε))
    let B : ℕ → Set Ω := fun n ↦ A (n + M)
    have hB_QI : IsPairwiseQuasiIndepSet μ (1 + ε) B := by
      rw [isPairwiseQuasiIndepSet_iff]; intro i j hij
      have hpair : ∀ {a b : ℕ}, a < b →
          μ.real (B a ∩ B b) ≤ (1 + ε) * μ.real (B a) * μ.real (B b) := fun {a b} hab ↦
        (hcorr (a + M) (b + M) (Nat.add_lt_add_right hab M)).trans <|
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by linarith [(hM (b + M) (Nat.le_add_left M b)).le]) measureReal_nonneg)
            measureReal_nonneg
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hpair hlt
      · rw [Set.inter_comm, mul_right_comm]; exact hpair hgt
    have hlim_eq : Filter.limsup B atTop = Filter.limsup A atTop := by
      ext ω; simp only [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop, B]
      exact ⟨fun h N ↦ let ⟨n, hn, hω⟩ := h N; ⟨n + M, le_add_right hn, hω⟩,
        fun h N ↦ let ⟨k, hk, hω⟩ := h (N + M)
          ⟨k - M, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩⟩
    rw [← hlim_eq]
    exact inv_le_measureReal_limsup_of_isPairwiseQuasiIndepSet (fun n ↦ hA (n + M))
      ((summable_nat_add_iff M).not.mpr hdiv) hB_QI (by positivity)
  have hlim_one : Tendsto (fun n : ℕ ↦ (1 + 1 / ((n : ℝ) + 1))⁻¹) atTop (𝓝 1) :=
    by simpa only [add_zero, inv_one] using ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).inv₀ (by norm_num)
  have hreal_one : μ.real (Filter.limsup A atTop) = 1 := le_antisymm measureReal_le_one
    (le_of_tendsto hlim_one (.of_forall fun n ↦ hge_inv (1 / ((n : ℝ) + 1)) (by positivity)))
  rw [← ofReal_measureReal (measure_ne_top μ _), hreal_one, ENNReal.ofReal_one]

end GeneralProbabilityHelpers

/-! ### 2. Private Analytical and `EReal` Limsup Helpers -/

section PrivateLilHelpers

private lemma log_log_pos_of_sixteen_le {x : ℝ} (hx : 16 ≤ x) : 0 < Real.log (Real.log x) := by
  have h16 := ProbabilityTheory.one_lt_log_log_of_sixteen_le (n := 16) le_rfl; norm_num at h16
  exact zero_lt_one.trans (h16.trans_le
    (Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hx)))

private lemma tendsto_lilDenom_atTop {σSq : ℝ} (hσ : 0 < σSq) :
    Tendsto (fun n : ℕ ↦ Real.sqrt (2 * σSq * (n : ℝ) * Real.log (Real.log (n : ℝ))))
      atTop atTop :=
  Real.tendsto_sqrt_atTop.comp <|
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 2 * σSq)).atTop_mul_atTop₀
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

private lemma lilDenom_pos_of_sixteen_le {σSq : ℝ} (hσ : 0 < σSq) {n : ℕ} (hn : 16 ≤ n) :
    0 < Real.sqrt (2 * σSq * (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
  Real.sqrt_pos.mpr (mul_pos (mul_pos (mul_pos two_pos hσ) (Nat.cast_pos.mpr (by omega)))
    (lt_trans zero_lt_one (ProbabilityTheory.one_lt_log_log_of_sixteen_le hn)))

private lemma lilDenom_mono_of_sixteen_le {σSq : ℝ} (hσ : 0 < σSq) {m n : ℕ}
    (hm : 16 ≤ m) (hmn : m ≤ n) :
    Real.sqrt (2 * σSq * (m : ℝ) * Real.log (Real.log (m : ℝ))) ≤
      Real.sqrt (2 * σSq * (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
  Real.sqrt_le_sqrt (mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmn) (by positivity))
    (Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < m)))
      (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hmn)))
    (lt_trans zero_lt_one (ProbabilityTheory.one_lt_log_log_of_sixteen_le hm)).le (by positivity))

private lemma ereal_le_coe_of_forall_le_add {z : EReal} {c : ℝ}
    (h : ∀ q : ℕ, z ≤ ((c + 1 / ((q : ℝ) + 1) : ℝ) : EReal)) : z ≤ (c : EReal) := by
  induction z using EReal.rec with
  | bot => exact bot_le
  | coe x =>
    rw [EReal.coe_le_coe_iff]
    have hlim : Tendsto (fun q : ℕ ↦ c + 1 / ((q : ℝ) + 1)) atTop (𝓝 c) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := c)).add
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    exact ge_of_tendsto hlim (.of_forall fun q ↦ EReal.coe_le_coe_iff.mp (h q))
  | top => exact absurd (h 0) (not_le_of_gt (EReal.coe_lt_top _))

private lemma coe_le_ereal_of_forall_sub_le {z : EReal} {c : ℝ}
    (h : ∀ q : ℕ, ((c - 1 / ((q : ℝ) + 5) : ℝ) : EReal) ≤ z) : (c : EReal) ≤ z := by
  induction z using EReal.rec with
  | bot => exact absurd (h 0) (not_le_of_gt (EReal.bot_lt_coe _))
  | coe x =>
    rw [EReal.coe_le_coe_iff]
    have hlim : Tendsto (fun q : ℕ ↦ c - 1 / ((q : ℝ) + 5)) atTop (𝓝 c) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := c)).sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    exact le_of_tendsto hlim (.of_forall fun q ↦ EReal.coe_le_coe_iff.mp (h q))
  | top => exact le_top

private lemma limsup_real_eq_of_limsup_ereal_eq {u : ℕ → ℝ} {c : ℝ}
    (h : Filter.limsup (fun n ↦ (u n : EReal)) atTop = (c : EReal)) :
    Filter.limsup u atTop = c := by
  have hlt_ev : ∀ b : ℝ, c < b → ∀ᶠ n in atTop, u n < b := fun b hb ↦
    (Filter.eventually_lt_of_limsup_lt (h ▸ EReal.coe_lt_coe_iff.mpr hb)).mono
      fun _ hn ↦ EReal.coe_lt_coe_iff.mp hn
  have hgt_fr : ∀ b : ℝ, b < c → ∃ᶠ n in atTop, b < u n := fun b hb ↦
    (Filter.frequently_lt_of_lt_limsup (h := h ▸ EReal.coe_lt_coe_iff.mpr hb)).mono
      fun _ hn ↦ EReal.coe_lt_coe_iff.mp hn
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop u :=
    ⟨c + 1, eventually_map.mpr ((hlt_ev (c + 1) (by linarith)).mono fun _ hn ↦ hn.le)⟩
  have hcob := IsCoboundedUnder.of_frequently_ge
    ((hgt_fr (c - 1) (by linarith)).mono fun _ hn ↦ hn.le)
  exact le_antisymm ((Filter.limsup_le_iff hcob hbdd).mpr hlt_ev)
    ((Filter.le_limsup_iff hcob hbdd).mpr hgt_fr)

private lemma limsup_ereal_add_of_tendsto_zero {u v : ℕ → ℝ} {c : ℝ}
    (hu : Filter.limsup (fun n ↦ (u n : EReal)) atTop = (c : EReal))
    (hv : Tendsto v atTop (𝓝 0)) :
    Filter.limsup (fun n ↦ ((u n + v n : ℝ) : EReal)) atTop = (c : EReal) := by
  refine le_antisymm (ereal_le_coe_of_forall_le_add fun q ↦ ?_)
    (coe_le_ereal_of_forall_sub_le fun q ↦ ?_)
  · let ε : ℝ := 1 / ((q : ℝ) + 1); have hε : 0 < ε := by positivity
    have hu_ev : ∀ᶠ n in atTop, u n < c + ε / 2 :=
      (Filter.eventually_lt_of_limsup_lt (hu ▸ EReal.coe_lt_coe_iff.mpr (by linarith))).mono
        fun _ hn ↦ EReal.coe_lt_coe_iff.mp hn
    refine Filter.limsup_le_of_le (h := ?_)
    filter_upwards [hu_ev, hv.eventually (gt_mem_nhds (by positivity : 0 < ε / 2))] with n h1 h2
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  · let ε : ℝ := 1 / ((q : ℝ) + 5); have hε : 0 < ε := by positivity
    have hu_fr : ∃ᶠ n in atTop, c - ε / 2 < u n :=
      (Filter.frequently_lt_of_lt_limsup (h := hu ▸ EReal.coe_lt_coe_iff.mpr (by linarith))).mono
        fun _ hn ↦ EReal.coe_lt_coe_iff.mp hn
    refine Filter.le_limsup_of_frequently_le
      ((hu_fr.and_eventually (hv.eventually (lt_mem_nhds (by linarith : -(ε / 2) < 0)))).mono
        fun _ ⟨h1, h2⟩ ↦ EReal.coe_le_coe_iff.mpr (by linarith))

private lemma summable_exp_neg_mul_log_log_floor_pow {θ p : ℝ} (hθ : 1 < θ) (hp : 1 < p) :
    Summable (fun k : ℕ ↦ Real.exp (-p * Real.log (Real.log ((⌊θ ^ k⌋₊ : ℕ) : ℝ)))) := by
  have hlogθ : 0 < Real.log θ := Real.log_pos hθ
  have hpow_top := tendsto_pow_atTop_atTop_of_one_lt hθ
  have hll_ge : ∀ᶠ k : ℕ in atTop,
      Real.log (k : ℝ) + Real.log (Real.log θ / 2) ≤
        Real.log (Real.log ((⌊θ ^ k⌋₊ : ℕ) : ℝ)) := by
    have hlog_ev := (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by positivity : 0 < Real.log θ / 2)).eventually_ge_atTop (Real.log 2)
    filter_upwards [hpow_top.eventually_ge_atTop 2, eventually_ge_atTop 1, hlog_ev]
      with k hpk hk1 hkl
    have hnk : θ ^ k / 2 ≤ ((⌊θ ^ k⌋₊ : ℕ) : ℝ) := by linarith [Nat.lt_floor_add_one (θ ^ k)]
    have hlog_ge : (k : ℝ) * (Real.log θ / 2) ≤ Real.log ((⌊θ ^ k⌋₊ : ℕ) : ℝ) := by
      have h1 := Real.log_le_log (by positivity : 0 < θ ^ k / 2) hnk
      rw [Real.log_div (pow_pos (by linarith) k).ne' two_ne_zero, Real.log_pow] at h1
      change Real.log 2 ≤ (Real.log θ / 2) * (k : ℝ) at hkl; linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have h2 := Real.log_le_log (by positivity : 0 < (k : ℝ) * (Real.log θ / 2)) hlog_ge
    rwa [Real.log_mul hk_pos.ne' (by positivity)] at h2
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hll_ge.and (eventually_ge_atTop 1))
  rw [← summable_nat_add_iff K]
  let C : ℝ := Real.exp (-p * Real.log (Real.log θ / 2))
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun m ↦ ?_)
    (((Real.summable_nat_rpow_inv.mpr hp).comp_injective (add_left_injective K)).mul_left C)
  obtain ⟨hll, hk1⟩ := hK (m + K) (Nat.le_add_left K m)
  have hk_pos : (0 : ℝ) < ((m + K : ℕ) : ℝ) := Nat.cast_pos.mpr hk1
  calc Real.exp (-p * Real.log (Real.log ((⌊θ ^ (m + K)⌋₊ : ℕ) : ℝ)))
      ≤ Real.exp (-p * (Real.log ((m + K : ℕ) : ℝ) + Real.log (Real.log θ / 2))) :=
        Real.exp_le_exp.mpr (by nlinarith)
    _ = C * Real.exp (-(Real.log ((m + K : ℕ) : ℝ) * p)) := by
        dsimp only [C]; rw [← Real.exp_add]; congr 1; ring
    _ = C * (((m + K : ℕ) : ℝ) ^ p)⁻¹ := by rw [Real.exp_neg, ← Real.rpow_def_of_pos hk_pos]

private lemma tendsto_floor_pow_div_floor_pow {θ : ℝ} (hθ : 1 < θ) :
    Tendsto (fun k : ℕ ↦ ((⌊θ ^ (k + 1)⌋₊ : ℕ) : ℝ) / ((⌊θ ^ k⌋₊ : ℕ) : ℝ)) atTop (𝓝 θ) := by
  have hpow_top := tendsto_pow_atTop_atTop_of_one_lt hθ
  have hratio : Tendsto (fun k : ℕ ↦ ((⌊θ ^ k⌋₊ : ℕ) : ℝ) / θ ^ k) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub hpow_top.inv_tendsto_atTop)
      tendsto_const_nhds ?_ (.of_forall fun k ↦
        (div_le_one (pow_pos (by linarith) k)).mpr (Nat.floor_le (pow_nonneg (by linarith) k)))
    filter_upwards [hpow_top.eventually_gt_atTop 0] with k hk
    dsimp only [Pi.inv_apply]; rw [le_div_iff₀ hk, sub_mul, one_mul, inv_mul_cancel₀ hk.ne']
    linarith [Nat.lt_floor_add_one (θ ^ k)]
  have hdiv := ((hratio.comp (tendsto_add_atTop_nat 1)).const_mul θ).div hratio one_ne_zero
  simp only [mul_one, div_one] at hdiv
  refine hdiv.congr' (hpow_top.eventually_ge_atTop 1 |>.mono fun k hk ↦ ?_)
  have hfl_pos : (0 : ℝ) < ((⌊θ ^ k⌋₊ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.floor_pos.mpr hk)
  have hpow_pos : (0 : ℝ) < θ ^ k := by linarith
  dsimp only [Pi.div_apply, Function.comp_apply]
  rw [pow_succ']; field_simp [hpow_pos.ne', hfl_pos.ne', (show θ ≠ 0 by linarith)]

private lemma tendsto_floor_pow_atTop {θ : ℝ} (hθ : 1 < θ) :
    Tendsto (fun k : ℕ ↦ ⌊θ ^ k⌋₊) atTop atTop :=
  tendsto_atTop_atTop.mpr fun M ↦ by
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt hθ).eventually_ge_atTop (M : ℝ))
    exact ⟨K, fun k hk ↦ Nat.le_floor (hK k hk)⟩

private lemma sqrt_pow_nat {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : Real.sqrt (x ^ k) = Real.sqrt x ^ k := by
  induction k with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx m), ih]

private lemma tendsto_log_log_add_div_log_log {L n : ℕ → ℕ} {c : ℝ} (hc : 1 / 2 < c)
    (hn_top : Tendsto n atTop atTop) (hLn_le : ∀ k, L k ≤ n k)
    (hdiv : Tendsto (fun k : ℕ ↦ (L k : ℝ) / (n k : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun k : ℕ ↦ Real.log (Real.log ((L k : ℝ) + 16)) / Real.log (Real.log (n k : ℝ)))
      atTop (𝓝 1) := by
  have hlogn_top : Tendsto (fun k : ℕ ↦ Real.log (n k : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp hn_top
  have hll_top : Tendsto (fun k : ℕ ↦ Real.log (Real.log (n k : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlogn_top
  have hlo : Tendsto (fun k : ℕ ↦ 1 - Real.log 2 / Real.log (Real.log (n k : ℝ))) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop hll_top)
  have hhi : Tendsto (fun k : ℕ ↦ 1 + Real.log 2 / Real.log (Real.log (n k : ℝ))) atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop hll_top)
  have hsq : ∀ᶠ k : ℕ in atTop,
      1 - Real.log 2 / Real.log (Real.log (n k : ℝ)) ≤
        Real.log (Real.log ((L k : ℝ) + 16)) / Real.log (Real.log (n k : ℝ)) ∧
      Real.log (Real.log ((L k : ℝ) + 16)) / Real.log (Real.log (n k : ℝ)) ≤
        1 + Real.log 2 / Real.log (Real.log (n k : ℝ)) := by
    filter_upwards [hn_top.eventually_ge_atTop 16, hdiv.eventually (lt_mem_nhds hc),
      hlogn_top.eventually_ge_atTop (2 * Real.log 2)] with k hk16 hLhalf hlog2
    have hnk_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogn_pos : 0 < Real.log (n k : ℝ) := by linarith [Real.log_pos one_lt_two]
    have hlln_pos : 0 < Real.log (Real.log (n k : ℝ)) :=
      lt_trans zero_lt_one (ProbabilityTheory.one_lt_log_log_of_sixteen_le hk16)
    have h16 : (16 : ℝ) ≤ (n k : ℝ) := by exact_mod_cast hk16
    have hL16_ge : (n k : ℝ) / 2 ≤ (L k : ℝ) + 16 := by
      linarith [((lt_div_iff₀ hnk_pos).mp hLhalf).le]
    have hL16_le : (L k : ℝ) + 16 ≤ 2 * (n k : ℝ) := by
      linarith [Nat.cast_le (α := ℝ).mpr (hLn_le k)]
    have hlog_lo : Real.log (n k : ℝ) / 2 ≤ Real.log ((L k : ℝ) + 16) := by
      have h1 := Real.log_le_log (by positivity : 0 < (n k : ℝ) / 2) hL16_ge
      rw [Real.log_div hnk_pos.ne' two_ne_zero] at h1; linarith
    have hlog_hi : Real.log ((L k : ℝ) + 16) ≤ 2 * Real.log (n k : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hL16_le
      rw [Real.log_mul two_ne_zero hnk_pos.ne'] at h1; linarith
    have hll_lo : Real.log (Real.log (n k : ℝ)) - Real.log 2 ≤
        Real.log (Real.log ((L k : ℝ) + 16)) := by
      have h1 := Real.log_le_log (by positivity : 0 < Real.log (n k : ℝ) / 2) hlog_lo
      rwa [Real.log_div hlogn_pos.ne' two_ne_zero] at h1
    have hll_hi : Real.log (Real.log ((L k : ℝ) + 16)) ≤
        Real.log (Real.log (n k : ℝ)) + Real.log 2 := by
      have h1 := Real.log_le_log (by linarith : 0 < Real.log ((L k : ℝ) + 16)) hlog_hi
      rw [Real.log_mul two_ne_zero hlogn_pos.ne'] at h1; linarith
    refine ⟨?_, ?_⟩
    · rw [← div_self hlln_pos.ne', ← sub_div]
      exact div_le_div_of_nonneg_right hll_lo hlln_pos.le
    · rw [← div_self hlln_pos.ne', ← add_div]
      exact div_le_div_of_nonneg_right hll_hi hlln_pos.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi (hsq.mono fun _ h ↦ h.1)
    (hsq.mono fun _ h ↦ h.2)

private lemma lil_block_prob_not_summable {R : ℕ} (hR4 : 4 ≤ R)
    {L : ℕ → ℕ} (hL_top : Tendsto L atTop atTop) (hL_le : ∀ k, L k ≤ R ^ k)
    {a : ℕ → ℝ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4)
    (ha_sq : ∀ k, a (L k) ^ 2 = (1 - η / 2) ^ 2 * (2 * Real.log (Real.log ((L k : ℝ) + 16))))
    {p : ℕ → ℝ} (hp_pos_ev : ∀ᶠ m in atTop, 0 < p m)
    (hp_lim : Tendsto (fun m ↦ 1 / a m ^ 2 * Real.log (p m)) atTop (𝓝 (-(1 / 2 : ℝ))))
    {A_prob : ℕ → ℝ} (hp_le_A : ∀ k, p (L k) ≤ A_prob k) : ¬ Summable A_prob := by
  have h1mη2 : 0 < 1 - η / 2 := by linarith
  let c₁ : ℝ := (1 + (1 - η / 2) ^ 2) / 2; have hc1_lt : c₁ < 1 := by dsimp only [c₁]; nlinarith
  have ht1_lt : -(c₁ / (1 - η / 2) ^ 2) / 2 < -(1 / 2 : ℝ) := by
    have : 1 < c₁ / (1 - η / 2) ^ 2 := by
      rw [one_lt_div (by positivity)]; dsimp only [c₁]; nlinarith
    linarith
  have htail_ge : ∀ᶠ k : ℕ in atTop, (Real.log (R : ℝ))⁻¹ * (1 / ((k : ℝ) + 1)) ≤ A_prob k := by
    filter_upwards [hL_top.eventually hp_pos_ev,
      (hp_lim.comp hL_top).eventually (lt_mem_nhds ht1_lt), eventually_ge_atTop 2]
      with k hpk hlim hk2
    have hll_pos : 0 < Real.log (Real.log ((L k : ℝ) + 16)) :=
      log_log_pos_of_sixteen_le (by linarith [Nat.cast_nonneg (α := ℝ) (L k)])
    have ha_pos : 0 < a (L k) ^ 2 := by rw [ha_sq k]; positivity
    have hlog_ge : -Real.log (Real.log ((L k : ℝ) + 16)) ≤ Real.log (p (L k)) := by
      have h1 : -(c₁ / (1 - η / 2) ^ 2) / 2 * a (L k) ^ 2 ≤ Real.log (p (L k)) := by
        have h := mul_le_mul_of_nonneg_left hlim.le ha_pos.le
        dsimp only [Function.comp_apply] at h
        rw [one_div_mul_eq_div, mul_div_cancel₀ _ ha_pos.ne'] at h; linarith
      have h2 : -(c₁ / (1 - η / 2) ^ 2) / 2 * a (L k) ^ 2 =
          -c₁ * Real.log (Real.log ((L k : ℝ) + 16)) := by
        rw [ha_sq k, show -(c₁ / (1 - η / 2) ^ 2) / 2 *
            ((1 - η / 2) ^ 2 * (2 * Real.log (Real.log ((L k : ℝ) + 16)))) =
          -(c₁ / (1 - η / 2) ^ 2 * (1 - η / 2) ^ 2) * Real.log (Real.log ((L k : ℝ) + 16)) by ring,
          div_mul_cancel₀ c₁ (pow_ne_zero 2 h1mη2.ne')]
      rw [h2] at h1; linarith [mul_le_mul_of_nonneg_right hc1_lt.le hll_pos.le]
    have hlog_Lk_pos : 0 < Real.log ((L k : ℝ) + 16) :=
      Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) (L k)])
    have hp_ge_inv : (Real.log ((L k : ℝ) + 16))⁻¹ ≤ p (L k) := by
      have h1 := Real.exp_le_exp.mpr hlog_ge
      rwa [Real.exp_neg, Real.exp_log hlog_Lk_pos, Real.exp_log hpk] at h1
    have hLk16_le : (L k : ℝ) + 16 ≤ (R : ℝ) ^ (k + 1) := by
      have h16_le : (16 : ℕ) ≤ R ^ k := (by norm_num : 16 = 4 ^ 2).trans_le
        ((Nat.pow_le_pow_left hR4 2).trans (Nat.pow_le_pow_right (by omega) hk2))
      have h2R : (2 : ℝ) * (R : ℝ) ^ k ≤ (R : ℝ) ^ (k + 1) := by
        rw [pow_succ']; exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2 ≤ R))
          (pow_nonneg (by positivity) k)
      linarith [show (L k : ℝ) ≤ (R : ℝ) ^ k by exact_mod_cast hL_le k,
        show (16 : ℝ) ≤ (R : ℝ) ^ k by exact_mod_cast h16_le]
    have hlog_le : Real.log ((L k : ℝ) + 16) ≤ ((k : ℝ) + 1) * Real.log (R : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hLk16_le
      rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at h1
    have hinv_le : (Real.log (R : ℝ))⁻¹ * (1 / ((k : ℝ) + 1)) ≤ (Real.log ((L k : ℝ) + 16))⁻¹ := by
      rw [one_div, ← mul_inv, mul_comm]; exact inv_anti₀ hlog_Lk_pos hlog_le
    exact (hinv_le.trans hp_ge_inv).trans (hp_le_A k)
  obtain ⟨K, hK⟩ := eventually_atTop.mp htail_ge; intro hsum
  have hR_gt1 : (1 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 1 < R)
  have h0 : Summable (fun m : ℕ ↦ (Real.log (R : ℝ))⁻¹ * (1 / ((m + (K + 1) : ℕ) : ℝ))) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity [Real.log_pos hR_gt1]) (fun m ↦ by
      simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one, add_assoc] using
        hK (m + K) (Nat.le_add_left K m)) (hsum.comp_injective (add_left_injective K))
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff (K + 1)).mp (by
    simpa only [mul_inv_cancel_left₀ (Real.log_pos hR_gt1).ne'] using
      h0.mul_left (Real.log (R : ℝ))))

private lemma lil_block_geom_setup {R : ℕ} (hR4 : 4 ≤ R) :
    let n : ℕ → ℕ := fun k ↦ R ^ k; let g : ℕ → ℕ := fun k ↦ 2 * k ^ 2
    let s : ℕ → ℕ := fun k ↦ n (k - 1) + g k; let L : ℕ → ℕ := fun k ↦ n k - s k
    Tendsto n atTop atTop ∧ Tendsto (fun k : ℕ ↦ (g k : ℝ) / Real.sqrt (n k : ℝ)) atTop (𝓝 0) ∧
      (∀ᶠ k : ℕ in atTop, s k + 16 ≤ n k) ∧
      Tendsto (fun k : ℕ ↦ (L k : ℝ) / (n k : ℝ)) atTop (𝓝 (1 - 1 / (R : ℝ))) ∧
      Tendsto L atTop atTop := by
  intro n g s L
  have hR_gt1 : (1 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 1 < R)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hn_top : Tendsto n atTop atTop := tendsto_atTop_atTop.mpr fun M ↦ by
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt hR_gt1).eventually_ge_atTop (M : ℝ))
    exact ⟨K, fun k hk ↦ by exact_mod_cast hK k hk⟩
  have hg_div_n : Tendsto (fun k : ℕ ↦ (g k : ℝ) / (n k : ℝ)) atTop (𝓝 0) := by
    simpa only [g, n, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, mul_div_assoc, mul_zero] using
      (tendsto_pow_const_div_const_pow_of_one_lt 2 hR_gt1).const_mul (2 : ℝ)
  have hg_div_sqrt_n : Tendsto (fun k : ℕ ↦ (g k : ℝ) / Real.sqrt (n k : ℝ)) atTop (𝓝 0) := by
    have hsqrtR : (1 : ℝ) < Real.sqrt (R : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hR_gt1
    refine (by simpa only [mul_zero] using
      (tendsto_pow_const_div_const_pow_of_one_lt 2 hsqrtR).const_mul (2 : ℝ) :
      Tendsto (fun k : ℕ ↦ 2 * ((k : ℝ) ^ 2 / Real.sqrt (R : ℝ) ^ k)) atTop (𝓝 0)).congr fun k ↦ ?_
    dsimp only [g, n]; rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_pow,
      sqrt_pow_nat hR_pos.le, mul_div_assoc]
  have hs_div_n : Tendsto (fun k : ℕ ↦ (s k : ℝ) / (n k : ℝ)) atTop (𝓝 (1 / (R : ℝ))) := by
    refine (by simpa only [add_zero] using (tendsto_const_nhds (x := 1 / (R : ℝ))).add hg_div_n :
      Tendsto (fun k : ℕ ↦ 1 / (R : ℝ) + (g k : ℝ) / (n k : ℝ)) atTop (𝓝 (1 / (R : ℝ)))).congr'
      ((eventually_ge_atTop 1).mono fun k _ ↦ ?_)
    dsimp only [s, n]; rw [Nat.cast_add, add_div, Nat.cast_pow, Nat.cast_pow]; congr 1
    rw [show k = (k - 1) + 1 by omega, pow_succ, Nat.add_sub_cancel]
    field_simp [(pow_pos hR_pos (k - 1)).ne', hR_pos.ne']
  have hs_le_n_ev : ∀ᶠ k : ℕ in atTop, s k + 16 ≤ n k := by
    have hlt : 1 / (R : ℝ) < 1 / 2 := by
      rw [div_lt_div_iff₀ hR_pos two_pos]; linarith [show (4 : ℝ) ≤ (R : ℝ) by exact_mod_cast hR4]
    filter_upwards [hs_div_n.eventually (gt_mem_nhds hlt), hn_top.eventually_ge_atTop 32]
      with k hsk hnk32
    have hnk_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs_lt : (s k : ℝ) < (n k : ℝ) / 2 := by
      have h := mul_lt_mul_of_pos_right hsk hnk_pos
      rwa [div_mul_cancel₀ _ hnk_pos.ne', one_div, inv_mul_eq_div] at h
    exact_mod_cast (by linarith [show (32 : ℝ) ≤ (n k : ℝ) by exact_mod_cast hnk32] :
      (s k : ℝ) + 16 ≤ (n k : ℝ))
  have hL_div_n : Tendsto (fun k : ℕ ↦ (L k : ℝ) / (n k : ℝ)) atTop (𝓝 (1 - 1 / (R : ℝ))) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hs_div_n).congr'
      ((hs_le_n_ev.and (eventually_ge_atTop 1)).mono fun k ⟨_, _⟩ ↦ by
        have hnk_pos : (0 : ℝ) < (n k : ℝ) := by exact_mod_cast (by omega : 0 < n k)
        dsimp only [L]; rw [Nat.cast_sub (by omega : s k ≤ n k), sub_div, div_self hnk_pos.ne'])
  have hhalf_lt : (1 / 2 : ℝ) < 1 - 1 / (R : ℝ) := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
      (by exact_mod_cast hR4 : (4 : ℝ) ≤ R)]
  have hL_top : Tendsto L atTop atTop := tendsto_atTop_atTop.mpr fun M ↦ by
    obtain ⟨K, hK⟩ := eventually_atTop.mp ((hL_div_n.eventually (lt_mem_nhds hhalf_lt)).and
      (hn_top.eventually_ge_atTop (2 * M)))
    refine ⟨K, fun k hk ↦ ?_⟩; obtain ⟨h1, h2⟩ := hK k hk
    have hL_ge : (1 / 2 : ℝ) * (n k : ℝ) ≤ (L k : ℝ) := by
      rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) (n k)) with h0 | hp
      · rw [← h0, mul_zero]; exact Nat.cast_nonneg _
      · exact ((lt_div_iff₀ hp).mp h1).le
    exact_mod_cast (by linarith [show (2 * M : ℝ) ≤ (n k : ℝ) by exact_mod_cast h2] :
      (M : ℝ) ≤ (L k : ℝ))
  exact ⟨hn_top, hg_div_sqrt_n, hs_le_n_ev, hL_div_n, hL_top⟩

private lemma lil_block_main_lim {σSq R Bf₀ C_hol ρ η : ℝ} (hvar : 0 < σSq)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hBf₀_nn : 0 ≤ Bf₀) (hC_nn : 0 ≤ C_hol)
    {n g r L : ℕ → ℕ} (hn_top : Tendsto n atTop atTop)
    (hLn_le : ∀ k, L k ≤ n k) (hr_ge : ∀ k, k ≤ r k)
    (hg_div_sqrt_n : Tendsto (fun k : ℕ ↦ (g k : ℝ) / Real.sqrt (n k : ℝ)) atTop (𝓝 0))
    (hL_div_n : Tendsto (fun k : ℕ ↦ (L k : ℝ) / (n k : ℝ)) atTop (𝓝 (1 - 1 / R)))
    (hhalf_lt : (1 / 2 : ℝ) < 1 - 1 / R) :
    let den : ℕ → ℝ := fun m ↦ Real.sqrt (2 * σSq * (m : ℝ) * Real.log (Real.log (m : ℝ)))
    let rhs : ℕ → ℝ := fun k ↦
      (1 - η / 2) * Real.sqrt ((L k : ℝ) / (n k : ℝ)) *
        Real.sqrt (Real.log (Real.log ((L k : ℝ) + 16)) / Real.log (Real.log (n k : ℝ))) -
      2 / Real.sqrt R - (Bf₀ * (g k : ℝ) + C_hol * ρ ^ (r k)) / den (n k)
    Tendsto rhs atTop (𝓝 ((1 - η / 2) * Real.sqrt (1 - 1 / R) - 2 / Real.sqrt R)) := by
  intro den rhs
  have h1 : Tendsto (fun k : ℕ ↦ (1 - η / 2) * Real.sqrt ((L k : ℝ) / (n k : ℝ)) *
      Real.sqrt (Real.log (Real.log ((L k : ℝ) + 16)) / Real.log (Real.log (n k : ℝ))))
      atTop (𝓝 ((1 - η / 2) * Real.sqrt (1 - 1 / R))) := by
    simpa only [Function.comp_apply, Real.sqrt_one, mul_one] using
      ((Real.continuous_sqrt.continuousAt.tendsto.comp hL_div_n).const_mul (1 - η / 2)).mul
        (Real.continuous_sqrt.continuousAt.tendsto.comp
          (tendsto_log_log_add_div_log_log hhalf_lt hn_top hLn_le hL_div_n))
  have herr1 : Tendsto (fun k : ℕ ↦ (Bf₀ * (g k : ℝ)) / den (n k)) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun k ↦ div_nonneg (mul_nonneg hBf₀_nn (Nat.cast_nonneg _))
        (Real.sqrt_nonneg _)) ?_
      (by simpa only [mul_zero] using hg_div_sqrt_n.const_mul (Bf₀ / Real.sqrt (2 * σSq)))
    filter_upwards [hn_top.eventually_ge_atTop 16] with k hk16
    have hnk_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden_ge : Real.sqrt (2 * σSq) * Real.sqrt (n k : ℝ) ≤ den (n k) := by
      dsimp only [den]; rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (le_mul_of_one_le_right (by positivity)
        (ProbabilityTheory.one_lt_log_log_of_sixteen_le hk16).le)
    exact (div_le_div_of_nonneg_left (mul_nonneg hBf₀_nn (Nat.cast_nonneg _))
      (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr hnk_pos))
      hden_ge).trans_eq (by ring)
  have herr2 : Tendsto (fun k : ℕ ↦ (C_hol * ρ ^ (r k)) / den (n k)) atTop (𝓝 0) :=
    (squeeze_zero (fun _ ↦ mul_nonneg hC_nn (pow_nonneg hρ0 _))
      (fun k ↦ mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1.le (hr_ge k)) hC_nn)
      (by simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C_hol)).div_atTop
      ((tendsto_lilDenom_atTop hvar).comp hn_top)
  have herr : Tendsto (fun k : ℕ ↦ (Bf₀ * (g k : ℝ) + C_hol * ρ ^ (r k)) / den (n k))
      atTop (𝓝 0) := by simpa only [add_zero, add_div] using herr1.add herr2
  simpa only [sub_zero] using (h1.sub (tendsto_const_nhds (x := 2 / Real.sqrt R))).sub herr

private lemma abs_birkhoffSum_sub_le_holder_pow {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [TopologicalSpace ι] {T : ι → ι → Prop} {ρ lam : ℝ} {ψ h : OneSidedMarkovSpace T → ℝ}
    {m ν : Measure (OneSidedMarkovSpace T)} {νHat : Measure (TwoSidedMarkovSpace T)}
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsOneSidedHolder ρ f) {L r : ℕ}
    {z y : OneSidedMarkovSpace T} (hagr : OneSidedAgreesUpTo (L + r) z y) :
    |birkhoffSum (oneSidedMarkovShift T) f L z - birkhoffSum (oneSidedMarkovShift T) f L y| ≤
      (oneSidedHolderSeminorm ρ f / (1 - ρ)) * ρ ^ r := by
  have hρ0 := H.rho_pos; have h1ρ : 0 < 1 - ρ := sub_pos.mpr H.rho_lt_one
  rw [birkhoffSum, birkhoffSum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j ∈ Finset.range L,
      |f ((oneSidedMarkovShift T)^[j] z) - f ((oneSidedMarkovShift T)^[j] y)| ≤
        oneSidedHolderSeminorm ρ f * ρ ^ (L - 1 - j + r) := fun j hj ↦ by
    have hjL := Finset.mem_range.mp hj
    exact (abs_sub_le_oneSidedHolderSeminorm_mul_pow hf (fun t ht ↦ by
      rw [oneSidedMarkovShift_iterate_val_apply, oneSidedMarkovShift_iterate_val_apply]
      exact hagr (t + j) (by omega) : OneSidedAgreesUpTo (L - j + r) _ _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0.le H.rho_lt_one.le (by omega))
        (oneSidedHolderSeminorm_nonneg hρ0 f))
  have hgeom : ∑ j ∈ Finset.range L, ρ ^ j ≤ (1 - ρ)⁻¹ := by
    rw [geom_sum_eq H.rho_lt_one.ne, show (ρ ^ L - 1) / (ρ - 1) = (1 - ρ ^ L) / (1 - ρ) by
      have : ρ - 1 ≠ 0 := sub_ne_zero.mpr H.rho_lt_one.ne; field_simp [this, h1ρ.ne']; ring,
      div_le_iff₀ h1ρ, inv_mul_cancel₀ h1ρ.ne']
    exact sub_le_self 1 (pow_nonneg hρ0.le L)
  calc ∑ j ∈ Finset.range L, |f ((oneSidedMarkovShift T)^[j] z) - f ((oneSidedMarkovShift T)^[j] y)|
      ≤ ∑ j ∈ Finset.range L, oneSidedHolderSeminorm ρ f * ρ ^ (L - 1 - j + r) :=
        Finset.sum_le_sum hterm
    _ = (oneSidedHolderSeminorm ρ f * ρ ^ r) * ∑ j ∈ Finset.range L, ρ ^ j := by
        rw [← Finset.sum_range_reflect (fun j ↦ ρ ^ j) L]
        simp_rw [pow_add, ← mul_assoc, mul_comm _ (ρ ^ r), mul_assoc, ← Finset.mul_sum]
    _ ≤ (oneSidedHolderSeminorm ρ f * ρ ^ r) * (1 - ρ)⁻¹ :=
        mul_le_mul_of_nonneg_left hgeom
          (mul_nonneg (oneSidedHolderSeminorm_nonneg hρ0 f) (pow_nonneg hρ0.le r))
    _ = (oneSidedHolderSeminorm ρ f / (1 - ρ)) * ρ ^ r := by ring

end PrivateLilHelpers

/-! ### 3. Law of the Iterated Logarithm for Hölder Observables under Ruelle–Gibbs Measures -/

namespace IsRuelleGibbsEquilibrium

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι]
  [MeasurableSingletonClass ι]
  {T : ι → ι → Prop} {ρ lam : ℝ} {ψ h : OneSidedMarkovSpace T → ℝ}
  {m ν : Measure (OneSidedMarkovSpace T)} {νHat : Measure (TwoSidedMarkovSpace T)}
  (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
include H

private lemma gordin_decomp_lil {f : OneSidedMarkovSpace T → ℝ} (hf : IsOneSidedHolder ρ f) :
    let v := normalizedTransferOp T ψ lam h (poissonOneSided T ψ lam h ν f)
    IsOneSidedHolder ρ v ∧
      ∀ (n : ℕ) (x : OneSidedMarkovSpace T),
        birkhoffSum (oneSidedMarkovShift T) f n x - (n : ℝ) * ∫ y, f y ∂ν =
          birkhoffSum (oneSidedMarkovShift T) (gordinDefect T ψ lam h ν f) n x +
            (v ((oneSidedMarkovShift T)^[n] x) - v x) := by
  intro v; let σ₁ := oneSidedMarkovShift T; let u := poissonOneSided T ψ lam h ν f
  have hpois := H.poissonOneSided_sub_normalizedTransferOp hf
  have hv_hol : IsOneSidedHolder ρ v := by
    rw [show v = u - (f - fun _ ↦ ∫ y, f y ∂ν) from funext fun x ↦ by
      simp only [Pi.sub_apply]; linarith [hpois x]]
    exact (H.isOneSidedHolder_poissonOneSided hf).sub (hf.sub (isOneSidedHolder_const H.rho_pos _))
  refine ⟨hv_hol, fun n x ↦ ?_⟩
  let f₀ : OneSidedMarkovSpace T → ℝ := fun y ↦ f y - ∫ z, f z ∂ν
  have h1 : birkhoffSum σ₁ f n x - (n : ℝ) * ∫ y, f y ∂ν = birkhoffSum σ₁ f₀ n x := by
    simp only [f₀, birkhoffSum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  have h2 : f₀ = gordinDefect T ψ lam h ν f + (fun y ↦ v (σ₁ y) - v y) := funext fun y ↦ by
    simp only [Pi.add_apply, f₀]; linarith [hpois y, gordinDefect_def T ψ lam h ν f y]
  rw [h1, h2, birkhoffSum_add_apply, IsDiscreteCoboundaryWith.birkhoffSum_eq (fun _ ↦ rfl) n x]

private lemma eventually_suffix_sum_gordinDefect_le {f : OneSidedMarkovSpace T → ℝ}
    (hf : IsOneSidedHolder ρ f) (hvar : 0 < asymptoticVariance (oneSidedMarkovShift T) f ν)
    {BM d η : ℝ} (hBM_pos : 0 < BM) (hd_pos : 0 < d) (hη0 : 0 < η)
    (hd_le_var : d ≤ η ^ 2 * asymptoticVariance (oneSidedMarkovShift T) f ν / (16 * BM ^ 2))
    (hM_bd : ∀ x, |gordinDefect T ψ lam h ν f x| ≤ BM)
    {n : ℕ → ℕ} (hn_top : Tendsto n atTop atTop)
    (hL_ratio : Tendsto (fun k : ℕ ↦ ((n (k + 1) - n k : ℕ) : ℝ) / (n k : ℝ)) atTop (𝓝 d)) :
    let σ₁ := oneSidedMarkovShift T; let σSq := asymptoticVariance σ₁ f ν
    let M := gordinDefect T ψ lam h ν f; let n : ℕ → ℕ := n
    let a : ℕ → ℝ := fun k ↦ Real.sqrt (2 * σSq * (n k : ℝ) * Real.log (Real.log (n k : ℝ)))
    ∀ᶠ k : ℕ in atTop,
      ν.real {x | ∃ j ≤ n (k + 1) - n k, (η / 2) * a k ≤
          ∑ r ∈ Finset.range j, (-M (σ₁^[n k + (n (k + 1) - n k - 1 - r)] x))} ≤
        Real.exp (-2 * Real.log (Real.log (n k : ℝ))) := by
  have := H.isProbabilityMeasure_nu; intro σ₁ σSq M _ a
  have hM_m : Measurable M := (H.isOneSidedHolder_gordinDefect hf).measurable H.rho_lt_one
  filter_upwards [hn_top.eventually_ge_atTop 16,
    hL_ratio.eventually (gt_mem_nhds (by linarith : d < 2 * d)),
    hL_ratio.eventually (lt_mem_nhds hd_pos)] with k hk16 hL_hi hL_lo
  have hnk_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < n (k + 1) - n k := Nat.cast_pos.mp (by
    have h := mul_pos hL_lo hnk_pos; rwa [div_mul_cancel₀ _ hnk_pos.ne'] at h)
  let L_k := n (k + 1) - n k
  let 𝒢_k : ℕ → MeasurableSpace (OneSidedMarkovSpace T) :=
    fun i ↦ MeasurableSpace.comap (σ₁^[n k + i]) inferInstance
  have hdoob := measureReal_sup_suffix_sum_ge_le_of_antitone_bounded (μ := ν) (𝒢 := 𝒢_k)
    (fun _ _ hij ↦ MeasurableSpace.comap_iterate_antitone (measurable_oneSidedMarkovShift T)
      (Nat.add_le_add_left hij (n k)))
    (fun i ↦ MeasurableSpace.comap_iterate_le (measurable_oneSidedMarkovShift T) (n k + i))
    (Y := fun i x ↦ -M (σ₁^[n k + i] x)) hBM_pos hL_pos
    (fun i _ ↦ stronglyMeasurable_comp_iterate_comap hM_m.neg.stronglyMeasurable (n k + i))
    (fun i _ ↦ .of_forall fun x ↦ by rw [abs_neg]; exact hM_bd _)
    (fun i _ ↦ (condExp_neg (fun x ↦ M (σ₁^[n k + i] x)) (𝒢_k (i + 1))).trans <| by
      filter_upwards [H.condExp_gordinDefect_comp_iterate_eq_zero hf (n k + i)] with x hx
      simp only [𝒢_k, add_assoc, Pi.neg_apply, Pi.zero_apply] at hx ⊢; rw [hx, neg_zero])
    (by positivity : 0 ≤ (η / 2) * a k)
  refine hdoob.trans (Real.exp_le_exp.mpr ?_)
  have hll_pos : 0 < Real.log (Real.log (n k : ℝ)) :=
    lt_trans zero_lt_one (ProbabilityTheory.one_lt_log_log_of_sixteen_le hk16)
  have ha_sq : a k ^ 2 = 2 * σSq * (n k : ℝ) * Real.log (Real.log (n k : ℝ)) :=
    Real.sq_sqrt (by positivity)
  have hL_le : (L_k : ℝ) ≤ 2 * d * (n k : ℝ) := (div_le_iff₀ hnk_pos).mp hL_hi.le
  have hcoeff : 2 * (2 * (L_k : ℝ) * BM ^ 2) ≤ (η / 2) ^ 2 * (2 * σSq * (n k : ℝ)) := by
    have h1 : d * (16 * BM ^ 2) ≤ η ^ 2 * σSq := (le_div_iff₀ (by positivity)).mp hd_le_var
    nlinarith [sq_nonneg BM]
  rw [neg_div, show -2 * Real.log (Real.log (n k : ℝ)) = -(2 * Real.log (Real.log (n k : ℝ)))
    by ring, neg_le_neg_iff, le_div_iff₀ (by positivity : 0 < 2 * (L_k : ℝ) * BM ^ 2),
    mul_pow, ha_sq]; nlinarith

private lemma eventually_endpoint_sum_gordinDefect_le {f : OneSidedMarkovSpace T → ℝ}
    (hf : IsOneSidedHolder ρ f) (hvar : 0 < asymptoticVariance (oneSidedMarkovShift T) f ν)
    {θ η : ℝ} (hθ : 1 < θ) (hθ_le : θ ≤ 1 + η / 4) (hη0 : 0 < η) :
    let σ₁ := oneSidedMarkovShift T; let σSq := asymptoticVariance σ₁ f ν
    let M := gordinDefect T ψ lam h ν f; let n : ℕ → ℕ := fun k ↦ ⌊θ ^ k⌋₊
    let a : ℕ → ℝ := fun k ↦ Real.sqrt (2 * σSq * (n k : ℝ) * Real.log (Real.log (n k : ℝ)))
    ∀ᶠ k : ℕ in atTop,
      ν.real {x | (1 + η / 2) * a k ≤ birkhoffSum σ₁ M (n (k + 1)) x} ≤
        Real.exp (-(1 + η / 8) * Real.log (Real.log (n k : ℝ))) := by
  intro σ₁ σSq M n a
  have hn_top : Tendsto n atTop atTop := tendsto_floor_pow_atTop hθ
  have hn_ratio := tendsto_floor_pow_div_floor_pow hθ
  have hn_inv : Tendsto (fun k : ℕ ↦ ((n k : ℕ) : ℝ) / ((n (k + 1) : ℕ) : ℝ)) atTop (𝓝 θ⁻¹) := by
    simpa only [inv_div] using hn_ratio.inv₀ (by linarith)
  let ε : ℝ := min (η / 4) (1 / 2)
  have hε_mem : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_min (by positivity) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨δ, hδ, C₃, C₄, C₁, C₀, Cc, _, _, _, _, _, hcgf⟩ :=
    H.forall_eps_cgf_bounds_birkhoffSum_gordinDefect hf ε hε_mem
  let t : ℕ → ℝ := fun k ↦ ((1 + η / 2) * a k) / ((1 + ε) * (n (k + 1) : ℝ) * σSq)
  have ht_zero : Tendsto t atTop (𝓝 0) := by
    have hll_div : Tendsto (fun m : ℕ ↦ Real.log (Real.log (m : ℝ)) / (m : ℝ)) atTop (𝓝 0) := by
      simpa using ProbabilityTheory.tendsto_rpow_log_log_div_rpow_atTop 1 zero_lt_one
    have hsqrt_div : Tendsto (fun k : ℕ ↦ a k / (n k : ℝ)) atTop (𝓝 0) := by
      have h1 := Real.continuous_sqrt.continuousAt.tendsto.comp (by
        simpa only [Function.comp_apply, mul_zero] using (hll_div.comp hn_top).const_mul (2 * σSq) :
        Tendsto (fun k : ℕ ↦ 2 * σSq * (Real.log (Real.log (n k : ℝ)) / (n k : ℝ))) atTop (𝓝 0))
      rw [Real.sqrt_zero] at h1
      refine h1.congr' (hn_top.eventually_ge_atTop 16 |>.mono fun k hk16 ↦ ?_)
      have hnk_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hll_nn : 0 ≤ Real.log (Real.log (n k : ℝ)) :=
        (lt_trans zero_lt_one (ProbabilityTheory.one_lt_log_log_of_sixteen_le hk16)).le
      dsimp only [a, Function.comp_apply]
      rw [show 2 * σSq * (Real.log (Real.log (n k : ℝ)) / (n k : ℝ)) =
          (2 * σSq * (n k : ℝ) * Real.log (Real.log (n k : ℝ))) / ((n k : ℝ) ^ 2) by
        field_simp [hnk_pos.ne'], Real.sqrt_div (by positivity), Real.sqrt_sq hnk_pos.le]
    have hprod := (hsqrt_div.mul hn_inv).const_mul ((1 + η / 2) / ((1 + ε) * σSq))
    rw [zero_mul, mul_zero] at hprod
    refine hprod.congr' (hn_top.eventually_ge_atTop 1 |>.mono fun k hk1 ↦ ?_)
    have hnk_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hk1
    dsimp only [t]; field_simp [hnk_pos.ne', hvar.ne', (show 1 + ε ≠ 0 by linarith [hε_mem.1])]
  have hnt3_zero : Tendsto (fun k : ℕ ↦ (n (k + 1) : ℝ) * t k ^ 3) atTop (𝓝 0) := by
    have hll_sq := ProbabilityTheory.tendsto_rpow_log_log_div_rpow_atTop (3 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2)
    have hlim := ((hll_sq.comp hn_top).mul (hn_inv.pow 2)).const_mul
      ((1 + η / 2) ^ 3 * (2 * σSq) ^ (3 / 2 : ℝ) / ((1 + ε) * σSq) ^ 3)
    rw [zero_mul, mul_zero] at hlim
    refine hlim.congr' ((hn_top.eventually_ge_atTop 16).and
      (hn_ratio.eventually (lt_mem_nhds hθ)) |>.mono fun k ⟨hk16, hgt⟩ ↦ ?_)
    have hnk_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnk1_pos : (0 : ℝ) < (n (k + 1) : ℝ) := hnk_pos.trans ((one_lt_div hnk_pos).mp hgt)
    have hll_pos : 0 < Real.log (Real.log (n k : ℝ)) :=
      lt_trans zero_lt_one (ProbabilityTheory.one_lt_log_log_of_sixteen_le hk16)
    have ha3 : a k ^ 3 = (2 * σSq) ^ (3 / 2 : ℝ) * ((n k : ℝ) * (n k : ℝ) ^ (1 / 2 : ℝ)) *
        Real.log (Real.log (n k : ℝ)) ^ (3 / 2 : ℝ) := by
      dsimp only [a]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * ((3 : ℕ) : ℝ) = 3 / 2 by norm_num,
        Real.mul_rpow (by positivity) hll_pos.le, Real.mul_rpow (by positivity) hnk_pos.le,
        show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hnk_pos, Real.rpow_one]
    have hnk_sq : ((n k : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (n k : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnk_pos.le]
    dsimp only [t, Function.comp_apply]; simp only [div_pow, mul_pow]; rw [ha3]
    field_simp [hnk_pos.ne', hnk1_pos.ne', hvar.ne', (show 1 + ε ≠ 0 by linarith [hε_mem.1]),
      (Real.rpow_pos_of_pos hnk_pos (1 / 2 : ℝ)).ne']
    rw [hnk_sq]
  have herr_div : Tendsto (fun k : ℕ ↦
      (C₃ * (n (k + 1) : ℝ) * t k ^ 3 + C₄ * (n (k + 1) : ℝ) * t k ^ 4 +
        C₁ * t k ^ 2 + C₀ * t k + Cc) / Real.log (Real.log (n k : ℝ))) atTop (𝓝 0) := by
    have hnum : Tendsto (fun k : ℕ ↦
        C₃ * ((n (k + 1) : ℝ) * t k ^ 3) + C₄ * (((n (k + 1) : ℝ) * t k ^ 3) * t k) +
          C₁ * t k ^ 2 + C₀ * t k + Cc) atTop (𝓝 Cc) := by
      simpa using ((((hnt3_zero.const_mul C₃).add ((hnt3_zero.mul ht_zero).const_mul C₄)).add
        ((ht_zero.pow 2).const_mul C₁)).add (ht_zero.const_mul C₀)).add tendsto_const_nhds
    have hll_top : Tendsto (fun k : ℕ ↦ Real.log (Real.log (n k : ℝ))) atTop atTop :=
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).comp
        hn_top
    exact (hnum.div_atTop hll_top).congr fun k ↦ by ring
  have hmain_lim : Tendsto (fun k : ℕ ↦
      ((1 + η / 2) ^ 2 / (1 + ε)) * ((n k : ℝ) / (n (k + 1) : ℝ)) -
        (C₃ * (n (k + 1) : ℝ) * t k ^ 3 + C₄ * (n (k + 1) : ℝ) * t k ^ 4 +
          C₁ * t k ^ 2 + C₀ * t k + Cc) / Real.log (Real.log (n k : ℝ)))
      atTop (𝓝 (((1 + η / 2) ^ 2 / (1 + ε)) * θ⁻¹)) := by
    simpa only [sub_zero] using (hn_inv.const_mul ((1 + η / 2) ^ 2 / (1 + ε))).sub herr_div
  have hlim_gt_p : 1 + η / 8 < ((1 + η / 2) ^ 2 / (1 + ε)) * θ⁻¹ := by
    have hdenom_pos : 0 < (1 + ε) * θ := by positivity [hε_mem.1]
    have hrew : ((1 + η / 2) ^ 2 / (1 + ε)) * θ⁻¹ = (1 + η / 2) ^ 2 / ((1 + ε) * θ) := by
      simp only [div_eq_mul_inv, mul_inv, mul_assoc]
    rw [hrew, lt_div_iff₀ hdenom_pos]
    rcases le_or_gt η 2 with hη2 | hη2
    · have hdenom_le : (1 + ε) * θ ≤ (1 + η / 4) ^ 2 := by
        have : 1 + ε ≤ 1 + η / 4 := by dsimp only [ε]; linarith [min_le_left (η / 4) (1 / 2)]
        nlinarith
      exact (mul_le_mul_of_nonneg_left hdenom_le (by positivity)).trans_lt
        (by nlinarith [sq_nonneg η, mul_nonneg (sq_nonneg η) (sub_nonneg.mpr hη2)])
    · have hdenom_le : (1 + ε) * θ ≤ (3 / 2) * (1 + η / 4) := by
        have : 1 + ε ≤ 3 / 2 := by dsimp only [ε]; linarith [min_le_right (η / 4) (1 / 2)]
        nlinarith
      exact (mul_le_mul_of_nonneg_left hdenom_le (by positivity)).trans_lt
        (by nlinarith [sq_nonneg η])
  have := H.isProbabilityMeasure_nu
  filter_upwards [hn_top.eventually_ge_atTop 16, hn_ratio.eventually (lt_mem_nhds hθ),
    ht_zero.eventually (gt_mem_nhds hδ), hmain_lim.eventually (lt_mem_nhds hlim_gt_p)]
    with k hk16 hgt htd hcoef
  have hnk_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk1_pos : (0 : ℝ) < (n (k + 1) : ℝ) := hnk_pos.trans ((one_lt_div hnk_pos).mp hgt)
  have hll_pos : 0 < Real.log (Real.log (n k : ℝ)) :=
    lt_trans zero_lt_one (ProbabilityTheory.one_lt_log_log_of_sixteen_le hk16)
  have ha_pos : 0 < a k := lilDenom_pos_of_sixteen_le hvar hk16
  have ht_pos : 0 < t k := by dsimp only [t]; positivity [hε_mem.1]
  obtain ⟨hint, _, hcgf_hi⟩ := hcgf (n (k + 1)) (t k) (by rw [abs_of_pos ht_pos]; exact htd.le)
  refine (ProbabilityTheory.measureReal_ge_le_of_cgf_le ((1 + η / 2) * a k) ht_pos.le
    hint hcgf_hi).trans (Real.exp_le_exp.mpr ?_)
  rw [abs_of_pos ht_pos]
  have ha_sq : a k ^ 2 = 2 * σSq * (n k : ℝ) * Real.log (Real.log (n k : ℝ)) :=
    Real.sq_sqrt (by positivity)
  have hquad : -(t k) * ((1 + η / 2) * a k) + (1 + ε) * (n (k + 1) : ℝ) * σSq * t k ^ 2 / 2 =
      -(((1 + η / 2) ^ 2 / (1 + ε)) * ((n k : ℝ) / (n (k + 1) : ℝ))) *
        Real.log (Real.log (n k : ℝ)) := by
    have h1ε_ne : 1 + ε ≠ 0 := by linarith [hε_mem.1]
    have h1 : -(t k) * ((1 + η / 2) * a k) + (1 + ε) * (n (k + 1) : ℝ) * σSq * t k ^ 2 / 2 =
        -((1 + η / 2) ^ 2 * a k ^ 2) / (2 * (1 + ε) * (n (k + 1) : ℝ) * σSq) := by
      dsimp only [t]; field_simp [hnk1_pos.ne', hvar.ne', h1ε_ne]; ring
    have hσne : σSq ≠ 0 := hvar.ne'
    rw [h1, ha_sq]; field_simp [hnk1_pos.ne', hσne, h1ε_ne]
  have hmul := mul_le_mul_of_nonneg_right hcoef.le hll_pos.le
  rw [sub_mul, div_mul_cancel₀ _ hll_pos.ne'] at hmul; linarith

private lemma ae_eventually_birkhoffSum_gordinDefect_le_lil
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsOneSidedHolder ρ f)
    (hvar : 0 < asymptoticVariance (oneSidedMarkovShift T) f ν) {η : ℝ} (hη0 : 0 < η) :
    ∀ᵐ x ∂ν, ∀ᶠ n : ℕ in atTop,
      birkhoffSum (oneSidedMarkovShift T) (gordinDefect T ψ lam h ν f) n x ≤
        (1 + η) * Real.sqrt (2 * asymptoticVariance (oneSidedMarkovShift T) f ν * (n : ℝ) *
          Real.log (Real.log (n : ℝ))) := by
  have := H.isProbabilityMeasure_nu
  let σ₁ := oneSidedMarkovShift T; let M := gordinDefect T ψ lam h ν f
  let σSq := asymptoticVariance σ₁ f ν
  have hM_hol : IsOneSidedHolder ρ M := H.isOneSidedHolder_gordinDefect hf
  let BM : ℝ := max (oneSidedSupNorm M) 1
  have hBM_pos : 0 < BM := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have hM_bd : ∀ x, |M x| ≤ BM := fun x ↦
    (abs_apply_le_oneSidedSupNorm hM_hol x).trans (le_max_left _ 1)
  let d : ℝ := min (η / 4) (η ^ 2 * σSq / (16 * BM ^ 2))
  have hd_pos : 0 < d := lt_min (by positivity) (by positivity)
  let θ : ℝ := 1 + d; have hθ : 1 < θ := by dsimp only [θ]; linarith
  have hθ_le : θ ≤ 1 + η / 4 := by
    dsimp only [θ, d]; linarith [min_le_left (η / 4) (η ^ 2 * σSq / (16 * BM ^ 2))]
  let n : ℕ → ℕ := fun k ↦ ⌊θ ^ k⌋₊
  have hn_top := tendsto_floor_pow_atTop hθ; have hn_ratio := tendsto_floor_pow_div_floor_pow hθ
  have hL_ratio : Tendsto (fun k : ℕ ↦ (((n (k + 1) - n k : ℕ) : ℝ) / ((n k : ℕ) : ℝ)))
      atTop (𝓝 d) := by
    refine (by simpa only [θ, add_sub_cancel_left] using hn_ratio.sub_const 1 :
      Tendsto (fun k : ℕ ↦ ((n (k + 1) : ℕ) : ℝ) / ((n k : ℕ) : ℝ) - 1) atTop (𝓝 d)).congr'
      ((hn_top.eventually_ge_atTop 1).and (hn_ratio.eventually (lt_mem_nhds hθ)) |>.mono
        fun k ⟨hk1, hgt⟩ ↦ ?_)
    have hnk_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hk1
    have hlt : n k < n (k + 1) := by exact_mod_cast (one_lt_div hnk_pos).mp hgt
    dsimp only; rw [Nat.cast_sub hlt.le, sub_div, div_self hnk_pos.ne']
  let a : ℕ → ℝ := fun k ↦ Real.sqrt (2 * σSq * (n k : ℝ) * Real.log (Real.log (n k : ℝ)))
  let E : ℕ → Set (OneSidedMarkovSpace T) := fun k ↦
    {x | ∃ m ∈ Set.Icc (n k) (n (k + 1)), (1 + η) * a k ≤ birkhoffSum σ₁ M m x}
  let E₁ : ℕ → Set (OneSidedMarkovSpace T) := fun k ↦
    {x | (1 + η / 2) * a k ≤ birkhoffSum σ₁ M (n (k + 1)) x}
  let E₂ : ℕ → Set (OneSidedMarkovSpace T) := fun k ↦
    {x | ∃ j ≤ n (k + 1) - n k, (η / 2) * a k ≤
      ∑ r ∈ Finset.range j, (-M (σ₁^[n k + (n (k + 1) - n k - 1 - r)] x))}
  have hE_sub (k : ℕ) (hkn : n k ≤ n (k + 1)) : E k ⊆ E₁ k ∪ E₂ k :=
    fun x ⟨m, ⟨_, hmk1⟩, hge⟩ ↦ by
    by_cases h1 : (1 + η / 2) * a k ≤ birkhoffSum σ₁ M (n (k + 1)) x
    · exact Or.inl h1
    · refine Or.inr ⟨n (k + 1) - m, by omega, ?_⟩
      have hsum_eq : ∑ r ∈ Finset.range (n (k + 1) - m),
            (-M (σ₁^[n k + (n (k + 1) - n k - 1 - r)] x)) =
          birkhoffSum σ₁ M m x - birkhoffSum σ₁ M (n (k + 1)) x := by
        have hsplit : birkhoffSum σ₁ M (n (k + 1)) x =
            birkhoffSum σ₁ M m x + ∑ i ∈ Finset.Ico m (n (k + 1)), M (σ₁^[i] x) := by
          simp only [birkhoffSum]; exact (Finset.sum_range_add_sum_Ico _ hmk1).symm
        rw [hsplit, sub_add_cancel_left, Finset.sum_neg_distrib, neg_inj]
        exact Finset.sum_bij (fun r _ ↦ n (k + 1) - 1 - r)
          (fun r hr ↦ Finset.mem_Ico.mpr
            ⟨by have := Finset.mem_range.mp hr; omega, by have := Finset.mem_range.mp hr; omega⟩)
          (fun _ h₁ _ h₂ _ ↦ by
            have := Finset.mem_range.mp h₁; have := Finset.mem_range.mp h₂; omega)
          (fun i hi ↦ by have := Finset.mem_Ico.mp hi; exact ⟨n (k + 1) - 1 - i,
            Finset.mem_range.mpr (by omega), by omega⟩)
          (fun r hr ↦ by have := Finset.mem_range.mp hr; congr 2; omega)
      rw [hsum_eq]; linarith
  have hE_sum : Summable (fun k : ℕ ↦ ν.real (E k)) := by
    have hev : ∀ᶠ k : ℕ in atTop, ν.real (E k) ≤
        Real.exp (-(1 + η / 8) * Real.log (Real.log (n k : ℝ))) +
          Real.exp (-2 * Real.log (Real.log (n k : ℝ))) := by
      filter_upwards [hn_top.eventually_ge_atTop 1, hn_ratio.eventually (lt_mem_nhds hθ),
        H.eventually_endpoint_sum_gordinDefect_le hf hvar hθ hθ_le hη0,
        H.eventually_suffix_sum_gordinDefect_le hf hvar hBM_pos hd_pos hη0
          (min_le_right _ _) hM_bd hn_top hL_ratio] with k hk1 hgt h1 h2
      have hkn : n k ≤ n (k + 1) := by
        exact_mod_cast ((one_lt_div (Nat.cast_pos.mpr hk1)).mp hgt).le
      exact (measureReal_mono (hE_sub k hkn)).trans
        ((measureReal_union_le _ _).trans (add_le_add h1 h2))
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev; rw [← summable_nat_add_iff K]
    exact Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun m ↦ hK (m + K) (Nat.le_add_left K m))
      (((summable_exp_neg_mul_log_log_floor_pow hθ (by linarith)).add
        (summable_exp_neg_mul_log_log_floor_pow hθ one_lt_two)).comp_injective
          (add_left_injective K))
  have hae_not : ∀ᵐ x ∂ν, ∀ᶠ k : ℕ in atTop, x ∉ E k := by
    rw [ae_iff]; exact measure_mono_null (fun x hx ↦ Filter.mem_limsup_iff_frequently_mem.mpr (by
      simpa only [Set.mem_ofPred_eq, Filter.not_eventually, not_not] using hx))
      (ProbabilityTheory.measure_limsup_eq_zero_of_summable_measureReal hE_sum)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hn_top.eventually_ge_atTop 16)
  filter_upwards [hae_not] with x hx; obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hx
  filter_upwards [eventually_ge_atTop (n (max K₀ K₁))] with m hm
  have hex : ∃ j : ℕ, m < n j := (hn_top.eventually_gt_atTop m).exists; let j₀ := Nat.find hex
  have hK_lt : max K₀ K₁ < j₀ := by
    by_contra! hle
    have h1 : n j₀ ≤ n (max K₀ K₁) := Nat.floor_mono (pow_le_pow_right₀ hθ.le hle)
    have h2 : m < n j₀ := Nat.find_spec hex; omega
  let k := j₀ - 1; have hnk_le_m : n k ≤ m := le_of_not_gt (Nat.find_min hex (by omega))
  have hm_le_nk1 : m ≤ n (k + 1) := by rw [show k + 1 = j₀ by omega]; exact (Nat.find_spec hex).le
  have hlt : birkhoffSum σ₁ M m x < (1 + η) * a k := by
    by_contra! hge
    exact hK₁ k ((le_max_right K₀ K₁).trans (by omega)) ⟨m, ⟨hnk_le_m, hm_le_nk1⟩, hge⟩
  exact hlt.le.trans (mul_le_mul_of_nonneg_left
    (lilDenom_mono_of_sixteen_le hvar (hK₀ k ((le_max_left K₀ K₁).trans (by omega))) hnk_le_m)
    (by positivity))

/-- **Upper Law of the Iterated Logarithm for one-sided Hölder observables**: under a Ruelle–Gibbs
equilibrium `ν`, for every `ρ`-Hölder observable `f` with positive asymptotic variance `σ^2 > 0`,
`limsup_{n → ∞} (S_n f(x) - n * ∫ f dν) / √(2 σ^2 n log log n) ≤ 1` in `EReal` for `ν`-a.e. `x`. -/
theorem ae_limsup_birkhoffSum_div_lil_le_one
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsOneSidedHolder ρ f)
    (hvar : 0 < asymptoticVariance (oneSidedMarkovShift T) f ν) :
    ∀ᵐ x ∂ν, Filter.limsup (fun n : ℕ ↦
      (((birkhoffSum (oneSidedMarkovShift T) f n x - (n : ℝ) * ∫ y, f y ∂ν) /
        Real.sqrt (2 * asymptoticVariance (oneSidedMarkovShift T) f ν * (n : ℝ) *
          Real.log (Real.log (n : ℝ))) : ℝ) : EReal)) atTop ≤ (1 : EReal) := by
  let σ₁ := oneSidedMarkovShift T; let σSq := asymptoticVariance σ₁ f ν
  let v := normalizedTransferOp T ψ lam h (poissonOneSided T ψ lam h ν f)
  obtain ⟨hv_hol, hdecomp⟩ := H.gordin_decomp_lil hf; let Bv : ℝ := 2 * oneSidedSupNorm v
  have hv_bd (n : ℕ) (x : OneSidedMarkovSpace T) : |v (σ₁^[n] x) - v x| ≤ Bv :=
    ((abs_sub _ _).trans (add_le_add (abs_apply_le_oneSidedSupNorm hv_hol _)
      (abs_apply_le_oneSidedSupNorm hv_hol _))).trans_eq (two_mul _).symm
  have hall : ∀ q : ℕ, ∀ᵐ x ∂ν, ∀ᶠ n : ℕ in atTop,
      (birkhoffSum σ₁ f n x - (n : ℝ) * ∫ y, f y ∂ν) /
        Real.sqrt (2 * σSq * (n : ℝ) * Real.log (Real.log (n : ℝ))) ≤
      1 + 1 / ((q : ℝ) + 1) := fun q ↦ by
    let η : ℝ := 1 / (2 * ((q : ℝ) + 1)); have hη0 : 0 < η := by positivity
    have hcob_small := ((tendsto_const_nhds (x := Bv)).div_atTop
      (tendsto_lilDenom_atTop hvar)).eventually (gt_mem_nhds hη0) |>.mono fun _ ↦ le_of_lt
    filter_upwards [H.ae_eventually_birkhoffSum_gordinDefect_le_lil hf hvar hη0] with x hx
    filter_upwards [hx, eventually_ge_atTop 16, hcob_small] with n hMn hn16 hbv
    have hden_pos := lilDenom_pos_of_sixteen_le hvar hn16
    rw [hdecomp n x, add_div]; have h1 := (div_le_iff₀ hden_pos).mpr hMn
    have h2 : (v (σ₁^[n] x) - v x) /
        Real.sqrt (2 * σSq * (n : ℝ) * Real.log (Real.log (n : ℝ))) ≤ η :=
      (div_le_div_of_nonneg_right ((le_abs_self _).trans (hv_bd n x)) hden_pos.le).trans hbv
    have h2η : 2 * η = 1 / ((q : ℝ) + 1) := by dsimp only [η]; field_simp
    linarith
  filter_upwards [ae_all_iff.mpr hall] with x hx
  exact ereal_le_coe_of_forall_le_add fun q ↦
    Filter.limsup_le_of_le (h := (hx q).mono fun _ hn ↦ EReal.coe_le_coe_iff.mpr hn)

private lemma asymptoticVariance_neg_eq {f : OneSidedMarkovSpace T → ℝ}
    (hf : IsOneSidedHolder ρ f) :
    asymptoticVariance (oneSidedMarkovShift T) (-f) ν =
      asymptoticVariance (oneSidedMarkovShift T) f ν := by
  rw [H.asymptoticVariance_eq_gordin_l2_sq hf]
  refine asymptoticVariance_eq_of_tendsto ((H.tendsto_variance_birkhoffSum_div hf).congr fun n ↦ ?_)
  congr 1; refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
  rw [show birkhoffSum (oneSidedMarkovShift T) (-f) n x =
      -birkhoffSum (oneSidedMarkovShift T) f n x by simp [birkhoffSum],
    show ∫ y, (-f) y ∂ν = -∫ y, f y ∂ν by simp only [Pi.neg_apply, integral_neg]]; ring

private lemma frequently_lil_block_hit [DecidableEq ι]
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsOneSidedHolder ρ f)
    (hvar : 0 < asymptoticVariance (oneSidedMarkovShift T) f ν)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4) {R : ℕ} (hR4 : 4 ≤ R)
    (hs_le_n_ev : ∀ᶠ k : ℕ in atTop, R ^ (k - 1) + 2 * k ^ 2 + 16 ≤ R ^ k)
    (hL_top : Tendsto (fun k : ℕ ↦ R ^ k - (R ^ (k - 1) + 2 * k ^ 2)) atTop atTop) :
    let σ₁ := oneSidedMarkovShift T; let σSq := asymptoticVariance σ₁ f ν
    let f₀ : OneSidedMarkovSpace T → ℝ := fun y ↦ f y - ∫ z, f z ∂ν
    let n : ℕ → ℕ := fun k ↦ R ^ k; let r : ℕ → ℕ := fun k ↦ k ^ 2
    let s : ℕ → ℕ := fun k ↦ n (k - 1) + 2 * k ^ 2; let L : ℕ → ℕ := fun k ↦ n k - s k
    let a : ℕ → ℝ := fun m ↦ (1 - η / 2) * Real.sqrt (2 * Real.log (Real.log ((m : ℝ) + 16)))
    ∀ᵐ x ∂ν, ∃ᶠ k : ℕ in atTop,
      ∃ y ∈ oneSidedCylinder T (oneSidedPrefixWord (L k + r k) (σ₁^[s k] x)),
        a (L k) * Real.sqrt (σSq * (L k : ℝ)) ≤ birkhoffSum σ₁ f₀ (L k) y := by
  classical
  have := H.isProbabilityMeasure_nu; have hmp := H.measurePreserving_oneSidedMarkovShift_nu
  intro σ₁ σSq f₀ n r s L a
  have hS_f₀ (m : ℕ) (x : OneSidedMarkovSpace T) :
      birkhoffSum σ₁ f₀ m x = birkhoffSum σ₁ f m x - (m : ℝ) * ∫ y, f y ∂ν := by
    simp only [f₀, birkhoffSum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  have h1mη2 : 0 < 1 - η / 2 := by linarith
  have ha_top : Tendsto a atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp ((Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).const_mul_atTop
        two_pos)).const_mul_atTop h1mη2
  have ha_sqrt : Tendsto (fun m : ℕ ↦ a m / Real.sqrt (m : ℝ)) atTop (𝓝 0) := by
    have hll_div := (ProbabilityTheory.tendsto_rpow_log_log_div_rpow_atTop (1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2)).comp (tendsto_add_atTop_nat 16)
    have hratio : Tendsto (fun m : ℕ ↦ Real.sqrt ((m : ℝ) + 16) / Real.sqrt (m : ℝ))
        atTop (𝓝 1) := by
      have h2 := Real.continuous_sqrt.continuousAt.tendsto.comp (by
        simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop) :
        Tendsto (fun m : ℕ ↦ (1 : ℝ) + 16 / (m : ℝ)) atTop (𝓝 1))
      rw [Real.sqrt_one] at h2; refine h2.congr' ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm; dsimp only [Function.comp_apply]
      rw [show (1 : ℝ) + 16 / (m : ℝ) = ((m : ℝ) + 16) / (m : ℝ) by field_simp [hm_pos.ne'],
        Real.sqrt_div (by positivity)]
    have hprod := (hll_div.mul hratio).const_mul ((1 - η / 2) * Real.sqrt 2)
    rw [zero_mul, mul_zero] at hprod
    refine hprod.congr' ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm16_pos : (0 : ℝ) < (m : ℝ) + 16 := by positivity
    dsimp only [a, Function.comp_apply]
    rw [Nat.cast_add, Nat.cast_ofNat, Real.sqrt_mul two_pos.le, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow]
    field_simp [(Real.sqrt_pos.mpr hm_pos).ne', (Real.sqrt_pos.mpr hm16_pos).ne']
  obtain ⟨hp_pos_ev, hp_lim⟩ := H.tendsto_inv_sq_mul_log_prob_birkhoffSum_ge hf hvar ha_top ha_sqrt
  let B : ℕ → Set (OneSidedMarkovSpace T) := fun k ↦
    {x | ∃ y ∈ oneSidedCylinder T (oneSidedPrefixWord (L k + r k) x),
      a (L k) * Real.sqrt (σSq * (L k : ℝ)) ≤ birkhoffSum σ₁ f₀ (L k) y}
  let A : ℕ → Set (OneSidedMarkovSpace T) := fun k ↦ σ₁^[s k] ⁻¹' B k
  let G : (k : ℕ) → Finset (Fin (L k + r k) → ι) := fun k ↦ Finset.univ.filter fun v ↦
    ∃ y ∈ oneSidedCylinder T v, a (L k) * Real.sqrt (σSq * (L k : ℝ)) ≤ birkhoffSum σ₁ f₀ (L k) y
  have hB_eq (k : ℕ) : B k = ⋃ v ∈ G k, oneSidedCylinder T v := by
    ext x; simp only [B, G, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_oneSidedCylinder_iff_oneSidedPrefixWord_eq]
    exact ⟨fun h ↦ ⟨oneSidedPrefixWord (L k + r k) x, h, rfl⟩, fun ⟨v, hv, hxv⟩ ↦ hxv ▸ hv⟩
  have hB_meas (k : ℕ) : MeasurableSet (B k) :=
    hB_eq k ▸ .biUnion (G k).countable_toSet fun v _ ↦ measurableSet_oneSidedCylinder T v
  have hA_meas (k : ℕ) : MeasurableSet (A k) :=
    ((measurable_oneSidedMarkovShift T).iterate (s k)) (hB_meas k)
  let F : (k : ℕ) → Finset (Fin (s k + (L k + r k)) → ι) := fun k ↦
    Finset.univ.filter fun w ↦ (fun i : Fin (L k + r k) ↦ w (Fin.natAdd (s k) i)) ∈ G k
  have hA_eq (k : ℕ) : A k = ⋃ w ∈ F k, oneSidedCylinder T w := by
    ext x; simp only [A, F, Set.mem_preimage, hB_eq k, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_oneSidedCylinder_iff_oneSidedPrefixWord_eq]
    have hshift : (fun i : Fin (L k + r k) ↦
        oneSidedPrefixWord (s k + (L k + r k)) x (Fin.natAdd (s k) i)) =
        oneSidedPrefixWord (L k + r k) (σ₁^[s k] x) := funext fun i ↦ by simp [σ₁, add_comm]
    refine ⟨fun ⟨v, hv, hpre⟩ ↦
        ⟨oneSidedPrefixWord (s k + (L k + r k)) x, by rwa [hshift, hpre], rfl⟩,
      fun ⟨w, hw, hxw⟩ ↦ ⟨fun i ↦ w (Fin.natAdd (s k) i), hw, by rw [← hxw, hshift]⟩⟩
  have hA_prob_eq (k : ℕ) : ν.real (A k) = ν.real (B k) := by
    dsimp only [A]; rw [Measure.real,
      (hmp.iterate (s k)).measure_preimage (hB_meas k).nullMeasurableSet, ← Measure.real]
  have hA_not_summable : ¬ Summable (fun k : ℕ ↦ ν.real (A k)) :=
    lil_block_prob_not_summable hR4 hL_top (fun _ ↦ Nat.sub_le _ _) hη0 hη1 (fun k ↦ by
      have hll_nn : 0 ≤ Real.log (Real.log ((L k : ℝ) + 16)) :=
        (log_log_pos_of_sixteen_le (by linarith [Nat.cast_nonneg (α := ℝ) (L k)])).le
      dsimp only [a]; rw [mul_pow, Real.sq_sqrt (by positivity)]) hp_pos_ev hp_lim fun k ↦ by
      rw [hA_prob_eq k]
      exact measureReal_mono fun x hx ↦
        ⟨x, mem_oneSidedCylinder_oneSidedPrefixWord _ x, by rwa [hS_f₀]⟩
  obtain ⟨D, hD_pos, γ, ⟨hγ0, hγ1⟩, hmix⟩ := H.exists_exp_cylinder_mixing hprim
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hs_le_n_ev.and (eventually_ge_atTop 1))
  let A' : ℕ → Set (OneSidedMarkovSpace T) := fun m ↦ A (m + k₀)
  have hA'_corr : ∀ i j : ℕ, i < j →
      ν.real (A' i ∩ A' j) ≤ (1 + D * γ ^ ((j + k₀) ^ 2)) * ν.real (A' i) * ν.real (A' j) := by
    intro i j hij; let a₁ := i + k₀; let a₂ := j + k₀
    have ha₁_ge : k₀ ≤ a₁ := Nat.le_add_left k₀ i; have ha₁_lt : a₁ < a₂ := by omega
    have hgap : s a₁ + (L a₁ + r a₁) + a₂ ^ 2 ≤ s a₂ := by
      have hlen : s a₁ + (L a₁ + r a₁) = n a₁ + r a₁ := by
        have := (hk₀ a₁ ha₁_ge).1; dsimp only [L, s, n]; omega
      rw [hlen]; have hn_le : n a₁ ≤ n (a₂ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hr_le : r a₁ ≤ a₂ ^ 2 := Nat.pow_le_pow_left (by omega) 2; dsimp only [s]; omega
    have hdisj : (F a₁ : Set (Fin (s a₁ + (L a₁ + r a₁)) → ι)).PairwiseDisjoint
        (oneSidedCylinder T) := fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      hne ((mem_oneSidedCylinder_iff_oneSidedPrefixWord_eq.mp hx₁).symm.trans
        (mem_oneSidedCylinder_iff_oneSidedPrefixWord_eq.mp hx₂))
    have hAi_sum : ν.real (A a₁) = ∑ w ∈ F a₁, ν.real (oneSidedCylinder T w) := by
      rw [hA_eq a₁, measureReal_biUnion_finset hdisj fun w _ ↦ measurableSet_oneSidedCylinder T w]
    have hInter_sum : ν.real (A a₁ ∩ A a₂) =
        ∑ w ∈ F a₁, ν.real (oneSidedCylinder T w ∩ σ₁^[s a₂] ⁻¹' B a₂) := by
      rw [show A a₁ ∩ A a₂ = ⋃ w ∈ F a₁, (oneSidedCylinder T w ∩ σ₁^[s a₂] ⁻¹' B a₂) by
          rw [hA_eq a₁, Set.iUnion₂_inter],
        measureReal_biUnion_finset (fun _ hw₁ _ hw₂ hne ↦ (hdisj hw₁ hw₂ hne).mono
          Set.inter_subset_left Set.inter_subset_left)
          fun w _ ↦ (measurableSet_oneSidedCylinder T w).inter (hA_meas a₂)]
    change ν.real (A a₁ ∩ A a₂) ≤ (1 + D * γ ^ (a₂ ^ 2)) * ν.real (A a₁) * ν.real (A a₂)
    rw [hInter_sum, hA_prob_eq a₂, hAi_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    have hm := (abs_sub_le_iff.mp (hmix (s a₁ + (L a₁ + r a₁)) w (B a₂) (hB_meas a₂) (s a₂)
      (by omega))).1
    have hmul_le : D * γ ^ (s a₂ - (s a₁ + (L a₁ + r a₁))) *
          (ν.real (oneSidedCylinder T w) * ν.real (B a₂)) ≤
        D * γ ^ (a₂ ^ 2) * (ν.real (oneSidedCylinder T w) * ν.real (B a₂)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hγ0.le hγ1.le (by omega)) hD_pos.le)
        (mul_nonneg measureReal_nonneg measureReal_nonneg)
    linarith
  have hc_lim : Tendsto (fun j : ℕ ↦ D * γ ^ ((j + k₀) ^ 2)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity) (fun j ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hγ0.le hγ1.le (calc j ≤ j + k₀ := Nat.le_add_right j k₀
        _ ≤ (j + k₀) * (j + k₀) := Nat.le_mul_self _
        _ = (j + k₀) ^ 2 := (sq _).symm)) hD_pos.le) (by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1).const_mul D)
  have hA'_prob1 : ν (Filter.limsup A' atTop) = 1 :=
    measure_limsup_eq_one_of_asymp_uncorr (fun m ↦ hA_meas (m + k₀))
      ((summable_nat_add_iff k₀).not.mpr hA_not_summable) hc_lim hA'_corr
  have hmeas_ls : MeasurableSet (Filter.limsup A' atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact .iInter fun _ ↦ .iUnion fun m ↦ .iUnion fun _ ↦ hA_meas (m + k₀)
  filter_upwards [ae_iff.mpr ((prob_compl_eq_zero_iff hmeas_ls).mpr hA'_prob1)] with x hx
  rw [Filter.frequently_atTop]; intro N
  obtain ⟨m, hm, hxm⟩ := Filter.frequently_atTop.mp (Filter.mem_limsup_iff_frequently_mem.mp hx) N
  exact ⟨m + k₀, le_add_right hm, hxm⟩

private lemma ae_sub_le_limsup_birkhoffSum_div_lil [DecidableEq ι]
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsOneSidedHolder ρ f)
    (hvar : 0 < asymptoticVariance (oneSidedMarkovShift T) f ν)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4) :
    ∀ᵐ x ∂ν, ((1 - η : ℝ) : EReal) ≤ Filter.limsup (fun n : ℕ ↦
      (((birkhoffSum (oneSidedMarkovShift T) f n x - (n : ℝ) * ∫ y, f y ∂ν) /
        Real.sqrt (2 * asymptoticVariance (oneSidedMarkovShift T) f ν * (n : ℝ) *
          Real.log (Real.log (n : ℝ))) : ℝ) : EReal)) atTop := by
  classical
  have := H.isProbabilityMeasure_nu
  let σ₁ := oneSidedMarkovShift T; let σSq := asymptoticVariance σ₁ f ν
  let f₀ : OneSidedMarkovSpace T → ℝ := fun y ↦ f y - ∫ z, f z ∂ν
  have hf₀_hol : IsOneSidedHolder ρ f₀ := hf.sub (isOneSidedHolder_const H.rho_pos _)
  have hS_f₀ (n : ℕ) (x : OneSidedMarkovSpace T) :
      birkhoffSum σ₁ f₀ n x = birkhoffSum σ₁ f n x - (n : ℝ) * ∫ y, f y ∂ν := by
    simp only [f₀, birkhoffSum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  have hR_lim : Tendsto (fun R : ℕ ↦ (1 - η / 2) * Real.sqrt (1 - 1 / (R : ℝ)) -
      2 / Real.sqrt (R : ℝ)) atTop (𝓝 (1 - η / 2)) := by
    have h1 : Tendsto (fun R : ℕ ↦ 1 - 1 / (R : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun R : ℕ ↦ 2 / Real.sqrt (R : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_apply, Real.sqrt_one, mul_one, sub_zero] using
      ((Real.continuous_sqrt.continuousAt.tendsto.comp h1).const_mul (1 - η / 2)).sub h2
  obtain ⟨R, hR4, _⟩ := ((eventually_ge_atTop 4).and
    (hR_lim.eventually (lt_mem_nhds (by linarith : 1 - 3 * η / 4 < 1 - η / 2)))).exists
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  let n : ℕ → ℕ := fun k ↦ R ^ k; let r : ℕ → ℕ := fun k ↦ k ^ 2
  let g : ℕ → ℕ := fun k ↦ 2 * k ^ 2; let s : ℕ → ℕ := fun k ↦ n (k - 1) + g k
  let L : ℕ → ℕ := fun k ↦ n k - s k
  obtain ⟨hn_top, hg_div_sqrt_n, hs_le_n_ev, hL_div_n, hL_top⟩ := lil_block_geom_setup hR4
  have hhalf_lt : (1 / 2 : ℝ) < 1 - 1 / (R : ℝ) := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
      (by exact_mod_cast hR4 : (4 : ℝ) ≤ R)]
  let a : ℕ → ℝ := fun m ↦ (1 - η / 2) * Real.sqrt (2 * Real.log (Real.log ((m : ℝ) + 16)))
  have hA_ae := H.frequently_lil_block_hit hprim hf hvar hη0 hη1 hR4 hs_le_n_ev hL_top
  have hf_neg : IsOneSidedHolder ρ (-f) := by
    rw [show -f = (fun _ ↦ (0 : ℝ)) - f from funext fun _ ↦ (zero_sub _).symm]
    exact (isOneSidedHolder_const H.rho_pos 0).sub hf
  have hvar_neg : 0 < asymptoticVariance σ₁ (-f) ν := (H.asymptoticVariance_neg_eq hf).symm ▸ hvar
  let den : ℕ → ℝ := fun m ↦ Real.sqrt (2 * σSq * (m : ℝ) * Real.log (Real.log (m : ℝ)))
  have hneg_ae : ∀ᵐ x ∂ν, ∀ᶠ m : ℕ in atTop, -2 * den m ≤ birkhoffSum σ₁ f₀ m x := by
    filter_upwards [H.ae_limsup_birkhoffSum_div_lil_le_one hf_neg hvar_neg] with x hx
    rw [H.asymptoticVariance_neg_eq hf] at hx
    filter_upwards [Filter.eventually_lt_of_limsup_lt
        (hx.trans_lt (EReal.coe_lt_coe_iff.mpr one_lt_two)),
      eventually_ge_atTop 16] with m hm hm16
    have hm_r := EReal.coe_lt_coe_iff.mp hm
    have hneg_eq : birkhoffSum σ₁ (-f) m x - (m : ℝ) * ∫ y, (-f) y ∂ν = -birkhoffSum σ₁ f₀ m x := by
      rw [hS_f₀]; simp only [Pi.neg_apply, integral_neg, birkhoffSum, Finset.sum_neg_distrib]; ring
    rw [hneg_eq, div_lt_iff₀ (lilDenom_pos_of_sixteen_le hvar hm16)] at hm_r; linarith
  let Bf₀ : ℝ := oneSidedSupNorm f₀; let C_hol : ℝ := oneSidedHolderSeminorm ρ f₀ / (1 - ρ)
  let rhs : ℕ → ℝ := fun k ↦
    (1 - η / 2) * Real.sqrt ((L k : ℝ) / (n k : ℝ)) *
      Real.sqrt (Real.log (Real.log ((L k : ℝ) + 16)) / Real.log (Real.log (n k : ℝ))) -
    2 / Real.sqrt (R : ℝ) - (Bf₀ * (g k : ℝ) + C_hol * ρ ^ (r k)) / den (n k)
  have hmain_lim := lil_block_main_lim (η := η) hvar H.rho_pos.le H.rho_lt_one
    (oneSidedSupNorm_nonneg f₀)
    (div_nonneg (oneSidedHolderSeminorm_nonneg H.rho_pos f₀) (sub_pos.mpr H.rho_lt_one).le)
    hn_top (fun k ↦ Nat.sub_le (n k) (s k)) (r := r)
    (fun k ↦ by dsimp only [r]; rw [sq]; exact Nat.le_mul_self k) hg_div_sqrt_n hL_div_n hhalf_lt
  have hmain_ev := (hmain_lim.eventually (lt_mem_nhds (by linarith : 1 - η <
    (1 - η / 2) * Real.sqrt (1 - 1 / (R : ℝ)) - 2 / Real.sqrt (R : ℝ)))).mono fun _ ↦ le_of_lt
  have hnk1_top : Tendsto (fun k : ℕ ↦ n (k - 1)) atTop atTop :=
    hn_top.comp (tendsto_sub_atTop_nat 1)
  filter_upwards [hA_ae, hneg_ae] with x hxA hxneg
  have hev_k : ∀ᶠ k : ℕ in atTop, 16 ≤ n (k - 1) ∧ s k + 16 ≤ n k ∧ 1 ≤ k ∧
      -2 * den (n (k - 1)) ≤ birkhoffSum σ₁ f₀ (n (k - 1)) x ∧ 1 - η ≤ rhs k := by
    filter_upwards [hnk1_top.eventually_ge_atTop 16, hs_le_n_ev, eventually_ge_atTop 1,
      hnk1_top.eventually hxneg, hmain_ev] with k h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  have hfreq_k : ∃ᶠ k : ℕ in atTop, 1 - η ≤ birkhoffSum σ₁ f₀ (n k) x / den (n k) := by
    refine (hxA.and_eventually hev_k).mono fun k ⟨hxAk, hnk1_16, _, hk1, hpref, hmain⟩ ↦ ?_
    have hnk_16 : 16 ≤ n k := by omega
    have hnk_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnk1_pos : (0 : ℝ) < (n (k - 1) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden_pos : 0 < den (n k) := lilDenom_pos_of_sixteen_le hvar hnk_16
    have hlln_pos : 0 < Real.log (Real.log (n k : ℝ)) :=
      lt_trans zero_lt_one (ProbabilityTheory.one_lt_log_log_of_sixteen_le hnk_16)
    have hsplit : birkhoffSum σ₁ f₀ (n k) x = birkhoffSum σ₁ f₀ (n (k - 1)) x +
        birkhoffSum σ₁ f₀ (g k) (σ₁^[n (k - 1)] x) + birkhoffSum σ₁ f₀ (L k) (σ₁^[s k] x) := by
      rw [show n k = s k + L k by dsimp only [L]; omega, birkhoffSum_add_right_apply,
        show s k = n (k - 1) + g k from rfl, birkhoffSum_add_right_apply]
    have hden_prev : den (n (k - 1)) ≤ den (n k) / Real.sqrt (R : ℝ) := by
      have hnk_eq : (n k : ℝ) = (R : ℝ) * (n (k - 1) : ℝ) := by
        dsimp only [n]; rw [show k = (k - 1) + 1 by omega, pow_succ', Nat.cast_mul,
          Nat.add_sub_cancel]
      have hll_le : Real.log (Real.log (n (k - 1) : ℝ)) ≤ Real.log (Real.log (n k : ℝ)) :=
        Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < n (k - 1))))
          (Real.log_le_log hnk1_pos (Nat.cast_le.mpr (Nat.pow_le_pow_right (by omega) (by omega))))
      have hll1_nn : 0 ≤ Real.log (Real.log (n (k - 1) : ℝ)) :=
        (lt_trans zero_lt_one (ProbabilityTheory.one_lt_log_log_of_sixteen_le hnk1_16)).le
      dsimp only [den]
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hR_pos), ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      rw [show 2 * σSq * (n (k - 1) : ℝ) * Real.log (Real.log (n (k - 1) : ℝ)) * (R : ℝ) =
        (2 * σSq * (n k : ℝ)) * Real.log (Real.log (n (k - 1) : ℝ)) by rw [hnk_eq]; ring]
      exact mul_le_mul_of_nonneg_left hll_le (by positivity)
    have hgap_bd : -(Bf₀ * (g k : ℝ)) ≤ birkhoffSum σ₁ f₀ (g k) (σ₁^[n (k - 1)] x) := by
      have habs : |birkhoffSum σ₁ f₀ (g k) (σ₁^[n (k - 1)] x)| ≤ Bf₀ * (g k : ℝ) := by
        rw [birkhoffSum]; exact (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun _ _ ↦ abs_apply_le_oneSidedSupNorm hf₀_hol _).trans_eq
            (by simp [Bf₀, mul_comm]))
      linarith [(abs_le.mp habs).1]
    obtain ⟨y, hy_cyl, hy_ge⟩ := hxAk
    have hhold := abs_birkhoffSum_sub_le_holder_pow H hf₀_hol (fun t ht ↦ by
      simpa only [oneSidedPrefixWord_apply] using (hy_cyl ⟨t, ht⟩).symm :
        OneSidedAgreesUpTo (L k + r k) (σ₁^[s k] x) y)
    have hpiece3 : a (L k) * Real.sqrt (σSq * (L k : ℝ)) - C_hol * ρ ^ (r k) ≤
        birkhoffSum σ₁ f₀ (L k) (σ₁^[s k] x) := by
      have hy' : a (L k) * Real.sqrt (σSq * (L k : ℝ)) ≤ birkhoffSum σ₁ f₀ (L k) y := hy_ge
      linarith [(abs_sub_le_iff.mp hhold).2]
    have haL_eq : (a (L k) * Real.sqrt (σSq * (L k : ℝ))) / den (n k) =
        (1 - η / 2) * Real.sqrt ((L k : ℝ) / (n k : ℝ)) *
          Real.sqrt (Real.log (Real.log ((L k : ℝ) + 16)) / Real.log (Real.log (n k : ℝ))) := by
      have hllL_nn : 0 ≤ Real.log (Real.log ((L k : ℝ) + 16)) :=
        (log_log_pos_of_sixteen_le (by linarith [Nat.cast_nonneg (α := ℝ) (L k)])).le
      have hden_split : den (n k) = Real.sqrt 2 * Real.sqrt σSq * Real.sqrt (n k : ℝ) *
          Real.sqrt (Real.log (Real.log (n k : ℝ))) := by
        dsimp only [den]; rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul two_pos.le]
      have hsq_var :
          Real.sqrt σSq = Real.sqrt (asymptoticVariance (oneSidedMarkovShift T) f ν) := rfl
      have hsq_ne : Real.sqrt σSq ≠ 0 := (Real.sqrt_pos.mpr hvar).ne'
      dsimp only [a]; rw [hden_split, Real.sqrt_mul two_pos.le, Real.sqrt_mul hvar.le, ← hsq_var,
        Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_div hllL_nn]
      field_simp [(Real.sqrt_pos.mpr two_pos).ne', hsq_ne,
        (Real.sqrt_pos.mpr hnk_pos).ne', (Real.sqrt_pos.mpr hlln_pos).ne']
    have hnum_ge : a (L k) * Real.sqrt (σSq * (L k : ℝ)) - 2 * (den (n k) / Real.sqrt (R : ℝ)) -
          (Bf₀ * (g k : ℝ) + C_hol * ρ ^ (r k)) ≤ birkhoffSum σ₁ f₀ (n k) x := by
      rw [hsplit]; linarith
    have hdiv_ge := div_le_div_of_nonneg_right hnum_ge hden_pos.le
    rw [sub_div, sub_div, haL_eq, show 2 * (den (n k) / Real.sqrt (R : ℝ)) / den (n k) =
      2 / Real.sqrt (R : ℝ) by field_simp [hden_pos.ne', (Real.sqrt_pos.mpr hR_pos).ne']] at hdiv_ge
    exact hmain.trans hdiv_ge
  refine Filter.le_limsup_of_frequently_le ?_; rw [Filter.frequently_atTop] at hfreq_k ⊢; intro N
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hn_top.eventually_ge_atTop N)
  obtain ⟨k, hk, hk_ge⟩ := hfreq_k K
  exact ⟨n k, hK k hk, EReal.coe_le_coe_iff.mpr (by rwa [← hS_f₀])⟩

/-- **Lower Law of the Iterated Logarithm for one-sided Hölder observables**: on a primitive
topological Markov shift, under a Ruelle–Gibbs equilibrium `ν`, for every `ρ`-Hölder observable `f`
with positive asymptotic variance `σ^2 > 0`,
`1 ≤ limsup_{n → ∞} (S_n f(x) - n * ∫ f dν) / √(2 σ^2 n log log n)` in `EReal` for `ν`-a.e. `x`. -/
theorem ae_one_le_limsup_birkhoffSum_div_lil [DecidableEq ι]
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsOneSidedHolder ρ f)
    (hvar : 0 < asymptoticVariance (oneSidedMarkovShift T) f ν) :
    ∀ᵐ x ∂ν, (1 : EReal) ≤ Filter.limsup (fun n : ℕ ↦
      (((birkhoffSum (oneSidedMarkovShift T) f n x - (n : ℝ) * ∫ y, f y ∂ν) /
        Real.sqrt (2 * asymptoticVariance (oneSidedMarkovShift T) f ν * (n : ℝ) *
          Real.log (Real.log (n : ℝ))) : ℝ) : EReal)) atTop := by
  filter_upwards [ae_all_iff.mpr fun q : ℕ ↦ H.ae_sub_le_limsup_birkhoffSum_div_lil hprim hf hvar
    (η := 1 / ((q : ℝ) + 5)) (by positivity) (by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) q])]
    with x hx; exact coe_le_ereal_of_forall_sub_le hx

/-- **Law of the Iterated Logarithm for one-sided Hölder observables (`EReal`)**: on a primitive
topological Markov shift, under a Ruelle–Gibbs equilibrium `ν`, for every `ρ`-Hölder observable `f`
with `σ^2 > 0`, `limsup_{n → ∞} (S_n f(x) - n * ∫ f dν) / √(2 σ^2 n log log n) = 1` in `EReal`
for `ν`-a.e. `x`. -/
theorem ae_limsup_birkhoffSum_div_lil_eq_one [DecidableEq ι]
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsOneSidedHolder ρ f)
    (hvar : 0 < asymptoticVariance (oneSidedMarkovShift T) f ν) :
    ∀ᵐ x ∂ν, Filter.limsup (fun n : ℕ ↦
      (((birkhoffSum (oneSidedMarkovShift T) f n x - (n : ℝ) * ∫ y, f y ∂ν) /
        Real.sqrt (2 * asymptoticVariance (oneSidedMarkovShift T) f ν * (n : ℝ) *
          Real.log (Real.log (n : ℝ))) : ℝ) : EReal)) atTop = (1 : EReal) :=
  (H.ae_limsup_birkhoffSum_div_lil_le_one hf hvar).mp
    ((H.ae_one_le_limsup_birkhoffSum_div_lil hprim hf hvar).mono fun _ hge hle ↦
      le_antisymm hle hge)

/-- **Law of the Iterated Logarithm for one-sided Hölder observables (`ℝ`)**: real-valued form of
`ae_limsup_birkhoffSum_div_lil_eq_one`. -/
theorem ae_limsup_birkhoffSum_div_lil_eq_one_real [DecidableEq ι]
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsOneSidedHolder ρ f)
    (hvar : 0 < asymptoticVariance (oneSidedMarkovShift T) f ν) :
    ∀ᵐ x ∂ν, Filter.limsup (fun n : ℕ ↦
      (birkhoffSum (oneSidedMarkovShift T) f n x - (n : ℝ) * ∫ y, f y ∂ν) /
        Real.sqrt (2 * asymptoticVariance (oneSidedMarkovShift T) f ν * (n : ℝ) *
          Real.log (Real.log (n : ℝ)))) atTop = 1 :=
  (H.ae_limsup_birkhoffSum_div_lil_eq_one hprim hf hvar).mono fun _ hx ↦
    limsup_real_eq_of_limsup_ereal_eq hx

/-! ### 4. Law of the Iterated Logarithm for Gibbs Cylinder Measures -/

/-- **Law of the Iterated Logarithm for Gibbs cylinder measures (`EReal`)**: on a primitive
topological Markov shift, under a Ruelle–Gibbs equilibrium `ν` with `ρ_ν > 0` and
`h_ν = sftTopologicalPressure T ψ - ∫ y, ψ y ∂ν`,
`limsup_{n → ∞} (log ν([x|_0^{n-1}]) + h_ν * n) / √(2 ρ_ν n log log n) = 1` in `EReal` a.e. -/
theorem ae_limsup_log_cylinder_div_lil_eq_one [DecidableEq ι]
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    (hvar : 0 < asymptoticVariance (oneSidedMarkovShift T) ψ ν) :
    ∀ᵐ x ∂ν, Filter.limsup (fun n : ℕ ↦
      (((Real.log (ν.real (oneSidedCylinder T (oneSidedPrefixWord n x))) +
          (sftTopologicalPressure T ψ - ∫ y, ψ y ∂ν) * (n : ℝ)) /
        Real.sqrt (2 * asymptoticVariance (oneSidedMarkovShift T) ψ ν * (n : ℝ) *
          Real.log (Real.log (n : ℝ))) : ℝ) : EReal)) atTop = (1 : EReal) := by
  obtain ⟨C₁, C₂, hC₁_pos, hC₁_le, hbds⟩ := H.gibbs_cylinder_bounds hprim
  have hC₂_pos : 0 < C₂ := hC₁_pos.trans_le hC₁_le; let B : ℝ := max |Real.log C₁| |Real.log C₂|
  let σ₁ := oneSidedMarkovShift T; let ρν := asymptoticVariance σ₁ ψ ν
  let R : ℕ → OneSidedMarkovSpace T → ℝ := fun n x ↦
    (Real.log (ν.real (oneSidedCylinder T (oneSidedPrefixWord n x))) +
        (sftTopologicalPressure T ψ - ∫ y, ψ y ∂ν) * (n : ℝ)) -
      (birkhoffSum σ₁ ψ n x - (n : ℝ) * ∫ y, ψ y ∂ν)
  have hR_bd (n : ℕ) (x : OneSidedMarkovSpace T) : |R n x| ≤ B := by
    have h := hbds n (oneSidedPrefixWord n x) x (mem_oneSidedCylinder_oneSidedPrefixWord n x)
    have hpos_rhs : 0 < lam⁻¹ ^ n * Real.exp (birkhoffSum σ₁ ψ n x) :=
      mul_pos (pow_pos (inv_pos.mpr H.eigval_pos) n) (Real.exp_pos _)
    have hlog_rhs : Real.log (lam⁻¹ ^ n * Real.exp (birkhoffSum σ₁ ψ n x)) =
        birkhoffSum σ₁ ψ n x - (n : ℝ) * Real.log lam := by
      rw [Real.log_mul (pow_pos (inv_pos.mpr H.eigval_pos) n).ne' (Real.exp_pos _).ne',
        Real.log_pow, Real.log_inv, Real.log_exp]; ring
    have hlo : Real.log C₁ ≤ R n x := by
      have h1 := Real.log_le_log (mul_pos hC₁_pos hpos_rhs) h.1
      rw [Real.log_mul hC₁_pos.ne' hpos_rhs.ne', hlog_rhs] at h1
      dsimp only [R]; rw [H.sftTopologicalPressure_eq_log_eigval]; linarith
    have hhi : R n x ≤ Real.log C₂ := by
      have h2 := Real.log_le_log ((mul_pos hC₁_pos hpos_rhs).trans_le h.1) h.2
      rw [Real.log_mul hC₂_pos.ne' hpos_rhs.ne', hlog_rhs] at h2
      dsimp only [R]; rw [H.sftTopologicalPressure_eq_log_eigval]; linarith
    exact abs_le.mpr
      ⟨by linarith [neg_abs_le (Real.log C₁), le_max_left |Real.log C₁| |Real.log C₂|],
       by linarith [le_abs_self (Real.log C₂), le_max_right |Real.log C₁| |Real.log C₂|]⟩
  filter_upwards [H.ae_limsup_birkhoffSum_div_lil_eq_one hprim H.isOneSidedHolder_potential hvar]
    with x hx
  have hR_zero : Tendsto (fun n : ℕ ↦ R n x /
      Real.sqrt (2 * ρν * (n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact div_le_div_of_nonneg_right (hR_bd n x) (Real.sqrt_nonneg _))
      ((tendsto_const_nhds (x := B)).div_atTop (tendsto_lilDenom_atTop hvar))
  have hadd := limsup_ereal_add_of_tendsto_zero (c := 1) hx hR_zero
  rwa [show (fun n : ℕ ↦ ((((birkhoffSum σ₁ ψ n x - (n : ℝ) * ∫ y, ψ y ∂ν) /
        Real.sqrt (2 * ρν * (n : ℝ) * Real.log (Real.log (n : ℝ))) +
      R n x / Real.sqrt (2 * ρν * (n : ℝ) * Real.log (Real.log (n : ℝ)))) : ℝ) : EReal)) =
    fun n : ℕ ↦ (((Real.log (ν.real (oneSidedCylinder T (oneSidedPrefixWord n x))) +
        (sftTopologicalPressure T ψ - ∫ y, ψ y ∂ν) * (n : ℝ)) /
      Real.sqrt (2 * asymptoticVariance (oneSidedMarkovShift T) ψ ν * (n : ℝ) *
        Real.log (Real.log (n : ℝ))) : ℝ) : EReal) from
    funext fun n ↦ by dsimp only [R, σ₁, ρν]; rw [← add_div]; congr 2; ring] at hadd

/-- **Law of the Iterated Logarithm for Gibbs cylinder measures (`ℝ`)**: real-valued form of
`ae_limsup_log_cylinder_div_lil_eq_one`. -/
theorem ae_limsup_log_cylinder_div_lil_eq_one_real [DecidableEq ι]
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    (hvar : 0 < asymptoticVariance (oneSidedMarkovShift T) ψ ν) :
    ∀ᵐ x ∂ν, Filter.limsup (fun n : ℕ ↦
      (Real.log (ν.real (oneSidedCylinder T (oneSidedPrefixWord n x))) +
          (sftTopologicalPressure T ψ - ∫ y, ψ y ∂ν) * (n : ℝ)) /
        Real.sqrt (2 * asymptoticVariance (oneSidedMarkovShift T) ψ ν * (n : ℝ) *
          Real.log (Real.log (n : ℝ)))) atTop = 1 :=
  (H.ae_limsup_log_cylinder_div_lil_eq_one hprim hvar).mono fun _ hx ↦
    limsup_real_eq_of_limsup_ereal_eq hx
end IsRuelleGibbsEquilibrium
/-! ### 5. Concrete `[Nontrivial]` Positive and Sharpness Witnesses -/
private lemma nontrivial_oneSidedFullFinTwo : Nontrivial (OneSidedMarkovSpace (FullRel (Fin 2))) :=
  ⟨⟨constOneSidedFull 0, constOneSidedFull 1, fun h ↦ by
    have h0 := congrFun (congrArg Subtype.val h) 0; simp at h0⟩⟩

/-- Concrete `[Nontrivial]` positive witness: on `OneSidedMarkovSpace (FullRel (Fin 2))`, the
`(1/3, 2/3)` binary Bernoulli Ruelle–Gibbs equilibrium has strictly positive variance and obeys
the LIL for Gibbs cylinder measures in both `EReal` and `ℝ`. -/
theorem bernoulli_fin_two_nonuniform_lil_witness :
    Nontrivial (OneSidedMarkovSpace (FullRel (Fin 2))) ∧
      let p : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 3 else 2 / 3
      let ν := bernoulliOneSidedMeasure p; let ψ := bernoulliPotential p
      let σ₁ := oneSidedMarkovShift (FullRel (Fin 2))
      let hν := sftTopologicalPressure (FullRel (Fin 2)) ψ - ∫ y, ψ y ∂ν
      let ρν := asymptoticVariance σ₁ ψ ν
      (0 < ρν) ∧ (∀ᵐ x ∂ν, Filter.limsup (fun n : ℕ ↦
        (((Real.log (ν.real (oneSidedCylinder (FullRel (Fin 2)) (oneSidedPrefixWord n x))) +
            hν * (n : ℝ)) /
          Real.sqrt (2 * ρν * (n : ℝ) * Real.log (Real.log (n : ℝ))) : ℝ) : EReal))
        atTop = (1 : EReal)) ∧
      (∀ᵐ x ∂ν, Filter.limsup (fun n : ℕ ↦
        (Real.log (ν.real (oneSidedCylinder (FullRel (Fin 2)) (oneSidedPrefixWord n x))) +
            hν * (n : ℝ)) /
          Real.sqrt (2 * ρν * (n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop = 1) := by
  refine ⟨nontrivial_oneSidedFullFinTwo, ?_⟩
  let p : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 3 else 2 / 3
  have hp0 : ∀ i : Fin 2, 0 < p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hp1 : ∑ i : Fin 2, p i = 1 := by rw [Fin.sum_univ_two]; norm_num [p]
  obtain ⟨_, H⟩ := exists_isRuelleGibbsEquilibrium_bernoulli hp0 hp1 (ρ := 1 / 2) (by norm_num)
    (by norm_num)
  have hvar : 0 < asymptoticVariance (oneSidedMarkovShift (FullRel (Fin 2)))
      (bernoulliPotential p) (bernoulliOneSidedMeasure p) :=
    (asymptoticVariance_bernoulliPotential_pos_iff hp0 hp1).mpr ⟨0, 1, by norm_num [p]⟩
  exact ⟨hvar, H.ae_limsup_log_cylinder_div_lil_eq_one isPrimitive_transitionMatrix_fullRel hvar,
    H.ae_limsup_log_cylinder_div_lil_eq_one_real isPrimitive_transitionMatrix_fullRel hvar⟩

/-- Concrete `[Nontrivial]` sharpness witness: on `OneSidedMarkovSpace (FullRel (Fin 2))`, the
uniform `(1/2, 1/2)` Bernoulli equilibrium at potential `0` has vanishing `ρ_ν = 0` and zero
centered log cylinder measures for all `n` and `x`. -/
theorem bernoulli_fin_two_uniform_lil_sharpness_witness :
    Nontrivial (OneSidedMarkovSpace (FullRel (Fin 2))) ∧
      let ν := bernoulliOneSidedFinTwo; let σ₁ := oneSidedMarkovShift (FullRel (Fin 2))
      let ψ : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ := 0
      let hν := sftTopologicalPressure (FullRel (Fin 2)) ψ - ∫ y, ψ y ∂ν
      asymptoticVariance σ₁ ψ ν = 0 ∧ hν = Real.log 2 ∧
      ∀ (n : ℕ) (x : OneSidedMarkovSpace (FullRel (Fin 2))),
        Real.log (ν.real (oneSidedCylinder (FullRel (Fin 2)) (oneSidedPrefixWord n x))) +
          hν * (n : ℝ) = 0 := by
  refine ⟨nontrivial_oneSidedFullFinTwo, ?_⟩
  let H := isRuelleGibbsEquilibrium_bernoulli_fin_two (ρ := 1 / 2) (by norm_num) (by norm_num)
  have hhν : sftTopologicalPressure (FullRel (Fin 2)) 0 -
      ∫ y, (0 : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ) y ∂bernoulliOneSidedFinTwo =
      Real.log 2 := by
    rw [H.sftTopologicalPressure_eq_log_eigval]; simp only [Pi.zero_apply, integral_zero, sub_zero]
  refine ⟨asymptoticVariance_zero _ _, hhν, fun n x ↦ ?_⟩; let w := oneSidedPrefixWord n x
  let ind : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ :=
    (oneSidedCylinder (FullRel (Fin 2)) w).indicator (fun _ ↦ 1)
  have hind_bd : ∀ z, |ind z| ≤ (1 : ℝ) := fun z ↦ by
    by_cases hz : z ∈ oneSidedCylinder (FullRel (Fin 2)) w <;> simp [ind, hz]
  have hiter_one : ∀ z : OneSidedMarkovSpace (FullRel (Fin 2)),
      (sftTransferOp (FullRel (Fin 2)) 0)^[n] ind z = 1 := fun z ↦ by
    classical
    have hadm (u : Fin n → Fin 2) :
        IsAdmissibleWord (FullRel (Fin 2)) (Fin.snoc u (z.1 0)) := fun _ _ ↦ trivial
    rw [sftTransferOp_iterate_eq_sum_word,
      Finset.sum_eq_single w (fun u _ huw ↦ ?_) (fun h ↦ absurd (Finset.mem_univ w) h)]
    · split_ifs with hw
      · simp [ind, birkhoffSum]
      · exact absurd (hadm w) hw
    · split_ifs with hw
      · dsimp only [ind]
        rw [Set.indicator_of_notMem (by rw [mem_oneSidedCylinder_iff_oneSidedPrefixWord_eq,
          oneSidedPrefixWord_oneSidedWordBranch]; exact huw), mul_zero]
      · exact absurd (hadm u) hw
  have hint := H.integral_sftTransferOp_iterate_m
    (measurable_const.indicator (measurableSet_oneSidedCylinder _ w)) ⟨1, hind_bd⟩ n
  have hint_lhs :
      ∫ z, (sftTransferOp (FullRel (Fin 2)) 0)^[n] ind z ∂bernoulliOneSidedFinTwo = 1 := by
    have hfn : (fun z ↦ (sftTransferOp (FullRel (Fin 2)) 0)^[n] ind z) = fun _ ↦ (1 : ℝ) :=
      funext hiter_one
    rw [hfn, integral_const, probReal_univ, one_smul]
  rw [hint_lhs, integral_indicator (measurableSet_oneSidedCylinder _ w), setIntegral_const,
    smul_eq_mul, mul_one] at hint
  have hcyl : bernoulliOneSidedFinTwo.real (oneSidedCylinder (FullRel (Fin 2)) w) =
      (2 : ℝ)⁻¹ ^ n := by rw [inv_pow]; exact eq_inv_of_mul_eq_one_right hint.symm
  rw [hhν, hcyl, Real.log_pow, Real.log_inv]; ring
end Dynamics
